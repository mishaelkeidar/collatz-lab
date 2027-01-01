// Collatz record search with versioned, crash-safe checkpoints.
// Usage: ./search <limit> <checkpoint_file>
// Legacy five-integer checkpoints remain readable; all new writes use v2.
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

#ifdef _WIN32
#include <windows.h>
#include <io.h>
#include <process.h>
#include <fcntl.h>
#include <sys/stat.h>
#define get_process_id _getpid
#define sync_file(fd) _commit(fd)
#define file_descriptor _fileno
#else
#include <unistd.h>
#include <fcntl.h>
#define get_process_id getpid
#define sync_file(fd) fsync(fd)
#define file_descriptor fileno
#endif

#define CHECKPOINT_VERSION 2
#define CHECKPOINT_BUFFER_SIZE 1024
#define CHUNK_SIZE UINT64_C(10000000)

typedef struct {
    uint64_t saved_limit, next_start, best_start, best_steps, peak_start, peak_value;
} checkpoint_t;

static uint64_t fnv1a64(const char *data, size_t length) {
    uint64_t hash = UINT64_C(14695981039346656037);
    size_t i;
    for (i = 0; i < length; ++i) {
        hash ^= (unsigned char)data[i];
        hash *= UINT64_C(1099511628211);
    }
    return hash;
}

static int valid_state(const checkpoint_t *cp, uint64_t requested_limit) {
    if (cp->next_start < 2 || cp->best_start == 0 || cp->peak_start == 0 ||
        cp->best_start >= cp->next_start || cp->peak_start >= cp->next_start ||
        cp->best_steps > UINT64_C(100000) || cp->peak_value < cp->peak_start)
        return 0;
    if (cp->saved_limit != 0 && cp->next_start > cp->saved_limit + 1)
        return 0;
    return requested_limit >= cp->next_start - 1;
}

static int read_checkpoint(const char *path, uint64_t requested_limit, checkpoint_t *cp) {
    FILE *file = fopen(path, "rb");
    char buffer[CHECKPOINT_BUFFER_SIZE];
    size_t length;
    unsigned long long v[6];
    int consumed = 0;

    if (!file) {
        if (errno == ENOENT) {
            cp->saved_limit = 0; cp->next_start = 1;
            cp->best_start = 1; cp->best_steps = 0;
            cp->peak_start = 1; cp->peak_value = 1;
            return 1;
        }
        fprintf(stderr, "checkpoint: cannot open '%s': %s\n", path, strerror(errno));
        return 0;
    }
    length = fread(buffer, 1, sizeof(buffer) - 1, file);
    if (ferror(file) || !feof(file)) {
        fprintf(stderr, "checkpoint: read error or file exceeds %u bytes\n",
                (unsigned)(sizeof(buffer) - 1));
        fclose(file);
        return 0;
    }
    if (fclose(file) != 0) {
        fprintf(stderr, "checkpoint: close failed while reading '%s'\n", path);
        return 0;
    }
    buffer[length] = '\0';

    if (strncmp(buffer, "COLLATZ_CHECKPOINT 2\n", 21) == 0) {
        char *checksum_line = strstr(buffer, "checksum=");
        unsigned long long recorded_checksum;
        size_t payload_length;
        uint64_t actual_checksum;
        int trailer_used = 0;
        if (!checksum_line || checksum_line == buffer || checksum_line[-1] != '\n') {
            fprintf(stderr, "checkpoint: missing or misplaced checksum\n");
            return 0;
        }
        payload_length = (size_t)(checksum_line - buffer);
        if (sscanf(checksum_line, "checksum=%16llx\n%n",
                   &recorded_checksum, &trailer_used) != 1 ||
            checksum_line[trailer_used] != '\0') {
            fprintf(stderr, "checkpoint: malformed checksum trailer\n");
            return 0;
        }
        actual_checksum = fnv1a64(buffer, payload_length);
        if (actual_checksum != (uint64_t)recorded_checksum) {
            fprintf(stderr, "checkpoint: checksum mismatch; refusing unsafe resume\n");
            return 0;
        }
        if (sscanf(buffer,
                   "COLLATZ_CHECKPOINT 2\n"
                   "limit=%llu\nnext_start=%llu\nbest_start=%llu\n"
                   "best_steps=%llu\npeak_start=%llu\npeak_value=%llu\n%n",
                   &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &consumed) != 6 ||
            (size_t)consumed != payload_length) {
            fprintf(stderr, "checkpoint: malformed v2 payload\n");
            return 0;
        }
        cp->saved_limit = (uint64_t)v[0]; cp->next_start = (uint64_t)v[1];
        cp->best_start = (uint64_t)v[2]; cp->best_steps = (uint64_t)v[3];
        cp->peak_start = (uint64_t)v[4]; cp->peak_value = (uint64_t)v[5];
    } else {
        // Strict compatibility reader for the historical five-integer format.
        if (sscanf(buffer, "%llu %llu %llu %llu %llu %n",
                   &v[1], &v[2], &v[3], &v[4], &v[5], &consumed) != 5) {
            fprintf(stderr, "checkpoint: unknown format or malformed legacy record\n");
            return 0;
        }
        while (buffer[consumed] == ' ' || buffer[consumed] == '\t' ||
               buffer[consumed] == '\r' || buffer[consumed] == '\n') ++consumed;
        if (buffer[consumed] != '\0') {
            fprintf(stderr, "checkpoint: trailing data in legacy record\n");
            return 0;
        }
        cp->saved_limit = 0; // The legacy format did not record its requested limit.
        cp->next_start = (uint64_t)v[1]; cp->best_start = (uint64_t)v[2];
        cp->best_steps = (uint64_t)v[3]; cp->peak_start = (uint64_t)v[4];
        cp->peak_value = (uint64_t)v[5];
    }
    if (!valid_state(cp, requested_limit)) {
        fprintf(stderr, "checkpoint: invalid or incompatible state for limit %" PRIu64 "\n",
                requested_limit);
        return 0;
    }
    return 1;
}

static int write_checkpoint_atomic(const char *path, uint64_t limit, const checkpoint_t *cp) {
    char payload[512], complete[640], temporary[PATH_MAX];
    int n, complete_length, fd = -1, attempt;
    FILE *file;
    size_t payload_length;
    uint64_t checksum;

    n = snprintf(payload, sizeof(payload),
        "COLLATZ_CHECKPOINT %d\nlimit=%" PRIu64 "\nnext_start=%" PRIu64
        "\nbest_start=%" PRIu64 "\nbest_steps=%" PRIu64
        "\npeak_start=%" PRIu64 "\npeak_value=%" PRIu64 "\n",
        CHECKPOINT_VERSION, limit, cp->next_start, cp->best_start,
        cp->best_steps, cp->peak_start, cp->peak_value);
    if (n < 0 || (size_t)n >= sizeof(payload)) {
        fprintf(stderr, "checkpoint: cannot serialize state\n"); return 0;
    }
    payload_length = (size_t)n;
    checksum = fnv1a64(payload, payload_length);
    n = snprintf(complete, sizeof(complete), "%schecksum=%016" PRIx64 "\n",
                 payload, checksum);
    if (n < 0 || (size_t)n >= sizeof(complete)) {
        fprintf(stderr, "checkpoint: serialized record is too large\n"); return 0;
    }
    complete_length = n;

    for (attempt = 0; attempt < 100; ++attempt) {
        n = snprintf(temporary, sizeof(temporary), "%s.tmp.%lu.%d",
                     path, (unsigned long)get_process_id(), attempt);
        if (n < 0 || (size_t)n >= sizeof(temporary)) {
            fprintf(stderr, "checkpoint: temporary path is too long\n"); return 0;
        }
#ifdef _WIN32
        fd = _open(temporary, _O_CREAT | _O_EXCL | _O_WRONLY | _O_BINARY,
                   _S_IREAD | _S_IWRITE);
#else
        fd = open(temporary, O_CREAT | O_EXCL | O_WRONLY, 0600);
#endif
        if (fd >= 0) break;
        if (errno != EEXIST) {
            fprintf(stderr, "checkpoint: cannot create temporary file: %s\n",
                    strerror(errno)); return 0;
        }
    }
    if (fd < 0) {
        fprintf(stderr, "checkpoint: could not reserve a unique temporary file\n"); return 0;
    }
#ifdef _WIN32
    file = _fdopen(fd, "wb");
#else
    file = fdopen(fd, "wb");
#endif
    if (!file) {
#ifdef _WIN32
        _close(fd);
#else
        close(fd);
#endif
        remove(temporary);
        fprintf(stderr, "checkpoint: cannot open temporary stream\n"); return 0;
    }
    if (fwrite(complete, 1, (size_t)complete_length, file) != (size_t)complete_length ||
        fflush(file) != 0 || sync_file(file_descriptor(file)) != 0) {
        fprintf(stderr, "checkpoint: write/flush/sync failed: %s\n", strerror(errno));
        fclose(file); remove(temporary); return 0;
    }
    if (fclose(file) != 0) {
        fprintf(stderr, "checkpoint: closing temporary file failed\n");
        remove(temporary); return 0;
    }
#ifdef _WIN32
    if (!MoveFileExA(temporary, path, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)) {
        fprintf(stderr, "checkpoint: atomic replacement failed (Windows error %lu)\n",
                (unsigned long)GetLastError());
        remove(temporary); return 0;
    }
#else
    if (rename(temporary, path) != 0) {
        fprintf(stderr, "checkpoint: atomic replacement failed: %s\n", strerror(errno));
        remove(temporary); return 0;
    }
#endif
    return 1;
}

int main(int argc, char **argv) {
    uint64_t limit, base;
    char *endptr = NULL;
    unsigned long long parsed_limit;
    checkpoint_t cp;

    if (argc != 3) {
        fprintf(stderr, "usage: %s <limit> <checkpoint_file>\n", argv[0]); return 1;
    }
    errno = 0;
    parsed_limit = strtoull(argv[1], &endptr, 10);
    if (errno != 0 || endptr == argv[1] || *endptr != '\0' ||
        parsed_limit == 0 || parsed_limit >= UINT64_MAX) {
        fprintf(stderr, "limit must be an integer in [1, UINT64_MAX-1]\n"); return 1;
    }
    limit = (uint64_t)parsed_limit;
    if (!read_checkpoint(argv[2], limit, &cp)) return 4;

    if (cp.next_start > limit) {
        printf("already done up to %" PRIu64 "\n", limit);
        printf("longest: start=%" PRIu64 " steps=%" PRIu64 "\n", cp.best_start, cp.best_steps);
        printf("highest peak: start=%" PRIu64 " peak=%" PRIu64 "\n", cp.peak_start, cp.peak_value);
        return 0;
    }

    base = cp.next_start;
    while (base <= limit) {
        uint64_t end = (limit - base >= CHUNK_SIZE - 1) ? base + CHUNK_SIZE - 1 : limit;
        uint64_t n0;
        for (n0 = base; n0 <= end; ++n0) {
            uint64_t n = n0, steps = 0, peak = n0;
            while (n != 1) {
                if (n & UINT64_C(1)) {
                    if (n > (UINT64_MAX - 1) / 3) {
                        fprintf(stderr, "OVERFLOW RISK: start=%" PRIu64 " n=%" PRIu64 "\n", n0, n);
                        return 3;
                    }
                    n = 3 * n + 1;
                    if (n > peak) peak = n;
                    ++steps;
                } else {
                    unsigned tz = (unsigned)__builtin_ctzll(n);
                    n >>= tz; steps += tz;
                }
                if (steps > UINT64_C(100000)) {
                    fprintf(stderr, "UNUSUAL: start=%" PRIu64 " exceeded 100000 steps\n", n0);
                    return 2;
                }
            }
            if (steps > cp.best_steps) { cp.best_steps = steps; cp.best_start = n0; }
            if (peak > cp.peak_value) { cp.peak_value = peak; cp.peak_start = n0; }
        }
        cp.next_start = end + 1;
        cp.saved_limit = limit;
        if (!write_checkpoint_atomic(argv[2], limit, &cp)) return 5;
        printf("checked up to %" PRIu64 "; longest start=%" PRIu64
               " steps=%" PRIu64 "; highest peak start=%" PRIu64
               " peak=%" PRIu64 "\n",
               end, cp.best_start, cp.best_steps, cp.peak_start, cp.peak_value);
        fflush(stdout);
        if (end == limit) break;
        base = end + 1;
    }
    printf("done up to %" PRIu64 "\n", limit);
    return 0;
}
