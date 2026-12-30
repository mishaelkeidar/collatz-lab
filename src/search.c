// Collatz record search with checkpointing.
// Usage: ./search <limit> <checkpoint_file>
// Searches starting values up to limit, tracking the longest
// stopping time and the highest peak. Resumes from checkpoint.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s <limit> <checkpoint_file>\n", argv[0]);
        return 1;
    }
    uint64_t limit = strtoull(argv[1], NULL, 10);
    const char *ckpt_path = argv[2];

    uint64_t start = 1;
    uint64_t best_start = 1, best_steps = 0;
    uint64_t peak_start = 1, peak_value = 1;

    FILE *f = fopen(ckpt_path, "r");
    if (f) {
        if (fscanf(f, "%llu %llu %llu %llu %llu",
                   (unsigned long long *)&start,
                   (unsigned long long *)&best_start,
                   (unsigned long long *)&best_steps,
                   (unsigned long long *)&peak_start,
                   (unsigned long long *)&peak_value) != 5) {
            start = 1;
        }
        fclose(f);
    }
    if (start > limit) {
        printf("already done up to %llu\n", (unsigned long long)limit);
        printf("longest: start=%llu steps=%llu\n",
               (unsigned long long)best_start, (unsigned long long)best_steps);
        printf("highest peak: start=%llu peak=%llu\n",
               (unsigned long long)peak_start, (unsigned long long)peak_value);
        return 0;
    }

    const uint64_t chunk = 10000000ULL;
    for (uint64_t base = start; base <= limit; base += chunk) {
        uint64_t end = base + chunk - 1;
        if (end > limit) end = limit;
        for (uint64_t n0 = base; n0 <= end; n0++) {
            uint64_t n = n0, steps = 0, peak = n0;
            while (n != 1) {
                if (n & 1ULL) {
                    if (n > (UINT64_MAX - 1) / 3) {
                        printf("OVERFLOW RISK: start=%llu n=%llu\n",
                               (unsigned long long)n0, (unsigned long long)n);
                        return 3;
                    }
                    n = 3 * n + 1;
                    if (n > peak) peak = n;
                    steps++;
                } else {
                    // count trailing zeros and divide at once
                    unsigned tz = __builtin_ctzll(n);
                    n >>= tz;
                    steps += tz;
                }
                if (steps > 100000) { // safety: would be a sensation
                    printf("UNUSUAL: start=%llu exceeded 100000 steps\n",
                           (unsigned long long)n0);
                    return 2;
                }
            }
            if (steps > best_steps) { best_steps = steps; best_start = n0; }
            if (peak > peak_value) { peak_value = peak; peak_start = n0; }
        }
        // checkpoint after each chunk: next start + records so far
        FILE *out = fopen(ckpt_path, "w");
        if (out) {
            fprintf(out, "%llu %llu %llu %llu %llu\n",
                    (unsigned long long)(end + 1),
                    (unsigned long long)best_start,
                    (unsigned long long)best_steps,
                    (unsigned long long)peak_start,
                    (unsigned long long)peak_value);
            fclose(out);
        }
        printf("checked up to %llu; longest start=%llu steps=%llu; "
               "highest peak start=%llu peak=%llu\n",
               (unsigned long long)end,
               (unsigned long long)best_start, (unsigned long long)best_steps,
               (unsigned long long)peak_start, (unsigned long long)peak_value);
        fflush(stdout);
    }
    printf("done up to %llu\n", (unsigned long long)limit);
    return 0;
}
