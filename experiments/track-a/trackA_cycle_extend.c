/* Track A: exhaustive composition check for Collatz cycles, m odd elements.
   Enumerates a_1..a_m >= 1, sum A, with 3^m < 2^A and 3^m*2^A <= 10^m
   (the latter from x_i >= 3 for a nontrivial cycle).
   Checks C mod (2^A - 3^m) == 0 where
   C = sum_{j=0}^{m-1} 3^(m-1-j) 2^(a_1+...+a_j).
   Candidates (rare) are printed for exact verification in Python.
   All arithmetic exact (__int128 for modular products). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int m, A;
static unsigned __int128 denom;
static uint64_t pow3mod[64], pow2mod[64];
static long long tested = 0;
static int a[64];

static void rec(int j, int prefix, uint64_t partial) {
    /* add term j: 3^(m-1-j) * 2^prefix  (mod denom) */
    uint64_t d = (uint64_t)denom;
    uint64_t term = (uint64_t)((unsigned __int128)pow3mod[m-1-j] * pow2mod[prefix] % d);
    partial += term; if (partial >= d) partial -= d; /* term,partial < d but sum may exceed 2d? no: both <d */
    if (j == m-1) {
        int last = A - prefix;
        if (last < 1) return;
        a[j] = last;
        tested++;
        if (partial == 0) {
            printf("CANDIDATE m=%d A=%d a=", m, A);
            for (int i=0;i<m;i++) printf("%d%s", a[i], i+1<m?",":"\n");
            fflush(stdout);
        }
        return;
    }
    int maxa = A - prefix - (m-1-j); /* leave >=1 for each remaining element */
    for (int v = 1; v <= maxa; v++) {
        a[j] = v;
        rec(j+1, prefix+v, partial);
    }
}

int main(int argc, char**argv) {
    int mlo = atoi(argv[1]), mhi = atoi(argv[2]);
    for (m = mlo; m <= mhi; m++) {
        /* powers for bounds, exact in __int128 (m<=30 fine) */
        unsigned __int128 pow3m = 1, pow10m = 1;
        for (int i=0;i<m;i++){ pow3m*=3; pow10m*=10; }
        for (A = 1; A <= 3*m; A++) {
            unsigned __int128 pow2A = (unsigned __int128)1 << A;
            if (!(pow3m < pow2A && pow3m*pow2A <= pow10m)) continue;
            denom = pow2A - pow3m;
            uint64_t d = (uint64_t)denom;
            pow3mod[0]=1%d; pow2mod[0]=1%d;
            for (int i=1;i<64;i++){ pow3mod[i]=(uint64_t)((unsigned __int128)pow3mod[i-1]*3%d);
                                    pow2mod[i]=(uint64_t)((unsigned __int128)pow2mod[i-1]*2%d); }
            tested = 0;
            rec(0, 0, 0);
            printf("m=%d A=%d denom=%llu tested=%lld\n", m, A,
                   (unsigned long long)d, tested);
            fflush(stdout);
        }
    }
    return 0;
}
