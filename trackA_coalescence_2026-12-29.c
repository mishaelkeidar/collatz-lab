/* Orbit merging / coalescence for the Collatz map C.
 * sigma(n) = steps to first reach 1 (sigma(1)=0), computed exactly
 * (uint64, overflow-guarded) for n <= N by memoised iteration.
 * For a pair (x,y) both reaching 1, the first common descendant w
 * (largest sigma(w) among common descendants; LCA in the reverse
 * tree rooted at 1) is found by climbing the deeper orbit first.
 * i = sigma(x)-sigma(w), j = sigma(y)-sigma(w) are componentwise
 * minimal among all meeting pairs (i',j') with C^i'(x)=C^j'(y).
 * Modes: argv[1]=N, argv[2]="full" (adjacent + offset pairs + random)
 *        or "scale" (sigma stats + random odd pairs only).
 * Random pairs: deterministic xorshift64, seed fixed, odd starts.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

static uint64_t Nglob;
static int32_t *sigma; /* size N+1, -1 unknown */

static inline uint64_t Cstep(uint64_t v) {
    return (v & 1ULL) ? 3*v + 1 : v >> 1;
}

static void compute_sigma(uint64_t N) {
    sigma = malloc((N+1) * sizeof(int32_t));
    if (!sigma) { fprintf(stderr,"oom\n"); exit(1); }
    for (uint64_t i = 0; i <= N; i++) sigma[i] = -1;
    sigma[1] = 0;
    uint64_t cap = 1<<16, top;
    uint64_t *stack = malloc(cap * sizeof(uint64_t));
    for (uint64_t n = 2; n <= N; n++) {
        if (sigma[n] >= 0) continue;
        top = 0;
        uint64_t v = n;
        while (v != 1 && (v > N || sigma[v] < 0)) {
            if (top == cap) { cap *= 2; stack = realloc(stack, cap*sizeof(uint64_t)); }
            stack[top++] = v;
            if ((v & 1ULL) && v > (UINT64_MAX-1)/3) {
                fprintf(stderr,"overflow guard at n=%llu\n",(unsigned long long)n); exit(1);
            }
            v = Cstep(v);
            if (top > 1000000) { fprintf(stderr,"step cap at n=%llu\n",(unsigned long long)n); exit(1); }
        }
        int32_t base = (v == 1) ? 0 : sigma[v];
        while (top > 0) {
            uint64_t u = stack[--top];
            base++;
            if (u <= N) sigma[u] = base;
        }
    }
    free(stack);
}

/* first common descendant; returns w, sets *pi,*pj */
static inline uint64_t lca(uint64_t x, uint64_t y, long *pi, long *pj) {
    long dx = sigma[x], dy = sigma[y];
    long i = 0, j = 0;
    while (x != y) {
        if (dx > dy)      { x = Cstep(x); i++; dx--; }
        else if (dy > dx) { y = Cstep(y); j++; dy--; }
        else              { x = Cstep(x); y = Cstep(y); i++; j++; dx--; dy--; }
    }
    *pi = i; *pj = j;
    return x;
}

#define HIST 8192
typedef struct {
    const char *name;
    uint64_t cnt;
    double sum_i, sum_j, sum_sum, sum_max, sum_sw, sum_absdelta;
    double sum_ratio;      /* (i+j)/(sigma_x+sigma_y) */
    double sum_sw_frac;    /* sigma(w)/min(sigma_x,sigma_y) */
    uint64_t sync, w1, wle4, wle10, wle100, wle1000;
    uint64_t hist_sum[HIST], hist_max[HIST], hist_i[HIST], hist_sw[HIST];
    long best_sum; uint64_t best_x, best_y, best_w; long best_i, best_j;
    long best_max; uint64_t bm_x, bm_y, bm_w; long bm_i, bm_j;
    uint64_t max_w, mw_x, mw_y; long mw_i, mw_j;
    uint64_t logw_hist[64];
    uint64_t wfreq[1001];
} Coll;

static void coll_init(Coll *c, const char *name) {
    memset(c, 0, sizeof(*c)); c->name = name; c->best_sum = -1; c->best_max = -1;
}
static void coll_add(Coll *c, uint64_t x, uint64_t y) {
    long i, j;
    uint64_t w = lca(x, y, &i, &j);
    long sx = sigma[x], sy = sigma[y];
    long sw = sx - i;
    /* internal consistency: sw must equal sy-j */
    if (sw != sy - j) { fprintf(stderr,"LCA inconsistency\n"); exit(1); }
    c->cnt++;
    c->sum_i += i; c->sum_j += j; c->sum_sum += (i+j);
    long mx = i > j ? i : j;
    c->sum_max += mx; c->sum_sw += sw;
    long delta = i - j;
    c->sum_absdelta += labs(delta);
    if (sx + sy > 0) c->sum_ratio += (double)(i+j)/(sx+sy);
    long mn = sx < sy ? sx : sy;
    if (mn > 0) c->sum_sw_frac += (double)sw/mn;
    if (delta % 3 == 0) c->sync++;
    if (w == 1) c->w1++;
    if (w <= 4) c->wle4++;
    if (w <= 10) c->wle10++;
    if (w <= 100) c->wle100++;
    if (w <= 1000) c->wle1000++;
    if (i+j < HIST) c->hist_sum[i+j]++;
    if (mx < HIST) c->hist_max[mx]++;
    if (i < HIST) c->hist_i[i]++;
    if (sw < HIST) c->hist_sw[sw]++;
    if (w <= 1000) c->wfreq[w]++;
    int lg = 63 - __builtin_clzll(w);
    c->logw_hist[lg]++;
    if (i+j > c->best_sum) { c->best_sum=i+j; c->best_x=x; c->best_y=y; c->best_w=w; c->best_i=i; c->best_j=j; }
    if (mx > c->best_max)  { c->best_max=mx; c->bm_x=x; c->bm_y=y; c->bm_w=w; c->bm_i=i; c->bm_j=j; }
    if (w > c->max_w)      { c->max_w=w; c->mw_x=x; c->mw_y=y; c->mw_i=i; c->mw_j=j; }
}
static long quantile(uint64_t *h, uint64_t cnt, double p) {
    uint64_t need = (uint64_t)ceil(p * (double)cnt), acc = 0;
    for (long v = 0; v < HIST; v++) { acc += h[v]; if (acc >= need) return v; }
    return -1;
}
static void coll_print(Coll *c) {
    double n = (double)c->cnt;
    printf("%s cnt=%llu mean_i=%.4f mean_j=%.4f mean_sum=%.4f med_sum=%ld q90_sum=%ld q99_sum=%ld "
           "mean_max=%.4f med_max=%ld mean_sigmaw=%.4f med_sigmaw=%ld q90_sigmaw=%ld "
           "mean_absdelta=%.4f sync_frac=%.6f w1_frac=%.6f wle10_frac=%.6f wle100_frac=%.6f wle1000_frac=%.6f "
           "mean_ratio=%.4f mean_sw_frac=%.4f "
           "max_sum=%ld at (%llu,%llu) w=%llu i=%ld j=%ld | max_max=%ld at (%llu,%llu) w=%llu i=%ld j=%ld | "
           "max_w=%llu at (%llu,%llu) i=%ld j=%ld\n",
        c->name, (unsigned long long)c->cnt,
        c->sum_i/n, c->sum_j/n, c->sum_sum/n,
        quantile(c->hist_sum,c->cnt,0.5), quantile(c->hist_sum,c->cnt,0.9), quantile(c->hist_sum,c->cnt,0.99),
        c->sum_max/n, quantile(c->hist_max,c->cnt,0.5),
        c->sum_sw/n, quantile(c->hist_sw,c->cnt,0.5), quantile(c->hist_sw,c->cnt,0.9),
        c->sum_absdelta/n, c->sync/n, c->w1/n, c->wle10/n, c->wle100/n, c->wle1000/n,
        c->sum_ratio/n, c->sum_sw_frac/n,
        c->best_sum, (unsigned long long)c->best_x,(unsigned long long)c->best_y,
        (unsigned long long)c->best_w, c->best_i, c->best_j,
        c->best_max, (unsigned long long)c->bm_x,(unsigned long long)c->bm_y,
        (unsigned long long)c->bm_w, c->bm_i, c->bm_j,
        (unsigned long long)c->max_w, (unsigned long long)c->mw_x,(unsigned long long)c->mw_y,
        c->mw_i, c->mw_j);
    /* sigma(w) tail + top w values */
    {
        long ds_[5] = {8,16,32,64,128};
        printf("%s P_sigmaw_ge:", c->name);
        for (int t = 0; t < 5; t++) {
            uint64_t acc = 0;
            for (long v = ds_[t]; v < HIST; v++) acc += c->hist_sw[v];
            printf(" %ld:%.6f", ds_[t], acc/n);
        }
        printf(" q75_sigmaw=%ld q95_sigmaw=%ld q99_sigmaw=%ld\n",
            quantile(c->hist_sw,c->cnt,0.75), quantile(c->hist_sw,c->cnt,0.95),
            quantile(c->hist_sw,c->cnt,0.99));
        printf("%s top_w:", c->name);
        uint64_t used[1001]; memcpy(used, c->wfreq, sizeof(used));
        for (int t = 0; t < 15; t++) {
            int bw = -1; uint64_t bc = 0;
            for (int wv = 1; wv <= 1000; wv++) if (used[wv] > bc) { bc = used[wv]; bw = wv; }
            if (bw < 0 || bc == 0) break;
            printf(" %d:%.6f", bw, bc/n); used[bw] = 0;
        }
        printf("\n");
    }
    /* log2(w) histogram, compact */
    printf("%s log2w_hist:", c->name);
    for (int k = 0; k < 64; k++) if (c->logw_hist[k]) printf(" %d:%llu", k, (unsigned long long)c->logw_hist[k]);
    printf("\n");
}

static uint64_t rng_state = 88172645463325252ULL;
static inline uint64_t xr(void) {
    uint64_t z = rng_state;
    z ^= z << 13; z ^= z >> 7; z ^= z << 17;
    rng_state = z; return z;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr,"usage: %s N full|scale [random_pairs]\n", argv[0]); return 1; }
    uint64_t N = strtoull(argv[1], NULL, 10);
    Nglob = N;
    int full = strcmp(argv[2], "full") == 0;
    uint64_t nrand = argc > 3 ? strtoull(argv[3], NULL, 10) : 200000;
    compute_sigma(N);

    /* sigma stats */
    double s_all=0, s_odd=0; uint64_t c_odd=0;
    uint64_t mod3_all[3]={0,0,0}, mod3_odd[3]={0,0,0};
    long smax=0; uint64_t smax_n=0;
    for (uint64_t n = 1; n <= N; n++) {
        long s = sigma[n];
        s_all += s; mod3_all[s%3]++;
        if (n & 1) { s_odd += s; c_odd++; mod3_odd[s%3]++; }
        if (s > smax) { smax = s; smax_n = n; }
    }
    printf("N=%llu mean_sigma=%.4f mean_sigma_odd=%.4f max_sigma=%ld at %llu "
           "sigma_mod3_all=%.6f,%.6f,%.6f sigma_mod3_odd=%.6f,%.6f,%.6f\n",
        (unsigned long long)N, s_all/N, s_odd/c_odd, smax, (unsigned long long)smax_n,
        mod3_all[0]/(double)N, mod3_all[1]/(double)N, mod3_all[2]/(double)N,
        mod3_odd[0]/(double)c_odd, mod3_odd[1]/(double)c_odd, mod3_odd[2]/(double)c_odd);

    /* pass-through proportions for trunk nodes (all starts, odd starts) */
    {
        uint64_t nodes[] = {40,16,22,20,10,5,13,80,364,58,184,94,70,34,52,850,32,44,7};
        int nn = sizeof(nodes)/sizeof(nodes[0]);
        uint64_t hit[32] = {0}, hitodd[32] = {0};
        for (uint64_t n = 1; n <= N; n++) {
            uint64_t v = n;
            /* walk to 1; sigma bound prevents cycle loop */
            for (long steps = sigma[n]; steps >= 0; steps--) {
                for (int t = 0; t < nn; t++) if (v == nodes[t]) { hit[t]++; if (n&1) hitodd[t]++; }
                if (v == 1) break;
                v = Cstep(v);
            }
        }
        printf("pass_frac:");
        for (int t = 0; t < nn; t++)
            printf(" %llu:%.6f/%.6f", (unsigned long long)nodes[t],
                   hit[t]/(double)N, hitodd[t]/(double)((N+1)/2));
        printf("\n");
    }
    /* random odd pairs */
    {
        Coll c; coll_init(&c, "random_odd");
        uint64_t nodd = (N+1)/2;
        for (uint64_t t = 0; t < nrand; t++) {
            uint64_t x = 2*(xr() % nodd) + 1;
            uint64_t y = 2*(xr() % nodd) + 1;
            coll_add(&c, x, y);
        }
        coll_print(&c);
    }
    if (!full) return 0;

    /* adjacent integers (n,n+1) */
    {
        Coll c; coll_init(&c, "adjacent_n_n1");
        for (uint64_t n = 1; n < N; n++) coll_add(&c, n, n+1);
        coll_print(&c);
    }
    /* adjacent odd (n,n+2) */
    {
        Coll c; coll_init(&c, "adjacent_odd_n_n2");
        for (uint64_t n = 1; n+2 <= N; n += 2) coll_add(&c, n, n+2);
        coll_print(&c);
    }
    /* offset pairs (n,n+d), n odd, n <= cap */
    {
        long ds[] = {2,4,6,8,10,12,14,16,18,20,24,28,32,36,40,48,56,64,72,80,96,112,128,160,192,256,320,384,512,768,1024,2048};
        uint64_t cap = argc > 4 ? strtoull(argv[4], NULL, 10) : (N < 200000 ? N : 200000);
        for (unsigned di = 0; di < sizeof(ds)/sizeof(ds[0]); di++) {
            long d = ds[di];
            char name[64]; snprintf(name, sizeof(name), "offset_d%ld", d);
            Coll c; coll_init(&c, name);
            for (uint64_t n = 1; n <= cap && n + d <= N; n += 2) coll_add(&c, n, n+d);
            coll_print(&c);
        }
    }
    return 0;
}
