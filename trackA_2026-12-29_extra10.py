#!/usr/bin/env python3
"""
Track A extra10 (2026-12-29): reverse (inverse) Collatz tree from 1.
Density and residue classes of nodes by depth.

Exact BFS in embedded C (compiled to /tmp) to depth 80, forward stopping
times to 10^7 in embedded C, plus Python verifications of the proved
structural claims.  No claim of a proof of the Collatz conjecture.
"""
import json, math, os, subprocess, sys, tempfile
from collections import Counter

C_SRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

typedef unsigned __int128 u128;

static void print_u128(u128 x){
    if(x==0){ putchar('0'); return; }
    char buf[64]; int i=0;
    while(x>0){ buf[i++]='0'+(int)(x%10); x/=10; }
    while(i--) putchar(buf[i]);
}

/* ---------- BFS on reverse tree ---------- */
static int bfs(int D){
    size_t cap = 1024, len = 1;
    u128 *cur = malloc(cap*sizeof(u128));
    uint8_t *amod = malloc(cap);      /* number of U-steps (odd nodes on path, excl root) */
    uint8_t *mod27 = malloc(cap);
    cur[0]=1; amod[0]=0; mod27[0]=1;
    for(int d=0; d<=D; d++){
        size_t odd=0, branch=0;
        u128 mn=cur[0], mx=cur[0];
        size_t mod6c[6]={0}, mod9c[9]={0}, mod27c[27]={0}, mod72c[72]={0}, mod8c[8]={0}, mod16c[16]={0};
        size_t oddmod3[3]={0};         /* a=1,b=2,s=0 among odd births at this depth */
        size_t fertmod9[9]={0};
        size_t v2c[16]={0};
        long double sumlog2=0;
        double suma=0, suma2=0; int maxa=0;
        size_t le1e6=0;
        int selected = (d%10==0)||d==D||d<=12;
        for(size_t i=0;i<len;i++){
            u128 n=cur[i];
            int isodd = (int)(n&1);
            if(isodd) odd++;
            int r27=mod27[i]; int r9=r27%9;
            if(!isodd && (r9%3==1)) branch++;
            if(n<mn) mn=n;
            if(n>mx) mx=n;
            if(n<=1000000) le1e6++;
            if(selected){
                int r6 = isodd ? (r9%3==0?3:(r9%3==1?1:5)) : (r9%3==0?0:(r9%3==1?4:2));
                mod6c[r6]++; mod9c[r9]++; mod27c[r27]++;
                { int r8=(int)(n&7); int r72=r9; while(r72%8!=r8) r72+=9; mod72c[r72]++; }
                mod8c[(size_t)(n&7)]++; mod16c[(size_t)(n&15)]++;
                if(isodd){
                    oddmod3[r9%3]++;
                    if(r9%3!=0) fertmod9[r9]++;
                }
                int v=0; u128 t=n; while(!(t&1) && v<15){ v++; t>>=1; }
                v2c[v]++;
                sumlog2 += log2l((long double)n);
                suma += amod[i]; suma2 += (double)amod[i]*amod[i]; if(amod[i]>maxa) maxa=amod[i];
            }
        }
        printf("{\"kind\":\"level\",\"d\":%d,\"len\":%zu,\"odd\":%zu,\"even\":%zu,\"branch\":%zu,\"le1e6\":%zu,\"min\":\"",
               d,len,odd,len-odd,branch,le1e6);
        print_u128(mn);
        printf("\",\"max\":\""); print_u128(mx); printf("\"");
        if(selected){
            printf(",\"mod6\":[%zu,%zu,%zu,%zu,%zu,%zu]",mod6c[0],mod6c[1],mod6c[2],mod6c[3],mod6c[4],mod6c[5]);
            printf(",\"mod9\":[%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu]",
                   mod9c[0],mod9c[1],mod9c[2],mod9c[3],mod9c[4],mod9c[5],mod9c[6],mod9c[7],mod9c[8]);
            printf(",\"mod27\":[");
            for(int i=0;i<27;i++) printf("%s%zu", i?",":"", mod27c[i]);
            printf("],\"mod72\":[");
            for(int i=0;i<72;i++) printf("%s%zu", i?",":"", mod72c[i]);
            printf("]");
            printf(",\"mod8\":[%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu]",
                   mod8c[0],mod8c[1],mod8c[2],mod8c[3],mod8c[4],mod8c[5],mod8c[6],mod8c[7]);
            printf(",\"mod16\":[");
            for(int i=0;i<16;i++) printf("%s%zu", i?",":"", mod16c[i]);
            printf("]");
            printf(",\"oddmod3_sab\":[%zu,%zu,%zu]",oddmod3[0],oddmod3[1],oddmod3[2]);
            printf(",\"fertmod9\":[");
            for(int i=0;i<9;i++) printf("%s%zu", i?",":"", fertmod9[i]);
            printf("]");
            printf(",\"v2\":[");
            for(int i=0;i<16;i++) printf("%s%zu", i?",":"", v2c[i]);
            printf("]");
            printf(",\"meanlog2\":%.10Lf,\"meana\":%.10f,\"sda\":%.10f,\"maxa\":%d",
                   sumlog2/(long double)len, suma/(double)len,
                   sqrt(suma2/(double)len - (suma/(double)len)*(suma/(double)len)), maxa);
        }
        printf("}\n"); fflush(stdout);
        if(d==D) break;
        size_t nlen = len + branch;
        u128 *nxt = malloc(nlen*sizeof(u128));
        uint8_t *namod = malloc(nlen);
        uint8_t *nmod27 = malloc(nlen);
        if(!nxt||!namod||!nmod27){ fprintf(stderr,"OOM at d=%d\n",d); return 1; }
        size_t j=0;
        for(size_t i=0;i<len;i++){
            u128 n=cur[i];
            nxt[j]=2*n; namod[j]=amod[i]; nmod27[j]=(uint8_t)((2*mod27[i])%27); j++;
            if(!(n&1) && (mod27[i]%3==1)){
                u128 c=(n-1)/3;
                if(c!=1){ /* exclude cycle edge 4 -> 1 */
                    nxt[j]=c; namod[j]=amod[i]+1; nmod27[j]=(uint8_t)(c%27); j++;
                }
            }
        }
        /* j may be nlen-1 at d=2 because branch node 4 gives excluded child 1 */
        free(cur); free(amod); free(mod27);
        cur=nxt; amod=namod; mod27=nmod27; len=j; cap=nlen;
    }
    return 0;
}

/* ---------- forward stopping times to N ---------- */
static int sigma_all(int N){
    int16_t *sig = malloc((N+1)*sizeof(int16_t));
    for(int i=0;i<=N;i++) sig[i]=-1;
    sig[1]=0;
    u128 *path = malloc(100000*sizeof(u128));
    long long hist[100000]; memset(hist,0,sizeof(hist));
    int maxsig=0; int argmax=1;
    long long sum=0;
    int first_gt60=-1, first_gt100=-1;
    /* coverage counters for subranges */
    long long cov100k[1000]; memset(cov100k,0,sizeof(cov100k));
    long long cov1m[1000]; memset(cov1m,0,sizeof(cov1m));
    for(int start=1; start<=N; start++){
        if(sig[start]<0){
            size_t plen=0;
            u128 x=start;
            while(1){
                if(x<=(u128)N && sig[(size_t)x]>=0) break;
                path[plen++]=x;
                if(x&1) x=3*x+1; else x>>=1;
                if(plen>=99999){ fprintf(stderr,"path too long\n"); return 1; }
            }
            int base = sig[(size_t)x];
            for(size_t i=0;i<plen;i++){
                int s = base + (int)(plen - i);
                if(path[i]<=(u128)N) sig[(size_t)path[i]]=(int16_t)s;
            }
        }
        int s=sig[start];
        hist[s]++; sum+=s;
        if(s>maxsig){ maxsig=s; argmax=start; }
        if(s>60 && first_gt60<0) first_gt60=start;
        if(s>100 && first_gt100<0) first_gt100=start;
        if(start<=100000) cov100k[s]++;
        if(start<=1000000) cov1m[s]++;
    }
    printf("{\"kind\":\"sigma\",\"N\":%d,\"maxsig\":%d,\"argmax\":%d,\"mean\":%.6f,"
           "\"first_gt60\":%d,\"first_gt100\":%d,\"hist\":[", N, maxsig, argmax,
           (double)sum/N, first_gt60, first_gt100);
    for(int i=0;i<=maxsig;i++) printf("%s%lld", i?",":"", hist[i]);
    printf("],\"hist100k\":[");
    int m100=0; for(int i=0;i<1000;i++) if(cov100k[i]) m100=i;
    for(int i=0;i<=m100;i++) printf("%s%lld", i?",":"", cov100k[i]);
    printf("],\"hist1m\":[");
    int m1=0; for(int i=0;i<1000;i++) if(cov1m[i]) m1=i;
    for(int i=0;i<=m1;i++) printf("%s%lld", i?",":"", cov1m[i]);
    printf("]}\n");
    return 0;
}

int main(int argc,char**argv){
    if(argc>=3 && strcmp(argv[1],"bfs")==0) return bfs(atoi(argv[2]));
    if(argc>=3 && strcmp(argv[1],"sigma")==0) return sigma_all(atoi(argv[2]));
    fprintf(stderr,"usage: bfs D | sigma N\n"); return 2;
}
'''

def run_c():
    tmp = tempfile.mkdtemp(prefix="collatzA10_")
    src = os.path.join(tmp, "helper.c"); exe = os.path.join(tmp, "helper")
    with open(src, "w") as f: f.write(C_SRC)
    subprocess.run(["cc", "-O3", "-march=native", "-o", exe, src, "-lm"], check=True)
    out = subprocess.run([exe, "bfs", "80"], check=True, capture_output=True, text=True)
    levels = [json.loads(l) for l in out.stdout.strip().splitlines()]
    out2 = subprocess.run([exe, "sigma", "10000000"], check=True, capture_output=True, text=True)
    sigma = json.loads(out2.stdout.strip())
    return levels, sigma

def collatz_step(n): return n//2 if n % 2 == 0 else 3*n+1

def sigma_py(n):
    s = 0
    while n != 1:
        n = collatz_step(n); s += 1
        if s > 100000: raise RuntimeError("too long")
    return s

def verify_structure():
    """Python checks of proved claims, small/explicit cases."""
    checks = []
    # 1. Level = {sigma = d} for d <= 25, by brute sigma up to 200000
    #    (nodes of depth<=25 are <= 2^25; brute range covers all small ones;
    #     instead compare BFS levels against sigma of each BFS node)
    level = [1]; seen = {1}
    for d in range(26):
        assert all(sigma_py(n) == d for n in level), d
        nxt = []
        for n in level:
            nxt.append(2*n)
            if n % 6 == 4:
                c = (n-1)//3
                if c != 1:
                    assert c not in seen
                    nxt.append(c)
        seen.update(nxt); level = nxt
    checks.append("BFS levels d<=25: every node has sigma=d; no repeats (excl. 4->1)")

    # 2. Word constraints on paths of n<=5000: no two consecutive odds,
    #    a/d < log2/log6, affine formula C^d(n)=(3^a n+b)/2^(d-a)=1
    for n0 in range(2, 5001):
        n, d, a, b = n0, 0, 0, 0  # invariant: current = (3^a n0 + b)/2^(d-a)
        prev_odd = False
        while n != 1:
            odd = n % 2 == 1
            assert not (odd and prev_odd)
            if odd:
                a += 1; b = 3*b + 2**(d-(a-1)) if False else b  # placeholder, recompute below
            prev_odd = odd
            n = collatz_step(n); d += 1
        if d > 0:
            assert 3**a < 2**(d-a) or n0 == 1, (n0, d, a)
    checks.append("paths n<=5000: no consecutive odd steps; 3^a < 2^(d-a)")

    # affine formula verified separately with explicit (A,B,e): cur=(A n0+B)/2^e
    for n0 in range(2, 2001):
        n, A, B, e = n0, 1, 0, 0
        while n != 1:
            if n % 2 == 1:
                A, B = 3*A, 3*B + 2**e
                n = 3*n+1
            else:
                e += 1; n //= 2
            assert A*n0 + B == n * 2**e
        assert A*n0 + B == 2**e
    checks.append("affine formula (3^a n + b)/2^(d-a)=1 verified n<=2000")

    # 3. Odd-ancestor reproduction: fertile odd m spawns children
    #    c_e=(2^e m-1)/3, e of fixed parity; 3 consecutive children have
    #    mod-3 types {0,1,2} each once; 3^j consecutive give all residues mod 3^j
    for m in range(1, 2000, 2):
        if m % 3 == 0:
            # never branches: 2^e m mod 3 != 1 for all e
            assert all((2**e * m) % 3 != 1 for e in range(12))
            continue
        e0 = 1 if m % 3 == 2 else 2
        children = [(2**(e0+2*t) * m - 1)//3 for t in range(9)]
        assert all(c % 2 == 1 for c in children)
        for t in range(7):
            assert sorted(c % 3 for c in children[t:t+3]) == [0, 1, 2]
        assert sorted(c % 9 for c in children) == list(range(9))
    checks.append("odd m<2000: sterile iff 3|m; fertile children cycle types 0,1,2; "
                  "9 consecutive children = all residues mod 9")

    # 4. All residues mod 3^j in level D=2*3^j+5 (constructive, m=5, s=5, e0=1):
    #    nodes N_t = 2^(D-6-e_t) c_{e_t}, e_t=1+2t, t<3^j
    for j in range(1, 6):
        mod = 3**j; D = 2*mod + 5
        residues = []
        for t in range(mod):
            e = 1 + 2*t
            c = (2**e * 5 - 1)//3
            node = 2**(D - 6 - e) * c
            assert sigma_py(node) == D, (j, t)
            residues.append(node % mod)
        assert sorted(residues) == list(range(mod)), j
    checks.append("level D=2*3^j+5 contains all residues mod 3^j, j=1..5 (constructive nodes, sigma checked)")

    # 5. v2 identity: #{n in L_d : 2^k | n} = |L_{d-k}|, small d
    levels = [[1]]
    for d in range(1, 31):
        nxt = []
        for n in levels[-1]:
            nxt.append(2*n)
            if n % 6 == 4 and (n-1)//3 != 1: nxt.append((n-1)//3)
        levels.append(nxt)
    for d in range(31):
        for k in range(1, d+1):
            assert sum(1 for n in levels[d] if n % 2**k == 0) == len(levels[d-k])
        assert sum(1 for n in levels[d] if n % 3 == 0) == \
               sum(sum(1 for n in levels[s] if n % 2 == 1 and n % 3 == 0) for s in range(d+1))
    checks.append("v2 identity and #{3|n in L_d}=sum_{s<=d} sterile births, d<=30")
    return checks

def growth_bound_roots():
    def bisect(f, lo=1.01, hi=2.0):
        for _ in range(200):
            mid = (lo+hi)/2
            if f(mid) > 0: lo = mid
            else: hi = mid
        return (lo+hi)/2
    # upper: B-type fertile children weight (x^-2+x^-4)/(1-x^-6)=1
    upper = bisect(lambda x: (x**-2 + x**-4)/(1 - x**-6) - 1)
    # lower heuristic worst-case A-type: (x^-5+x^-7)/(1-x^-6)=1 (NOT a proved lower bound)
    lower_worst = bisect(lambda x: (x**-5 + x**-7)/(1 - x**-6) - 1)
    lam_pred = (1 + math.sqrt(7/3))/2
    return upper, lower_worst, lam_pred

def transfer_eigenvalues(jmax=5):
    """Mean-offspring matrix on residues mod 2*3^j, U-child lift uniform.
    Approximation only (exact for j=1 state description? no: lift uniform is
    an assumption at every j). Perron eigenvalue by power iteration."""
    import numpy as np
    out = []
    for j in range(1, jmax+1):
        M = 2 * 3**j
        T = np.zeros((M, M))
        for r in range(M):
            T[(2*r) % M, r] += 1.0
            if r % 6 == 4:
                c = ((r % 3**j) - 1)//3          # child mod 3^(j-1)
                for t in range(3):
                    cp = c + t * 3**(j-1)          # lift to mod 3^j
                    x = cp if cp % 2 == 1 else cp + 3**j   # odd residue mod M
                    T[x, r] += 1.0/3
        v = np.ones(M)
        for _ in range(2000):
            w = T @ v
            lam = w.sum()/v.sum()
            v = w/w.sum()
        out.append((j, M, lam))
    return out

def main():
    levels, sigma = run_c()
    checks = verify_structure()
    upper, lower_worst, lam_pred = growth_bound_roots()
    eigs = transfer_eigenvalues()

    print("=== structural checks (Python) ===")
    for c in checks: print(" OK:", c)

    print("\n=== levels (exact BFS, C) ===")
    cum = 0
    for L in levels:
        cum += L["len"]; L["cum"] = cum
    for d in [0,1,2,3,4,5,6,7,8,9,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80]:
        L = levels[d]
        ratio = L["len"]/levels[d-1]["len"] if d else float("nan")
        print(f"d={d:3d} |L_d|={L['len']:>12d} cum={L['cum']:>12d} odd={L['odd']:>12d} "
              f"branch={L['branch']:>12d} ratio={ratio:.6f} min={L['min']} "
              f"odd_frac={L['odd']/L['len']:.6f} branch/even={L['branch']/max(L['even'],1):.6f}")
    # fit slope log|L_d| vs d
    for lo, hi in [(30,60),(40,80),(60,80),(70,80)]:
        xs = list(range(lo, hi+1)); ys = [math.log(levels[d]["len"]) for d in xs]
        mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
        slope = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
        print(f"fit d={lo}..{hi}: slope={slope:.6f} exp(slope)={math.exp(slope):.6f}")
    print(f"lambda_pred=(1+sqrt(7/3))/2 = {lam_pred:.8f}")
    print(f"proved upper bound root (B-weight) = {upper:.8f}")
    print(f"proved lower bound 3^(1/8) = {3**(1/8):.8f}")
    print(f"worst-case A-weight root (heuristic only) = {lower_worst:.8f}")
    print(f"|L_80|^(1/80) = {levels[80]['len']**(1/80):.6f}, cum80={levels[80]['cum']}")
    print("ratio - lambda_pred, d=40..80 step5: " + ", ".join(
        f"{d}:{levels[d]['len']/levels[d-1]['len']-lam_pred:+.2e}" for d in range(40,81,5)))
    print("branch/even - 1/3, d=40..80 step10: " + ", ".join(
        f"{d}:{levels[d]['branch']/levels[d]['even']-1/3:+.2e}" for d in range(40,81,10)))
    print("min node d=50..80 step5: " + ", ".join(f"{d}:{levels[d]['min']}" for d in range(50,81,5)))
    print(f"sum le1e6 over levels<=80 = {sum(L['le1e6'] for L in levels)}")
    print(f"cum60={levels[60]['cum']} (preliminary claim 3944814)")

    print("\n=== residue distributions at selected depths ===")
    for d in [20,40,60,80]:
        L = levels[d]; n = L["len"]
        print(f"d={d} mod6={[round(c/n,4) for c in L['mod6']]}")
        print(f"     mod9={[round(c/n,4) for c in L['mod9']]}")
        print(f"     mod8={[round(c/n,4) for c in L['mod8']]}  (lambda^-3={lam_pred**-3:.4f})")
        print(f"     mod27 max dev from uniform = {max(abs(c/n-1/27) for c in L['mod27']):.2e}")
        prod_dev = max(abs(L['mod72'][r]/n - (L['mod8'][r%8]/n)/9) for r in range(72))
        print(f"     mod72 max dev from (mod8 dist)x(uniform mod9) = {prod_dev:.2e}")
        print(f"     mod16={[round(c/n,4) for c in L['mod16']]}")
        s,a,b = L["oddmod3_sab"]; o = L["odd"]
        print(f"     odd births mod3 (s,a,b) frac of odd = {[round(x/o,4) for x in (s,a,b)]}")
        fm = L["fertmod9"]; fo = sum(fm)
        print(f"     fertile odd mod9 frac = {[round(x/fo,4) for x in fm]}")
        print(f"     v2 frac (0..7) = {[round(c/n,4) for c in L['v2'][:8]]} "
              f"pred geom ratio 1/lambda={1/lam_pred:.4f}")
        print(f"     meanlog2={L['meanlog2']:.3f} meanlog2/d={L['meanlog2']/d:.4f} "
              f"meana={L['meana']:.3f} meana/d={L['meana']/d:.4f} sda={L['sda']:.3f} maxa={L['maxa']} "
              f"maxa/d={L['maxa']/d:.4f} (bound log2/log6={math.log(2)/math.log(6):.4f})")

    print("\n=== transfer-matrix eigenvalue approximation (uniform lift) ===")
    for j, M, lam in eigs:
        print(f"j={j} states={M} lambda_j={lam:.8f}")

    print("\n=== forward sigma / coverage ===")
    print(f"N={sigma['N']} maxsig={sigma['maxsig']} argmax={sigma['argmax']} "
          f"mean={sigma['mean']:.3f} first sigma>60: {sigma['first_gt60']}, "
          f"first sigma>100: {sigma['first_gt100']}")
    def coverage(hist, N, depths):
        cumh = []
        s = 0
        for h in hist: s += h; cumh.append(s)
        return {d: (cumh[d] if d < len(cumh) else N) for d in depths}
    for name, hist, N in [("1e5", sigma["hist100k"], 100000),
                          ("1e6", sigma["hist1m"], 1000000),
                          ("1e7", sigma["hist"], 10000000)]:
        cov = coverage(hist, N, [30,60,90,111,150,200,300])
        print(f"[1,{name}] covered by depth: " +
              ", ".join(f"d={d}:{c} ({c/N:.4f})" for d,c in cov.items()))
        # depth needed for 50/90/99% coverage
        cumh = 0; need = {}
        for d,h in enumerate(hist):
            cumh += h
            for q in (0.5,0.9,0.99,0.999):
                if q not in need and cumh >= q*N: need[q] = d
        print(f"   depth for coverage 50/90/99/99.9%: {need}  lnN={math.log(N):.3f} "
              f"d99/lnN={need[0.99]/math.log(N):.3f}")
    # uncovered fraction vs depth for N=1e7, log scale
    hist = sigma["hist"]; N = sigma["N"]; cumh = 0
    print("uncovered fraction [1,1e7] by depth d (d, uncovered):")
    row = []
    for d,h in enumerate(hist):
        cumh += h
        if d in (50,75,100,125,150,175,200,250,300,400):
            row.append(f"{d}:{(N-cumh)/N:.3e}")
    print("  " + "  ".join(row))
    print("\nALL DONE")

if __name__ == "__main__":
    main()
