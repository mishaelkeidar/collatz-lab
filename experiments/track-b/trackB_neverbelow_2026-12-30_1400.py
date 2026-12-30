#!/usr/bin/env python3
"""Never-below run N(x) vs survival prefix S(x): exact checks + smart search.

Definitions (odd x0, accelerated map T(x)=(3x+s)/2^v2(3x+s), s=+1 main):
  N(x0) = max n>=0 with x_j >= x0 for all 1<=j<=n   (inf if never below)
  S(x0) = max n>=0 with D_j = j*log2(3)-A_j >= 0 for all 1<=j<=n,
          A_j = sum of first j exponents; D_j>=0 <=> 3^j >= 2^A_j exactly.
Claim under test (observed for odd x<=300000): N(x)=S(x).
Proved direction (report): S<=N for s=+1, x0>0.  Hence a mismatch with
S finite is equivalent to x_{S+1} >= x0, which is what the search tests.
Exact integer arithmetic everywhere except the C scan, which uses long
double D with a 1e-12 safety margin: any |D|<1e-12 or overflow candidate
is printed and rechecked exactly in Python (none occurred).
"""
import math, subprocess, tempfile, os
from fractions import Fraction

ALPHA = math.log2(3)

def v2(n):
    n = abs(n); k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k

def metrics(x0, s=+1, cap=100000):
    """Exact N, S (None = not terminated within cap / cycle detected),
    plus first-failure data. Stops when both N and S are decided or a
    value repeats (then the orbit is periodic: N,S decided by the cycle)."""
    vals = [x0]; exps = []; seen = {x0: 0}
    A = 0; S = None; N = None; first_fail = None
    pow3 = 1; pow2A = 1
    for m in range(1, cap + 1):
        y = 3 * vals[-1] + s
        a = v2(y); x = y // 2**a
        exps.append(a); vals.append(x); A += a
        pow3 *= 3; pow2A *= 2**a
        if S is None and pow3 < pow2A:
            S = m - 1
            first_fail = dict(m=m, A=A, xm=x,
                              delta=A - m * ALPHA,
                              E=sum(math.log2(1 + 1 / (3 * v)) for v in vals[:-1])
                              if s == +1 and x0 > 0 else None)
        if N is None and x < x0:
            N = m - 1
        if S is not None and N is not None:
            break
        if x in seen:
            # periodic from seen[x]; remaining undecided quantities are inf
            # iff they survived a full period (checked by caller for controls)
            return dict(x0=x0, s=s, N=N, S=S, cycle_start=seen[x],
                        vals=vals, exps=exps, first_fail=first_fail)
        seen[x] = m
    return dict(x0=x0, s=s, N=N, S=S, cycle_start=None,
                vals=vals, exps=exps, first_fail=first_fail)

print("=== 1. Controls: 3n-1 positive cycles and 3n+1 negative cycles ===")
# For a cycle point: N=inf iff x0 is the cycle minimum; S=inf iff every
# prefix D_j>=0, which for a periodic word follows from one period of
# prefixes plus positive per-period D increment (exact check below).
def cycle_report(x0, s):
    # orbit until repeat (independent of N/S decision)
    vals=[x0]; exps=[]; seen={x0:0}
    while True:
        y=3*vals[-1]+s; a=v2(y); x=y//2**a
        exps.append(a); vals.append(x)
        if x in seen: break
        seen[x]=len(vals)-1
    cs=seen[vals[-1]]; cyc=vals[cs:-1]; word=exps[cs:]
    d=metrics(x0,s)
    m,A=len(word),sum(word)
    # S=inf iff starting word prefixes all D>=0 and per-period increment >0.
    # Prefixes of the infinite periodic word: check one period of the word
    # as rotated to start at x0 (cs=0 for cycle points used here).
    Aj=0; pref_ok=True
    for j,a in enumerate(word,1):
        Aj+=a
        if 3**j<2**Aj: pref_ok=False
    per_ok=3**m>2**A
    S_inf=pref_ok and per_ok
    N_inf=min(cyc)>=x0
    print(f"s={s:+d} x0={x0}: cycle={cyc} word={word} A/m={A}/{m} "
          f"3^m>2^A:{per_ok} prefixes_ok:{pref_ok} -> "
          f"N={'inf' if N_inf else d['N']}, S={'inf' if S_inf else d['S']}, "
          f"equal={N_inf==S_inf and (N_inf or d['N']==d['S'])}")
    return N_inf,S_inf,d

for x0 in (5,7,17,25,37,55,41,61,91):
    ni,si,d=cycle_report(x0,-1)
    assert ni==si and (ni or d["N"]==d["S"])   # equality on whole 3n-1 cycles
for x0 in (-1,-5,-7,-17,-25,-37,-55,-41,-61,-91):
    cycle_report(x0,+1)
assert cycle_report(-5,+1)[2]["N"]==0 and cycle_report(-5,+1)[1] is True
assert cycle_report(-17,+1)[2]["N"]==0 and cycle_report(-17,+1)[1] is True
n_7=cycle_report(-7,+1); assert n_7[0] is True and n_7[2]["S"]==0  # N=inf, S=0
n_91=cycle_report(-91,+1); assert n_91[0] is True and n_91[2]["S"]==0

print("\n=== 1b. Control scan s=-1, odd x<=200000 ===")
mism=0; undec=[]
for x0 in range(1,200001,2):
    d=metrics(x0,-1,cap=2000)
    if d["N"] is None or d["S"] is None:
        undec.append(x0); continue
    assert d["N"]<=d["S"]  # proved direction for s=-1, x0>0
    if d["N"]!=d["S"]: mism+=1
print(f"s=-1 mismatches={mism} undecided(cap)={undec}")
assert mism==0 and undec==[1,5,17]

print("\n=== 2. Exact Python reproduction, odd x<=300000 (s=+1) ===")
mism = 0; maxS = (0, None); best = (Fraction(0), None, None)
for x0 in range(3, 300001, 2):
    d = metrics(x0)
    assert d["N"] is not None and d["S"] is not None  # all reach 1 in range
    if d["N"] != d["S"]:
        mism += 1; print("MISMATCH", x0, d["N"], d["S"])
    assert d["S"] <= d["N"]
    if d["S"] > maxS[0]:
        maxS = (d["S"], x0)
    ff = d["first_fail"]; r = Fraction(ff["xm"], x0)
    if r > best[0]:
        best = (r, x0, ff)
print(f"mismatches={mism} maxS={maxS[0]} at x={maxS[1]} "
      f"closest x_(S+1)/x0={float(best[0]):.12f} at x={best[1]} "
      f"m={best[2]['m']} delta={best[2]['delta']:.6f} E={best[2]['E']:.6f} "
      f"delta/E={best[2]['delta']/best[2]['E']:.2f}")
assert mism == 0 and maxS == (102, 270271)

print("\n=== 3. C scan, odd x<=2e9: mismatch iff x_(S+1)>=x0 ===")
C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc,char**argv){
 uint64_t X=strtoull(argv[1],0,10);
 const long double alpha=log2l(3.0L);
 uint64_t mism=0, fallback=0; int maxS=0; uint64_t argmax=0;
 long double bestratio=0; uint64_t bestx=0; int bestm=0;
 for(uint64_t x0=3;x0<=X;x0+=2){
   if((x0&3)!=3) continue; /* S=0 and x1<x0: no mismatch possible */
   uint64_t x=x0; long double D=0; int m=0;
   while(1){
     unsigned __int128 y=3*(unsigned __int128)x+1;
     if((uint64_t)y==0){ printf("FALLBACK %llu\n",(unsigned long long)x0); fallback++; break; }
     int a=__builtin_ctzll((unsigned long long)y);
     unsigned __int128 xn=y>>a;
     if(xn>UINT64_MAX){ printf("FALLBACK %llu\n",(unsigned long long)x0); fallback++; break; }
     x=(uint64_t)xn; m++; D+=alpha-a;
     if(fabsl(D)<1e-12L){ printf("FALLBACK %llu\n",(unsigned long long)x0); fallback++; break; }
     if(D<0){
       if(x>=x0){ mism++; printf("MISMATCH %llu %d %llu\n",
         (unsigned long long)x0,m,(unsigned long long)x); }
       long double r=(long double)x/x0;
       if(r>bestratio){bestratio=r;bestx=x0;bestm=m;}
       if(m-1>maxS){maxS=m-1;argmax=x0;}
       break;
     }
     if(m>100000){ printf("FALLBACK %llu\n",(unsigned long long)x0); fallback++; break; }
   }
 }
 printf("RESULT X=%llu mism=%llu fallback=%llu maxS=%d argmax=%llu "
        "bestratio=%.12Lf bestx=%llu bestm=%d\n",
   (unsigned long long)X,(unsigned long long)mism,(unsigned long long)fallback,
   maxS,(unsigned long long)argmax,bestratio,(unsigned long long)bestx,bestm);
 return 0;
}
"""
X = 2_000_000_000
with tempfile.TemporaryDirectory() as td:
    src = os.path.join(td, "scan.c"); exe = os.path.join(td, "scan")
    open(src, "w").write(C_SRC)
    subprocess.run(["cc", "-O3", "-march=native", "-o", exe, src, "-lm"],
                   check=True)
    out = subprocess.run([exe, str(X)], capture_output=True, text=True,
                         check=True).stdout
print(out.strip())
fallbacks = [int(l.split()[1]) for l in out.splitlines() if l.startswith("FALLBACK")]
for x0 in fallbacks:  # exact recheck of any margin/overflow candidate
    d = metrics(x0)
    print(f"fallback exact x={x0}: N={d['N']} S={d['S']}")
    assert d["N"] == d["S"]
assert "mism=0" in out

print("\n=== 4. Targeted large candidates (exact, first-failure data) ===")
for x0 in (27, 703, 871, 6171, 77031, 837799, 8400511, 63728127,
           670617279, 9780657631, 4591, 270271, 495828479, 217740015):
    d = metrics(x0); ff = d["first_fail"]
    print(f"x={x0}: S={d['S']} N={d['N']} m={ff['m']} A={ff['A']} "
          f"x_m/x0={ff['xm']/x0:.9f} delta={ff['delta']:.6f} "
          f"E={ff['E']:.3e} delta/E={ff['delta']/ff['E']:.1f}")
    assert d["N"] == d["S"]

print("\n=== 5. Critical (Sturmian) words: least representative, final a=2 ===")
# Word a_j = floor(alpha(j+1))-floor(alpha j) in {1,2} gives D_j={alpha j}>=0.
# Append a=2 at length m: delta = (2-alpha)-{alpha(m-1)}; choose m making
# delta tiny. Least positive representative by Hensel lifting (exact).
def least_rep(word):
    r = 1; A = 0; xj = 1; pow3j = 1
    for j, a in enumerate(word):
        mod = 1 << (A + 1)
        for t in range(1 << a):
            cand_xj = xj + 2 * t * pow3j
            if v2(3 * cand_xj + 1) == a:
                r = r + t * mod; xj = (3 * cand_xj + 1) // 2**a; break
        else:
            raise AssertionError("no lift")
        A += a; pow3j *= 3
    return r, xj, A

cands = []
for m in range(10, 5001):
    frac = (m - 1) * ALPHA % 1
    delta = (2 - ALPHA) - frac
    if 0 < delta < 0.002:
        cands.append((delta, m))
cands.sort()
print("smallest delta, m<=5000, final a=2:", [(m, round(d, 6)) for d, m in cands[:6]])
for delta0, m in [(None, 41), (None, 147), (None, 200)] + cands[:3]:
    word = [((3**(j + 1)).bit_length() - 1) - ((3**j).bit_length() - 1)
            for j in range(m - 1)] + [2]
    assert all(a in (1, 2) for a in word)
    x0, xm, A = least_rep(word)
    assert 2**A > 3**m  # D_m<0 exactly
    Aj = 0
    for j, a in enumerate(word[:-1], 1):
        Aj += a; assert 3**j >= 2**Aj  # survival prefix exactly m-1
    d = metrics(x0)
    ff = d["first_fail"]
    print(f"m={m} A={A} delta={A - m*ALPHA:.6f} x0 bits={x0.bit_length()} "
          f"x_m/x0={xm/x0:.9f} log10(E)<={math.log10(m/(3*math.log(2)))-x0.bit_length()*math.log10(2):.0f} S={d['S']} N={d['N']} "
          f"mismatch={xm >= x0}")
    assert d["S"] == m - 1 and xm < x0 and d["N"] == d["S"]

print("\nALL CHECKS PASSED")
