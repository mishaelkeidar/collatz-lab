#!/usr/bin/env python3
"""Track A mini-tests: directions 7,8,12,14,15,17 (30 Dec 2026).
Exact arithmetic (Fraction / sympy symbolic) except where labelled numeric.
s=+1: T(x)=(3x+1)/2^v2(3x+1);  s=-1: T(x)=(3x-1)/2^v2(3x-1), x odd.
Word a=(a1..am): w_{a,s}(x)=(3^m x + s*C)/2^A,
 C=sum_{j=0}^{m-1} 3^(m-1-j) 2^(a1+..+aj)  (empty sum=0), A=sum a.
Fixed point x*=s*C/(2^A-3^m), multiplier lam=3^m/2^A.
"""
from fractions import Fraction
from itertools import product
import sympy as sp

def C_of(a):
    C, S = 0, 0
    for j, aj in enumerate(a):
        if j > 0: S += a[j-1]
        C += 3**(len(a)-1-j) * 2**S
    return C

def fixed(a, s):
    A, m = sum(a), len(a)
    return Fraction(s*C_of(a), 2**A - 3**m)

def v2(n):
    n = abs(n); k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k

def exponents(x, s, m):
    out = []
    for _ in range(m):
        y = 3*x + s; a = v2(y); out.append(a); x = y // 2**a
    return tuple(out), x

def consistent(a, s):
    x = fixed(a, s)
    if x.denominator != 1 or x % 2 == 0: return False
    ex, back = exponents(int(x), s, len(a))
    return ex == tuple(a) and back == int(x)

print("== 7 INTEGRAL EQUATIONS: finite-section exponent kernel + singular invariant measures ==")
# States 1..N plus tail state N+1 (a>N). P_ij = P(next exponent=j)=2^-j (j<=N),
# P_i,tail = 2^-N. Rows identical (iid, journal) => rank 1.
N = 8
P = sp.Matrix(N+1, N+1, lambda i, j: sp.Rational(1, 2**(j+1)) if j < N else sp.Rational(1, 2**N))
print("N=", N, "row sums:", set(P.row(i).__iter__().__length_hint__() for i in range(0)) or
      [sum(P.row(i)) for i in range(N+1)])
print("rank(P)=", P.rank(), "eigenvals:", P.eigenvals())
# Cylinder measure: each word with sum A is exactly 1 odd residue class mod 2^(A+1), both signs.
for s in (+1, -1):
    ok = True; total = 0
    for m in range(1, 5):
        for a in product(range(1, 5), repeat=m):
            A = sum(a); mod = 2**(A+1); total += 1
            hits = [x for x in range(1, mod, 2) if exponents(x, s, m)[0] == a]
            if len(hits) != 1: ok = False; print("  FAIL", s, a, hits)
    print(f"s={s:+d}: {total} words (m<=4, a_i<=4), each exactly 1 odd class mod 2^(A+1): {ok}")
# Singular invariant measures delta_cycle exist on both sides.
for s, starts in [(-1, [1, 5, 17]), (+1, [-1, -5, -17])]:
    for x0 in starts:
        seen, x = [], x0
        while x not in seen:
            seen.append(x); y = 3*x + s; x = y // 2**v2(y)
        print(f"s={s:+d} cycle from {x0}: {seen} (returns to {x})")

print("\n== 8 COMPLEX ANALYSIS: affine branch compositions, multiplier vs integrality ==")
cnt = {}
examples = []
for s in (+1, -1):
    for m in range(1, 7):
        for a in product(range(1, 5), repeat=m):
            x = fixed(a, s); lam = Fraction(3**m, 2**sum(a))
            key = (s, lam < 1, x > 0, x.denominator == 1, consistent(a, s))
            cnt[key] = cnt.get(key, 0) + 1
            if s == +1 and lam < 1 and x > 0 and x.denominator != 1 and len(examples) < 3:
                examples.append((a, str(x), str(lam)))
for k in sorted(cnt): print("s,attracting(lam<1),x*>0,integer,consistent =", k, "count", cnt[k])
print("attracting, positive, NON-integer fixed points (s=+1), e.g.:", examples)
print("genuine s=-1 cycle word (1,2): x*=", fixed((1,2),-1), "lam=", Fraction(9,8),
      "consistent:", consistent((1,2),-1), " (repelling, lam>1)")
print("same word s=+1: x*=", fixed((1,2),+1), "consistent:", consistent((1,2),+1))

print("\n== 12 FREE GROUPS: affine group is metabelian; cycle word != identity ==")
# affine map (alpha,beta): x -> alpha x + beta, exact Fractions
def compose(f, g): return (f[0]*g[0], f[0]*g[1] + f[1])   # f after g
def inv(f): return (1/f[0], -f[1]/f[0])
def comm(f, g): return compose(compose(f, g), compose(inv(f), inv(g)))
for s in (+1, -1):
    gens = {a: (Fraction(3, 2**a), Fraction(s, 2**a)) for a in (1, 2, 3)}
    c12, c13 = comm(gens[1], gens[2]), comm(gens[1], gens[3])
    print(f"s={s:+d} [f1,f2]={c12} [f1,f3]={c13} (alpha=1: translations)")
    print(f"s={s:+d} [[f1,f2],[f1,f3]]={comm(c12, c13)} (identity: nontrivial word = id)")
w = (Fraction(9, 8), Fraction(-5, 8))  # word (1,2), s=-1
print("s=-1 cycle word (1,2): w=", w, "w != id, yet w(5)=", w[0]*5 + w[1])

print("\n== 14 LIE ALGEBRAS: aff(1) structure, Killing form, log of branch ==")
e1 = sp.Matrix([[1, 0], [0, 0]]); e2 = sp.Matrix([[0, 1], [0, 0]])
print("[e1,e2]=", (e1*e2 - e2*e1).tolist(), "= e2")
# ad matrices in basis (e1,e2): ad_e1: e1->0,e2->e2 ; ad_e2: e1->-e2,e2->0
ad1 = sp.Matrix([[0, 0], [0, 1]]); ad2 = sp.Matrix([[0, 0], [-1, 0]])
K = sp.Matrix(2, 2, lambda i, j: sp.trace([ad1, ad2][i]*[ad1, ad2][j]))
print("Killing form matrix:", K.tolist(), "det=", K.det(), "(degenerate: solvable, not semisimple)")
lam, b = sp.symbols('lam b', positive=True)
# log [[lam,b],[0,1]] = [[log lam, b*log(lam)/(lam-1)],[0,0]]; verify exp symbolically via series-free formula
t = sp.symbols('t')
L = sp.Matrix([[sp.log(lam), b*sp.log(lam)/(lam-1)], [0, 0]])
print("exp(log) check (numeric lam=9/8,b=+-5/8):",
      [sp.N(L.subs({lam: sp.Rational(9,8), b: sp.Rational(s*5,8)}).exp()) for s in (+1,-1)])

print("\n== 15 GALOIS THEORY: fixed point always rational (degree 1), both signs ==")
deg = {}
for s in (+1, -1):
    for m in range(1, 6):
        for a in product(range(1, 4), repeat=m):
            x = fixed(a, s)
            deg[(s, consistent(a, s), x.denominator == 1)] = deg.get((s, consistent(a, s), x.denominator == 1), 0) + 1
for k in sorted(deg): print("s,consistent,integer =", k, "count", deg[k], " (all x* in Q, minpoly degree 1, Gal trivial)")

print("\n== 17 DIFFERENTIAL GALOIS: same word, gauge-equivalent ODEs, opposite verdicts ==")
t, y = sp.symbols('t y'); lamv = sp.Rational(9, 8)
for s in (+1, -1):
    xs = fixed((1, 2), s)
    # ODE y' = log(lam)(y - x*); solution y=x*+c*lam^t; time-1 map y -> lam*y+(1-lam)x*
    sol = xs + (y - xs) * lamv**t
    print(f"s={s:+d} x*={xs} consistent={consistent((1,2),s)} "
          f"d/dt sol - log(lam)(sol-x*) simplifies to:",
          sp.simplify(sp.diff(sol, t) - sp.log(lamv)*(sol - xs)),
          "| time-1 map:", sp.expand(sol.subs(t, 1)), "vs w(y)=", sp.expand(lamv*y + Fraction(s*5, 8)))
print("gauge z=y-x* gives z'=log(9/8) z for BOTH signs: same PV group G_m (cited standard fact),")
print("yet s=-1 is a positive cycle (5->7->5) and s=+1 is the negative cycle (-5->-7->-5).")

print("\n== 8b truncated Artin-Mazur zeta: periodic points with a_i<=K ==")
for K in (2, 3):
    for m in range(1, 5):
        row = []
        for s in (+1, -1):
            pts = {fixed(a, s) for a in product(range(1, K+1), repeat=m)}
            row.append(len(pts))
        print(f"K={K} m={m}: #distinct fixed points s=+1,-1 = {row}, K^m={K**m}")
print("=> zeta_K(z)=exp(sum_m (Kz)^m/m)=1/(1-Kz), pole z=1/K, identical both signs (proved by word count).")
