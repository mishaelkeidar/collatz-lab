#!/usr/bin/env python3
"""Track B, 2026-12-30 08:00: predecessor-of-minimum (dir. 21) and
index alignment (dir. 14) checks on known cycles.

Sign convention: T_s(x) = (3x+s)/2^{v2(3x+s)} for odd x, s=+1 (Collatz,
negative cycles) or s=-1 (3n-1, positive cycles).  Shortcut C_s(x) =
(3x+s)/2 if x odd else x/2.  A block: k odd terms, first k-1 accel
exponents =1, terminating exponent A>=2, ell=A-1.  Merging predecessor
pred=(n-s)/2 (Lemma 9 sign-general form), condition 4 | a*3^k - s where
n+s=2^k*a, merge value w=(a*3^k-s)/4.
"""
from fractions import Fraction

def v2(m):
    assert m != 0
    c = 0
    while m % 2 == 0:
        m //= 2; c += 1
    return c

def accel(s, x):
    assert x % 2 != 0
    a = v2(3*x+s)
    return (3*x+s)//2**a, a

def shortcut(s, x):
    return (3*x+s)//2 if x % 2 != 0 else x//2

def iterate(f, x, t):
    for _ in range(t):
        x = f(x)
    return x

def blocks(s, cycle):
    """cycle: list of odd terms in accel order. Return block dicts."""
    K = len(cycle)
    exps = [accel(s, x)[1] for x in cycle]
    term = [j for j in range(K) if exps[j] >= 2]
    assert term, f"no terminating step in {cycle} (s={s})"
    out = []
    m = len(term)
    for i in range(m):
        q = term[i]                      # terminating position (peak)
        prev = term[i-1]                 # previous terminating position
        start = (prev + 1) % K           # block start index in cycle
        k = (q - prev) % K or K          # number of odd terms in block
        n = cycle[start]
        terms = [iterate(lambda y: accel(s, y)[0], n, t) for t in range(k)]
        peak = terms[-1]
        A = accel(s, peak)[1]
        nxt = accel(s, peak)[0]
        out.append(dict(i=i, start=start, q=q, k=k, n=n, terms=terms,
                        peak=peak, A=A, ell=A-1, nxt=nxt,
                        T=sum(Fraction(1, t) for t in terms)))
    return out

def check_cycle(s, cycle, label):
    K = len(cycle)
    # cycle validity
    for j, x in enumerate(cycle):
        assert accel(s, x)[0] == cycle[(j+1) % K], (label, j)
    bl = blocks(s, cycle)
    m = len(bl)
    print(f"\n== {label}: s={s:+d}, K={K}, m={m}, cycle={cycle}")
    assert sum(b['k'] for b in bl) == K
    assert sum(b['T'] for b in bl) == sum(Fraction(1, x) for x in cycle)
    for b in bl:
        i, k, n, ell = b['i'], b['k'], b['n'], b['ell']
        # index alignment: n_{i+1 mod m} = accel^[k_i] n_i ; peak = accel^[k_i-1] n_i
        assert iterate(lambda y: accel(s, y)[0], n, k) == bl[(i+1) % m]['n'] == b['nxt']
        assert iterate(lambda y: accel(s, y)[0], n, k-1) == b['peak']
        # exponents inside block: 1,...,1,A with A=ell+1>=2
        ex = [accel(s, t)[1] for t in b['terms']]
        assert ex[:-1] == [1]*(k-1) and ex[-1] == b['A'] == ell+1 >= 2, ex
        # n+s = 2^k * a, a odd (maximality)
        assert (n+s) % 2**k == 0
        a = (n+s)//2**k
        assert a % 2 != 0
        # shortcut: k odd steps + ell even steps to next minimum
        assert iterate(lambda y: shortcut(s, y), n, k+ell) == b['nxt']
        pred = (n-s)//2
        cond = (a*3**k - s) % 4 == 0
        print(f" block {i}: n={n} k={k} ell={ell} A={b['A']} peak={b['peak']} "
              f"next={b['nxt']} T={b['T']} a={a} pred={pred} "
              f"lemma9cond(4|a*3^k-s)={cond} ell>=2={ell>=2}")
        assert cond == (ell >= 2), "ell>=2 iff Lemma-9 condition"
        if ell >= 2:
            w = (a*3**k - s)//4
            assert iterate(lambda y: shortcut(s, y), n, k+2) == w
            assert iterate(lambda y: shortcut(s, y), pred, k+1) == w
            # accel merge: q = pred if k>=2 (odd), else pred/2 (odd half)
            q = pred if k >= 2 else pred//2
            assert q % 2 != 0
            assert iterate(lambda y: accel(s, y)[0], q, k) == b['nxt']
            print(f"   merge: w={w}, C^{k+2}(n)=C^{k+1}(pred)=w; "
                  f"accel^{k}(q={q})=next={b['nxt']}; pred in cycle={pred in cycle}")
    # periodic extension wrap: block m-1 -> block 0 already asserted via %m
    return bl

# Known cycles
check_cycle(+1, [1], "trivial +1")            # A=2, ell=1: no Lemma-9 block
check_cycle(+1, [-5, -7], "negative +1, m=1")
bl_neg17 = check_cycle(+1, [-17, -25, -37, -55, -41, -61, -91], "negative +1 (-17)")
check_cycle(-1, [5, 7], "3n-1, m=1")
bl_17 = check_cycle(-1, [17, 25, 37, 55, 41, 61, 91], "3n-1 (17)")

# --- Direction 21 counterexample to "minimality alone forces pred > X0" ---
# 3n-1 cycle above: global cycle minimum 17, block n=41 has ell=3>=2,
# pred=21.  Minimality holds, Lemma 9 holds, yet pred=21 <= X0 for any
# X0>=21 (e.g. X0=25): no contradiction, because the verification
# hypothesis (every y<=X0 reaches the trivial cycle {1}) is FALSE here:
# 21 merges into the nontrivial cycle instead.
b = [b for b in bl_17 if b['ell'] >= 2][0]
assert b['n'] == 41 and (b['n']+1)//2 == 21
orb, y = [], 21
for _ in range(12):
    orb.append(y); y = shortcut(-1, y)
print(f"\nDir21 counterexample (3n-1): cycle min=17, block n=41, ell=3, pred=21; "
      f"C-orbit of 21: {orb} -> merges into cycle, never reaches 1.")
print("=> minimality + Lemma 9 do NOT force pred>X0; the cited verification "
      "(all y<=X0 reach 1) + nontriviality is the load-bearing input.")
# pred is below its block minimum but above global cycle minimum here;
# pred < n always, so minimality gives an upper bound direction, not lower.
assert 17 < 21 < 41

# Boundary arithmetic (X0 = 2^71, verification only for y < X0):
X0 = 2**71
# H5 equality case pred=X0: n=2*X0+1, k=1, a=X0+1; ell>=2 iff 4|3a-1?
a = X0 + 1
print(f"\nBoundary pred=X0=2^71: a=X0+1, (3a-1) mod 4 = {(3*a-1)%4} "
      f"(!=0, so ell=1, H5 not triggered)")
assert (3*a-1) % 4 != 0
# H6 equality case pred=X0 for n_next=2*X0+1 with 16*n_next=27*x+19:
# mod 3: LHS 16*n_next, RHS 19 mod 3 = 1; n_next mod 3:
print(f"H6 boundary: n_next=2^72+1 mod 3 = {(2*X0+1)%3}, but affine identity "
      f"forces n_next = 1 mod 3 -> pred=X0 impossible in tight case")
assert (2*X0+1) % 3 == 2
# With verification <=X0: pred>X0 integer => pred>=X0+1 (H6 form). OK.

print("\nALL CHECKS PASSED")
