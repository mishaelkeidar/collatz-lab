"""Track A: continued fraction of log2(3) and cycle approximation bounds.
Numerical (mpmath, 120 digits) - not interval-certified.
"""
from mpmath import mp, mpf, log, floor, sqrt
mp.dps = 120
alpha = log(3) / log(2)
print("alpha =", alpha)

x = alpha
cf = []
for i in range(50):
    a = int(floor(x)); cf.append(a); x = 1 / (x - a)
print("CF partial quotients:", cf)

bound = 1 / (3 * log(2) * 2**71)   # 0 < A/m - alpha < bound if x_min >= 2^71
print("approx-error bound 1/(3 ln2 2^71) =", mp.nstr(bound, 6))
print("Legendre threshold: m < sqrt(3 ln2 2^71 / 2) =", mp.nstr(sqrt(3*log(2)*2**71/2), 10))

p2, p1 = 0, 1
q2, q1 = 1, 0
print(f"{'k':>3} {'a_k':>5} {'p_k':>22} {'q_k':>22} {'p_k/q_k-alpha':>16} {'q^2|err|':>10}  side/good-enough?")
for i, a in enumerate(cf):
    p = a * p1 + p2; q = a * q1 + q2
    err = mpf(p) / q - alpha
    print(f"{i:>3} {a:>5} {p:>22} {q:>22} {mp.nstr(err,5):>16} {mp.nstr(q*q*abs(err),5):>10}  "
          f"{'above' if err>0 else 'below'} {'ERR<bound' if 0<err<bound else ''}")
    p2, p1 = p1, p
    q2, q1 = q1, q

print("\n--- semiconvergents (intermediate fractions) near the threshold ---")
# rebuild convergents list
convs = []
p2, p1 = 0, 1; q2, q1 = 1, 0
for a in cf:
    p = a*p1+p2; q = a*q1+q2; convs.append((p,q)); p2,p1 = p1,p; q2,q1 = q1,q
for k in range(18, 26):
    pk, qk = convs[k]; pk1, qk1 = convs[k-1]
    for t in range(1, cf[k]+1):
        p, q = t*pk1 + (convs[k-2][0] if k>=2 else 1), t*qk1 + (convs[k-2][1] if k>=2 else 0)
        err = mpf(p)/q - alpha
        print(f"k={k} t={t}/{cf[k]} q={q} err={mp.nstr(err,5)} {'above' if err>0 else 'below'}")
print("q21+q22 =", convs[21][1]+convs[22][1])
print("q22+q23 =", convs[22][1]+convs[23][1])
