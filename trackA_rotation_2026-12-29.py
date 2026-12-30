#!/usr/bin/env python3
"""Track A (29 Dec 2026): cyclic matrix / rotation adversarial checks.

Exact rational arithmetic only.  For exponent vector a (length m>=1) the
system is  -3 x_i + 2^{a_i} x_{i+1} = 1  (indices mod m).
Claims checked:
  det M_a = (-1)^{m-1} (2^A - 3^m),  A = sum a
  x_r = C_r / (2^A - 3^m),
    C_r = sum_{j=0}^{m-1} 3^{m-1-j} 2^{a_r+...+a_{r+j-1}}
  rotation: sol(R a) = R sol(a);  2^{a_r} C_{r+1} = 3 C_r + (2^A-3^m)
  gcd(C_r, 2^A-3^m) independent of r  (a_i>=1), hence all x_r have the
    same denominator in lowest terms; x_0 integral iff all integral
  sign(x_r) = sign(2^A-3^m) for all r
Plus the named examples: trivial, -1, -5, -17, rational non-integral,
repeated trivial cycle, non-rotation permutation, symmetrization failure.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def matrix(a):
    m = len(a)
    M = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        M[i][i] += -3
        M[i][(i + 1) % m] += Fraction(2) ** a[i]
    return M


def det(M):
    n = len(M)
    M = [row[:] for row in M]
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= f * M[c][k]
    return d


def solve(a):
    """Exact solution of M_a x = 1 via the C_r formula; verified below."""
    m, A = len(a), sum(a)
    D = 2**A - 3**m
    C = []
    for r in range(m):
        s, pref = 0, 0
        for j in range(m):
            s += 3 ** (m - 1 - j) * 2**pref
            pref += a[(r + j) % m]
        C.append(s)
    return [Fraction(c, D) for c in C], C, D


def check(a):
    m, A = len(a), sum(a)
    x, C, D = solve(a)
    assert det(matrix(a)) == (-1) ** (m - 1) * D, a
    for i in range(m):  # the system itself
        assert -3 * x[i] + 2 ** a[i] * x[(i + 1) % m] == 1, a
    # rotation by one: solution rotates, nothing else changes
    ra = a[1:] + a[:1]
    rx, rC, rD = solve(ra)
    assert rD == D and rx == x[1:] + x[:1] and rC == C[1:] + C[:1], a
    for r in range(m):  # C recurrence + gcd/denominator invariance
        assert 2 ** a[r] * C[(r + 1) % m] == 3 * C[r] + D, a
        assert gcd(C[r], D) == gcd(C[0], D), a
        assert x[r].denominator == x[0].denominator, a
        assert (x[r] > 0) == (D > 0), a
    return x, C, D


# Exhaustive small exponent vectors (a_i >= 1 as in Collatz).
count = 0
for m in range(1, 6):
    for a in product(range(1, 5), repeat=m):
        check(list(a))
        count += 1
print(f"exhaustive a_i in 1..4, m<=5: {count} vectors, all claims hold")

# Named examples.
examples = {
    "trivial m=1 a=(2)": [2],
    "-1 cycle a=(1)": [1],
    "-5 cycle a=(1,2)": [1, 2],
    "-17 cycle a=(1,1,1,2,1,1,4)": [1, 1, 1, 2, 1, 1, 4],
    "rational a=(3)": [3],
    "rational a=(1,3)": [1, 3],
    "repeated trivial a=(2,2)": [2, 2],
    "perm A a=(3,2,1,1)": [3, 2, 1, 1],
    "perm B a=(3,1,2,1) (not a rotation of A)": [3, 1, 2, 1],
}
for name, a in examples.items():
    x, C, D = check(a)
    print(f"{name}: D={D} C={C} x={[str(v) for v in x]} det={det(matrix(a))}")

# Symmetrization/averaging is NOT a symmetry: -5 cycle, mean x = -6,
# constant-exponent system with a = A/m = 3/2 would give 1/(2^{3/2}-3).
import math
print("mean of -5 cycle:", Fraction(-5 - 7, 2),
      " constant-exponent value:", 1 / (2**1.5 - 3))

# Smith normal form (sympy) for the two non-rotation permutations:
# same (m, A) hence same determinant/spectrum; integral structure may differ.
try:
    from sympy import Matrix
    from sympy.matrices.normalforms import smith_normal_form
    for a in ([3, 2, 1, 1], [3, 1, 2, 1], [2, 1, 1, 3]):
        M = Matrix([[int(v) for v in row] for row in matrix(a)])
        print("SNF", a, smith_normal_form(M).diagonal())
except Exception as e:  # pragma: no cover
    print("SNF check skipped:", e)

print("ALL CHECKS PASSED")
