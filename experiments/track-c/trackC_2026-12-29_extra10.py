"""Exact-rational pre-check for DeltaEnclosure.lean (Track C, extra10).
Verifies the two key inequalities and prints margins/tail widths.
mpmath (if present) only for decimal orientation of the gaps."""
from fractions import Fraction as F
pL,qL=12261796429850908150604,7736332199829210068325
pR,qR=325919355854421968365,205632218873398596256
def bounds(x,n):
    S=sum(x**(2*i+1)/(2*i+1) for i in range(n))
    return 2*S, 2*S+2*x**(2*n+1)/(1-x*x)
L2,U2=bounds(F(1,3),48); L32,U32=bounds(F(1,5),33)
assert (F(pL,qL)-1)*U2 < L32
assert U32 < (F(pR,qR)-1-F(19,10**44))*L2
print("key_left margin  =", float(L32-(F(pL,qL)-1)*U2))
print("key_right margin =", float((F(pR,qR)-1-F(19,10**44))*L2-U32))
print("log2 width       =", float(U2-L2))
print("log(3/2) width   =", float(U32-L32))
try:
    import mpmath as mp; mp.mp.dps=60; d=mp.log(3,2)
    print("delta-pL/qL      =", mp.nstr(d-mp.mpf(pL)/qL,8))
    print("pR/qR-delta      =", mp.nstr(mp.mpf(pR)/qR-d,8))
    print("pR/qR-delta-19e-44 =", mp.nstr(mp.mpf(pR)/qR-d-mp.mpf(19)/10**44,8))
except ImportError: pass
print("ALL EXACT CHECKS PASSED")
