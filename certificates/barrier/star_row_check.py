# star-row check in the D = infinity world W_H(y, inf). A proof with cutoff Dp has star mass
# x_* = kappa_inf * sum_{d > Dp} 1/d, which must satisfy x_* <= B(Dp) (Josepho's (6), jo_eval.build).
# Rigorous upper bound: kappa_inf <= kappa_D (Z_inf >= Z_D), and sum_{d > Dp} 1/d <= [Z_D - Z_Dp] (exact) + Zt(D).
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import josepho_eval as JE
from fractions import Fraction
y = int(sys.argv[1]); D = int(float(sys.argv[2])); Zt = float(sys.argv[3])
a, _ = JE.build(y, D)
ks = sorted(a)
import bisect
inv = [1.0 / d for d in ks]
import itertools
cum = list(itertools.accumulate(inv))
ZD = cum[-1]; kD = 1 / ZD
for e in range(3, len(str(D))):
    Dp = 10 ** e
    if Dp >= D: break
    i = bisect.bisect_right(ks, Dp)
    tailp = ZD - cum[i - 1] + Zt
    _, Bsc = JE.build(y, Dp); B = Bsc / JE.SC
    xs = kD * tailp * (1 + 1e-9)
    print("y", y, "Dp 1e%d" % e, "world star mass <= %.3e" % xs, "(exact part %.3e)" % (kD * (ZD - cum[i - 1])), "B(Dp) %.3e" % B, "OK" if xs <= B else "NOT CERTIFIED", flush=True)
