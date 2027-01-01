# CERTIFIED interval for alpha_H(y, infinity), the harmonic loss of the D = infinity world W_H(y, inf).
# Exact integer floors/ceilings (scale 1e30) over states d <= D, plus the tail
#   Zt := sum_{d in S_y, d > D} 1/d <= B Z_D / (1 - B),   with B = B(D) from Josepho's (6) as computed by jo_eval.build (ceiling).
# LEMMA STAR-H (bound_barrier.md sec. 3): sum_{d > D} 1/d <= B(D) * Z_inf. Hence Zt <= B (Z_D + Zt), which gives the bound above.
# Since 0 <= L <= 1:  A/(Z_D + Zt) <= alpha_H(inf) <= (A + Zt)/Z_D.  The barrier is 1/(1 - alpha_H(inf)) >= 1/(1 - lower).
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import josepho_eval as JE
from fractions import Fraction
SC = JE.SC
y = int(sys.argv[1]); D = int(float(sys.argv[2]))
a, Bsc = JE.build(y, D)
s1_lo = s1_hi = sL_lo = sL_hi = 0
for d, ad in a.items():
    s1_lo += SC // d; s1_hi += -((-SC) // d)
    num = ad - d; den = ad * d
    sL_lo += (SC * num) // den; sL_hi += -((-SC * num) // den)
B = Fraction(Bsc, SC); ZD_hi = Fraction(s1_hi, SC)
assert B < 1
Zt = B * ZD_hi / (1 - B)
Zt_sc = -((-Zt.numerator * SC) // Zt.denominator)
lo = Fraction(sL_lo, s1_hi + Zt_sc); hi = Fraction(sL_hi + Zt_sc, s1_lo)
print("y", y, "D %.0e" % D, "states", len(a), "B(D) %.4e" % float(B), "Z_D %.10f" % (s1_lo / SC), "Zt <= %.4e" % float(Zt))
print("  alpha_H(y, inf) in [%.10f, %.10f]   barrier 1/(1-alpha_H(inf)) >= %.7f  (true value <= %.7f)" % (float(lo), float(hi), float(1 / (1 - lo)), float(1 / (1 - hi))), flush=True)
