# (31 Dec): TAIL FIX for the empty-bottom family. add_family_cf.py / build_corr.py step (c) integrate the family
# (K = 1 atoms v = p - 1, weight c x CK(1) = c per du, kernel Xi_k(sigma_u), sigma_u = 1 + log(gam u/lam)/lam, f = 1) only over
# u = lnln p in [u_c, 40]. This script ADDS the omitted part u in (40, U1] to UB (same binning as the original: sigma beyond the
# last bin goes to the last bin), and prints a rigorous bound for the remainder u > U1. No other field is changed.
# For u > 40 the cut term is 0 (w_c = max(0, u_c - a1 u) = 0 since u > u_c/a1), and the family merges are not added (the original
# adds merge rows only for u < 14; for u > 14 the HL deletion probability min(1, S/(e^U + e^u)) <= S e^{-u} is negligible).
# Xi_k by direct trapezoid quadrature on y in [-16, 40] (step 0.002); F(y) at both ends < 1e-40 of its maximum.
# Remainder bound (u > U1, s = sigma_u): with g(x) = exp(-e^{-lam x}) <= 1 and g(x) <= exp(-e^{lam A}) for x <= -A,
#   |Xi_k(s)| <= Xi_0(s) <= int_{y > s - A} F + exp(-e^{lam A}) int F,  A = s/2,
# integrated over u by the substitution u = e^t (Gaussian tail via erfc). usage: python -I add_family_tail.py in.npz out.npz c [U1]
import numpy as np, math, sys
rho = 0.5425985860984710; lam = math.log(1/rho); gam = 0.3234575341913807; b = math.log(gam/lam) + lam/2
g = dict(np.load(sys.argv[1])); out = sys.argv[2]; cfam = float(sys.argv[3]); U1 = float(sys.argv[4]) if len(sys.argv) > 4 else 1e8
y = np.arange(-16, 40, 0.002); dy = 0.002; F = np.exp(b*y - lam*y**2/2); E = np.exp(-2j*np.pi*y); IF = F.sum()*dy
t = np.linspace(math.log(40.0), math.log(U1), 6001); u = np.exp(t)
wq = np.gradient(u)                                   # du on the log grid (trapezoid weights below)
w0 = np.empty(u.size); w1 = np.empty(u.size, complex)
for i, uu in enumerate(u):
    s = 1 + math.log(gam*uu/lam)/lam
    p = np.exp(-np.exp(np.clip(-lam*(y - s), -700, 700)))*F
    w0[i] = p.sum()*dy; w1[i] = (p*E).sum()*dy
du = np.diff(u); m0 = cfam*((w0[1:] + w0[:-1])/2*du).sum(); m1 = cfam*((w1[1:] + w1[:-1])/2*du).sum()
# rigorous remainder beyond U1
def tailF(x):   # int_{y > x} F(y) dy, F = exp(b y - lam y^2/2) = exp(b^2/(2 lam)) exp(-lam (y - b/lam)^2 / 2)
    return math.exp(b*b/(2*lam))*math.sqrt(math.pi/(2*lam))*math.erfc(math.sqrt(lam/2)*(x - b/lam))
tt = np.linspace(math.log(U1), math.log(U1) + 400, 40001); rem = 0.0
for a_, b_ in zip(tt[:-1], tt[1:]):
    tm = a_; s = 1 + (math.log(gam/lam) + tm)/lam; A = s/2
    rem += (tailF(s - A) + math.exp(-math.exp(min(lam*A, 700)))*IF)*math.exp(b_)*(b_ - a_)   # sup over the cell: e^{b_} >= u, integrand decreasing
rem *= cfam
SB = g['SB']; last = SB.size - 1
UB = g['UB'].copy()
for c, val in ((0, m0), (1, m0), (2, m1), (3, m1)):
    UB[0, c, last] = UB[0, c, last] + val
g['UB'] = UB; g['tailfix_u'] = np.array([40.0, U1]); g['tailfix_rem_bound'] = np.array(rem)
np.savez(out, **g)
print('family tail u in (40, %.0e]: mode-0 %.6e, mode-1 %.6e (|.| %.6e, arg %.2f deg); remainder u > %.0e: |mode-k| <= %.3e' % (
    U1, m0, m1.real, abs(m1), math.degrees(np.angle(m1)), U1, rem))
print('saved', out)
