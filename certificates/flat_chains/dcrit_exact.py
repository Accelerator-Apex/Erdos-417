# d_crit of the I8 functional (i8_z.py at h0 = 28, soft walls rel_h28), computed with EXACT rational arithmetic on the stored
# float data (UB, ww, A, f, KQ0, KQ1, soft-wall factors as i8_z.py computes them in float). The only roundings are the 2 x nrow row
# sums of KQ0/KQ1, done by math.fsum (correctly rounded: error <= ulp/2 = 2^-53 |sum|); their effect is bounded and propagated.
# Definitions (deleted nominal, I8 convention): W, Wf, Z, Zf as in i8_z.py; theta_1 = Z/W, theta_g = (Z - Zf)/(W - Wf),
# dv = theta_g - theta_1, d_crit = min_{u >= 0} |theta_g + u dv|.  usage: python -I dcrit_exact.py nominal.npz rel.npy
import sys, math, numpy as np
from fractions import Fraction as Fr
fn, relf = sys.argv[1], sys.argv[2]
g = np.load(fn); SB = g['SB'] + 0.0025; sig = g['sig']; Ks = g['K']; Dw = float(g['dws'])
R = np.load(relf); sgr = np.arange(-1.5, 4.501, 0.05)
def fac(K, k, s): return 1 + np.interp(s, sgr, R[K-1, k].real) + 1j*np.interp(s, sgr, R[K-1, k].imag)
F0 = np.array([fac(K, 0, s) for K, s in zip(Ks, sig)]).real; F1 = np.array([fac(K, 1, s) for K, s in zip(Ks, sig)])
UBfac = np.array([[fac(K, c//2, SB) for c in range(4)] for K in (1, 2)])
UB = g['UB']; wa = g['ww']*g['A']; f = g['f']     # wa as i8_z.py forms it (float product, taken as data)
def cx(z): return (Fr(float(z.real)), Fr(float(z.imag)))
def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
# undeleted parts (exact)
S = [[Fr(0), Fr(0)] for _ in range(4)]
for K in range(2):
    for c in range(4):
        for i in range(SB.size):
            p = cmul(cx(UB[K, c, i]), cx(UBfac[K, c, i])); S[c][0] += p[0]; S[c][1] += p[1]
# deleted parts: row sums by fsum, then exact
KQ0 = g['KQ0']; KQ1 = g['KQ1']; n = KQ0.shape[0]
D0 = Fr(0); D0f = Fr(0); D1 = [Fr(0), Fr(0)]; D1f = [Fr(0), Fr(0)]; err0 = Fr(0); err1 = Fr(0)
Dwf = Fr(Dw); eps = Fr(1, 2**53)
for r in range(n):
    s0 = math.fsum(KQ0[r].tolist()); s1r = math.fsum(KQ1[r].real.tolist()); s1i = math.fsum(KQ1[r].imag.tolist())
    w = Fr(float(wa[r])); fr = Fr(float(f[r])); a0 = w*Dwf*Fr(float(F0[r]))
    t0 = a0*Fr(s0); D0 += t0; D0f += fr*t0; err0 += abs(a0)*abs(Fr(s0))*eps
    m = (w*Dwf*Fr(float(F1[r].real)), w*Dwf*Fr(float(F1[r].imag)))
    t1 = cmul(m, (Fr(s1r), Fr(s1i))); D1[0] += t1[0]; D1[1] += t1[1]; D1f[0] += fr*t1[0]; D1f[1] += fr*t1[1]
    err1 += (abs(m[0]) + abs(m[1]))*(abs(Fr(s1r)) + abs(Fr(s1i)))*eps
W = S[0][0] - D0; Wf = S[1][0] - D0f
Z = (S[2][0] - D1[0], S[2][1] - D1[1]); Zf = (S[3][0] - D1f[0], S[3][1] - D1f[1])
th1 = (Z[0]/W, Z[1]/W); den = W - Wf; thg = ((Z[0] - Zf[0])/den, (Z[1] - Zf[1])/den)
dv = (thg[0] - th1[0], thg[1] - th1[1]); dv2 = dv[0]**2 + dv[1]**2
ust = max(Fr(0), -(thg[0]*dv[0] + thg[1]*dv[1])/dv2)
p = (thg[0] + ust*dv[0], thg[1] + ust*dv[1]); d2 = p[0]**2 + p[1]**2
print('rows %d; W %.10f Wf %.10f |Z| %.6e ; u* = %.6f ; d_crit^2 (exact rational on the data) = %.10e ; d_crit = %.10e' % (
    n, float(W), float(Wf), math.hypot(float(Z[0]), float(Z[1])), float(ust), float(d2), math.sqrt(float(d2))))
# error propagation. Row-sum roundings perturb W, Wf by <= e0 = err0 (|f| <= 1) and Z, Zf by <= e1 = err1 (each component pair).
e0 = err0; e1 = err1
# crude rigorous Lipschitz: |delta theta_1| <= (e1 + |theta_1| e0)/(W - e0); |delta theta_g| <= (2 e1 + |theta_g| 2 e0)/(den - 2 e0)
nth1 = Fr(math.hypot(float(th1[0]), float(th1[1])) * (1 + 1e-12)); nthg = Fr(math.hypot(float(thg[0]), float(thg[1])) * (1 + 1e-12))
dt1 = (e1 + nth1*e0)/(W - e0); dtg = (2*e1 + nthg*2*e0)/(den - 2*e0)
# minimiser over u >= 0 lies in [0, Umax] with Umax = 2(|theta_g| + 1)/|dv| (f(u) >= u|dv| - |theta_g|), so
# d' >= d - (1 + Umax) dtg - Umax dt1
ndv = Fr(math.sqrt(float(dv2)) * (1 - 1e-12)); Umax = 2*(nthg + Fr(1, 10**6))/ndv
lo = Fr(math.sqrt(float(d2)) * (1 - 1e-12)) - (1 + Umax)*dtg - Umax*dt1
target = Fr(805, 10**10); target2 = Fr(8051, 10**11)
print('row-sum error bounds e0 %.3e e1 %.3e ; perturbation of d_crit <= %.3e ; certified d_crit >= %.12e' % (float(e0), float(e1), float(math.sqrt(float(d2)) - lo), float(lo)))
print('d_crit >= 805/10^10:', lo >= target, '; d_crit >= 8051/10^11:', lo >= target2)
