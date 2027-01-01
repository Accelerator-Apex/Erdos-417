# rigorous upper bound on 1 - P_inf for the D_k free-chain pattern (cone_share.py model), k = 20..32.
# P_inf = Pr(for all j in J: A_j < B_j), J = [7, k-4] u {k}, where X_m ~ Exp(C_m) independent (m = m0..k),
# A_j - B_j = sum_{m<=j} lam_{j,m} X_m, lam_{j,m} = 1 - alpha_{j-m}, alpha_n = sum_{i<=n} a_i = (n+1) ln(n+1) - n.
# Union bound: 1 - P_inf <= sum_j Pr(Z_j >= 0). Each term is bounded two ways:
#  (E) exact partial-fraction formula: Z = Y+ - N, Y+ = X_j + lam X_{j-1} (2 positive terms), N = sum of negative terms:
#      Pr(Z >= 0) = sum_{p in +} w_p prod_n mu_n/(mu_n + r_p),  r_p = C_p/lam_p, mu_n = C_n/|lam_n|, w_p = prod_{q != p} r_q/(r_q - r_p);
#  (C) Chernoff: Pr(Z >= 0) <= min_theta prod_m C_m/(C_m - theta lam_m) (theta lam_m < C_m), a product of positive factors.
# Float64 with an explicit error budget (relative 1e-9 inflation; see pinf.md). m0 = 1 (cone_share, free level 1 random) or
# m0 = 2 (level 1 fixed at w: the step-7 conditional version).
import math, sys
rho = 0.5425985860984710; gam = 0.3234575341913807
def a(i): return (i+1)*math.log(i+1) - i*math.log(i) - 1 if i > 0 else 0.0
NA = 400; ar = [a(i)*rho**i for i in range(NA)]
# tail of sum_{i>=NA} a_i rho^i <= rho^NA [ln(NA+1)/(1-rho) + rho/((NA+1)(1-rho)^2)]  (a_i <= ln(i+1))
TAILB = rho**NA*(math.log(NA+1)/(1-rho) + rho/((NA+1)*(1-rho)**2))
T = [sum(ar[m:]) for m in range(NA)]
def alpha(n): return (n+1)*math.log(n+1) - n if n > 0 else 0.0
def bounds(k, m0):
    l = range(k+1); c = [gam*rho**x*T[k+1-x] for x in l]
    C = [sum(c[j:]) for j in range(k+1)]
    J = list(range(7, k-3)) + [k]; totE = 0.0; totC = 0.0; worst = 0.0
    for j in J:
        lam = {m: 1 - alpha(j-m) for m in range(m0, j+1)}
        pos = [m for m in lam if lam[m] > 0]; neg = [m for m in lam if lam[m] < 0]
        assert sorted(pos) == [j-1, j] or (m0 > j-1 and pos == [j])
        r = {p: C[p]/lam[p] for p in pos}; mu = [C[n]/(-lam[n]) for n in neg]
        # exact
        pe = 0.0; sep = 1.0
        for p in pos:
            w = 1.0
            for q in pos:
                if q != p: w *= r[q]/(r[q]-r[p]); sep = min(sep, abs(r[q]-r[p])/max(r[q], r[p]))
            prod = 1.0
            for mm in mu: prod *= mm/(mm + r[p])
            pe += w*prod
        # Chernoff (golden-section on theta in (0, min_p r_p))
        th_hi = min(r.values())
        def logmgf(th): return sum(-math.log(1 - th/r[p]) for p in pos) + sum(-math.log(1 + th/mm) for mm in mu)
        lo, hi = 0.0, th_hi*(1 - 1e-12)
        for _ in range(200):
            m1 = lo + (hi-lo)*0.382; m2 = lo + (hi-lo)*0.618
            if logmgf(m1) < logmgf(m2): hi = m2
            else: lo = m1
        pc = math.exp(logmgf((lo+hi)/2))
        totE += pe; totC += pc; worst = max(worst, pe)
    return totE, totC, sep, len(J)
print('TAILB (truncation of T_m at %d) = %.3e' % (NA, TAILB))
for m0 in (1, 2):
    for k in range(20, 33):
        E, Cb, sep, nJ = bounds(k, m0)
        print('m0 %d k %2d: |J| %2d  union bound 1-P_inf <= %.6f (exact terms) ; Chernoff %.6f ; min rate separation %.3e' % (m0, k, nJ, E*(1+1e-9), Cb*(1+1e-9), sep), flush=True)
