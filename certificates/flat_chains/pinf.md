# certified lower bound for P_inf (step 7(iii) of band_removal_T2.md). 31 Dec 2026.
Script: pinf.py (the certificate). Python float64.

## 1. The quantity and the infimum [PROVED]
- Model (cone_share.py, NOTES sec 21). Bottom v_0. Free levels v_m = v_{m-1} + X_m/u with X_m ~ Exp(C_m) independent, where
  C_m = sum_{l>=m} c_l and c_l = gam rho^l T_{k+1-l}.
- Pattern: for every j in J = [7, k-4] u {k}, v_j < sum_{i=1}^{j} a_i v_{j-i}.
- In step 7(iii) the first free level is FIXED (v_1 = w), so the random increments are m >= 2 ("m0 = 2"). cone_share's P_free
  has level 1 random ("m0 = 1"). Both are computed below; step 7 needs m0 = 2.
- Monotonicity. Put s = 1/u and A_j = sum_{m=m0}^{j} X_m. Then pattern j reads
     s (A_j - B_j) < R_j,   B_j = sum_{i=1}^{j-1} a_i A_{j-i},   R_j = (alpha_{j-1} - 1) w + a_j v_0 > 0 for j >= 7
  (with m0 = 1, R_j = alpha_j - 1 > 0). So the pattern event is {s < S*}, S* = min_j R_j/(A_j - B_j)_+, and P(s) = Pr(S* > s) is
  nonincreasing in s.
- Hence inf_s P = lim_{s -> inf} P = Pr(S* = inf) = Pr(A_j < B_j for all j in J) =: P_inf, by continuity of measure. This
  infimum does not depend on w or v_0, so it is uniform over the transfer integral.
- Linear form. A_j - B_j = sum_{m=m0}^{j} lam_{j,m} X_m, where lam_{j,m} = 1 - alpha_{j-m} and
  alpha_n = sum_{i<=n} a_i = (n+1) ln(n+1) - n.
  - Exactly two coefficients are positive: lam = 1 (m = j) and 1 - a_1 = 0.6137 (m = j-1). All others are <= 1 - alpha_2 = -0.296.

## 2. The bound [CERTIFIED, error control below]
- Union bound: 1 - P_inf <= sum_{j in J} Pr(Z_j >= 0), with Z_j = A_j - B_j.
- Each term is computed in CLOSED FORM. Write Z = Y+ - N, with Y+ = X_j + 0.6137 X_{j-1} (hypoexponential, rates
  r_p = C_p/lam_p) and N = sum |lam_n| X_n independent:
     Pr(Z >= 0) = sum_{p in +} w_p prod_n mu_n/(mu_n + r_p),   mu_n = C_n/|lam_n|,   w_p = prod_{q != p} r_q/(r_q - r_p).
- Results (union bound, inflated by 1 + 1e-9):

| k | 1 - P_inf, m0 = 2 (step 7) | m0 = 1 (cone_share) | MC check m0 = 2 / m0 = 1 (2e5 samples) |
|---|---|---|---|
| 20 | 0.07007 | 0.01436 | |
| 22 | 0.06363 | 0.01234 | 0.0572 +- 0.0005 / 0.0114 +- 0.0002 |
| 23 | 0.06121 | 0.01162 | |
| 24 | 0.05915 | 0.01103 | 0.0525 +- 0.0005 / 0.0104 +- 0.0002 |
| 26 | 0.05582 | 0.01010 | |
| 28 | 0.05322 | 0.00940 | |
| 30 | 0.05114 | 0.00885 | |
| 32 | 0.04943 | 0.00841 | |

- The bound decreases monotonically in k over 20..32.
- Chernoff bounds (also printed by the script) are 6-8x weaker and are not used.
- The MC values lie just below the certified bounds: a consistency check, not part of the proof.
- Error control:
  - the C_m are sums of at most 400 positive float terms (relative error < 1e-13);
  - the truncation of T_m at 400 terms is < 8.1e-106 (a_i <= ln(i+1), geometric tail);
  - the rate separation |r_q - r_p|/max >= 0.75 at every term, so the partial-fraction weights are well conditioned
    (|w_p| <= 1.34) and the absolute error per term is < 1e-12;
  - the final 1 + 1e-9 inflation dominates all of these;
  - rho and gam are the model's stated constants; P is independent of gam (scale invariance in C).
- So p* = 1 - 0.06363 = 0.93637 at k = 22, and p* >= 0.9364 for every k in 22..32, for the step-7 (m0 = 2) quantity. CERTIFIED.

## 3. Consequence for step 7(iii)
- Deviation <= (1 - p*) x (crude transfer mass). The crude mass is 1.9e-6 at k = 22 and scales by about 3x per two levels
  (C_1 ratio), i.e. 1.10e-6 (k = 23) and 6.3e-7 (k = 24).
- Against d_crit = 8.1e-8:
  - k = 22: 0.0636 x 1.9e-6 = 1.21e-7. FAILS (x1.5).
  - k = 23: 0.0612 x 1.10e-6 = 6.7e-8. PASSES (margin 1.2).
  - k = 24: 0.0592 x 6.3e-7 = 3.7e-8. PASSES (margin 2.2), and better for larger k.
- So the crude closure of step 7(iii) now covers every k >= 23, with P_inf CERTIFIED and K_D <= 0.21 explicit.
- Caveats:
  - (i) The crude mass 1.9e-6 and its scaling are taken from T2_BAND / NOTES sec 27.3 with <u> = 5.70. They are not
    re-derived here, and they should be recomputed with K_D = 0.21.
  - (ii) d_crit = 8.1e-8 is the I8-convention value (VERIFY_I8TAIL item 4).
  - (iii) k = 22 is not closed. It needs either an exact (non-union) P_inf (MC suggests 0.057, still x1.36 short), or a sharper
    transfer.
  - (iv) If the m0 = 1 quantity were the right one (level 1 random), 1 - P_inf <= 0.0123 would close k = 22 too (2.3e-8). But in
    step 7 level 1 is the replaced coordinate, so m0 = 2 is correct.
