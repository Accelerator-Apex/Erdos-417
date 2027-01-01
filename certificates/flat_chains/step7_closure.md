# Step 7(iii) crude closure. Necessity check, a corrected bound, and Lean. 31 Dec 2026.
Lean: lean/Erdos417/Step7_Closure.lean, Step7_Closure2.lean and Step7_Closure3.lean.

## 1. What 0.0113 bounds
- NOTES sec 26.5 / 27.3 and step7.out: eps_T ~ C_1 x <u> x 0.0113.
- 0.0113 = 2 e* + atom = 2(5.5e-3) + 2.86e-4 is a bound on sup_x |Delta(x)|. Here Delta(x) = mu_Delta([UC, UC + x]) is the CUMULATIVE
  discrepancy from the cut, and mu_Delta = (1/(p-1)-prime measure) - Lebesgue in v = lnln p.
- The crude estimate needs: relative transfer error = u C_1 x E_T, with E_T = int g d mu_Delta and g(v) = e^{-u C_1 (v - v_lo)}.
- Integrating by parts against the TAIL D(v) = mu_Delta([v, inf)) gives
     E_T = D(v_lo) - u C_1 int g D,   so   u C_1 |E_T| <= u C_1 K_D e^{-2 v_lo} (1 + u C_1/2),
  using |D(v)| <= K_D e^{-2v} for v >= UC and int_{v_lo}^inf e^{-2v} = e^{-2 v_lo}/2.
- The certified constant K_D e^{-2 UC} = 0.21/(ln 3500)^2 = 3.154e-3 is <= 0.0113. So the old constant is DOMINATED (factor 0.279).
  No re-derivation of the mass is needed: this one line replaces it.
- The tail form gives a better result than the cumulative form because D(v) -> 0 while Delta(x) does not.
- New crude mass, <u> C_1 K_D e^{-2UC} with <u> = e^lam/gam = 5.698:
  - k = 22: 5.26e-7 (old 1.88e-6)
  - k = 23: 3.02e-7
  - k = 24: 1.74e-7

## 2. CORRECTION to my T2_BAND step 7(iii) [ERROR in my earlier write-up, fixed here]
- T2_BAND bounded the pattern part by "(1 - P_inf) x crude mass", treating it as a nonnegative perturbation.
- That is invalid: d mu_Delta is a SIGNED measure, and its total variation is not small. Only its cumulative tail D is small.
- Correct bound: integrate h = g (1 - P) by parts:
     int h d mu_Delta = h(v_lo) D(v_lo) + int h' D,   h' = g'(1 - P) - g dP/dw.
- P(u, w) is NONDECREASING in w. The pattern condition s(A'_j - B'_j) < (alpha_{j-1} - 1) w + a_j v_0 has a right side
  increasing in w. Hence int g |dP/dw| |D| <= sup|D| (1 - P(v_lo)).
- Therefore
     relative deviation <= (1 - P_inf) K_D e^{-2UC} (2 u C_1 + (u C_1)^2/2),
  and averaging over the class gives (1 - P_inf) K_D e^{-2UC} (2 C_1 <u> + C_1^2 <u^2>/2), with <u^2> = e^{4 lam - 2b}/lam^2 = 59.83.
- The P = 1 part is the cut-facet Laplace form, which is invisible (T2_BAND 7(ii)).

## 3. Result [CERTIFIED inputs, except d_crit]
| k | C_1 | 1 - P_inf (cert.) | deviation bound | vs d_crit 8.05e-8 |
|---|---|---|---|---|
| 22 | 2.925e-5 | 0.06364 | 6.69e-8 | PASSES (margin 1.20) |
| 23 | 1.683e-5 | 0.06122 | 3.70e-8 | passes |
| 24 | 9.66e-6 | 0.05916 | 2.05e-8 | passes |
| >= 25 | falls about 1.73x per level | | | passes |
- Step 7(iii) is now closed for every k >= 22, i.e. the whole FR range at h0 = 28 (k >= h0 - 6 = 22).
- d_crit = 8.0519e-8 is the I8-convention float on the tail-fixed central nominal (VERIFY_I8TAIL item 4). It is EVIDENCE-grade, not
  interval-certified. The margin at k = 22 is 20%.

## 4. Lean [compiled]
- lean/Erdos417/Step7_Closure.lean contains named rational inputs (upper bounds; dcrit a lower bound), a
  docstring saying which inputs are certified outside Lean, `dev q C1 = q KD e2UC (2 C1 mu1 + C1^2 mu2/2)`, and theorems
  closure_k22, closure_k23, closure_k24 : dev < dcrit, proved by norm_num.
- `lean_slot.ps1 -File Erdos417\Step7_Closure.lean`: exit 0. Axioms are [propext, Classical.choice, Quot.sound] for all three.
  No sorry, no native_decide.
- It checks only the final rational arithmetic. The analysis (sec 1-2) and the inputs live outside Lean.
