import Mathlib.Tactic.NormNum

/-!
# Step 7(iii) crude closure: rational arithmetic (agent Q9-0, 31 Dec 2026)

Inputs are rational UPPER bounds (lower for `dcrit`) of quantities computed OUTSIDE Lean:
* `KD = 21/100`: K_D, the sup of |E(x)| (ln x)^2 over x >= 3500 for the 1/(p-1) measure
  (CERTIFIED numerically + Dusart 2010 Thm 6.10; Erdos417_FINAL/07_Independent_checks/CITATIONS_CHECKED.md).
* `e2UC = 1502/100000 >= e^{-2 UC} = 1/(ln 3500)^2 = 0.0150164`.
* `mu1 = 57/10 >= <u> = e^lam/gam = 5.69776`, `mu2 = 60 >= <u^2> = e^{4 lam - 2 b}/lam^2 = 59.83` (closed forms).
* `C1_k`: C_1 = sum_{l>=1} c_l of the D_k free cone (float, Q90_verify/STEP7_CLOSURE.md).
* `q_k >= 1 - P_inf` (CERTIFIED union bound, Q90_verify/P_INF.md, q90_pinf.py, level 1 fixed).
* `dcrit = 805/10^10 <= d_crit = 8.0519e-8` (I8 convention, tail-fixed nominal; EVIDENCE float, VERIFY_I8TAIL.md item 4).
The deviation bound (proved on paper in STEP7_CLOSURE.md) is
  `dev q C1 = q * KD * e2UC * (2 * C1 * mu1 + C1^2 * mu2 / 2)`.
This file only checks `dev < dcrit` for k = 22, 23, 24. It contains no analysis.
-/

namespace Step7

def KD : ℚ := 21 / 100
def e2UC : ℚ := 1502 / 100000
def mu1 : ℚ := 57 / 10
def mu2 : ℚ := 60
def dcrit : ℚ := 805 / 10 ^ 10

def C1_22 : ℚ := 2926 / 10 ^ 8
def C1_23 : ℚ := 1684 / 10 ^ 8
def C1_24 : ℚ := 967 / 10 ^ 8
def q22 : ℚ := 6364 / 10 ^ 5
def q23 : ℚ := 6122 / 10 ^ 5
def q24 : ℚ := 5916 / 10 ^ 5

def dev (q C1 : ℚ) : ℚ := q * KD * e2UC * (2 * C1 * mu1 + C1 ^ 2 * mu2 / 2)

theorem closure_k22 : dev q22 C1_22 < dcrit := by
  unfold dev q22 C1_22 KD e2UC mu1 mu2 dcrit; norm_num

theorem closure_k23 : dev q23 C1_23 < dcrit := by
  unfold dev q23 C1_23 KD e2UC mu1 mu2 dcrit; norm_num

theorem closure_k24 : dev q24 C1_24 < dcrit := by
  unfold dev q24 C1_24 KD e2UC mu1 mu2 dcrit; norm_num

end Step7

#print axioms Step7.closure_k22
#print axioms Step7.closure_k23
#print axioms Step7.closure_k24
