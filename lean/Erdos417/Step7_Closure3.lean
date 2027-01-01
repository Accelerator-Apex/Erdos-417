import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Step 7 closure for k = 25, 26, 27, and for every k >= 28 (agent Q9-0, 1 Jan 2027)

Same inputs and deviation bound as `Step7_Closure.lean` / `Step7_Closure2.lean`:
`dev q C1 = q * KD * e2UC * (2 * C1 * mu1 + C1^2 * mu2 / 2)` against the CERTIFIED `dcritCert = 8051/10^11`.
Inputs certified outside Lean:
* `q_k` >= 1 - P_inf (certified union bound, Q90_verify/P_INF.md; level 1 fixed): 0.057373 (k=25), 0.055818 (26), 0.054445 (27).
* `C1_k` = sum_{l>=1} c_l (float, q90_c1.py): 5.531879e-6 (25), 3.160624e-6 (26), 1.802167e-6 (27), 1.025662e-6 (28).
* For k >= 28: C_1(k) <= C_1(28) (C_1 decreasing in k for k >= 28: written proof in 07_Independent_checks/PREMISES_CLOSE.md),
  and the trivial bound 1 - P_inf <= 1 is used, so no P_inf input is needed there.
-/

namespace Step7c

def KD : ℚ := 21 / 100
def e2UC : ℚ := 1502 / 100000
def mu1 : ℚ := 57 / 10
def mu2 : ℚ := 60
def dcritCert : ℚ := 8051 / 10 ^ 11

def dev (q C1 : ℚ) : ℚ := q * KD * e2UC * (2 * C1 * mu1 + C1 ^ 2 * mu2 / 2)

theorem closure_k25 : dev (5738 / 10 ^ 5) (554 / 10 ^ 8) < dcritCert := by
  unfold dev KD e2UC mu1 mu2 dcritCert; norm_num
theorem closure_k26 : dev (5582 / 10 ^ 5) (317 / 10 ^ 8) < dcritCert := by
  unfold dev KD e2UC mu1 mu2 dcritCert; norm_num
theorem closure_k27 : dev (5445 / 10 ^ 5) (181 / 10 ^ 8) < dcritCert := by
  unfold dev KD e2UC mu1 mu2 dcritCert; norm_num

/-- Every k >= 28: any C1 in [0, C_1(28)] with the trivial factor 1 - P_inf <= 1. -/
theorem closure_ge28 (C1 : ℚ) (h0 : 0 ≤ C1) (h1 : C1 ≤ 1026 / 10 ^ 9) : dev 1 C1 < dcritCert := by
  unfold dev KD e2UC mu1 mu2 dcritCert
  have hsq : C1 ^ 2 ≤ (1026 / 10 ^ 9) ^ 2 := by
    have := mul_le_mul h1 h1 h0 (by norm_num)
    nlinarith [this]
  nlinarith [hsq, h1, h0]

end Step7c

#print axioms Step7c.closure_k25
#print axioms Step7c.closure_k26
#print axioms Step7c.closure_k27
#print axioms Step7c.closure_ge28
