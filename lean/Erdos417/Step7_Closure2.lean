import Mathlib.Tactic.NormNum

/-!
# Step 7 closure against the certified d_crit lower bound (agent Q9-0, 1 Jan 2027)

Self-contained restatement of `Step7_Closure.lean` (same inputs, same `dev`), with
`dcritCert = 8051/10^11`, a CERTIFIED lower bound for d_crit of the I8 functional (h0 = 28, tail-fixed nominal A).
It was computed outside Lean by exact rational arithmetic on the stored data (Q90_verify/q90_dcrit_exact.py):
d_crit >= 8.051927561e-8, with the row-sum roundings bounded by 2.2e-19. See Q90_verify/EASY_CHECKS.md.
The other inputs are as documented in `Step7_Closure.lean`.
-/

namespace Step7b

def KD : ℚ := 21 / 100
def e2UC : ℚ := 1502 / 100000
def mu1 : ℚ := 57 / 10
def mu2 : ℚ := 60
def dcritCert : ℚ := 8051 / 10 ^ 11
def C1_22 : ℚ := 2926 / 10 ^ 8
def q22 : ℚ := 6364 / 10 ^ 5
def C1_23 : ℚ := 1684 / 10 ^ 8
def q23 : ℚ := 6122 / 10 ^ 5
def C1_24 : ℚ := 967 / 10 ^ 8
def q24 : ℚ := 5916 / 10 ^ 5

def dev (q C1 : ℚ) : ℚ := q * KD * e2UC * (2 * C1 * mu1 + C1 ^ 2 * mu2 / 2)

theorem closure_k22_cert : dev q22 C1_22 < dcritCert := by
  unfold dev q22 C1_22 KD e2UC mu1 mu2 dcritCert; norm_num
theorem closure_k23_cert : dev q23 C1_23 < dcritCert := by
  unfold dev q23 C1_23 KD e2UC mu1 mu2 dcritCert; norm_num
theorem closure_k24_cert : dev q24 C1_24 < dcritCert := by
  unfold dev q24 C1_24 KD e2UC mu1 mu2 dcritCert; norm_num

end Step7b

#print axioms Step7b.closure_k22_cert
#print axioms Step7b.closure_k23_cert
#print axioms Step7b.closure_k24_cert
