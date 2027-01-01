import Erdos417.BoundRB_T_Exact
import Erdos417.WeakDuality

/-!
# `(3/2)·TsumRough S65 ≤ T15_up` (helper ID9, tag BoundRB_T)
-/

namespace OAI.TotientAsymptotic.Erdos417F

theorem three_halves_TsumRough_S65_le_T15_up :
    (3 / 2 : ℝ) * TsumRough S65 ≤ (Erdos417WeakDuality.T15_up : ℝ) := by
  have h := TsumRough_S65_le_exact
  have : (Erdos417WeakDuality.T15_up : ℝ) = 20510987 / 10 ^ 10 := by
    unfold Erdos417WeakDuality.T15_up; push_cast; norm_num
  rw [this]
  linarith

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.three_halves_TsumRough_S65_le_T15_up
