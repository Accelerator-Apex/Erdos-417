import Erdos417.BoundRB_T_Core
import Erdos417.WeakDuality

/-!
# `TsumRough S65 ≤ 17/10000` (helper ID9, tag BoundRB_T)

Finite part: candidates `n < 1500` (trial division by `2..39`, `n ∉ S65`), scaled by `10^12`;
tail: odd numbers coprime to `6` beyond `1500`, bounded by `2/(36·249)`.
`(3/2)·(17/10000) + LP_up < 1/6`, so this gives `limsup V/V' < 6/5` downstream.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace BoundRBT

theorem six_finite : bsum (Gnat (10 ^ 12) 1500 38 1) 375 2 0 ≤ 1289414893 := by
  decide +kernel

theorem six_card : ((Finset.range 6).filter (fun r => Nat.Coprime r 6)).card ≤ 2 := by
  decide +kernel

end BoundRBT

open BoundRBT in
theorem TsumRough_S65_le_six : TsumRough S65 ≤ 17 / 10000 := by
  have h := TsumRough_le_generic (10 ^ 12) 1500 38 1 375 2 6 250 1289414893 2 []
    (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    six_card six_finite
  refine h.trans ?_
  norm_num

theorem six_q_check : (3 / 2 : ℚ) * (17 / 10000) + Erdos417WeakDuality.LP_up < 1 / 6 := by
  unfold Erdos417WeakDuality.LP_up; norm_num

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TsumRough_S65_le_six
