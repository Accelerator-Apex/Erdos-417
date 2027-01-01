import Mathlib

/-!
# LP weak duality and the final arithmetic of the 1.1992347 bound (agent R2-Q5, 24 Dec 2026)

* `weak_duality`: for a finite LP `max c·x, A x ≤ b, x ≥ 0`, any primal-feasible `x` and any dual-feasible `y`
  (`y ≥ 0`, `Aᵀ y ≥ c`) satisfy `c·x ≤ b·y`.
* `final_bound`: with C-3PO's certificate (BP12, jcert3_S65_J3_D13.log) `LP ≤ 0.1640837067` and
  `1.5·T ≤ 0.0020510987` (the logged floats `0.16408370669574587` and `0.002051098664750329`, rounded UP at
  the 10th decimal), `1/(1 − LP − 1.5T) < 1.1992347`.
-/

namespace Erdos417WeakDuality

open Finset

/-- **Weak duality** for finite LPs over an ordered field. -/
theorem weak_duality {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : Type*} [Fintype m] [Fintype n]
    (A : m → n → K) (b : m → K) (c : n → K) (x : n → K) (y : m → K)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, A i j * x j ≤ b i)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, c j ≤ ∑ i, A i j * y i) :
    ∑ j, c j * x j ≤ ∑ i, b i * y i := by
  calc ∑ j, c j * x j ≤ ∑ j, (∑ i, A i j * y i) * x j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hATy j) (hx j)
    _ = ∑ i, (∑ j, A i j * x j) * y i := by
        simp only [sum_mul]; rw [sum_comm]; congr 1; ext i; congr 1; ext j; ring
    _ ≤ ∑ i, b i * y i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx i) (hy i)

/-- The certified rational upper values (BP12, rounded up). -/
def LP_up : ℚ := 1640837067 / 10 ^ 10
def T15_up : ℚ := 20510987 / 10 ^ 10

/-- The final arithmetic, exactly over `ℚ`. -/
theorem final_arith : 1 / (1 - LP_up - T15_up) < 11992347 / 10 ^ 7 := by
  unfold LP_up T15_up; norm_num

/-- `1/(1 − 0.1640837067 − 0.0020510987) < 6/5` as well. -/
theorem final_arith_six_fifths : 1 / (1 - LP_up - T15_up) < 6 / 5 := by
  unfold LP_up T15_up; norm_num

/-- **Final step, monotone form over `ℝ`.** If the true `LP` and `1.5·T` are at most the certified
values, then `1/(1 − LP − 1.5T) < 1.1992347`. -/
theorem final_bound (LP T15 : ℝ) (hLP : LP ≤ (LP_up : ℝ)) (hT : T15 ≤ (T15_up : ℝ)) :
    1 / (1 - LP - T15) < 11992347 / 10 ^ 7 := by
  have hq : (1 : ℝ) / (1 - (LP_up : ℝ) - (T15_up : ℝ)) < 11992347 / 10 ^ 7 := by
    have := final_arith
    have h' : ((1 / (1 - LP_up - T15_up) : ℚ) : ℝ) < ((11992347 / 10 ^ 7 : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; exact h'
  have hpos : (0 : ℝ) < 1 - (LP_up : ℝ) - (T15_up : ℝ) := by
    unfold LP_up T15_up; push_cast; norm_num
  have hle : 1 - (LP_up : ℝ) - (T15_up : ℝ) ≤ 1 - LP - T15 := by linarith
  calc 1 / (1 - LP - T15) ≤ 1 / (1 - (LP_up : ℝ) - (T15_up : ℝ)) :=
        one_div_le_one_div_of_le hpos hle
    _ < _ := hq

/-- Combined: weak duality bounds the LP value by the dual objective; if the dual objective is at
most `LP_up` and `1.5T ≤ T15_up`, then `1/(1 − c·x − 1.5T) < 1.1992347` for every feasible `x`. -/
theorem bound_from_dual {m n : Type*} [Fintype m] [Fintype n]
    (A : m → n → ℝ) (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) (y : m → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, A i j * x j ≤ b i)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, c j ≤ ∑ i, A i j * y i)
    (hdual : ∑ i, b i * y i ≤ (LP_up : ℝ)) (T15 : ℝ) (hT : T15 ≤ (T15_up : ℝ)) :
    1 / (1 - ∑ j, c j * x j - T15) < 11992347 / 10 ^ 7 :=
  final_bound _ _ ((weak_duality A b c x y hx hAx hy hATy).trans hdual) hT

end Erdos417WeakDuality

#print axioms Erdos417WeakDuality.weak_duality
#print axioms Erdos417WeakDuality.final_arith
#print axioms Erdos417WeakDuality.final_bound
#print axioms Erdos417WeakDuality.bound_from_dual
