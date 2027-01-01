import Mathlib

/-!
# Small verified exp enclosure kit (helper R7-A7, item 4a)

Rational upper / lower bounds for `Real.exp x` at rational `x`:
Taylor with remainder (`Real.exp_bound`, `Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`) on `[-1, 1]`,
and integer range reduction with Mathlib's `exp_one_gt_d9`, `exp_one_lt_d9`.
All numeric side conditions are closed by `norm_num` (kernel-checked rational arithmetic).
-/

namespace Erdos417.NumExp

open Real Finset

/-- `e < eU` -/
lemma exp_one_le_eU : Real.exp 1 ≤ 27182818286 / 10 ^ 10 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

/-- `eL < e` -/
lemma eL_le_exp_one : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith

lemma exp_le_taylor_pos {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (n : ℕ) (hn : 0 < n) {A : ℝ}
    (hA : (∑ m ∈ range n, f ^ m / (m.factorial : ℝ)) + f ^ n * (n + 1) / (n.factorial * n) ≤ A) :
    Real.exp f ≤ A :=
  (Real.exp_bound' h0 h1 hn).trans hA

lemma le_exp_taylor_pos {f : ℝ} (h0 : 0 ≤ f) (n : ℕ) {B : ℝ}
    (hB : B ≤ ∑ m ∈ range n, f ^ m / (m.factorial : ℝ)) : B ≤ Real.exp f :=
  hB.trans (Real.sum_le_exp_of_nonneg h0 n)

lemma exp_le_taylor_neg {x : ℝ} (h0 : x ≤ 0) (h1 : -1 ≤ x) (n : ℕ) (hn : 0 < n) {A : ℝ}
    (hA : (∑ m ∈ range n, x ^ m / (m.factorial : ℝ)) + (-x) ^ n * ((n + 1) / (n.factorial * n)) ≤ A) :
    Real.exp x ≤ A := by
  have hx : |x| ≤ 1 := abs_le.mpr ⟨h1, by linarith⟩
  have h := Real.exp_bound hx hn
  rw [abs_of_nonpos h0] at h
  have := (abs_sub_le_iff.1 h).1
  push_cast at this
  linarith

lemma le_exp_taylor_neg {x : ℝ} (h0 : x ≤ 0) (h1 : -1 ≤ x) (n : ℕ) (hn : 0 < n) {B : ℝ}
    (hB : B ≤ (∑ m ∈ range n, x ^ m / (m.factorial : ℝ)) - (-x) ^ n * ((n + 1) / (n.factorial * n))) :
    B ≤ Real.exp x := by
  have hx : |x| ≤ 1 := abs_le.mpr ⟨h1, by linarith⟩
  have h := Real.exp_bound hx hn
  rw [abs_of_nonpos h0] at h
  have := (abs_sub_le_iff.1 h).2
  push_cast at this
  linarith

lemma exp_le_split_pos (x f : ℝ) (j : ℕ) (hx : x = f + j) {A U : ℝ} (hA : Real.exp f ≤ A)
    (hU : A * (27182818286 / 10 ^ 10) ^ j ≤ U) : Real.exp x ≤ U := by
  have h1 : Real.exp x = Real.exp f * Real.exp 1 ^ j := by
    rw [hx, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  have h2 : Real.exp 1 ^ j ≤ (27182818286 / 10 ^ 10) ^ j :=
    pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_eU j
  rw [h1]
  calc Real.exp f * Real.exp 1 ^ j ≤ A * (27182818286 / 10 ^ 10) ^ j :=
        mul_le_mul hA h2 (pow_nonneg (Real.exp_pos 1).le _) ((Real.exp_pos f).le.trans hA)
    _ ≤ U := hU

lemma exp_le_split_neg (x f : ℝ) (j : ℕ) (hx : x = f - j) {A U : ℝ} (hA : Real.exp f ≤ A)
    (hU : A ≤ U * (27182818283 / 10 ^ 10) ^ j) : Real.exp x ≤ U := by
  have hp : 0 < Real.exp 1 ^ j := pow_pos (Real.exp_pos 1) j
  have h1 : Real.exp x = Real.exp f / Real.exp 1 ^ j := by
    rw [hx, sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  have h2 : (27182818283 / 10 ^ 10 : ℝ) ^ j ≤ Real.exp 1 ^ j :=
    pow_le_pow_left₀ (by norm_num) eL_le_exp_one j
  have hU0 : 0 ≤ U := by
    have := (Real.exp_pos f).le.trans (hA.trans hU)
    have hq : (0 : ℝ) < (27182818283 / 10 ^ 10) ^ j := pow_pos (by norm_num) j
    exact nonneg_of_mul_nonneg_left this hq
  rw [h1, div_le_iff₀ hp]
  calc Real.exp f ≤ U * (27182818283 / 10 ^ 10) ^ j := hA.trans hU
    _ ≤ U * Real.exp 1 ^ j := mul_le_mul_of_nonneg_left h2 hU0

lemma le_exp_split_pos (x f : ℝ) (j : ℕ) (hx : x = f + j) {B L : ℝ} (hB : B ≤ Real.exp f)
    (hL : L ≤ B * (27182818283 / 10 ^ 10) ^ j) : L ≤ Real.exp x := by
  have h1 : Real.exp x = Real.exp f * Real.exp 1 ^ j := by
    rw [hx, Real.exp_add, ← Real.exp_nat_mul, mul_one]
  have h2 : (27182818283 / 10 ^ 10 : ℝ) ^ j ≤ Real.exp 1 ^ j :=
    pow_le_pow_left₀ (by norm_num) eL_le_exp_one j
  rw [h1]
  exact hL.trans (mul_le_mul hB h2 (pow_nonneg (by norm_num) _) (Real.exp_pos f).le)

lemma le_exp_split_neg (x f : ℝ) (j : ℕ) (hx : x = f - j) {B L : ℝ} (hB : B ≤ Real.exp f)
    (hL : L * (27182818286 / 10 ^ 10) ^ j ≤ B) : L ≤ Real.exp x := by
  have hp : 0 < Real.exp 1 ^ j := pow_pos (Real.exp_pos 1) j
  have h1 : Real.exp x = Real.exp f / Real.exp 1 ^ j := by
    rw [hx, sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  have h2 : Real.exp 1 ^ j ≤ (27182818286 / 10 ^ 10) ^ j :=
    pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_eU j
  rw [h1, le_div_iff₀ hp]
  rcases le_or_gt L 0 with hL0 | hL0
  · exact (mul_nonpos_of_nonpos_of_nonneg hL0 hp.le).trans (Real.exp_pos f).le
  · calc L * Real.exp 1 ^ j ≤ L * (27182818286 / 10 ^ 10) ^ j := mul_le_mul_of_nonneg_left h2 hL0.le
      _ ≤ B := hL
      _ ≤ Real.exp f := hB

end Erdos417.NumExp
