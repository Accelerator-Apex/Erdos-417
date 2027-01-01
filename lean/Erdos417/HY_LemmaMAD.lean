/-
HUYANG (30 Dec 2026): Lemma MAD (ID9 R7.2) and the triangle step of R7.3, finite-sum form.
For weights w_a >= 0 and values f_a in [0,1] with weighted mean r (sum w f = r sum w, 0 <= r <= 1):
  sum w |f - r| <= 2 r (1 - r) sum w,   and   sum w |f - rho| <= sum w |f - r| + |rho - r| sum w.
-/
import Mathlib

namespace Erdos417.HY

open Finset

/-- pointwise step: `w |f - r| <= 2 (1 - r) w f - (w f - w r)` for `w >= 0`, `f, r` in `[0,1]`. -/
lemma mad_pointwise (w f r : ℝ) (hw : 0 ≤ w) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    w * |f - r| ≤ 2 * (1 - r) * (w * f) - (w * f - w * r) := by
  rcases le_total r f with h | h
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg hw hr0, mul_nonneg (mul_nonneg hw hr0) (sub_nonneg.mpr hf1)]
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hw hf0, mul_nonneg (mul_nonneg hw hf0) (sub_nonneg.mpr hr1)]

theorem lemma_MAD {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmean : ∑ i ∈ s, w i * f i = r * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |f i - r| ≤ 2 * r * (1 - r) * ∑ i ∈ s, w i := by
  have h1 : ∑ i ∈ s, w i * |f i - r| ≤ ∑ i ∈ s, (2 * (1 - r) * (w i * f i) - (w i * f i - w i * r)) :=
    Finset.sum_le_sum (fun i hi => mad_pointwise (w i) (f i) r (hw i hi) (hf0 i hi) (hf1 i hi) hr0 hr1)
  have h2 : ∑ i ∈ s, (2 * (1 - r) * (w i * f i) - (w i * f i - w i * r))
      = 2 * (1 - r) * (∑ i ∈ s, w i * f i) - ((∑ i ∈ s, w i * f i) - (∑ i ∈ s, w i) * r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h2, hmean] at h1
  linarith

theorem MAD_triangle {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (r ρ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * |f i - ρ| ≤ ∑ i ∈ s, w i * |f i - r| + |ρ - r| * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have h := abs_sub_le (f i) r ρ
  have h' : |r - ρ| = |ρ - r| := abs_sub_comm r ρ
  nlinarith [hw i hi, mul_le_mul_of_nonneg_left h (hw i hi)]

/-- combined form used for ts and the transfer rows: on `|ρ - r| ≤ e`, the k=1 factor is at most `(2 r (1-r) + e) W`. -/
theorem S_eff_bound {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (r ρ e : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmean : ∑ i ∈ s, w i * f i = r * ∑ i ∈ s, w i) (he : |ρ - r| ≤ e) :
    ∑ i ∈ s, w i * |f i - ρ| ≤ (2 * r * (1 - r) + e) * ∑ i ∈ s, w i := by
  have hW : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have a := MAD_triangle s w f r ρ hw
  have b := lemma_MAD s w f r hw hf0 hf1 hr0 hr1 hmean
  have c : |ρ - r| * ∑ i ∈ s, w i ≤ e * ∑ i ∈ s, w i := mul_le_mul_of_nonneg_right he hW
  nlinarith

end Erdos417.HY

#print axioms Erdos417.HY.S_eff_bound
#print axioms Erdos417.HY.lemma_MAD
