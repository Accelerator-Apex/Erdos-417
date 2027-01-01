import Mathlib

/-!
# By-construction reducers for `hred`, `h2b`, `hTL.hmass` (helper IT-O, round 3, 26 Dec 2026)

The wiring states these three inputs as inequalities about abstract data. Each is, on paper, an identity or a
definition plus the triangle inequality. Here the inequality form is PROVED from the paper form, so that a rewiring
that DEFINES `ts`, `td` and the omitted atoms in the paper's way gets the inputs for free.

* `hred_of_identity` (ID9 R4.2): `ts ρ = Σ_a A_a (f_a − ρ) m_a(ρ)` with `‖A_a‖ ≤ w_a` and `‖m_a(ρ)‖ ≤ Fr_a`
  ⇒ `‖ts ρ‖ ≤ Σ_a w_a |f_a − ρ| Fr_a` (the `hred` shape with `Fr_a = Σ_c p_{a,c} μ_c(Bad_c)`).
* `h2b_of_def` (MSE6_b1 Step 2b): `td ρ = Σ_b Σ_{η ∈ B_b} [N η ≥ 1] z(ρ, η)` with `‖z(ρ, η)‖ ≤ c(ρ, η)`
  ⇒ `‖td ρ‖ ≤ Σ_b Σ_{η ∈ B_b, N η ≥ 1} c(ρ, η)` (the `h2b` shape).
* `hmass_of_atoms` (GAPS5 Lemma TL: the omitted atoms are distinct values `v ∈ V_Z`, `v > X = 10¹³`, of mass `≤ sf/v`):
  an injective `i ↦ v_i ∈ V` with `v_i > 10¹³` and `a_i ≤ sf/v_i` ⇒ `Σ_{i ∈ s} a_i ≤ sf Σ_{v ∈ V, v > 10¹³} 1/v`
  for every finite `s` (the `hTL.hmass` shape).
-/

namespace Erdos417Paper

open Finset

/-- **`hred` from the atom identity.** -/
theorem hred_of_identity {ι : Type*} (s : Finset ι) (ts : ℝ → ℂ) (A : ι → ℂ) (m : ι → ℝ → ℂ) (w f Fr : ι → ℝ)
    (hA : ∀ a ∈ s, ‖A a‖ ≤ w a) (hm : ∀ ρ, ∀ a ∈ s, ‖m a ρ‖ ≤ Fr a)
    (hid : ∀ ρ, ts ρ = ∑ a ∈ s, A a * ((f a - ρ : ℝ) : ℂ) * m a ρ) :
    ∀ ρ, ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fr a := by
  intro ρ
  rw [hid ρ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hA a ha
  have h2 := hm ρ a ha
  have h0 : 0 ≤ ‖A a‖ := norm_nonneg _
  have h3 : ‖A a‖ * |f a - ρ| ≤ w a * |f a - ρ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have h4 : 0 ≤ w a * |f a - ρ| := mul_nonneg (h0.trans h1) (abs_nonneg _)
  exact mul_le_mul h3 h2 (norm_nonneg _) h4

/-- **`h2b` from the definition of `td` as a sum over boxes of the collision terms.** -/
theorem h2b_of_def {α β : Type*} (td : ℝ → ℂ) (boxes : Finset β) (Bx : β → Finset α) (N : α → ℕ)
    (z : ℝ → α → ℂ) (c : ℝ → α → ℝ) (hz : ∀ ρ, ∀ b ∈ boxes, ∀ η ∈ Bx b, 1 ≤ N η → ‖z ρ η‖ ≤ c ρ η)
    (hdef : ∀ ρ, td ρ = ∑ b ∈ boxes, ∑ η ∈ Bx b, if 1 ≤ N η then z ρ η else 0) :
    ∀ ρ, ‖td ρ‖ ≤ ∑ b ∈ boxes, ∑ η ∈ (Bx b).filter (fun η => 1 ≤ N η), c ρ η := by
  intro ρ
  rw [hdef ρ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η hη => ?_)
  rw [Finset.mem_filter] at hη
  exact hz ρ b hb η hη.1 hη.2

/-- **`hTL.hmass` from the atom structure of Lemma TL.** -/
theorem hmass_of_atoms {ι : Type*} (a : ι → ℝ) (sf : ℝ) (V : Finset ℕ) (vm : ι → ℕ) (hinj : Function.Injective vm)
    (hV : ∀ i, vm i ∈ V) (hbig : ∀ i, 10 ^ 13 < vm i) (ha : ∀ i, a i ≤ sf / vm i)
    (hsf : 0 ≤ sf) :
    ∀ s : Finset ι, ∑ i ∈ s, a i ≤ sf * ∑ v ∈ V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v := by
  intro s
  have hsub : s.image vm ⊆ V.filter (fun v => 10 ^ 13 < v) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨hV i, hbig i⟩
  calc ∑ i ∈ s, a i ≤ ∑ i ∈ s, sf * ((1 : ℝ) / vm i) :=
        Finset.sum_le_sum fun i _ => by rw [mul_one_div]; exact ha i
    _ = sf * ∑ v ∈ s.image vm, (1 : ℝ) / v := by
        rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    _ ≤ sf * ∑ v ∈ V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v := by
        refine mul_le_mul_of_nonneg_left ?_ hsf
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by positivity

end Erdos417Paper

#print axioms Erdos417Paper.hred_of_identity
#print axioms Erdos417Paper.h2b_of_def
#print axioms Erdos417Paper.hmass_of_atoms
