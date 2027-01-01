import Mathlib

/-!
# Linear interpolation error for a `C²` function `ℝ → ℂ` (helper R7-A7)

`‖f(s) − L(s)‖ ≤ (s − s₀)(s₁ − s)/2 · M` when `‖f''‖ ≤ M` on `[s₀, s₁]`, `L` the chord.
Proof: for `A = f(s) − L(s)`, `ψ(u) = Re(conj A · (f − L)(u)) + ‖A‖ M (u − s₀)(u − s₁)/2` is convex
(`ψ'' ≥ 0`) and vanishes at `s₀, s₁`.
-/

namespace Erdos417.Interp

open Complex Set

lemma hasDerivAt_re {h : ℝ → ℂ} {h' : ℂ} {u : ℝ} (H : HasDerivAt h h' u) :
    HasDerivAt (fun v => (h v).re) h'.re u := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H
  exact this

/-- the chord -/
noncomputable def chord (f : ℝ → ℂ) (s0 s1 u : ℝ) : ℂ :=
  (((s1 - u) / (s1 - s0) : ℝ) : ℂ) * f s0 + (((u - s0) / (s1 - s0) : ℝ) : ℂ) * f s1

theorem interp_err {f f1 f2 : ℝ → ℂ} (hf : ∀ u, HasDerivAt f (f1 u) u) (hf1 : ∀ u, HasDerivAt f1 (f2 u) u)
    {s0 s1 M : ℝ} (hs : s0 < s1) (hM : ∀ u ∈ Icc s0 s1, ‖f2 u‖ ≤ M) {s : ℝ} (hs0 : s0 ≤ s) (hs1 : s ≤ s1) :
    ‖f s - chord f s0 s1 s‖ ≤ (s - s0) * (s1 - s) / 2 * M := by
  have hδ : 0 < s1 - s0 := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s0 ⟨le_rfl, hs.le⟩)
  set A := f s - chord f s0 s1 s with hA
  by_cases hA0 : A = 0
  · rw [hA0, norm_zero]; have := mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs1); positivity
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA0
  set Δ : ℂ := (f s1 - f s0) / ((s1 - s0 : ℝ) : ℂ)
  have hδc : ((s1 - s0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  -- the chord as an affine function with derivative Δ
  have hchord : ∀ u, chord f s0 s1 u = f s0 + ((u - s0 : ℝ) : ℂ) * Δ := by
    intro u; unfold chord; simp only [Δ]
    have h' : (s1 : ℂ) - s0 ≠ 0 := by push_cast at hδc; exact hδc
    push_cast; field_simp; ring
  have hdc : ∀ u, HasDerivAt (chord f s0 s1) Δ u := by
    intro u
    have : chord f s0 s1 = fun v => f s0 + ((v - s0 : ℝ) : ℂ) * Δ := funext hchord
    rw [this]
    have h1 : HasDerivAt (fun v : ℝ => ((v - s0 : ℝ) : ℂ)) 1 u := by
      simpa using ((hasDerivAt_id u).sub_const s0).ofReal_comp
    simpa using (h1.mul_const Δ).const_add (f s0)
  set e : ℝ → ℂ := fun u => f u - chord f s0 s1 u
  have he : ∀ u, HasDerivAt e (f1 u - Δ) u := fun u => (hf u).sub (hdc u)
  have he1 : ∀ u, HasDerivAt (fun u => f1 u - Δ) (f2 u) u := fun u => by simpa using (hf1 u).sub_const Δ
  set ψ : ℝ → ℝ := fun u => (starRingEnd ℂ A * e u).re + ‖A‖ * M * ((u - s0) * (u - s1)) / 2
  set ψ1 : ℝ → ℝ := fun u => (starRingEnd ℂ A * (f1 u - Δ)).re + ‖A‖ * M * (2 * u - s0 - s1) / 2
  set ψ2 : ℝ → ℝ := fun u => (starRingEnd ℂ A * f2 u).re + ‖A‖ * M
  have hψ : ∀ u, HasDerivAt ψ (ψ1 u) u := by
    intro u
    have h1 := hasDerivAt_re ((he u).const_mul (starRingEnd ℂ A))
    have h2 : HasDerivAt (fun u : ℝ => ‖A‖ * M * ((u - s0) * (u - s1)) / 2) (‖A‖ * M * (2 * u - s0 - s1) / 2) u := by
      have := (((hasDerivAt_id u).sub_const s0).mul ((hasDerivAt_id u).sub_const s1)).const_mul (‖A‖ * M)
      exact (this.div_const 2).congr_deriv (by simp only [id]; ring)
    exact h1.add h2
  have hψ1 : ∀ u, HasDerivAt ψ1 (ψ2 u) u := by
    intro u
    have h1 := hasDerivAt_re ((he1 u).const_mul (starRingEnd ℂ A))
    have h2 : HasDerivAt (fun u : ℝ => ‖A‖ * M * (2 * u - s0 - s1) / 2) (‖A‖ * M) u := by
      have := ((((hasDerivAt_id u).const_mul 2).sub_const s0).sub_const s1).const_mul (‖A‖ * M)
      exact (this.div_const 2).congr_deriv (by ring)
    exact h1.add h2
  have hconv : ConvexOn ℝ (Icc s0 s1) ψ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc s0 s1)
      (fun u _ => (hψ u).continuousAt.continuousWithinAt)
      (fun u _ => (hψ u).hasDerivWithinAt) (fun u _ => (hψ1 u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hb := hM u ⟨hu.1.le, hu.2.le⟩
    have h3 : |(starRingEnd ℂ A * f2 u).re| ≤ ‖A‖ * M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    simp only [ψ2]
    linarith [neg_abs_le (starRingEnd ℂ A * f2 u).re]
  have he0 : e s0 = 0 := by simp only [e]; rw [hchord]; simp
  have he1' : e s1 = 0 := by
    simp only [e]; rw [hchord]; simp only [Δ]; field_simp; ring
  have hψ0 : ψ s0 = 0 := by simp only [ψ]; rw [he0]; simp
  have hψ1' : ψ s1 = 0 := by simp only [ψ]; rw [he1']; simp
  have hab : (s1 - s) / (s1 - s0) + (s - s0) / (s1 - s0) = 1 := by field_simp; ring
  have key := hconv.2 ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ (div_nonneg (by linarith : (0:ℝ) ≤ s1 - s) hδ.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ s - s0) hδ.le) hab
  have hpt : ((s1 - s) / (s1 - s0)) • s0 + ((s - s0) / (s1 - s0)) • s1 = s := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt, hψ0, hψ1'] at key
  simp only [smul_eq_mul, mul_zero, add_zero] at key
  have hes : e s = A := rfl
  have hre : (starRingEnd ℂ A * A).re = ‖A‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [ψ, hes, hre] at key
  have : ‖A‖ * ‖A‖ ≤ ‖A‖ * ((s - s0) * (s1 - s) / 2 * M) := by nlinarith
  exact le_of_mul_le_mul_left this hAn

end Erdos417.Interp

#print axioms Erdos417.Interp.interp_err
