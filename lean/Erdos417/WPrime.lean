import Mathlib.Analysis.Fourier.AddCircle

/-!
# Lemma W′ / Lemma 2b, abstract Fourier form (agent R2-Q5, 24 Dec 2026)

Setting of THEOREM_HL Lemma 2b: `P₀ = P_{f₀}` and `P₁ = P_1` are continuous 1-periodic (complex-valued)
functions, i.e. continuous maps on `AddCircle 1`, with `P₁` nowhere zero, and `R = P₀ / P₁` on `[0,1)`.
Then `R` is constant on `[0,1)` iff the Fourier coefficients are proportional:
`c_k(f₀) = ρ · c_k(1)` for all `k` (with `ρ` real).

The analytic content is Fourier uniqueness for continuous functions on the circle
(`fourierCoeff_eq_zero_iff`), proved from Mathlib's L² Fourier theory.
-/

open MeasureTheory AddCircle

namespace Erdos417WPrime

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Fourier uniqueness: a continuous function on the circle with all Fourier coefficients zero is zero. -/
theorem eq_zero_of_fourierCoeff_eq_zero (f : C(AddCircle (1 : ℝ), ℂ))
    (h : ∀ n : ℤ, fourierCoeff (⇑f) n = 0) : f = 0 := by
  have hs : Summable (fourierCoeff (⇑f)) := by
    have : fourierCoeff (⇑f) = fun _ => 0 := funext h
    rw [this]; exact summable_zero
  have h1 := hasSum_fourier_series_of_summable hs
  have h2 : HasSum (fun i : ℤ => fourierCoeff (⇑f) i • fourier i) (0 : C(AddCircle (1 : ℝ), ℂ)) := by
    have : (fun i : ℤ => fourierCoeff (⇑f) i • (fourier i : C(AddCircle (1 : ℝ), ℂ))) = fun _ => 0 := by
      funext i; rw [h i, zero_smul]
    rw [this]; exact hasSum_zero
  exact h1.unique h2

/-- Fourier coefficients of a continuous function, through the L² Hilbert basis (linear in `f`). -/
lemma coeff_eq_repr (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    fourierCoeff (⇑f) n = fourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f) n := by
  rw [fourierBasis_repr, fourierCoeff_toLp]

/-- Linearity: `c_n(P₀ − ρP₁) = c_n(P₀) − ρ c_n(P₁)`. -/
lemma fourierCoeff_sub_smul (P₀ P₁ : C(AddCircle (1 : ℝ), ℂ)) (ρ : ℂ) (n : ℤ) :
    fourierCoeff (⇑(P₀ - ρ • P₁)) n = fourierCoeff (⇑P₀) n - ρ * fourierCoeff (⇑P₁) n := by
  rw [coeff_eq_repr, coeff_eq_repr P₀, coeff_eq_repr P₁]
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Proportional coefficients iff proportional functions. -/
theorem coeff_prop_iff (P₀ P₁ : C(AddCircle (1 : ℝ), ℂ)) (ρ : ℂ) :
    (∀ n : ℤ, fourierCoeff (⇑P₀) n = ρ * fourierCoeff (⇑P₁) n) ↔ ∀ t, P₀ t = ρ * P₁ t := by
  constructor
  · intro h t
    have h0 := eq_zero_of_fourierCoeff_eq_zero (P₀ - ρ • P₁) (fun n => by
      rw [fourierCoeff_sub_smul, h n, sub_self])
    have := congrArg (fun g : C(AddCircle (1 : ℝ), ℂ) => g t) h0
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
      smul_eq_mul] at this
    exact sub_eq_zero.mp this
  · intro h n
    have hz : P₀ - ρ • P₁ = 0 := by
      ext t; simp [h t]
    have := fourierCoeff_sub_smul P₀ P₁ ρ n
    rw [hz] at this
    have h00 : fourierCoeff (⇑(0 : C(AddCircle (1 : ℝ), ℂ))) n = 0 := by
      simp [fourierCoeff]
    rw [h00] at this
    exact (sub_eq_zero.mp this.symm)

/-- Every point of the circle is the image of a point of `[0,1)`. -/
lemma exists_Ico (y : AddCircle (1 : ℝ)) : ∃ s ∈ Set.Ico (0 : ℝ) 1, ((s : ℝ) : AddCircle (1 : ℝ)) = y := by
  refine ⟨(AddCircle.equivIco 1 0 y : ℝ), by simpa using (AddCircle.equivIco 1 0 y).2, ?_⟩
  conv_rhs => rw [← (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply y]
  rw [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_symm_apply]

/-- **Lemma 2b / W′ (abstract form).** If `R = P₀/P₁` on `[0,1)` with `P₀, P₁` continuous on the
circle and `P₁` nowhere zero, then `R` is constant on `[0,1)` iff there is a real `ρ` with
`c_k(P₀) = ρ c_k(P₁)` for every `k ∈ ℤ`. -/
theorem lemma2b (R : ℝ → ℝ) (P₀ P₁ : C(AddCircle (1 : ℝ), ℂ)) (hP₁ : ∀ t, P₁ t ≠ 0)
    (hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, (R s : ℂ) = P₀ (s : AddCircle (1 : ℝ)) / P₁ (s : AddCircle (1 : ℝ))) :
    (∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) ↔
      ∃ ρ : ℝ, ∀ n : ℤ, fourierCoeff (⇑P₀) n = (ρ : ℂ) * fourierCoeff (⇑P₁) n := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (coeff_prop_iff P₀ P₁ c).mpr ?_⟩
    intro t
    obtain ⟨s, hs, rfl⟩ := exists_Ico t
    have := hR s hs
    rw [hc s hs] at this
    rw [eq_div_iff (hP₁ _)] at this
    exact this.symm
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ, fun s hs => ?_⟩
    have h := (coeff_prop_iff P₀ P₁ ρ).mp hρ (s : AddCircle (1 : ℝ))
    have := hR s hs
    rw [h, mul_div_assoc, div_self (hP₁ _), mul_one] at this
    exact_mod_cast this

/-- The direction used in Theorem 1, step 1, at `k = 0, 1`. -/
theorem lemma2b_k01 (R : ℝ → ℝ) (P₀ P₁ : C(AddCircle (1 : ℝ), ℂ)) (hP₁ : ∀ t, P₁ t ≠ 0)
    (hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, (R s : ℂ) = P₀ (s : AddCircle (1 : ℝ)) / P₁ (s : AddCircle (1 : ℝ)))
    (hconst : ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) :
    ∃ ρ : ℝ, fourierCoeff (⇑P₀) 0 = (ρ : ℂ) * fourierCoeff (⇑P₁) 0 ∧
      fourierCoeff (⇑P₀) 1 = (ρ : ℂ) * fourierCoeff (⇑P₁) 1 := by
  obtain ⟨ρ, hρ⟩ := (lemma2b R P₀ P₁ hP₁ hR).mp hconst
  exact ⟨ρ, hρ 0, hρ 1⟩

/-- **Lemma W (coefficient form).** If `P_f = ν * G_f` on the coefficient side, i.e.
`c_k(P_f) = ν̂(k) c_k(G_f)` with `ν̂(k) ≠ 0` for all `k` (ν f-free), then `R` is constant on `[0,1)` iff
`G_{f₀} = ρ G_1` for a real `ρ` (stated for continuous `G`). -/
theorem lemmaW (R : ℝ → ℝ) (P₀ P₁ G₀ G₁ : C(AddCircle (1 : ℝ), ℂ)) (ν : ℤ → ℂ) (hν : ∀ k, ν k ≠ 0)
    (hP₁ : ∀ t, P₁ t ≠ 0)
    (hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, (R s : ℂ) = P₀ (s : AddCircle (1 : ℝ)) / P₁ (s : AddCircle (1 : ℝ)))
    (h₀ : ∀ k, fourierCoeff (⇑P₀) k = ν k * fourierCoeff (⇑G₀) k)
    (h₁ : ∀ k, fourierCoeff (⇑P₁) k = ν k * fourierCoeff (⇑G₁) k) :
    (∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) ↔ ∃ ρ : ℝ, ∀ t, G₀ t = (ρ : ℂ) * G₁ t := by
  rw [lemma2b R P₀ P₁ hP₁ hR]
  refine exists_congr fun ρ => ?_
  rw [← coeff_prop_iff G₀ G₁ ρ]
  refine forall_congr' fun k => ?_
  rw [h₀, h₁, mul_left_comm]
  exact mul_right_inj' (hν k)

end Erdos417WPrime

#print axioms Erdos417WPrime.eq_zero_of_fourierCoeff_eq_zero
#print axioms Erdos417WPrime.coeff_prop_iff
#print axioms Erdos417WPrime.lemma2b
#print axioms Erdos417WPrime.lemma2b_k01
#print axioms Erdos417WPrime.lemmaW
