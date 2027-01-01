import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Divisors

/-!
# Lemma X / X′ (re-splits above the cut, piece TAIL `ts`): the union-bound core (agent Chopper, 25 Dec 2026)

DO_I6/I6_STATUS.md §4.3. A re-split candidate is described by a pair `(g, A)`: `g ∣ v` with `g ≤ T`, and
`1 ≤ A ≤ T/g`. 21B Lemma 6.4, with 21B Lemma 6.2's bound `M_{A,C} ≤ M̄`, gives for each pair a 1/Q-mass
`≤ c·M̄/A` with `c = 26501 e^{-u₀}(u₀² + 2u₀ + 2)`. That per-pair bound is the hypothesis `hpair`
(PROVED-EXT on paper). Lean PROVES the rest of the proof of Lemma X′: the union bound and
`Σ_{g ∣ v, g ≤ T} Σ_{A ≤ T/g} 1/A ≤ N_g(T)(1 + ln T)`, where `N_g(T) = #{g ∣ v : g ≤ T} ≤ min(T, τ(v))`.
The final numbers (`≤ 10^{-114}` at `h₀ = 8`) are NOT checked here.
-/

open MeasureTheory

namespace Erdos417LemmaX

/-- `Σ_{A=1}^{⌊T/g⌋} 1/A ≤ 1 + ln T`. -/
theorem harmonic_div_le (T g : ℕ) :
    ∑ A ∈ Finset.Icc 1 (T / g), (1 : ℝ) / A ≤ 1 + Real.log T := by
  have h1 : ∑ A ∈ Finset.Icc 1 (T / g), (1 : ℝ) / A = (harmonic (T / g) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [h1]
  refine (harmonic_le_one_add_log _).trans ?_
  have : Real.log ((T / g : ℕ) : ℝ) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos (T / g) with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg T
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self T g)
  linarith

/-- **Lemma X′, union-bound core.** -/
theorem lemmaX_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (v T : ℕ) (E : ℕ → ℕ → Set Ω) (c Mbar : ℝ) (hcM : 0 ≤ c * Mbar)
    (hpair : ∀ g ∈ v.divisors.filter (· ≤ T), ∀ A ∈ Finset.Icc 1 (T / g),
      μ.real (E g A) ≤ c * Mbar / A) :
    μ.real (⋃ g ∈ v.divisors.filter (· ≤ T), ⋃ A ∈ Finset.Icc 1 (T / g), E g A) ≤
      c * Mbar * (v.divisors.filter (· ≤ T)).card * (1 + Real.log T) := by
  calc μ.real (⋃ g ∈ v.divisors.filter (· ≤ T), ⋃ A ∈ Finset.Icc 1 (T / g), E g A)
      ≤ ∑ g ∈ v.divisors.filter (· ≤ T), μ.real (⋃ A ∈ Finset.Icc 1 (T / g), E g A) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ v.divisors.filter (· ≤ T), c * Mbar * (1 + Real.log T) := by
        refine Finset.sum_le_sum fun g hg => ?_
        calc μ.real (⋃ A ∈ Finset.Icc 1 (T / g), E g A)
            ≤ ∑ A ∈ Finset.Icc 1 (T / g), μ.real (E g A) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ A ∈ Finset.Icc 1 (T / g), c * Mbar * ((1 : ℝ) / A) :=
              Finset.sum_le_sum fun A hA => by rw [mul_one_div]; exact hpair g hg A hA
          _ = c * Mbar * ∑ A ∈ Finset.Icc 1 (T / g), (1 : ℝ) / A := by rw [Finset.mul_sum]
          _ ≤ c * Mbar * (1 + Real.log T) := mul_le_mul_of_nonneg_left (harmonic_div_le T g) hcM
    _ = c * Mbar * (v.divisors.filter (· ≤ T)).card * (1 + Real.log T) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- `N_g(T) ≤ T` and `N_g(T) ≤ τ(v)`. -/
theorem card_le (v T : ℕ) :
    (v.divisors.filter (· ≤ T)).card ≤ T ∧ (v.divisors.filter (· ≤ T)).card ≤ v.divisors.card := by
  refine ⟨?_, Finset.card_le_card (Finset.filter_subset _ _)⟩
  calc (v.divisors.filter (· ≤ T)).card ≤ (Finset.Icc 1 T).card := by
        refine Finset.card_le_card fun g hg => ?_
        rw [Finset.mem_filter, Nat.mem_divisors] at hg
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hg.1.1 (Nat.pos_of_ne_zero hg.1.2), hg.2⟩
    _ = T := by simp

end Erdos417LemmaX

#print axioms Erdos417LemmaX.harmonic_div_le
#print axioms Erdos417LemmaX.lemmaX_core
#print axioms Erdos417LemmaX.card_le
