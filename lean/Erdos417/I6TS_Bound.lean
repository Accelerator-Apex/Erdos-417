import Erdos417.LemmaXCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Piece TAIL, part `ts` (re-splits above the cut): the deterministic chain to a total bound (helper BD-72, 26 Dec 2026)

Paper sources: DO_I6/I6_STATUS.md §4.3 (Lemma X, X′), 21B_L6/NOTES.md §6, §6b (Lemma 6.2, Lemma 6.4, PROVED-EXT),
thread D's D/ID9/NOTES.md (Lemma X‴, Lemma CS, Lemma K/Kmom, Lemma MAD, the final ts at `h₀ = 16`).

What is PROVED here (Lean, standard axioms only):
* `union_core`: the union bound over pairs `(g, A)`, `g ∈ G`, `1 ≤ A ≤ n g ≤ T`, with a per-pair bound `c·M̄/A`:
  mass `≤ c·M̄·#G·(1 + ln T)`. It covers Lemma X (`G = {g ∣ v, g ≤ T}`, `n g = T/g`) and Lemma X‴ (`G = {g ∣ v}`, `n g = T`).
* `lemmaX_mass`, `lemmaX3_mass`: the union bound with 21B Lemma 6.4 (`hL64`) and Lemma 6.2 (`hL62`) as named per-pair inputs.
* `lemmaX_numeric`: for EVERY `u₀ ≥ 585` (all levels `h₀ ≥ 8`; `u₀(8) = 585.89`, `u₀(16) = 155962.1`), with
  `#G ≤ T ≤ e^{u₀/2}`, the Lemma X mass is `≤ 10^{-100}` (the paper's `10^{-114}` at `h₀ = 8` uses the sharper `Σ ≤ 3T`; the
  Lean bound uses `#G (1 + ln T)` and a crude polynomial bound, and is uniform in `u₀`).
* `lemmaX3_numeric` (general) and `lemmaX3_h016`: if `#G ≤ e^{θu₀}` (τ-good) and `ln T ≤ exp((1−θ)u₀ − Λ)`, the mass is
  `≤ 2·26501·1.0124·(u₀²+2u₀+2)(u₀+1.8)·e^{−Λ}`; at `h₀ = 16` (`u₀ ∈ [155962, 155963]`, `θ = 0.95`, `Λ = 116`) this is `≤ 10^{-30}`.
  (ID9 writes `exp((1−θ)u₀ − 115)` for `≤ 10^{-30}`; with 115 the bound is `1.16·10^{-30}`; 116 gives `≤ 10^{-30}`.)
* `config_mass_le`: the case split of Lemma CS: `Bad ⊆ E_X ∪ E_X‴ ∪ E_τ ∪ E_S` (cases Q and N are not in `Bad`: Q is never
  better, N is booked under `td`) gives the per-configuration mass as a sum of four.
* `atom_avg_le`: an atom's relative mass (a weighted average of configuration masses) is `≤` the configuration sup.
* `mad_le`, `mad_shift`, `mad_unit` (**Lemma MAD**, ID9 R7.2): `Σ w|f − ρ̂| ≤ 2ρ̂(1−ρ̂)W`, `Σ w|f−ρ| ≤ Σ w|f−ρ̂| + |ρ−ρ̂|W`,
  `Σ w|f−ρ| ≤ W` for `f, ρ ∈ [0,1]`.
* `ts_bound`, `ts_bound_near`: from the reduction `‖ts ρ‖ ≤ Σ_a w_a |f_a − ρ| Fr_a` (hypothesis `hred`, ID9 R4.2/R7.1),
  `‖ts ρ‖ ≤ F̄·W` on `[0,1]` (the form `tail_bound_of_split`'s `hs` asks for), and `≤ F̄(2ρ̂(1−ρ̂) + |ρ−ρ̂|)W`.
* `atom_split_le`: an atom's average splits into τ-good configurations (per-configuration bound) and τ-bad ones
  (their weighted mass, the τ-bad input).
* `ts_bound_full`: everything chained: per-pair inputs ⇒ total `ts` bound `F̄·W` with `F̄ = 10^{-100} + ε_X‴ + ε_S + ε_τ`.
* `ts_bound_h016`: the same at `h₀ = 16` with `ε_X‴ = 10^{-30}` discharged.

Named inputs (NOT proved here): `hL64` (21B Lemma 6.4, Brun sieve, PROVED-EXT), `hL62` (21B Lemma 6.2 + `ln m ≤ 3e^{u₀}`,
PROVED-EXT), `hτ` (per atom, the weighted mass of the τ-bad configurations `τ(v) > e^{0.95u₀}`; ID9 R5.3: fraction `≤ 1.16·10^{-7}`
at `U = u₀`, PROVED in model M1–M4 + H_W),
`hS` (Lemma CS case S, `≤ exp(−e^{150})`, PROVED on paper), `hcov` (Lemma CS case split for τ-good configurations:
`Bad ⊆ E_X ∪ E_X‴ ∪ E_S`, PROVED on paper), `hred`
(the atom reduction `ts = Σ A_a (f_a − ρ) m_a`, ID9 R4.2, PROVED on paper; needs H_fc).
-/

open MeasureTheory Real Set

namespace Erdos417TS

set_option exponentiation.threshold 400

/-! ## 1. The union bound -/

/-- `Σ_{A=1}^{n} 1/A ≤ 1 + ln T` for `n ≤ T`. -/
theorem harmonic_le_of_le (n T : ℕ) (hn : n ≤ T) :
    ∑ A ∈ Finset.Icc 1 n, (1 : ℝ) / A ≤ 1 + Real.log T := by
  have h1 : ∑ A ∈ Finset.Icc 1 n, (1 : ℝ) / A = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [h1]
  refine (harmonic_le_one_add_log _).trans ?_
  have : Real.log (n : ℝ) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg T
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hn)
  linarith

/-- **Union bound over the pairs `(g, A)`.** -/
theorem union_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Finset ℕ) (n : ℕ → ℕ) (T : ℕ) (hnT : ∀ g ∈ G, n g ≤ T)
    (E : ℕ → ℕ → Set Ω) (c Mbar : ℝ) (hcM : 0 ≤ c * Mbar)
    (hpair : ∀ g ∈ G, ∀ A ∈ Finset.Icc 1 (n g), μ.real (E g A) ≤ c * Mbar / A) :
    μ.real (⋃ g ∈ G, ⋃ A ∈ Finset.Icc 1 (n g), E g A) ≤ c * Mbar * G.card * (1 + Real.log T) := by
  calc μ.real (⋃ g ∈ G, ⋃ A ∈ Finset.Icc 1 (n g), E g A)
      ≤ ∑ g ∈ G, μ.real (⋃ A ∈ Finset.Icc 1 (n g), E g A) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ G, c * Mbar * (1 + Real.log T) := by
        refine Finset.sum_le_sum fun g hg => ?_
        calc μ.real (⋃ A ∈ Finset.Icc 1 (n g), E g A)
            ≤ ∑ A ∈ Finset.Icc 1 (n g), μ.real (E g A) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ A ∈ Finset.Icc 1 (n g), c * Mbar * ((1 : ℝ) / A) :=
              Finset.sum_le_sum fun A hA => by rw [mul_one_div]; exact hpair g hg A hA
          _ = c * Mbar * ∑ A ∈ Finset.Icc 1 (n g), (1 : ℝ) / A := by rw [Finset.mul_sum]
          _ ≤ c * Mbar * (1 + Real.log T) :=
              mul_le_mul_of_nonneg_left (harmonic_le_of_le _ T (hnT g hg)) hcM
    _ = c * Mbar * G.card * (1 + Real.log T) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The constant of 21B Lemma 6.4 summed over `u > u₀`: `c(u₀) = 26501 e^{−u₀}(u₀² + 2u₀ + 2)`. -/
noncomputable def cL64 (u0 : ℝ) : ℝ := 26501 * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)

/-- The Lemma 6.2 bound on `M_{A,C}` used in Lemma X: `M̄(u₀) = 1.0124 (u₀ + 1.8)` (valid when `lnln v ≤ u₀`). -/
noncomputable def Mbar (u0 : ℝ) : ℝ := 1.0124 * (u0 + 1.8)

theorem cL64_nonneg (u0 : ℝ) (hu : 0 ≤ u0) : 0 ≤ cL64 u0 := by unfold cL64; positivity
theorem Mbar_nonneg (u0 : ℝ) (hu : 0 ≤ u0) : 0 ≤ Mbar u0 := by unfold Mbar; positivity

/-- Per-pair input in the paper's form: **21B Lemma 6.4** (`hL64`, PROVED-EXT: the 1/Q-mass of `Q` with `lnln Q > u₀`,
`A ∣ Q − 1` and `C(Q−1)/A + 1` prime is `≤ 26501 (M_{A,C}/A) e^{−u₀}(u₀²+2u₀+2)`, for `u₀ ≥ 12.01`, `A ≤ exp(e^{u₀}/2)`)
and **21B Lemma 6.2** (`hL62`, PROVED-EXT: `M_{A,C} ≤ 1.0124 (U + 1.8)` with `U = u₀` when `lnln v ≤ u₀`) give the
`c·M̄/A` form of `union_core`. -/
theorem pair_of_L64_L62 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u0 : ℝ) (hu : 0 ≤ u0)
    (G : Finset ℕ) (n : ℕ → ℕ) (E : ℕ → ℕ → Set Ω) (M : ℕ → ℕ → ℝ)
    (hL64 : ∀ g ∈ G, ∀ A ∈ Finset.Icc 1 (n g),
      μ.real (E g A) ≤ 26501 * (M g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL62 : ∀ g ∈ G, ∀ A ∈ Finset.Icc 1 (n g), M g A ≤ Mbar u0) :
    ∀ g ∈ G, ∀ A ∈ Finset.Icc 1 (n g), μ.real (E g A) ≤ cL64 u0 * Mbar u0 / A := by
  intro g hg A hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (Finset.mem_Icc.mp hA).1
  have hApos : (0 : ℝ) < A := by linarith
  refine (hL64 g hg A hA).trans ?_
  have hk : 0 ≤ 26501 * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2) := by positivity
  have hMA : M g A / A ≤ Mbar u0 / A := div_le_div_of_nonneg_right (hL62 g hg A hA) hApos.le
  calc 26501 * (M g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)
      = (26501 * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)) * (M g A / A) := by ring
    _ ≤ (26501 * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)) * (Mbar u0 / A) := mul_le_mul_of_nonneg_left hMA hk
    _ = cL64 u0 * Mbar u0 / A := by unfold cL64; ring

/-- **Lemma X / X′ mass** (union over `g ∣ v, g ≤ T`, `A ≤ T/g`), per-pair inputs as named hypotheses. -/
theorem lemmaX_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (u0 : ℝ) (hu : 0 ≤ u0)
    (v T : ℕ) (E : ℕ → ℕ → Set Ω) (M : ℕ → ℕ → ℝ)
    (hL64 : ∀ g ∈ v.divisors.filter (· ≤ T), ∀ A ∈ Finset.Icc 1 (T / g),
      μ.real (E g A) ≤ 26501 * (M g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL62 : ∀ g ∈ v.divisors.filter (· ≤ T), ∀ A ∈ Finset.Icc 1 (T / g), M g A ≤ Mbar u0) :
    μ.real (⋃ g ∈ v.divisors.filter (· ≤ T), ⋃ A ∈ Finset.Icc 1 (T / g), E g A) ≤
      cL64 u0 * Mbar u0 * (v.divisors.filter (· ≤ T)).card * (1 + Real.log T) :=
  union_core μ _ (fun g => T / g) T (fun g _ => Nat.div_le_self T g) E _ _
    (mul_nonneg (cL64_nonneg u0 hu) (Mbar_nonneg u0 hu))
    (pair_of_L64_L62 μ u0 hu _ (fun g => T / g) E M hL64 hL62)

/-- **Lemma X‴ mass** (ID9 §4b: all `g ∣ v`, `A ≤ T`), per-pair inputs as named hypotheses. -/
theorem lemmaX3_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (u0 : ℝ) (hu : 0 ≤ u0)
    (v T : ℕ) (E : ℕ → ℕ → Set Ω) (M : ℕ → ℕ → ℝ)
    (hL64 : ∀ g ∈ v.divisors, ∀ A ∈ Finset.Icc 1 T,
      μ.real (E g A) ≤ 26501 * (M g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL62 : ∀ g ∈ v.divisors, ∀ A ∈ Finset.Icc 1 T, M g A ≤ Mbar u0) :
    μ.real (⋃ g ∈ v.divisors, ⋃ A ∈ Finset.Icc 1 T, E g A) ≤
      cL64 u0 * Mbar u0 * v.divisors.card * (1 + Real.log T) :=
  union_core μ _ (fun _ => T) T (fun _ _ => le_rfl) E _ _
    (mul_nonneg (cL64_nonneg u0 hu) (Mbar_nonneg u0 hu))
    (pair_of_L64_L62 μ u0 hu _ (fun _ => T) E M hL64 hL62)

/-! ## 2. The numbers -/

theorem exp_nat_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

/-- **Lemma X, numbers, uniform in `u₀ ≥ 585`.** With `N ≤ e^{u₀/2}` and `T ≤ e^{u₀/2}` (Lemma X: `T = ⌊e^{u₀/2}⌋`,
`N = #{g ∣ v : g ≤ T} ≤ T`): `c(u₀) M̄(u₀) N (1 + ln T) ≤ 10^{-100}`. -/
theorem lemmaX_numeric (u0 : ℝ) (hu : 585 ≤ u0) (N T : ℕ) (hN : (N : ℝ) ≤ exp (u0 / 2))
    (hT : (T : ℝ) ≤ exp (u0 / 2)) :
    cL64 u0 * Mbar u0 * N * (1 + Real.log T) ≤ 1e-100 := by
  have hu0 : 0 ≤ u0 := by linarith
  have hlog : Real.log T ≤ u0 / 2 := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · calc Real.log T ≤ Real.log (exp (u0 / 2)) := Real.log_le_log (by exact_mod_cast h) hT
        _ = u0 / 2 := Real.log_exp _
  have hlog0 : 0 ≤ Real.log (T : ℝ) := Real.log_natCast_nonneg T
  set E := exp (u0 / 100) with hEdef
  have hE : u0 ≤ 100 * E := by have := Real.add_one_le_exp (u0 / 100); linarith
  have hP : (u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) * (1 + u0 / 2) ≤ 0.52 * u0 ^ 4 := by
    have hx : 0 ≤ u0 - 585 := by linarith
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, mul_nonneg hx (pow_nonneg hu0 2),
      mul_nonneg hx (pow_nonneg hu0 3), pow_nonneg hu0 2, pow_nonneg hu0 3]
  have hu4 : u0 ^ 4 ≤ 10 ^ 8 * exp (u0 / 25) := by
    calc u0 ^ 4 ≤ (100 * E) ^ 4 := pow_le_pow_left₀ hu0 hE 4
      _ = 10 ^ 8 * E ^ 4 := by ring
      _ = 10 ^ 8 * exp (u0 / 25) := by
          rw [hEdef, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hexp : exp (-u0) * exp (u0 / 2) * exp (u0 / 25) ≤ exp (-269) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h269 : (26501 * 1.0124 * 0.52 * 10 ^ 8 : ℝ) * 1e100 ≤ exp 269 := by
    have := exp_nat_ge 269
    push_cast at this
    refine le_trans ?_ this
    rw [show (26501 * 1.0124 * 0.52 * 10 ^ 8 : ℝ) * 1e100 = 13951398448 * 10 ^ 102 by norm_num,
      show (2.7182818283 : ℝ) = 27182818283 / 10000000000 by norm_num, div_pow,
      le_div_iff₀ (by positivity)]
    have h : (13951398448 * 10 ^ 102 * 10000000000 ^ 269 : ℕ) ≤ 27182818283 ^ 269 := by decide
    exact_mod_cast h
  have hpos : 0 < exp (269 : ℝ) := Real.exp_pos _
  have h269' : exp (-269 : ℝ) = 1 / exp 269 := by rw [Real.exp_neg]; ring
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hpoly0 : 0 ≤ (u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) := by positivity
  calc cL64 u0 * Mbar u0 * N * (1 + Real.log T)
      = (26501 * 1.0124) * (exp (-u0) * N) * ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) * (1 + Real.log T)) := by
        unfold cL64 Mbar; ring
    _ ≤ (26501 * 1.0124) * (exp (-u0) * exp (u0 / 2)) *
          ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) * (1 + u0 / 2)) := by
        gcongr
    _ ≤ (26501 * 1.0124) * (exp (-u0) * exp (u0 / 2)) * (0.52 * u0 ^ 4) := by gcongr
    _ ≤ (26501 * 1.0124) * (exp (-u0) * exp (u0 / 2)) * (0.52 * (10 ^ 8 * exp (u0 / 25))) := by gcongr
    _ = (26501 * 1.0124 * 0.52 * 10 ^ 8) * (exp (-u0) * exp (u0 / 2) * exp (u0 / 25)) := by ring
    _ ≤ (26501 * 1.0124 * 0.52 * 10 ^ 8) * exp (-269) := by gcongr
    _ ≤ 1e-100 := by
        rw [h269', ← mul_div_assoc, mul_one, div_le_iff₀ hpos]
        linarith

/-- **Lemma X‴, numbers, general form.** If `N ≤ e^{θu₀}` (τ-good: `τ(v) ≤ e^{θu₀}`), `ln T ≤ exp((1−θ)u₀ − Λ)` and
`Λ ≤ (1−θ)u₀`, then `c(u₀) M̄(u₀) N (1 + ln T) ≤ 2·26501·1.0124·(u₀²+2u₀+2)(u₀+1.8)·e^{−Λ}`. -/
theorem lemmaX3_numeric (u0 θ Λ : ℝ) (hu : 0 ≤ u0) (hΛ : Λ ≤ (1 - θ) * u0) (N T : ℕ)
    (hN : (N : ℝ) ≤ exp (θ * u0)) (hT : Real.log T ≤ exp ((1 - θ) * u0 - Λ)) :
    cL64 u0 * Mbar u0 * N * (1 + Real.log T) ≤
      2 * (26501 * 1.0124) * ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8)) * exp (-Λ) := by
  have hlog0 : 0 ≤ Real.log (T : ℝ) := Real.log_natCast_nonneg T
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hpoly0 : 0 ≤ (u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) := by positivity
  have key : exp (-u0) * N * (1 + Real.log T) ≤ 2 * exp (-Λ) := by
    calc exp (-u0) * N * (1 + Real.log T) ≤ exp (-u0) * exp (θ * u0) * (1 + exp ((1 - θ) * u0 - Λ)) := by
          gcongr
      _ = exp (-((1 - θ) * u0)) + exp (-Λ) := by
          rw [mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
          congr 1 <;> (congr 1; ring)
      _ ≤ exp (-Λ) + exp (-Λ) := by
          have : exp (-((1 - θ) * u0)) ≤ exp (-Λ) := Real.exp_le_exp.mpr (by linarith)
          linarith
      _ = 2 * exp (-Λ) := by ring
  calc cL64 u0 * Mbar u0 * N * (1 + Real.log T)
      = (26501 * 1.0124) * ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8)) * (exp (-u0) * N * (1 + Real.log T)) := by
        unfold cL64 Mbar; ring
    _ ≤ (26501 * 1.0124) * ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8)) * (2 * exp (-Λ)) := by gcongr
    _ = _ := by ring

/-- **Lemma X‴ at `h₀ = 16`** (`u₀ = 0.9 P(16) = 155962.1`, `θ = 0.95`, `Λ = 116`): `≤ 10^{-30}`. -/
theorem lemmaX3_h016 (u0 : ℝ) (h1 : 155962 ≤ u0) (h2 : u0 ≤ 155963) (N T : ℕ)
    (hN : (N : ℝ) ≤ exp (0.95 * u0)) (hT : Real.log T ≤ exp ((1 - 0.95) * u0 - 116)) :
    cL64 u0 * Mbar u0 * N * (1 + Real.log T) ≤ 1e-30 := by
  have hu : (0 : ℝ) ≤ u0 := by linarith
  refine (lemmaX3_numeric u0 0.95 116 hu (by linarith) N T hN hT).trans ?_
  have hpoly : (u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8) ≤
      ((155963 : ℝ) ^ 2 + 2 * 155963 + 2) * (155963 + 1.8) := by gcongr
  have h116 : (2 * (26501 * 1.0124) * (((155963 : ℝ) ^ 2 + 2 * 155963 + 2) * (155963 + 1.8))) * 1e30 ≤
      exp 116 := by
    have := exp_nat_ge 116
    push_cast at this
    refine le_trans ?_ this
    rw [show (2.7182818283 : ℝ) = 27182818283 / 10000000000 by norm_num, div_pow,
      le_div_iff₀ (by positivity)]
    norm_num
  have hpos : 0 < exp (116 : ℝ) := Real.exp_pos _
  have he : exp (-116 : ℝ) = 1 / exp 116 := by rw [Real.exp_neg]; ring
  calc 2 * (26501 * 1.0124) * ((u0 ^ 2 + 2 * u0 + 2) * (u0 + 1.8)) * exp (-116)
      ≤ 2 * (26501 * 1.0124) * (((155963 : ℝ) ^ 2 + 2 * 155963 + 2) * (155963 + 1.8)) * exp (-116) := by
        gcongr
    _ ≤ 1e-30 := by
        rw [he, ← mul_div_assoc, mul_one, div_le_iff₀ hpos]
        linarith

/-! ## 3. Case split, averaging, Lemma MAD -/

/-- **Lemma CS case split, per configuration.** -/
theorem config_mass_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Bad EX EX3 Etau ES : Set Ω) (hcov : Bad ⊆ EX ∪ EX3 ∪ Etau ∪ ES) :
    μ.real Bad ≤ μ.real EX + μ.real EX3 + μ.real Etau + μ.real ES := by
  refine (measureReal_mono hcov).trans ?_
  have a1 := measureReal_union_le (μ := μ) (EX ∪ EX3 ∪ Etau) ES
  have a2 := measureReal_union_le (μ := μ) (EX ∪ EX3) Etau
  have a3 := measureReal_union_le (μ := μ) EX EX3
  linarith

/-- An atom's relative mass, a weighted average of its configurations' masses, is `≤` their sup. -/
theorem atom_avg_le {κ : Type*} (C : Finset κ) (p m : κ → ℝ) (F : ℝ)
    (hp : ∀ c ∈ C, 0 ≤ p c) (hsum : ∑ c ∈ C, p c = 1) (hm : ∀ c ∈ C, m c ≤ F) :
    ∑ c ∈ C, p c * m c ≤ F := by
  calc ∑ c ∈ C, p c * m c ≤ ∑ c ∈ C, p c * F :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hm c hc) (hp c hc)
    _ = F := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Lemma MAD** (ID9 R7.2): `0 ≤ f ≤ 1`, `w ≥ 0`, `ρ̂ = Σ w f / W` ⇒ `Σ w |f − ρ̂| ≤ 2 ρ̂ (1 − ρ̂) W`. -/
theorem mad_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (W ρh : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hρ0 : 0 ≤ ρh) (hρ1 : ρh ≤ 1)
    (hW : ∑ a ∈ s, w a = W) (hρ : ∑ a ∈ s, w a * f a = ρh * W) :
    ∑ a ∈ s, w a * |f a - ρh| ≤ 2 * ρh * (1 - ρh) * W := by
  have hterm : ∀ a ∈ s, w a * |f a - ρh| ≤ w a * (2 * (1 - ρh) * f a - (f a - ρh)) := by
    intro a ha
    refine mul_le_mul_of_nonneg_left ?_ (hw a ha)
    obtain ⟨h0, h1⟩ := hf a ha
    rcases le_total (f a) ρh with h | h
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith [mul_nonneg hρ0 (sub_nonneg.mpr h1)]
  calc ∑ a ∈ s, w a * |f a - ρh| ≤ ∑ a ∈ s, w a * (2 * (1 - ρh) * f a - (f a - ρh)) :=
        Finset.sum_le_sum hterm
    _ = (1 - 2 * ρh) * ∑ a ∈ s, w a * f a + ρh * ∑ a ∈ s, w a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = 2 * ρh * (1 - ρh) * W := by rw [hρ, hW]; ring

/-- `Σ w|f − ρ| ≤ Σ w|f − ρ̂| + |ρ − ρ̂| W`. -/
theorem mad_shift {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (ρ ρh : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∑ a ∈ s, w a * |f a - ρ| ≤ ∑ a ∈ s, w a * |f a - ρh| + |ρ - ρh| * ∑ a ∈ s, w a := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have : |f a - ρ| ≤ |f a - ρh| + |ρ - ρh| := by
    calc |f a - ρ| = |(f a - ρh) + (ρh - ρ)| := by ring_nf
      _ ≤ |f a - ρh| + |ρh - ρ| := abs_add_le _ _
      _ = |f a - ρh| + |ρ - ρh| := by rw [abs_sub_comm ρh ρ]
  nlinarith [hw a ha]

/-- `Σ w|f − ρ| ≤ W` for `f, ρ ∈ [0,1]`. -/
theorem mad_unit {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (ρ : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∑ a ∈ s, w a * |f a - ρ| ≤ ∑ a ∈ s, w a := by
  refine Finset.sum_le_sum fun a ha => ?_
  have : |f a - ρ| ≤ 1 := by
    rw [abs_le]; obtain ⟨h0, h1⟩ := hf a ha; constructor <;> linarith [hρ.1, hρ.2]
  nlinarith [hw a ha]

/-! ## 4. The total ts bound -/

/-- **ts from the atom reduction.** `hred` (ID9 R4.2, paper): `‖ts ρ‖ ≤ Σ_a w_a |f_a − ρ| Fr_a`, with `Fr_a` the atom's
relative re-split mass. Then `‖ts ρ‖ ≤ F̄ W` on `[0,1]`. -/
theorem ts_bound {ι : Type*} (s : Finset ι) (ts : ℝ → ℂ) (w f Fr : ι → ℝ) (W Fbar : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hW : ∑ a ∈ s, w a = W)
    (hFr0 : ∀ a ∈ s, 0 ≤ Fr a) (hFr : ∀ a ∈ s, Fr a ≤ Fbar)
    (hred : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fr a) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ Fbar * W := by
  intro ρ hρ
  have hF0 : ∀ a ∈ s, w a * |f a - ρ| * Fr a ≤ w a * |f a - ρ| * Fbar := fun a ha =>
    mul_le_mul_of_nonneg_left (hFr a ha) (mul_nonneg (hw a ha) (abs_nonneg _))
  calc ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fr a := hred ρ hρ
    _ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fbar := Finset.sum_le_sum hF0
    _ = Fbar * ∑ a ∈ s, w a * |f a - ρ| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Fbar * W := by
        rcases lt_or_ge Fbar 0 with hneg | hnn
        · -- Fbar < 0 is impossible when s is nonempty; in general use Fr ≥ 0
          by_cases hs : s = ∅
          · subst hs; simp at hW; subst hW; simp
          · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
            exact absurd ((hFr0 a ha).trans (hFr a ha)) (not_le.mpr hneg)
        · rw [← hW]; exact mul_le_mul_of_nonneg_left (mad_unit s w f ρ hw hf hρ) hnn

/-- **ts near `ρ̂`** (the form ID9 R7.3 proposes for the `k = 1` tail): `‖ts ρ‖ ≤ F̄ (2ρ̂(1−ρ̂) + |ρ−ρ̂|) W`. -/
theorem ts_bound_near {ι : Type*} (s : Finset ι) (ts : ℝ → ℂ) (w f Fr : ι → ℝ) (W ρh Fbar : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hρ0 : 0 ≤ ρh) (hρ1 : ρh ≤ 1)
    (hW : ∑ a ∈ s, w a = W)
    (hρ : ∑ a ∈ s, w a * f a = ρh * W)
    (hFr : ∀ a ∈ s, Fr a ≤ Fbar) (hFbar : 0 ≤ Fbar)
    (ρ : ℝ) (hred : ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fr a) :
    ‖ts ρ‖ ≤ Fbar * ((2 * ρh * (1 - ρh) + |ρ - ρh|) * W) := by
  have hF0 : ∀ a ∈ s, w a * |f a - ρ| * Fr a ≤ w a * |f a - ρ| * Fbar := fun a ha =>
    mul_le_mul_of_nonneg_left (hFr a ha) (mul_nonneg (hw a ha) (abs_nonneg _))
  have h1 := mad_shift s w f ρ ρh hw
  have h2 := mad_le s w f W ρh hw hf hρ0 hρ1 hW hρ
  rw [hW] at h1
  calc ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fr a := hred
    _ ≤ ∑ a ∈ s, w a * |f a - ρ| * Fbar := Finset.sum_le_sum hF0
    _ = Fbar * ∑ a ∈ s, w a * |f a - ρ| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Fbar * ((2 * ρh * (1 - ρh) + |ρ - ρh|) * W) := by
        refine mul_le_mul_of_nonneg_left ?_ hFbar
        linarith

/-- Splitting an atom's average over τ-good and τ-bad configurations. -/
theorem atom_split_le {κ : Type*} (C : Finset κ) (p m : κ → ℝ) (good : κ → Prop) [DecidablePred good]
    (G ετ : ℝ) (hG : 0 ≤ G) (hp : ∀ c ∈ C, 0 ≤ p c) (hsum : ∑ c ∈ C, p c = 1)
    (hgood : ∀ c ∈ C, good c → m c ≤ G)
    (hbad : ∑ c ∈ C.filter (fun c => ¬ good c), p c * m c ≤ ετ) :
    ∑ c ∈ C, p c * m c ≤ G + ετ := by
  rw [← Finset.sum_filter_add_sum_filter_not C good]
  have h1 : ∑ c ∈ C.filter good, p c * m c ≤ G := by
    calc ∑ c ∈ C.filter good, p c * m c ≤ ∑ c ∈ C.filter good, p c * G :=
          Finset.sum_le_sum fun c hc => by
            rw [Finset.mem_filter] at hc
            exact mul_le_mul_of_nonneg_left (hgood c hc.1 hc.2) (hp c hc.1)
      _ = G * ∑ c ∈ C.filter good, p c := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ G * ∑ c ∈ C, p c := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c hc _ => hp c hc) hG
      _ = G := by rw [hsum, mul_one]
  linarith

/-- **The full ts chain.** Atoms `a ∈ s` with configurations `c ∈ C a`, configuration weights `p a c` (`Σ_c p = 1`),
per-configuration 1/Q-measures `μ c` and bad sets. Each configuration has a lower value `v c`, the Lemma X window `TX c`,
the Lemma X‴ window `T3 c`, pair events `E c g A`, `M_{A,C}` values `M c g A`; `good c` is "τ-good". Inputs:
`hL64X`/`hL62X`, `hL643`/`hL623` (21B Lemmas 6.4, 6.2, PROVED-EXT), `hcov` (Lemma CS for τ-good configurations, paper),
`hS` (case S mass, paper), `hτ` (the τ-bad configurations' weighted mass per atom, ID9 R5.3, paper in model M1–M4 + H_W),
`hTX` (Lemma X window), `hX3` (X‴ numbers for τ-good configurations), `hred` (atom reduction, paper).
Output: `‖ts ρ‖ ≤ (10^{-100} + ε₃ + εS + ετ) W` on `[0,1]`. -/
theorem ts_bound_full {ι κ Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (C : ι → Finset κ) (p : ι → κ → ℝ) (μ : κ → Measure Ω) [∀ c, IsFiniteMeasure (μ c)]
    (ts : ℝ → ℂ) (w f : ι → ℝ) (W u0 ε3 ετ εS : ℝ) (hu : 585 ≤ u0) (hε3 : 0 ≤ ε3) (hεS : 0 ≤ εS)
    (good : κ → Prop) [DecidablePred good]
    (v TX T3 : κ → ℕ) (E : κ → ℕ → ℕ → Set Ω) (M : κ → ℕ → ℕ → ℝ)
    (Bad ES : κ → Set Ω)
    (hTX : ∀ c, (TX c : ℝ) ≤ exp (u0 / 2))
    (hL64X : ∀ c, ∀ g ∈ (v c).divisors.filter (· ≤ TX c), ∀ A ∈ Finset.Icc 1 (TX c / g),
      (μ c).real (E c g A) ≤ 26501 * (M c g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL62X : ∀ c, ∀ g ∈ (v c).divisors.filter (· ≤ TX c), ∀ A ∈ Finset.Icc 1 (TX c / g), M c g A ≤ Mbar u0)
    (hL643 : ∀ c, good c → ∀ g ∈ (v c).divisors, ∀ A ∈ Finset.Icc 1 (T3 c),
      (μ c).real (E c g A) ≤ 26501 * (M c g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL623 : ∀ c, good c → ∀ g ∈ (v c).divisors, ∀ A ∈ Finset.Icc 1 (T3 c), M c g A ≤ Mbar u0)
    (hX3 : ∀ c, good c → cL64 u0 * Mbar u0 * (v c).divisors.card * (1 + Real.log (T3 c)) ≤ ε3)
    (hcov : ∀ c, good c → Bad c ⊆ (⋃ g ∈ (v c).divisors.filter (· ≤ TX c), ⋃ A ∈ Finset.Icc 1 (TX c / g), E c g A) ∪
      (⋃ g ∈ (v c).divisors, ⋃ A ∈ Finset.Icc 1 (T3 c), E c g A) ∪ ES c)
    (hS : ∀ c, good c → (μ c).real (ES c) ≤ εS)
    (hτ : ∀ a ∈ s, ∑ c ∈ (C a).filter (fun c => ¬ good c), p a c * (μ c).real (Bad c) ≤ ετ)
    (hp : ∀ a ∈ s, ∀ c ∈ C a, 0 ≤ p a c) (hp1 : ∀ a ∈ s, ∑ c ∈ C a, p a c = 1)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hW : ∑ a ∈ s, w a = W)
    (hred : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * ∑ c ∈ C a, p a c * (μ c).real (Bad c)) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ (1e-100 + ε3 + εS + ετ) * W := by
  have hu0 : (0 : ℝ) ≤ u0 := by linarith
  have hconf : ∀ c, good c → (μ c).real (Bad c) ≤ 1e-100 + ε3 + εS := by
    intro c hc
    refine (measureReal_mono (hcov c hc)).trans ?_
    have a1 := measureReal_union_le (μ := μ c)
      ((⋃ g ∈ (v c).divisors.filter (· ≤ TX c), ⋃ A ∈ Finset.Icc 1 (TX c / g), E c g A) ∪
        (⋃ g ∈ (v c).divisors, ⋃ A ∈ Finset.Icc 1 (T3 c), E c g A)) (ES c)
    have a2 := measureReal_union_le (μ := μ c)
      (⋃ g ∈ (v c).divisors.filter (· ≤ TX c), ⋃ A ∈ Finset.Icc 1 (TX c / g), E c g A)
      (⋃ g ∈ (v c).divisors, ⋃ A ∈ Finset.Icc 1 (T3 c), E c g A)
    have hX := lemmaX_mass (μ c) u0 hu0 (v c) (TX c) (E c) (M c) (hL64X c) (hL62X c)
    have hcard : ((v c).divisors.filter (· ≤ TX c)).card ≤ TX c := (Erdos417LemmaX.card_le (v c) (TX c)).1
    have hXn := lemmaX_numeric u0 hu _ (TX c)
      ((by exact_mod_cast hcard : (((v c).divisors.filter (· ≤ TX c)).card : ℝ) ≤ TX c).trans (hTX c)) (hTX c)
    have h3 := lemmaX3_mass (μ c) u0 hu0 (v c) (T3 c) (E c) (M c) (hL643 c hc) (hL623 c hc)
    linarith [hS c hc, hX3 c hc]
  refine ts_bound s ts w f (fun a => ∑ c ∈ C a, p a c * (μ c).real (Bad c)) W _ hw hf hW
    (fun a ha => Finset.sum_nonneg fun c hc => mul_nonneg (hp a ha c hc) measureReal_nonneg)
    (fun a ha => ?_) hred
  have := atom_split_le (C a) (p a) (fun c => (μ c).real (Bad c)) good (1e-100 + ε3 + εS) ετ
    (by positivity) (hp a ha) (hp1 a ha) (fun c _ hc => hconf c hc) (hτ a ha)
  linarith

/-- **ts at `h₀ = 16`**: as `ts_bound_full` with `good c :≡ τ(v_c) ≤ e^{0.95 u₀}` and the Lemma X‴ term discharged
(`ε₃ = 10^{-30}`) from the window `ln T₃ ≤ exp(0.05 u₀ − 116)`. -/
theorem ts_bound_h016 {ι κ Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (C : ι → Finset κ) (p : ι → κ → ℝ) (μ : κ → Measure Ω) [∀ c, IsFiniteMeasure (μ c)]
    (ts : ℝ → ℂ) (w f : ι → ℝ) (W u0 ετ εS : ℝ) (h1 : 155962 ≤ u0) (h2 : u0 ≤ 155963) (hεS : 0 ≤ εS)
    (v TX T3 : κ → ℕ) (E : κ → ℕ → ℕ → Set Ω) (M : κ → ℕ → ℕ → ℝ)
    (Bad ES : κ → Set Ω)
    (hTX : ∀ c, (TX c : ℝ) ≤ exp (u0 / 2))
    (hT3 : ∀ c, Real.log (T3 c) ≤ exp ((1 - 0.95) * u0 - 116))
    (hL64X : ∀ c, ∀ g ∈ (v c).divisors.filter (· ≤ TX c), ∀ A ∈ Finset.Icc 1 (TX c / g),
      (μ c).real (E c g A) ≤ 26501 * (M c g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL62X : ∀ c, ∀ g ∈ (v c).divisors.filter (· ≤ TX c), ∀ A ∈ Finset.Icc 1 (TX c / g), M c g A ≤ Mbar u0)
    (hL643 : ∀ c, ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0) → ∀ g ∈ (v c).divisors, ∀ A ∈ Finset.Icc 1 (T3 c),
      (μ c).real (E c g A) ≤ 26501 * (M c g A / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))
    (hL623 : ∀ c, ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0) → ∀ g ∈ (v c).divisors, ∀ A ∈ Finset.Icc 1 (T3 c),
      M c g A ≤ Mbar u0)
    (hcov : ∀ c, ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0) →
      Bad c ⊆ (⋃ g ∈ (v c).divisors.filter (· ≤ TX c), ⋃ A ∈ Finset.Icc 1 (TX c / g), E c g A) ∪
        (⋃ g ∈ (v c).divisors, ⋃ A ∈ Finset.Icc 1 (T3 c), E c g A) ∪ ES c)
    (hS : ∀ c, ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0) → (μ c).real (ES c) ≤ εS)
    (hτ : ∀ a ∈ s, ∑ c ∈ (C a).filter (fun c => ¬ ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0)),
      p a c * (μ c).real (Bad c) ≤ ετ)
    (hp : ∀ a ∈ s, ∀ c ∈ C a, 0 ≤ p a c) (hp1 : ∀ a ∈ s, ∑ c ∈ C a, p a c = 1)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) (hW : ∑ a ∈ s, w a = W)
    (hred : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖ts ρ‖ ≤ ∑ a ∈ s, w a * |f a - ρ| * ∑ c ∈ C a, p a c * (μ c).real (Bad c)) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ (1e-100 + 1e-30 + εS + ετ) * W := by
  classical
  exact ts_bound_full s C p μ ts w f W u0 1e-30 ετ εS (by linarith) (by norm_num) hεS
    (fun c => ((v c).divisors.card : ℝ) ≤ exp (0.95 * u0)) v TX T3 E M Bad ES hTX hL64X hL62X hL643 hL623
    (fun c hc => lemmaX3_h016 u0 h1 h2 _ (T3 c) hc (hT3 c)) hcov hS hτ hp hp1 hw hf hW hred

end Erdos417TS

#print axioms Erdos417TS.union_core
#print axioms Erdos417TS.lemmaX_mass
#print axioms Erdos417TS.lemmaX3_mass
#print axioms Erdos417TS.lemmaX_numeric
#print axioms Erdos417TS.lemmaX3_numeric
#print axioms Erdos417TS.lemmaX3_h016
#print axioms Erdos417TS.config_mass_le
#print axioms Erdos417TS.mad_le
#print axioms Erdos417TS.ts_bound
#print axioms Erdos417TS.ts_bound_near
#print axioms Erdos417TS.ts_bound_full
#print axioms Erdos417TS.ts_bound_h016
