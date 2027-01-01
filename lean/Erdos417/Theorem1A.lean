import Erdos417.Theorem1LogicV2

/-!
# Theorem 1 tied to OpenAI's `A`-functions (coordinator, 25 Dec 2026)

`Theorem1LogicV2.theorem1V2` takes `P₀, P₁ : C(AddCircle 1, ℂ)` as free data plus the hypothesis `RRep`
(`R = P₀/P₁`). Nothing tied them to OpenAI's `A(f₀; ·)` and `A(1; ·)` (Chopper's scope note).

Here the role of `P₀, P₁` is played by OpenAI's functions themselves, transported to the circle through
the representative in `[0,1)`:
`P0A t = A(f₀; rep t)`, `P1A t = A(1; rep t)`.
The link `R = P0A / P1A` and `P1A ≠ 0` are PROVED (from `R_eq_A_f0_div` and OAI's lower bound `A(1; ·) ≥ c₋ > 0`),
so `RRep` is no longer a hypothesis.

**No continuity is needed.** The proof only uses the direction "R constant ⇒ Fourier coefficients
proportional", and that follows from the POINTWISE identity `P0A = ρ₀ · P1A` on the circle and the
linearity `fourierCoeff (c · f) = c · fourierCoeff f` (true for every function).

The hypothesis `I6RepA` is the I6 representation stated for these true coefficients. The `P₀, P₁`
fields of the `TestData` record are IGNORED by every statement below.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The representative in `[0,1)` of a point of the circle `ℝ/ℤ`. -/
noncomputable def rep (t : AddCircle (1 : ℝ)) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) 0 t : Ico (0 : ℝ) (0 + 1)) : ℝ)

lemma rep_mem (t : AddCircle (1 : ℝ)) : rep t ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 t).2
  simpa [rep] using h

lemma rep_coe {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : rep (s : AddCircle (1 : ℝ)) = s := by
  have hs' : s ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hs
  simp only [rep, AddCircle.equivIco_coe_eq hs']

/-- OpenAI's `A(f₀; ·)` on the circle. -/
noncomputable def P0A (t : AddCircle (1 : ℝ)) : ℂ := ((A (fk 0) (rep t) : ℝ) : ℂ)

/-- OpenAI's `A(1; ·)` on the circle. -/
noncomputable def P1A (t : AddCircle (1 : ℝ)) : ℂ := ((A (fun _ => (1 : ℝ)) (rep t) : ℝ) : ℂ)

lemma A1_pos (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : 0 < A (fun _ => (1 : ℝ)) s := by
  obtain ⟨cm, cp, hcm, hb⟩ := totient_asymptotic_formula.2.1
  exact lt_of_lt_of_le hcm (hb s hs).1

/-- PROVED: `P1A` never vanishes. -/
lemma P1A_ne (t : AddCircle (1 : ℝ)) : P1A t ≠ 0 := by
  unfold P1A
  exact_mod_cast (A1_pos _ (rep_mem t)).ne'

/-- PROVED: `R = P0A / P1A` on `[0,1)` (this replaces the hypothesis `RRep`). -/
lemma R_eq_P0A_div (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
    (R s : ℂ) = P0A (s : AddCircle (1 : ℝ)) / P1A (s : AddCircle (1 : ℝ)) := by
  unfold P0A P1A
  rw [rep_coe hs, R_eq_A_f0_div s hs]
  push_cast; rfl

/-- PROVED: if `R` is constant (`= c`), then `c ∈ [0,1]` and the Fourier coefficients of OpenAI's
functions are proportional, `ĉ_k(A(f₀)) = c · ĉ_k(A(1))` for every `k`. No continuity is used. -/
theorem coeff_of_RConst (hc : RConst) :
    ∃ c : ℝ, c ∈ Icc (0 : ℝ) 1 ∧ ∀ k : ℤ, fourierCoeff P0A k = (c : ℂ) * fourierCoeff P1A k := by
  obtain ⟨c, hcR⟩ := hc
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hc01 := R_mem_Icc 0 h0mem
  rw [hcR 0 h0mem] at hc01
  have hfun : P0A = fun t => (c : ℂ) * P1A t := by
    funext t
    have hs := rep_mem t
    have h1 : R (rep t) = c := hcR _ hs
    have h2 := R_eq_A_f0_div (rep t) hs
    have hA := (A1_pos _ hs).ne'
    have hA0 : A (fk 0) (rep t) = c * A (fun _ => (1 : ℝ)) (rep t) := by
      rw [← h1, h2, div_mul_cancel₀ _ hA]
    unfold P0A P1A
    rw [hA0]; push_cast; ring
  refine ⟨c, ⟨hc01.1, hc01.2⟩, fun k => ?_⟩
  rw [hfun]
  exact fourierCoeff.const_mul P1A (c : ℂ) k

namespace TestData

variable (d : TestData)

/-- The I6 representation for OpenAI's TRUE coefficients `ĉ_k(A(f₀))`, `ĉ_k(A(1))`, `k = 0, 1`,
plus the exact algebra of `D`. (The `P₀, P₁` fields of `d` are not used.) -/
def I6RepA : Prop :=
  d.γ₀ ≠ -1 ∧ d.γ₁ ≠ -1 ∧
  (∀ ρ : ℝ, (fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0) / (1 + d.γ₀) =
      d.W * (d.ρhat - ρ) + d.E₀ ρ - d.Par₀ ρ + d.t₀ ρ) ∧
  (∀ ρ : ℝ, (fourierCoeff P0A 1 - ρ * fourierCoeff P1A 1) / (1 + d.γ₁) =
      d.D ρ + d.E₁ ρ - d.Par₁ ρ + d.t₁ ρ) ∧
  (∀ ρ : ℝ, d.D ρ = d.D d.ρhat - ((ρ - d.ρhat : ℝ) : ℂ) * ((d.κ * d.W : ℝ) : ℂ))

/-- Steps 1–2 for the true coefficients. -/
theorem step12A (h6 : d.I6RepA) (hc : RConst) :
    ∃ ρ₀ ∈ Icc (0 : ℝ) 1, 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀ ∧
      0 = d.D ρ₀ + d.E₁ ρ₀ - d.Par₁ ρ₀ + d.t₁ ρ₀ := by
  obtain ⟨c, hc01, hprop⟩ := coeff_of_RConst hc
  obtain ⟨-, -, hk0, hk1, -⟩ := h6
  refine ⟨c, hc01, ?_, ?_⟩
  · rw [← hk0 c, hprop 0, sub_self, zero_div]
  · rw [← hk1 c, hprop 1, sub_self, zero_div]

theorem step4A (h6 : d.I6RepA) (ρ₀ : ℝ)
    (hk0 : 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀)
    (hk1 : 0 = d.D ρ₀ + d.E₁ ρ₀ - d.Par₁ ρ₀ + d.t₁ ρ₀) :
    d.D d.ρhat = -d.E₁ ρ₀ + d.κ * d.E₀ ρ₀ + d.Lam ρ₀ - d.t₁ ρ₀ + d.κ * d.t₀ ρ₀ := by
  obtain ⟨-, -, -, -, hD⟩ := h6
  have := hD ρ₀
  unfold TestData.Lam
  push_cast at this
  rw [this] at hk1
  linear_combination (-1 : ℂ) * hk1 + (d.κ : ℂ) * hk0

/-- Theorem 2 (dichotomy) for the true coefficients. -/
theorem theorem2A (h6 : d.I6RepA) (hs : d.StructBoundsV2)
    (hp : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) (hc : RConst) :
    ∃ ρ₀ ∈ Icc (0 : ℝ) 1, |ρ₀ - d.ρhat| ≤ d.e₀ ∧
      ‖d.D d.ρhat‖ - d.Str₁ - d.Str₀ - d.T₁ - |d.κ| * d.T₀ ≤ ‖d.Lam ρ₀‖ := by
  obtain ⟨ρ₀, h01, hk0, hk1⟩ := d.step12A h6 hc
  have he := d.step3V2 hs hp ρ₀ h01 hk0
  have hE := d.step4A h6 ρ₀ hk0 hk1
  obtain ⟨-, ht₀, ht₁, hE₁, hE₀, -, -⟩ := hs
  refine ⟨ρ₀, h01, he, ?_⟩
  have hκt : ‖(d.κ : ℂ) * d.t₀ ρ₀‖ ≤ |d.κ| * d.T₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht₀ ρ₀ h01) (abs_nonneg _)
  have hb : ‖d.D d.ρhat‖ ≤
      ‖d.E₁ ρ₀‖ + ‖(d.κ : ℂ) * d.E₀ ρ₀‖ + ‖d.Lam ρ₀‖ + ‖d.t₁ ρ₀‖ + ‖(d.κ : ℂ) * d.t₀ ρ₀‖ := by
    have a1 := norm_add_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀ + d.Lam ρ₀ - d.t₁ ρ₀) ((d.κ : ℂ) * d.t₀ ρ₀)
    have a2 := norm_sub_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀ + d.Lam ρ₀) (d.t₁ ρ₀)
    have a3 := norm_add_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀) (d.Lam ρ₀)
    have a4 := norm_add_le (-d.E₁ ρ₀) ((d.κ : ℂ) * d.E₀ ρ₀)
    rw [norm_neg] at a4
    rw [hE]; linarith
  linarith [hE₁ ρ₀ h01 he, hE₀ ρ₀ h01 he, ht₁ ρ₀ h01]

/-- **Theorem 1 (conditional NO) for OpenAI's true `A`-functions.** No `RRep` hypothesis:
if the I6 representation holds for the true coefficients, with the structural and HL-derived bounds on
`ρ ∈ [0,1]` and the certified inequality `I8`, then `R` is not constant and `V/V′` has no limit. -/
theorem theorem1A (h6 : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2) (h8 : d.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hnc : ¬ RConst := by
    intro hc
    obtain ⟨hp, hΛ, hA⟩ := hHL
    obtain ⟨ρ₀, h01, he, hb⟩ := d.theorem2A h6 hs hp hc
    have h1 := hΛ ρ₀ h01
    have h2 : |ρ₀ - d.ρhat| * d.Advone ≤ d.e₀ * d.Advone := mul_le_mul_of_nonneg_right he hA
    exact absurd (by linarith : ‖d.D d.ρhat‖ ≤ d.Str₁ + d.Str₀ + d.Advhat + d.e₀ * d.Advone + d.T₁
      + |d.κ| * d.T₀) (not_le.mpr h8)
  exact ⟨hnc, fun hL => hnc (erdos417_unconditional.2.1.mp hL)⟩

end TestData

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.R_eq_P0A_div
#print axioms OAI.TotientAsymptotic.Erdos417F.coeff_of_RConst
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1A
