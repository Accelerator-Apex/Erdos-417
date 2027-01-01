import Erdos417.F0
import Erdos417.Theorem1Logic

/-!
# Theorem 1 (conditional NO), corrected version V2 (agent Chopper, 25 Dec 2026)

**Why V2.** `Theorem1Logic.StructBounds` requires `∀ ρ : ℝ, ‖t₀ ρ‖ ≤ T₀` (and likewise for `t₁` and `E₀`).
The real tails `t_k(ρ)` are affine in `ρ`, so for a nonzero tail this cannot hold for every real `ρ`:
`theorem1` was sound but could never be applied to real data (found by D-O, 25 Dec). The old file is
kept unchanged.

**Fix.** Every bound is now required only for `ρ ∈ [0,1]` (`StructBoundsV2`, `HLBoundsV2`). This is not
circular: the `ρ₀` of Lemma 2b is the constant value `c` of `R`, and `R_mem_Icc` (PROVED here, no
hypotheses) shows `0 ≤ R s ≤ 1` on `[0,1)`, because `R s` is a limit of `V′(x)/V(x) ∈ [0,1]` along
`x → ∞` with `θ(x) = s`. So `ρ₀ ∈ [0,1]` before any bound is used.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

/-- **`0 ≤ R s ≤ 1` on `[0,1)`**, with no hypotheses: `R s` is the limit of `V′/V ∈ [0,1]` along the
phase filter `θ(x) = s`. -/
theorem R_mem_Icc (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : 0 ≤ R s ∧ R s ≤ 1 := by
  let F : Filter ℝ := atTop ⊓ 𝓟 {x | theta x = s}
  haveI : F.NeBot := frequently_iff_neBot.mp (phase_of_lam lam_pos s hs)
  have hθ : ∀ᶠ x in F, theta x = s := mem_inf_of_right (mem_principal_self _)
  have hF : F ≤ atTop := inf_le_left
  have e1 : Tendsto (fun x => V' x / V x) F (𝓝 (R s)) := by
    have h := (erdos417_unconditional.1).mono_left hF
    have h' := h.add (tendsto_const_nhds (x := R s))
    simp only [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hθ] with x hx
    rw [hx]; ring
  have hle : ∀ x, V' x / V x ≤ 1 := fun x =>
    div_le_one_of_le₀ (by rw [V'_eq_M]; exact M_le_V x x) (V_nonneg x)
  have hge : ∀ x, 0 ≤ V' x / V x := fun x =>
    div_nonneg (by unfold V'; positivity) (V_nonneg x)
  exact ⟨ge_of_tendsto' e1 hge, le_of_tendsto' e1 hle⟩

namespace TestData

variable (d : TestData)

/-- Structural bounds, required only on `ρ ∈ [0,1]`. -/
def StructBoundsV2 : Prop :=
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.E₀ ρ‖ ≤ d.B₀ * (d.SA₀ + |ρ - d.ρhat| * d.Sw)) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.t₀ ρ‖ ≤ d.T₀) ∧ (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.t₁ ρ‖ ≤ d.T₁) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - d.ρhat| ≤ d.e₀ → ‖d.E₁ ρ‖ ≤ d.Str₁) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - d.ρhat| ≤ d.e₀ → ‖(d.κ : ℂ) * d.E₀ ρ‖ ≤ d.Str₀) ∧
  0 < d.W - d.B₀ * d.Sw - d.Adv₀one ∧ 0 < d.W

/-- Parity bounds (from Lemma S + HL_∪), required only on `ρ ∈ [0,1]`. -/
def HLBoundsV2 : Prop :=
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Lam ρ‖ ≤ d.Advhat + |ρ - d.ρhat| * d.Advone) ∧ 0 ≤ d.Advone

/-- The old (all-`ρ`) bounds imply the new ones, so V2 is strictly more general. -/
theorem structBoundsV2_of_old (hs : d.StructBounds) : d.StructBoundsV2 := by
  obtain ⟨a, b, c, e, f, g, h⟩ := hs
  exact ⟨fun ρ _ => a ρ, fun ρ _ => b ρ, fun ρ _ => c ρ, fun ρ _ => e ρ, fun ρ _ => f ρ, g, h⟩

theorem hlBoundsV2_of_old (hHL : d.HLBounds) : d.HLBoundsV2 := by
  obtain ⟨a, b, c⟩ := hHL
  exact ⟨fun ρ _ => a ρ, fun ρ _ => b ρ, c⟩

/-- Steps 1–2, V2: if `R` is constant (= `c`), the identities hold at `ρ₀ = c ∈ [0,1]`. -/
theorem step12V2 (hR : d.RRep) (h6 : d.I6Rep) (hc : RConst) :
    ∃ ρ₀ ∈ Icc (0 : ℝ) 1, 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀ ∧
      0 = d.D ρ₀ + d.E₁ ρ₀ - d.Par₁ ρ₀ + d.t₁ ρ₀ := by
  obtain ⟨c, hcR⟩ := hc
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hc01 := R_mem_Icc 0 h0mem
  rw [hcR 0 h0mem] at hc01
  have hprop : ∀ n : ℤ, fourierCoeff (⇑d.P₀) n = ((c : ℝ) : ℂ) * fourierCoeff (⇑d.P₁) n := by
    refine (Erdos417WPrime.coeff_prop_iff d.P₀ d.P₁ (c : ℂ)).mpr ?_
    intro t
    obtain ⟨s, hs, rfl⟩ := Erdos417WPrime.exists_Ico t
    have := hR.2 s hs
    rw [hcR s hs, eq_div_iff (hR.1 _)] at this
    exact this.symm
  obtain ⟨-, -, hk0, hk1, -⟩ := h6
  refine ⟨c, ⟨hc01.1, hc01.2⟩, ?_, ?_⟩
  · rw [← hk0 c, hprop 0, sub_self, zero_div]
  · rw [← hk1 c, hprop 1, sub_self, zero_div]

/-- Step 3, V2: `|ρ₀ − ρ̂₀| ≤ e₀**` for `ρ₀ ∈ [0,1]`. -/
theorem step3V2 (hs : d.StructBoundsV2)
    (hp : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one)
    (ρ₀ : ℝ) (h01 : ρ₀ ∈ Icc (0 : ℝ) 1)
    (hk0 : 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀) :
    |ρ₀ - d.ρhat| ≤ d.e₀ := by
  obtain ⟨hE₀, ht₀, -, -, -, hden, hW⟩ := hs
  have hid : ((d.W * (ρ₀ - d.ρhat) : ℝ) : ℂ) = d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀ := by
    push_cast; linear_combination hk0
  have hn : d.W * |ρ₀ - d.ρhat| ≤ ‖d.E₀ ρ₀‖ + ‖d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := by
    have := congrArg norm hid
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hW] at this
    rw [this]
    calc ‖d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀‖ ≤ ‖d.E₀ ρ₀ - d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := norm_add_le _ _
      _ ≤ ‖d.E₀ ρ₀‖ + ‖d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := by linarith [norm_sub_le (d.E₀ ρ₀) (d.Par₀ ρ₀)]
  have h1 := hE₀ ρ₀ h01; have h2 := hp ρ₀ h01; have h3 := ht₀ ρ₀ h01
  unfold TestData.e₀
  rw [le_div_iff₀ hden]
  nlinarith [abs_nonneg (ρ₀ - d.ρhat)]

/-- **Theorem 2 (dichotomy), V2.** -/
theorem theorem2V2 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBoundsV2)
    (hp : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) (hc : RConst) :
    ∃ ρ₀ ∈ Icc (0 : ℝ) 1, |ρ₀ - d.ρhat| ≤ d.e₀ ∧
      ‖d.D d.ρhat‖ - d.Str₁ - d.Str₀ - d.T₁ - |d.κ| * d.T₀ ≤ ‖d.Lam ρ₀‖ := by
  obtain ⟨ρ₀, h01, hk0, hk1⟩ := d.step12V2 hR h6 hc
  have he := d.step3V2 hs hp ρ₀ h01 hk0
  have hE := d.step4 h6 ρ₀ hk0 hk1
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

/-- Step 5 (Lemma 7**_∪), V2. -/
theorem lemma7V2 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (hc : RConst) :
    ‖d.D d.ρhat‖ ≤ d.Str₁ + d.Str₀ + d.Advhat + d.e₀ * d.Advone + d.T₁ + |d.κ| * d.T₀ := by
  obtain ⟨hp, hΛ, hA⟩ := hHL
  obtain ⟨ρ₀, h01, he, hb⟩ := d.theorem2V2 hR h6 hs hp hc
  have h1 := hΛ ρ₀ h01
  have h2 : |ρ₀ - d.ρhat| * d.Advone ≤ d.e₀ * d.Advone := mul_le_mul_of_nonneg_right he hA
  linarith

/-- **Theorem 1 (conditional NO), V2**: bounds needed only on `ρ ∈ [0,1]`. -/
theorem theorem1V2 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (h8 : d.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hnc : ¬ RConst := fun hc => absurd (d.lemma7V2 hR h6 hs hHL hc) (not_le.mpr h8)
  exact ⟨hnc, fun hL => hnc (erdos417_unconditional.2.1.mp hL)⟩

end TestData

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.R_mem_Icc
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.structBoundsV2_of_old
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.step12V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.step3V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem2V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.lemma7V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1V2
