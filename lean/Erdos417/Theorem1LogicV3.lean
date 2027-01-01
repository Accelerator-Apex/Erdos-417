import Erdos417.Theorem1A
import Erdos417.I6Link

/-!
# Theorem 1, V3: the `k = 1` tail is needed only near `ρ̂` (helper BD-72, round 3, 26 Dec 2026)

Thread D, ID9 R7.3: in the proof of Theorem 1 the `k = 1` tail `t₁` is evaluated at ONE point only, `ρ₀ = c`
(the constant value of `R`), and only after `|ρ₀ − ρ̂| ≤ e₀**` has been shown from the `k = 0` identity
(`step3V2`). So the hypothesis `‖t₁ ρ‖ ≤ T₁` is needed only on the window
`ρ ∈ [0,1]`, `|ρ − ρ̂| ≤ e₀**` (`e₀** = TestData.e₀ = I6Data.e0s`, the certificate's own radius).
`t₀` keeps the `[0,1]` form (it is used before the window is known).

* `TestData.StructBoundsV3`: `StructBoundsV2` with the `t₁` field restricted to the window; implied by V2
  (`structBoundsV3_of_V2`), so V3 is strictly more general.
* `TestData.theorem2V3`, `TestData.theorem1V3`: Theorem 2 / Theorem 1 for OpenAI's true `A`-functions
  (as `Theorem1A.theorem1A`) from `StructBoundsV3`.
* `I6Data.structBoundsV3_of_data`, `I6Data.theorem1_of_I6pieces_V3`, `I6Data.theorem1_of_I6pieces_linked_V3`:
  the I6-pieces chain (I6Bounds, I6Link) with the window form of TAIL at `k = 1`.
The old files are unchanged.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

namespace TestData

variable (d : TestData)

/-- Structural bounds, V3: as V2, but `‖t₁ ρ‖ ≤ T₁` only on the window `|ρ − ρ̂| ≤ e₀**`. -/
def StructBoundsV3 : Prop :=
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.E₀ ρ‖ ≤ d.B₀ * (d.SA₀ + |ρ - d.ρhat| * d.Sw)) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.t₀ ρ‖ ≤ d.T₀) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - d.ρhat| ≤ d.e₀ → ‖d.t₁ ρ‖ ≤ d.T₁) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - d.ρhat| ≤ d.e₀ → ‖d.E₁ ρ‖ ≤ d.Str₁) ∧
  (∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - d.ρhat| ≤ d.e₀ → ‖(d.κ : ℂ) * d.E₀ ρ‖ ≤ d.Str₀) ∧
  0 < d.W - d.B₀ * d.Sw - d.Adv₀one ∧ 0 < d.W

/-- V2 implies V3. -/
theorem structBoundsV3_of_V2 (hs : d.StructBoundsV2) : d.StructBoundsV3 := by
  obtain ⟨a, b, c, e, f, g, h⟩ := hs
  exact ⟨a, b, fun ρ hρ _ => c ρ hρ, e, f, g, h⟩

/-- Step 3, V3: `|ρ₀ − ρ̂| ≤ e₀**` (uses only the `k = 0` fields). -/
theorem step3V3 (hs : d.StructBoundsV3)
    (hp : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one)
    (ρ₀ : ℝ) (h01 : ρ₀ ∈ Icc (0 : ℝ) 1)
    (hk0 : 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀) :
    |ρ₀ - d.ρhat| ≤ d.e₀ := by
  obtain ⟨hE₀, ht₀, -, hE₁, hE₀', hden, hW⟩ := hs
  -- V2 with a dummy `t₁` field: `step3V2` never reads it
  have hs2 : ({ d with t₁ := fun _ => 0, T₁ := 0 } : TestData).StructBoundsV2 :=
    ⟨hE₀, ht₀, fun ρ _ => by simp, hE₁, hE₀', hden, hW⟩
  exact TestData.step3V2 { d with t₁ := fun _ => 0, T₁ := 0 } hs2 hp ρ₀ h01 hk0

/-- **Theorem 2 (dichotomy), V3**, for the true coefficients. -/
theorem theorem2V3 (h6 : d.I6RepA) (hs : d.StructBoundsV3)
    (hp : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) (hc : RConst) :
    ∃ ρ₀ ∈ Icc (0 : ℝ) 1, |ρ₀ - d.ρhat| ≤ d.e₀ ∧
      ‖d.D d.ρhat‖ - d.Str₁ - d.Str₀ - d.T₁ - |d.κ| * d.T₀ ≤ ‖d.Lam ρ₀‖ := by
  obtain ⟨ρ₀, h01, hk0, hk1⟩ := d.step12A h6 hc
  have he := d.step3V3 hs hp ρ₀ h01 hk0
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
  -- `t₁` is used ONLY here, at `ρ₀`, with `he` in hand (R7.3)
  linarith [hE₁ ρ₀ h01 he, hE₀ ρ₀ h01 he, ht₁ ρ₀ h01 he]

/-- **Theorem 1 (conditional NO), V3**, for OpenAI's true `A`-functions: the `k = 1` tail bound only on the
window `|ρ − ρ̂| ≤ e₀**`. -/
theorem theorem1V3 (h6 : d.I6RepA) (hs : d.StructBoundsV3) (hHL : d.HLBoundsV2) (h8 : d.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hnc : ¬ RConst := by
    intro hc
    obtain ⟨hp, hΛ, hA⟩ := hHL
    obtain ⟨ρ₀, h01, he, hb⟩ := d.theorem2V3 h6 hs hp hc
    have h1 := hΛ ρ₀ h01
    have h2 : |ρ₀ - d.ρhat| * d.Advone ≤ d.e₀ * d.Advone := mul_le_mul_of_nonneg_right he hA
    exact absurd (by linarith : ‖d.D d.ρhat‖ ≤ d.Str₁ + d.Str₀ + d.Advhat + d.e₀ * d.Advone + d.T₁
      + |d.κ| * d.T₀) (not_le.mpr h8)
  exact ⟨hnc, fun hL => hnc (erdos417_unconditional.2.1.mp hL)⟩

end TestData

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-- **StructBoundsV3 from DELTA and TAIL**, TAIL at `k = 1` only on the window `|ρ − ρ̂| ≤ e₀**`. -/
theorem structBoundsV3_of_data (hω : ‖X.ω‖ = 1) (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0)
    (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ X.e0s → ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W) :
    X.toTestData.StructBoundsV3 := by
  have hSw : 0 ≤ X.Sw := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hSz : 0 ≤ ∑ i, ‖X.z i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨fun ρ _ => X.E0_bound hδ0 ρ, ht0, ht1, ?_, ?_, hden, hW⟩
  · intro ρ _ hρ0
    have hρ : |ρ - X.ρhat| ≤ X.e0s := hρ0
    have h := X.E1_bound hω hδ1 ρ
    have k : |ρ - X.ρhat| * ∑ i, ‖X.z i‖ ≤ X.e0s * ∑ i, ‖X.z i‖ :=
      mul_le_mul_of_nonneg_right hρ hSz
    have k' := mul_le_mul_of_nonneg_left k he1
    show ‖X.E1 ρ‖ ≤ X.Str1
    unfold Str1
    nlinarith
  · intro ρ _ hρ0
    have hρ : |ρ - X.ρhat| ≤ X.e0s := hρ0
    show ‖(X.κ : ℂ) * X.E0 ρ‖ ≤ X.Str0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := X.E0_bound hδ0 ρ
    have k : X.e0 * (X.SA0 + |ρ - X.ρhat| * X.Sw) ≤ X.e0 * (X.SA0 + X.e0s * X.Sw) := by
      apply mul_le_mul_of_nonneg_left _ he0
      linarith [mul_le_mul_of_nonneg_right hρ hSw]
    unfold Str0
    exact mul_le_mul_of_nonneg_left (h.trans k) (abs_nonneg _)

/-- **Theorem 1 from the named I6 pieces, V3** (TAIL at `k = 1` on the window only). -/
theorem theorem1_of_I6pieces_V3 {J : Type} [Fintype J] (F : I6Families J)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0)
    (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ X.e0s → ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ)
    (h8 : X.toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hω0 : X.ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  have hg1 : (1 + X.γ₁) * X.ω ≠ 0 := mul_ne_zero hγ1 hω0
  exact X.toTestData.theorem1V3 (X.i6RepA_of_data hγ0 hg1 hrot)
    (X.structBoundsV3_of_data hω he0 he1 hδ0 hδ1 ht0 ht1 hden hW)
    (X.hlBoundsV2_of_data F hreg hHL hP0 hP1 hA0 hA1 hA2 hA3) h8

/-- **Theorem 1 from the I6 pieces, LINK by construction, V3.** -/
theorem theorem1_of_I6pieces_linked_V3 {J : Type} [Fintype J] (F : I6Families J)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(X.link F).t0 ρ‖ ≤ X.T0)
    (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ (X.link F).e0s → ‖(X.link F).t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - F.adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (h8 : (X.link F).toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) :=
  (X.link F).theorem1_of_I6pieces_V3 F hγ0 hγ1 hω hrot he0 he1 hδ0 hδ1 ht0 ht1 hden hW hreg hHL
    rfl rfl rfl rfl rfl rfl h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.structBoundsV3_of_V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.step3V3
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem2V3
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1V3
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.structBoundsV3_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6pieces_V3
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6pieces_linked_V3
