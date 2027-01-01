import Erdos417.I6Structure
import Erdos417.LemmaSCut

/-!
# I6's bounds from named pieces (agent Chopper, 25 Dec 2026)

Continues `I6Structure.lean` (where `I6RepA` is PROVED for the data-built `TestData`).
* `E0_bound`, `E1_bound`, `structBoundsV2_of_data`: the δ-terms of `StructBoundsV2` are PROVED from
  the per-atom bounds `‖δ_{a,k}‖ ≤ e_k` (piece **DELTA**: paper C1–C3 = T1/21B Lemma 3.1 with Lemma Z,
  K = 2 union Lemma U2, Kubilius), leaving only the tail bounds `‖t_k‖ ≤ T_k` on `[0,1]` (piece **TAIL**:
  O2/C5 fixed-cut representation, O3b bottom truncation, C4 re-splits).
* `parity_affine`, `hlBoundsV2_of_data`: `HLBoundsV2` is PROVED from HL_∪ for each family (piece **HL**,
  the parity hypothesis) via `LemmaSCut.lemmaS`, once the parity terms ARE the measure integrals
  `Σ_j ∫ K_{j,k}^ρ d(N_j − H_j)` over `(a_j, b_j]` and the kernels are Lipschitz (piece **KREG**, I6(d)).
* `theorem1_of_I6pieces`: NO from DELTA + TAIL + HL + KREG + positivity + I8 (no `I6RepA`,
  `StructBoundsV2`, `HLBoundsV2` hypotheses any more).

## The named pieces and their status (paper references: DO_I6/I6_STATUS.md, I6_LEFT.md, GAPS2–6)
| piece | Lean form | paper | status |
|---|---|---|---|
| ROT | `S₁ = ω κ W`, `‖ω‖ = 1`, `γ₀ ≠ −1`, `1+γ₁ ≠ 0` | THEOREM_HL §5 (rotation by arg S₁); γ_k from C5 | `ω, κ` exist iff `S₁ ≠ 0` (numeric); γ_k part of O2 (OPEN) |
| DELTA | `‖δ_{a,k}‖ ≤ e_k`, δ f-free | C1 (21B Lemma 3.1 + Lemma Z), C2 (Lemma U2), C3 (Kubilius) | PROVED-EXT / PROVED on paper; Lean cores: `LemmaZReduction` (finite reduction of Lemma Z only) |
| TAIL | `‖t_k(ρ)‖ ≤ T_k` on [0,1] | split in `I6Tail.lean`: tc (C5/O2), ts (C4), td (b1'), tb (O3b) | tc OPEN (core); ts PROVED for t ≤ e^{u₀/2} (Lemma X), rest OPEN; td: S2 PROVED mod Selberg (Lean core `SieveCore`), allocation part OPEN; tb PROVED computer-assisted at Z = 3500 (Lemma TL + Lemma BC; `bc_tail_le` in Lean, used in `tail_bound_of_split`) |
| KREG | kernels continuous, Lipschitz on the boxes; finite measures; boxes ≥ δ | I6(d) (C¹ kernels) | paper |
| HL | HL_∪ per family on half-open intervals | THEOREM_HL §3 (HL_∪⁺) | HYPOTHESIS (parity barrier) |
| LINK | parity terms = the families' measure integrals; Adv = Lemma-S constants; the family list is complete | O1e (completeness), O1f | definitional, except O1e (OPEN / computation) |
| POS | `0 < W − e₀ S_w − Adv₀¹`, `0 < W` | — | numeric |
| I8 | `(★★_ε)` | — | numeric (CertI8*, model EVIDENCE) |
Lean cores NOT wired here: `MatchingM` (M2 uniqueness makes the atom split n = n_b n_c n_w well defined; the
atoms are abstract in `I6Data`), `LemmaSCore` (superseded by `LemmaSCut`, which IS used), `Rigidity`
(feeds the bound and the barrier results, not I6).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory
open scoped Topology

/-! ## 1. Parity: Lemma S for an affine family of kernels -/

/-- signed integral `∫_{(a,b]} G d(N − H)` -/
noncomputable def sInt (N H : Measure ℝ) (a b : ℝ) (G : ℝ → ℂ) : ℂ :=
  (∫ t in a..b, G t ∂N) - ∫ t in a..b, G t ∂H

theorem sInt_comb (N H : Measure ℝ) [IsFiniteMeasure N] [IsFiniteMeasure H] (a b : ℝ)
    (G1 G2 : ℝ → ℂ) (h1 : Continuous G1) (h2 : Continuous G2) (c d : ℂ) :
    c * sInt N H a b G1 + d * sInt N H a b G2 = sInt N H a b (fun t => c * G1 t + d * G2 t) := by
  have i1 : ∀ μ : Measure ℝ, IsFiniteMeasure μ → IntervalIntegrable (fun t => c * G1 t) μ a b :=
    fun μ _ => (continuous_const.mul h1).intervalIntegrable _ _
  have i2 : ∀ μ : Measure ℝ, IsFiniteMeasure μ → IntervalIntegrable (fun t => d * G2 t) μ a b :=
    fun μ _ => (continuous_const.mul h2).intervalIntegrable _ _
  unfold sInt
  beta_reduce
  rw [intervalIntegral.integral_add (i1 N inferInstance) (i2 N inferInstance),
    intervalIntegral.integral_add (i1 H inferInstance) (i2 H inferInstance),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Parity bound for an affine kernel `Ka − ρ Kb`** from HL_∪ and Lemma S. -/
theorem parity_affine (N H : Measure ℝ) [IsFiniteMeasure N] [IsFiniteMeasure H]
    (Ka Kb : ℝ → ℂ) (hKa : Continuous Ka) (hKb : Continuous Kb)
    (a b ε δ ρhat Mhat Mb : ℝ) (hδ : 0 < δ) (hL : δ ≤ b - a) (hε : 0 ≤ ε) (hMhat : 0 ≤ Mhat)
    (hMb : 0 ≤ Mb)
    (hLhat : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖(Ka s - ρhat * Kb s) - (Ka t - ρhat * Kb t)‖ ≤ Mhat * |s - t|)
    (hLb : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖Kb s - Kb t‖ ≤ Mb * |s - t|)
    (hHL : ∀ x y : ℝ, a ≤ x → y ≤ b → δ ≤ y - x →
      |N.real (Ioc x y) - H.real (Ioc x y)| ≤ ε * H.real (Ioc x y))
    (ρ : ℝ) :
    ‖sInt N H a b (fun t => Ka t - ρ * Kb t)‖ ≤
      (ε * (∫ t in a..b, ‖Ka t - ρhat * Kb t‖ ∂H) + 4 * (1 + ε) * δ * Mhat * H.real (Ioc a b)) +
      |ρ - ρhat| * (ε * (∫ t in a..b, ‖Kb t‖ ∂H) + 4 * (1 + ε) * δ * Mb * H.real (Ioc a b)) := by
  have hab : a ≤ b := by linarith
  have hr : 0 ≤ |ρ - ρhat| := abs_nonneg _
  have hG : Continuous (fun t => Ka t - (ρ : ℂ) * Kb t) := hKa.sub (continuous_const.mul hKb)
  have hGh : Continuous (fun t => Ka t - (ρhat : ℂ) * Kb t) := hKa.sub (continuous_const.mul hKb)
  have hdecomp : ∀ t, Ka t - (ρ : ℂ) * Kb t =
      (Ka t - ρhat * Kb t) - ((ρ - ρhat : ℝ) : ℂ) * Kb t := by
    intro t; push_cast; ring
  have hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖(Ka s - ρ * Kb s) - (Ka t - ρ * Kb t)‖ ≤
      (Mhat + |ρ - ρhat| * Mb) * |s - t| := by
    intro s hs t ht
    rw [hdecomp s, hdecomp t]
    have e : ((Ka s - ρhat * Kb s) - ((ρ - ρhat : ℝ) : ℂ) * Kb s) -
        ((Ka t - ρhat * Kb t) - ((ρ - ρhat : ℝ) : ℂ) * Kb t) =
        ((Ka s - ρhat * Kb s) - (Ka t - ρhat * Kb t)) - ((ρ - ρhat : ℝ) : ℂ) * (Kb s - Kb t) := by
      ring
    rw [e]
    have h2 : ‖((ρ - ρhat : ℝ) : ℂ) * (Kb s - Kb t)‖ ≤ |ρ - ρhat| * (Mb * |s - t|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hLb s hs t ht) hr
    have h3 := norm_sub_le ((Ka s - ρhat * Kb s) - (Ka t - ρhat * Kb t))
      (((ρ - ρhat : ℝ) : ℂ) * (Kb s - Kb t))
    have h4 := hLhat s hs t ht
    nlinarith
  have hS := Erdos417LemmaSCut.lemmaS (N := N) (H := H) _ hG a b ε δ (Mhat + |ρ - ρhat| * Mb) hδ hL
    hε (by positivity) hLip hHL
  have hJ : ∫ t in a..b, ‖Ka t - ρ * Kb t‖ ∂H ≤
      (∫ t in a..b, ‖Ka t - ρhat * Kb t‖ ∂H) + |ρ - ρhat| * ∫ t in a..b, ‖Kb t‖ ∂H := by
    have h1 : ∫ t in a..b, ‖Ka t - ρ * Kb t‖ ∂H ≤
        ∫ t in a..b, (‖Ka t - ρhat * Kb t‖ + |ρ - ρhat| * ‖Kb t‖) ∂H := by
      refine intervalIntegral.integral_mono_on hab (hG.norm.intervalIntegrable _ _)
        ((hGh.norm.add (continuous_const.mul hKb.norm)).intervalIntegrable _ _) ?_
      intro t _
      rw [hdecomp t]
      calc ‖(Ka t - ρhat * Kb t) - ((ρ - ρhat : ℝ) : ℂ) * Kb t‖
          ≤ ‖Ka t - ρhat * Kb t‖ + ‖((ρ - ρhat : ℝ) : ℂ) * Kb t‖ := norm_sub_le _ _
        _ = ‖Ka t - ρhat * Kb t‖ + |ρ - ρhat| * ‖Kb t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have iA : IntervalIntegrable (fun t => ‖Ka t - ρhat * Kb t‖) H a b :=
      hGh.norm.intervalIntegrable _ _
    have iB : IntervalIntegrable (fun t => |ρ - ρhat| * ‖Kb t‖) H a b :=
      (continuous_const.mul hKb.norm).intervalIntegrable _ _
    rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hHnn : 0 ≤ H.real (Ioc a b) := measureReal_nonneg
  have k1 := mul_le_mul_of_nonneg_left hJ hε
  unfold sInt
  nlinarith [hS, k1, hHnn]

/-! ## 2. Families of the parity terms -/

/-- The parity families: measures `N_j, H_j` on `(a_j, b_j]`, kernels `K_{j,k}(f₀;·)`, `K_{j,k}(1;·)`,
Lipschitz constants, the HL tolerance `ε` and the interval length `δ`. -/
structure I6Families (J : Type) [Fintype J] where
  Nm : J → Measure ℝ
  Hm : J → Measure ℝ
  a : J → ℝ
  b : J → ℝ
  K0f : J → ℝ → ℂ
  K01 : J → ℝ → ℂ
  K1f : J → ℝ → ℂ
  K11 : J → ℝ → ℂ
  M0hat : J → ℝ
  M01 : J → ℝ
  MLhat : J → ℝ
  MLb : J → ℝ
  ε : ℝ
  δ : ℝ

namespace I6Families

variable {J : Type} [Fintype J] (F : I6Families J)

/-- `L_j = ω⁻¹ K_{j,1} − κ K_{j,0}` (the deviation kernels), `f₀` and `1` parts -/
noncomputable def La (ω : ℂ) (κ : ℝ) (j : J) (t : ℝ) : ℂ := ω⁻¹ * F.K1f j t - κ * F.K0f j t
noncomputable def Lb (ω : ℂ) (κ : ℝ) (j : J) (t : ℝ) : ℂ := ω⁻¹ * F.K11 j t - κ * F.K01 j t

noncomputable def Par0 (ρ : ℝ) : ℂ :=
  ∑ j, sInt (F.Nm j) (F.Hm j) (F.a j) (F.b j) (fun t => F.K0f j t - ρ * F.K01 j t)
noncomputable def Par1 (ρ : ℝ) : ℂ :=
  ∑ j, sInt (F.Nm j) (F.Hm j) (F.a j) (F.b j) (fun t => F.K1f j t - ρ * F.K11 j t)

noncomputable def bnd (j : J) (G : ℝ → ℂ) (M : ℝ) : ℝ :=
  F.ε * (∫ t in F.a j..F.b j, ‖G t‖ ∂F.Hm j) +
    4 * (1 + F.ε) * F.δ * M * (F.Hm j).real (Ioc (F.a j) (F.b j))

noncomputable def adv0hat (ρhat : ℝ) : ℝ :=
  ∑ j, F.bnd j (fun t => F.K0f j t - ρhat * F.K01 j t) (F.M0hat j)
noncomputable def adv0one : ℝ := ∑ j, F.bnd j (F.K01 j) (F.M01 j)
noncomputable def advhat (ω : ℂ) (κ ρhat : ℝ) : ℝ :=
  ∑ j, F.bnd j (fun t => F.La ω κ j t - ρhat * F.Lb ω κ j t) (F.MLhat j)
noncomputable def advone (ω : ℂ) (κ : ℝ) : ℝ := ∑ j, F.bnd j (F.Lb ω κ j) (F.MLb j)

/-- Piece **KREG** (I6(d): kernels continuous and Lipschitz on the boxes; finite measures;
boxes at least `δ` long). -/
def Regular (ω : ℂ) (κ ρhat : ℝ) : Prop :=
  (∀ j, IsFiniteMeasure (F.Nm j) ∧ IsFiniteMeasure (F.Hm j)) ∧
  (∀ j, Continuous (F.K0f j) ∧ Continuous (F.K01 j) ∧ Continuous (F.K1f j) ∧ Continuous (F.K11 j)) ∧
  0 < F.δ ∧ (∀ j, F.δ ≤ F.b j - F.a j) ∧ 0 ≤ F.ε ∧
  (∀ j, 0 ≤ F.M0hat j ∧ 0 ≤ F.M01 j ∧ 0 ≤ F.MLhat j ∧ 0 ≤ F.MLb j) ∧
  (∀ j, ∀ s ∈ Icc (F.a j) (F.b j), ∀ t ∈ Icc (F.a j) (F.b j),
    ‖(F.K0f j s - ρhat * F.K01 j s) - (F.K0f j t - ρhat * F.K01 j t)‖ ≤ F.M0hat j * |s - t| ∧
    ‖F.K01 j s - F.K01 j t‖ ≤ F.M01 j * |s - t| ∧
    ‖(F.La ω κ j s - ρhat * F.Lb ω κ j s) - (F.La ω κ j t - ρhat * F.Lb ω κ j t)‖ ≤
      F.MLhat j * |s - t| ∧
    ‖F.Lb ω κ j s - F.Lb ω κ j t‖ ≤ F.MLb j * |s - t|)

/-- Piece **HL** (the parity hypothesis HL_∪ on half-open intervals, family by family). -/
def HL : Prop :=
  ∀ j, ∀ x y : ℝ, F.a j ≤ x → y ≤ F.b j → F.δ ≤ y - x →
    |(F.Nm j).real (Ioc x y) - (F.Hm j).real (Ioc x y)| ≤ F.ε * (F.Hm j).real (Ioc x y)

theorem bnd_nonneg {ω : ℂ} {κ ρhat : ℝ} (hreg : F.Regular ω κ ρhat) (j : J) (G : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M) :
    0 ≤ F.bnd j G M := by
  obtain ⟨-, -, hδ, hL, hε, -, -⟩ := hreg
  have hab : F.a j ≤ F.b j := by linarith [hL j]
  unfold bnd
  have h1 : 0 ≤ ∫ t in F.a j..F.b j, ‖G t‖ ∂F.Hm j :=
    intervalIntegral.integral_nonneg hab fun u _ => norm_nonneg _
  have h2 : 0 ≤ (F.Hm j).real (Ioc (F.a j) (F.b j)) := measureReal_nonneg
  positivity

end I6Families

/-! ## 3. Bounds for the data-built `TestData` -/

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

theorem E0_bound (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (ρ : ℝ) :
    ‖X.E0 ρ‖ ≤ X.e0 * (X.SA0 + |ρ - X.ρhat| * X.Sw) := by
  unfold E0 SA0 Sw
  calc ‖∑ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * X.del0 i‖
      ≤ ∑ i, ‖(((X.f i - ρ) * X.w i : ℝ) : ℂ) * X.del0 i‖ := norm_sum_le _ _
    _ ≤ ∑ i, X.e0 * (|X.w i| * |X.f i - X.ρhat| + |ρ - X.ρhat| * |X.w i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h1 : |X.f i - ρ| ≤ |X.f i - X.ρhat| + |ρ - X.ρhat| := by
          have := abs_sub_le (X.f i) X.ρhat ρ
          rwa [abs_sub_comm X.ρhat ρ] at this
        have k1 : |X.f i - ρ| * |X.w i| ≤ (|X.f i - X.ρhat| + |ρ - X.ρhat|) * |X.w i| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have k2 : |X.f i - ρ| * |X.w i| * ‖X.del0 i‖ ≤
            ((|X.f i - X.ρhat| + |ρ - X.ρhat|) * |X.w i|) * X.e0 :=
          mul_le_mul k1 (hδ0 i) (norm_nonneg _) (by positivity)
        linarith
    _ = X.e0 * ((∑ i, |X.w i| * |X.f i - X.ρhat|) + |ρ - X.ρhat| * ∑ i, |X.w i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem E1_bound (hω : ‖X.ω‖ = 1) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1) (ρ : ℝ) :
    ‖X.E1 ρ‖ ≤ X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + |ρ - X.ρhat| * ∑ i, ‖X.z i‖) := by
  unfold E1
  rw [norm_mul, norm_inv, hω, inv_one, one_mul]
  calc ‖∑ i, ((X.f i - ρ : ℝ) : ℂ) * X.z i * X.del1 i‖
      ≤ ∑ i, ‖((X.f i - ρ : ℝ) : ℂ) * X.z i * X.del1 i‖ := norm_sum_le _ _
    _ ≤ ∑ i, X.e1 * (‖X.z i‖ * |X.f i - X.ρhat| + |ρ - X.ρhat| * ‖X.z i‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |X.f i - ρ| ≤ |X.f i - X.ρhat| + |ρ - X.ρhat| := by
          have := abs_sub_le (X.f i) X.ρhat ρ
          rwa [abs_sub_comm X.ρhat ρ] at this
        have k1 : |X.f i - ρ| * ‖X.z i‖ ≤ (|X.f i - X.ρhat| + |ρ - X.ρhat|) * ‖X.z i‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        have k2 : |X.f i - ρ| * ‖X.z i‖ * ‖X.del1 i‖ ≤
            ((|X.f i - X.ρhat| + |ρ - X.ρhat|) * ‖X.z i‖) * X.e1 :=
          mul_le_mul k1 (hδ1 i) (norm_nonneg _) (by positivity)
        linarith
    _ = X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + |ρ - X.ρhat| * ∑ i, ‖X.z i‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem e0_toTestData : X.toTestData.e₀ = X.e0s := rfl

/-- **StructBoundsV2 from the pieces DELTA (per-atom δ bounds) and TAIL (tail bounds on `[0,1]`).** -/
theorem structBoundsV2_of_data (hω : ‖X.ω‖ = 1) (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W) :
    X.toTestData.StructBoundsV2 := by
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

/-- **HLBoundsV2 from the pieces HL and KREG** (via Lemma S), when the parity terms of the data are the
families' measure integrals and the Adv constants are the families' Lemma-S bounds. -/
theorem hlBoundsV2_of_data {J : Type} [Fintype J] (F : I6Families J)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ) :
    X.toTestData.HLBoundsV2 := by
  obtain ⟨hfin, hcont, hδ, hL, hε, hM, hLip⟩ := hreg
  have hreg' : F.Regular X.ω X.κ X.ρhat := ⟨hfin, hcont, hδ, hL, hε, hM, hLip⟩
  -- per-family bounds
  have fam : ∀ j (Ka Kb : ℝ → ℂ), Continuous Ka → Continuous Kb → ∀ Mhat Mb : ℝ, 0 ≤ Mhat → 0 ≤ Mb →
      (∀ s ∈ Icc (F.a j) (F.b j), ∀ t ∈ Icc (F.a j) (F.b j),
        ‖(Ka s - X.ρhat * Kb s) - (Ka t - X.ρhat * Kb t)‖ ≤ Mhat * |s - t|) →
      (∀ s ∈ Icc (F.a j) (F.b j), ∀ t ∈ Icc (F.a j) (F.b j), ‖Kb s - Kb t‖ ≤ Mb * |s - t|) →
      ∀ ρ : ℝ, ‖sInt (F.Nm j) (F.Hm j) (F.a j) (F.b j) (fun t => Ka t - ρ * Kb t)‖ ≤
        F.bnd j (fun t => Ka t - X.ρhat * Kb t) Mhat + |ρ - X.ρhat| * F.bnd j Kb Mb := by
    intro j Ka Kb hKa hKb Mhat Mb hMh hMb h1 h2 ρ
    haveI := (hfin j).1
    haveI := (hfin j).2
    exact parity_affine (F.Nm j) (F.Hm j) Ka Kb hKa hKb (F.a j) (F.b j) F.ε F.δ X.ρhat Mhat Mb hδ (hL j)
      hε hMh hMb h1 h2 (hHL j) ρ
  have sumb : ∀ (r : ℝ) (g h : J → ℝ) (G : J → ℂ), (∀ j, ‖G j‖ ≤ g j + r * h j) →
      ‖∑ j, G j‖ ≤ (∑ j, g j) + r * ∑ j, h j := by
    intro r g h G hG
    calc ‖∑ j, G j‖ ≤ ∑ j, ‖G j‖ := norm_sum_le _ _
      _ ≤ ∑ j, (g j + r * h j) := Finset.sum_le_sum fun j _ => hG j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro ρ _
    show ‖X.Par0 ρ‖ ≤ X.Adv0hat + |ρ - X.ρhat| * X.Adv0one
    rw [hP0, hA0, hA1]
    unfold I6Families.Par0 I6Families.adv0hat I6Families.adv0one
    exact sumb _ _ _ _ fun j => fam j (F.K0f j) (F.K01 j) (hcont j).1 (hcont j).2.1 _ _ (hM j).1 (hM j).2.1
      (fun s hs t ht => (hLip j s hs t ht).1) (fun s hs t ht => (hLip j s hs t ht).2.1) ρ
  · intro ρ _
    -- Λ(ρ) = Σ_j ∫ (La − ρ Lb) d(N_j − H_j)
    have hLam : X.toTestData.Lam ρ = ∑ j, sInt (F.Nm j) (F.Hm j) (F.a j) (F.b j)
        (fun t => F.La X.ω X.κ j t - ρ * F.Lb X.ω X.κ j t) := by
      show X.Par1r ρ - (X.κ : ℂ) * X.Par0 ρ = _
      unfold Par1r
      rw [hP0, hP1]
      unfold I6Families.Par0 I6Families.Par1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      haveI := (hfin j).1
      haveI := (hfin j).2
      have hc1 : Continuous (fun t => F.K1f j t - ρ * F.K11 j t) :=
        (hcont j).2.2.1.sub (continuous_const.mul (hcont j).2.2.2)
      have hc0 : Continuous (fun t => F.K0f j t - ρ * F.K01 j t) :=
        (hcont j).1.sub (continuous_const.mul (hcont j).2.1)
      rw [sub_eq_add_neg, ← neg_mul, sInt_comb _ _ _ _ _ _ hc1 hc0]
      congr 1
      funext t
      unfold I6Families.La I6Families.Lb
      ring
    show ‖X.toTestData.Lam ρ‖ ≤ X.Advhat + |ρ - X.ρhat| * X.Advone
    rw [hLam, hA2, hA3]
    unfold I6Families.advhat I6Families.advone
    have cLa : ∀ j, Continuous (F.La X.ω X.κ j) := fun j =>
      (continuous_const.mul (hcont j).2.2.1).sub (continuous_const.mul (hcont j).1)
    have cLb : ∀ j, Continuous (F.Lb X.ω X.κ j) := fun j =>
      (continuous_const.mul (hcont j).2.2.2).sub (continuous_const.mul (hcont j).2.1)
    exact sumb _ _ _ _ fun j => fam j _ _ (cLa j) (cLb j) _ _ (hM j).2.2.1 (hM j).2.2.2
      (fun s hs t ht => (hLip j s hs t ht).2.2.1) (fun s hs t ht => (hLip j s hs t ht).2.2.2) ρ
  · show 0 ≤ X.Advone
    rw [hA3]
    exact Finset.sum_nonneg fun j _ => F.bnd_nonneg hreg' j _ _ (hM j).2.2.2

/-- **Theorem 1 from the named I6 pieces.** No `I6RepA`, `StructBoundsV2` or `HLBoundsV2`
hypothesis: they are PROVED from
ROT (`S₁ = ω κ W`, `‖ω‖ = 1`, `γ₀ ≠ −1`, `1 + γ₁ ≠ 0`), DELTA (`‖δ_{a,k}‖ ≤ e_k`), TAIL (`‖t_k‖ ≤ T_k`
on `[0,1]`), KREG, HL, the parity link (the parity terms are the families' integrals) and positivity.
I8 remains the numeric hypothesis. -/
theorem theorem1_of_I6pieces {J : Type} [Fintype J] (F : I6Families J)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ)
    (h8 : X.toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hω0 : X.ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  have hg1 : (1 + X.γ₁) * X.ω ≠ 0 := mul_ne_zero hγ1 hω0
  exact X.toTestData.theorem1A (X.i6RepA_of_data hγ0 hg1 hrot)
    (X.structBoundsV2_of_data hω he0 he1 hδ0 hδ1 ht0 ht1 hden hW)
    (X.hlBoundsV2_of_data F hreg hHL hP0 hP1 hA0 hA1 hA2 hA3) h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.parity_affine
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.E0_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.E1_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.structBoundsV2_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.hlBoundsV2_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6pieces
