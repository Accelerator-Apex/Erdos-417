import Erdos417.I6Link
import Erdos417.I6TD_Alloc
import Erdos417.TailKS_Shift
import Erdos417.TailKS_NumA
import Erdos417.TailBoundBCNum
import Erdos417.CertI8S_bootlo
import Erdos417.I6TS_Bound
import Erdos417.I6SL_ShiftLaw

/-!
# Final wiring of Theorem 1 (helper BD-72, 26 Dec 2026)

`theorem1_final`: Erdős #417 "no limit" (`¬ RConst ∧ ¬ ∃ L, V/V' → L`) from
* **(a) HL**: `F.HL` for the parity families `F = C.toFamilies …` (HL_∪⁺, the parity hypothesis);
* **(b) O2**: `O2Input`: the fixed-cut representation error `tc_k = t_k − ts_k − td_k − tb_k` (DEFINED as what is
  left of the tail after the three other sources) is bounded by `Tc_k` on `[0,1]`, and `γ₀ ≠ −1`, `1 + γ₁ ≠ 0`;
* **(c)** the named inputs below, each a `Prop` with its status in the docstring.

What this file DISCHARGES in Lean (no hypothesis left for it):
* **ROT** (`S₁ = ωκW`, `‖ω‖ = 1`): by construction (`I6Data.rotT`: `ω = S₁/‖S₁‖`, `κ = ‖S₁‖/W`); `S₁ ≠ 0` is DERIVED
  from the certificate's lower bound `‖D ρ̂‖ ≥ cNormD > 0`.
* **LINK**: by construction (`I6Data.link`, I6Link.lean).
* **KREG**: for Lemma-4 atom configurations (`lemma4Configs`: `X_k^q = c_k^q Ξ_k(σ_q(u))`), from the sharp
  Lipschitz bound `atom_lipschitz_sharp` (I6Lip_Sharp) and `regular_toFamilies` (KernelReg).
* **POS**: `0 < W`, `0 < W − e₀S_w − Adv₀¹`, `0 ≤ T₀`, `0 ≤ B₀SA₀ + Adv₀hat + T₀`: derived from the certificate constants.
* **I8 arithmetic**: the scalar inequality (★★_ε) for the worst CertI8S scenario (`ScenCB23_h16_bootlo`, lhs/rhs 0.9822)
  with explicit ROOMS for the tails beyond tb (`roomT0 = 5·10⁻⁴`, `roomT1 = 4·10⁻¹⁰`) and for the δ-terms
  (`roomStr = 10⁻¹¹`, `roomB = 10⁻⁶`): `arith_room`, by `norm_num`.
* **ts** (re-splits): `Erdos417TS.ts_bound_h016` (I6TS_Bound) from `TSData.Valid`.
* **td** (deep collisions): `td_bound_of_boxes` (I6TD_Alloc) from `TDData.Valid`.
* **tb** (bottom truncation): Lemma TL with the shifted kernels (`TailKS_Shift.hT_of_sup`, `TailFM_Link.tl_k1_factM`),
  `X₀ ≤ 0.8481` from `NumA` (`X0_le_8481`), the Lemma BC value `R_3500(10¹³) ≤ 0.00249` (`bc_3500_1e13`), the soft-wall
  factor: `tb₀ ≤ sf·r·X₀ = cT0`, `tb₁ ≤ sf·r·(Ŝ₁ + P₁/20) = cT1` (exactly the certificate's tail constants).
* **DELTA, C2′** (`delta_of_shiftlaw`): a δ defined as a ratio of union weights `PW t / PW t' − 1` obeys
  `|δ| ≤ e^{ΣD} − 1` (21B Lemma 5.2, `lemma52_concrete`, I6SL_ShiftLaw). The per-atom δ bound itself stays an input.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory Real
open scoped Topology

namespace I6Data

variable {ι : Type} [Fintype ι]

/-- `X` rotated by `arg S₁` (`ω = S₁/‖S₁‖`, `κ = ‖S₁‖/W`) and with tail constants `T₀, T₁`. -/
noncomputable def rotT (X : I6Data ι) (T0 T1 : ℝ) : I6Data ι :=
  { X with ω := X.S1 / ((‖X.S1‖ : ℝ) : ℂ), κ := ‖X.S1‖ / X.W, T0 := T0, T1 := T1 }

variable (X : I6Data ι) (T0 T1 : ℝ)

theorem rotT_S1 : (X.rotT T0 T1).S1 = X.S1 := rfl
theorem rotT_W : (X.rotT T0 T1).W = X.W := rfl
theorem rotT_T0 : (X.rotT T0 T1).T0 = T0 := rfl
theorem rotT_T1 : (X.rotT T0 T1).T1 = T1 := rfl

theorem rotT_norm (hS : X.S1 ≠ 0) : ‖(X.rotT T0 T1).ω‖ = 1 := by
  show ‖X.S1 / ((‖X.S1‖ : ℝ) : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr hS)

theorem rotT_rot (hS : X.S1 ≠ 0) (hW : X.W ≠ 0) :
    (X.rotT T0 T1).S1 = (X.rotT T0 T1).ω * (((X.rotT T0 T1).κ * (X.rotT T0 T1).W : ℝ) : ℂ) := by
  show X.S1 = X.S1 / ((‖X.S1‖ : ℝ) : ℂ) * (((‖X.S1‖ / X.W) * X.W : ℝ) : ℂ)
  have hn : ((‖X.S1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hS
  rw [div_mul_cancel₀ _ hW, div_mul_cancel₀ _ hn]

/-- If `S₁ = 0` the rotated `D` vanishes (so a positive lower bound on `‖D ρ̂‖` forces `S₁ ≠ 0`). -/
theorem rotT_D_zero (hS : X.S1 = 0) (ρ : ℝ) : (X.rotT T0 T1).D ρ = 0 := by
  show (X.S1 / ((‖X.S1‖ : ℝ) : ℂ))⁻¹ * _ = 0
  rw [hS]; simp

end I6Data

/-! ## 2. KREG for Lemma-4 atom configurations -/

open Erdos417.I6Lip in
/-- Lemma-4 atom configurations: `X₀^q(u) = c₀^q Ξ₀(σ_q(u))`, `X₁^q(u) = c₁^q Ξ₁(σ_q(u))`, Lipschitz constants the sharp
ones of `atom_lipschitz_sharp` (`M = ‖c‖ D λ e^{λt − b + λ/2} Ξ₀(s+1)`, `σ_q([a_j, b_j]) ⊆ [s, t]`, `|σ_q'| ≤ D`). -/
noncomputable def lemma4Configs {J P : Type} [Fintype J] [Fintype P] (fam : P → J) (φ : P → ℝ) (c0 c1 : P → ℂ)
    (bb lam : P → ℝ) (σ : P → ℝ → ℝ) (Dσ s t : P → ℝ) : I6Configs J P where
  fam := fam
  φ := φ
  X0 q u := c0 q * Xi (bb q) (lam q) 0 (σ q u)
  X1 q u := c1 q * Xi (bb q) (lam q) 1 (σ q u)
  M0 q := ‖c0 q‖ * Dσ q * lam q * Real.exp (lam q * t q - bb q + lam q / 2) * Xi0R (bb q) (lam q) (s q + 1)
  M1 q := ‖c1 q‖ * Dσ q * lam q * Real.exp (lam q * t q - bb q + lam q / 2) * Xi0R (bb q) (lam q) (s q + 1)

/-- **Input (c1), KREG data** (paper: I6(d); the depth maps of the Lemma-4 atoms). For every configuration `q`:
`λ_q > 0`, `σ_q` differentiable, `|σ_q'| ≤ D_q` and `σ_q ∈ [s_q, t_q]` on its family's box. Status: properties of the
explicit depth maps (PROVED on paper; checkable per configuration). -/
structure Lemma4Valid {J P : Type} (fam : P → J) (lam : P → ℝ) (σ : P → ℝ → ℝ) (Dσ s t : P → ℝ)
    (a b : J → ℝ) : Prop where
  hlam : ∀ q, 0 < lam q
  hσd : ∀ q, Differentiable ℝ (σ q)
  hD : ∀ q, ∀ u ∈ Icc (a (fam q)) (b (fam q)), |deriv (σ q) u| ≤ Dσ q
  hmem : ∀ q, ∀ u ∈ Icc (a (fam q)) (b (fam q)), σ q u ∈ Icc (s q) (t q)

/-- **Input (c2), family setup** (THEOREM_HL §3): finite measures `N_j, H_j`, box length `δ > 0`, `δ ≤ b_j − a_j`,
`ε ≥ 0`. Status: by construction of the families. -/
structure FamValid {J : Type} (Nm Hm : J → Measure ℝ) (a b : J → ℝ) (ε δ : ℝ) : Prop where
  hfin : ∀ j, IsFiniteMeasure (Nm j) ∧ IsFiniteMeasure (Hm j)
  hδ : 0 < δ
  hL : ∀ j, δ ≤ b j - a j
  hε : 0 ≤ ε

open Erdos417.I6Lip in
/-- **KREG PROVED** for Lemma-4 atom configurations. -/
theorem regular_lemma4 {J P : Type} [Fintype J] [Fintype P] [DecidableEq J] (fam : P → J) (φ : P → ℝ)
    (c0 c1 : P → ℂ) (bb lam : P → ℝ) (σ : P → ℝ → ℝ) (Dσ s t : P → ℝ)
    (Nm Hm : J → Measure ℝ) (a b : J → ℝ) (ε δ : ℝ) (ω : ℂ) (κ ρhat : ℝ) (hω : ‖ω‖ = 1)
    (hK : Lemma4Valid fam lam σ Dσ s t a b) (hF : FamValid Nm Hm a b ε δ) :
    ((lemma4Configs fam φ c0 c1 bb lam σ Dσ s t).toFamilies Nm Hm a b ε δ κ ρhat).Regular ω κ ρhat := by
  have hD0 : ∀ q, 0 ≤ Dσ q := fun q =>
    (abs_nonneg _).trans (hK.hD q (a (fam q)) ⟨le_rfl, by linarith [hF.hL (fam q), hF.hδ]⟩)
  refine (lemma4Configs fam φ c0 c1 bb lam σ Dσ s t).regular_toFamilies Nm Hm a b ε δ ω κ ρhat hω hF.hfin
    hF.hδ hF.hL hF.hε (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_)
  · exact continuous_const.mul ((differentiable_Xi _ _ (hK.hlam q) 0).continuous.comp (hK.hσd q).continuous)
  · exact continuous_const.mul ((differentiable_Xi _ _ (hK.hlam q) 1).continuous.comp (hK.hσd q).continuous)
  · have := Xi0R_nonneg (bb q) (lam q) (hK.hlam q) (s q + 1)
    have := hK.hlam q; have := hD0 q
    show 0 ≤ ‖c0 q‖ * Dσ q * lam q * Real.exp _ * _
    positivity
  · have := Xi0R_nonneg (bb q) (lam q) (hK.hlam q) (s q + 1)
    have := hK.hlam q; have := hD0 q
    show 0 ≤ ‖c1 q‖ * Dσ q * lam q * Real.exp _ * _
    positivity
  · exact atom_lipschitz_sharp (bb q) (lam q) (hK.hlam q) 0 (c0 q) (σ q) _ _ (Dσ q) (s q) (t q)
      (fun u _ => (hK.hσd q) u) (hK.hD q) (hK.hmem q)
  · exact atom_lipschitz_sharp (bb q) (lam q) (hK.hlam q) 1 (c1 q) (σ q) _ _ (Dσ q) (s q) (t q)
      (fun u _ => (hK.hσd q) u) (hK.hD q) (hK.hmem q)

/-! ## 3. tb: Lemma TL with the shifted kernels, NumA, Lemma BC -/

section TB

open Erdos417.I6Lip Erdos417.TailKS Erdos417.I6Lip.TailKSNum

lemma gamC_pos : 0 < gamC := by unfold gamC; norm_num

/-- Data of the omitted bottom atoms (Lemma TL, O3b): positions `v₀`, masses `a`, values `f`, HL deletion weights
`q ∘ dep`, the `k = 1` HL error terms `e`, the omitted bottom values `V`, the soft-wall factor `sf`, and the
kernel parameters `ρ, a₁, u_c, v_min` (kernel constants `b = bC`, `λ = lamC`, `γ = gamC` of TailKS_NumA). -/
structure TLData (ι' : Type) where
  rho : ℝ
  a1 : ℝ
  uc : ℝ
  vmin : ℝ
  v0 : ι' → ℝ
  a : ι' → ℝ
  f : ι' → ℝ
  d : ι' → ℝ
  q : ι' → ℝ → ℝ
  dep : ι' → ℝ → ℝ
  e : ι' → ℂ
  V : Finset ℕ
  sf : ℝ

namespace TLData

variable {ι' : Type} (T : TLData ι')

/-- The bottom-truncation tail `tb_k(ρ) = Σ'_i a_i (f_i − ρ) (∫_{w ≥ w_c} (1 − q_i(dep_i w)) K_{v_i,k}(w) dw − e_i)`. -/
noncomputable def tb (k : ℤ) (e : ι' → ℂ) (ρ : ℝ) : ℂ :=
  ∑' i, ((T.a i * (T.f i - ρ) : ℝ) : ℂ) *
    ((∫ w in Ici (T.uc - T.a1 * T.v0 i),
      ((1 - T.q i (T.dep i w) : ℝ) : ℂ) * Kk bC lamC gamC (sigV lamC gamC T.rho (T.v0 i)) k w) - e i)

/-- **Input (c3), Lemma TL data** (DO_I6 O3b; TailBound, TailFM_Link). Status of each field:
`hρ, hvmin, ha1, hv, hwc, hsf`: numeric facts about the explicit model parameters (computed);
`ha, hf, hdep, hdd, hq, hq0, hq1, hsum`: structure of the atoms and HL deletion weights (PROVED on paper);
`hV`: the omitted values are Z-smooth, `Z = 3500` (by construction);
`hmass`: Lemma TL's mass statement, the omitted atoms' mass is `≤ sf · Σ_{v ∈ V, v > 10¹³} 1/v` (PROVED on paper);
`hσ0`: `σ* ≥ 11/40` (computed: `σ* = 0.27505658…`);
`hS1`: `sup_{σ ≥ σ*} ‖Ξ₁(σ)‖ ≤ Ŝ₁ = 299/250000000` (computed, NOT in Lean);
`he`: `‖e_i‖ ≤ δ_T P₁`, `δ_T = 1/20`, `P₁ = 1789/10⁸` (HL_∪⁺ on paper, `P1_reduction` in Lean, numeric `P₁` computed). -/
structure Valid : Prop where
  hρ : 0 < T.rho
  hvmin : 0 < T.vmin
  ha1 : T.a1 ≤ 1 / T.rho
  hv : ∀ i, T.v0 i ∈ Icc T.vmin T.uc
  hwc : ∀ i, 0 ≤ T.uc - T.a1 * T.v0 i
  ha : ∀ i, 0 ≤ T.a i
  hf : ∀ i, T.f i ∈ Icc (0 : ℝ) 1
  hdep : ∀ i, MonotoneOn (T.dep i) (Ici (T.uc - T.a1 * T.v0 i))
  hdd : ∀ i, ∀ w ∈ Ici (T.uc - T.a1 * T.v0 i), T.d i ≤ T.dep i w
  hq : ∀ i, AntitoneOn (T.q i) (Ici (T.d i))
  hq0 : ∀ i, ∀ w ∈ Ici (T.uc - T.a1 * T.v0 i), 0 ≤ T.q i (T.dep i w)
  hq1 : ∀ i, ∀ w ∈ Ici (T.uc - T.a1 * T.v0 i), T.q i (T.dep i w) ≤ 1
  hsum : Summable T.a
  hV : ∀ v ∈ T.V, v ∈ Erdos417.BC.VZ 3500
  hsf0 : 0 ≤ T.sf
  hsf : T.sf ≤ 502737 / 500000
  hmass : ∀ s : Finset ι', ∑ i ∈ s, T.a i ≤ T.sf * ∑ v ∈ T.V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v
  hσ0 : 11 / 40 ≤ sigStar lamC gamC T.rho T.a1 T.uc T.vmin
  hS1 : ∀ σ, sigStar lamC gamC T.rho T.a1 T.uc T.vmin ≤ σ → ‖Xi bC lamC 1 σ‖ ≤ 299 / 250000000
  he : ∀ i, ‖T.e i‖ ≤ 1 / 20 * (1789 / 100000000)

end TLData

open Erdos417.Tail Erdos417.Tail.BCData Erdos417.BC Finset Classical in
/-- **Input (c4), Lemma BC bucket data** (the four count hypotheses of `bc_3500_1e13`: bucket masses of `V_1000`
(exact enumeration to 10¹³), `R_1000(10¹³) ≤ R1`, Gonk's W2 bounds, the Euler product). Status: computed (not
replayed in Lean); the final bucket sum `num_check` IS checked in Lean by `decide`. -/
def BCData : Prop :=
  (∀ M k, k < cs.length →
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ 1000})).filter (fun u => kapG cs u = k),
        (1 : ℝ) / u ≤ (SI.getD k 0 : ℝ) / 2 ^ 56) ∧
  (∀ M,
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ 1000})).filter
        (fun u => kapG cs u = cs.length), (1 : ℝ) / u ≤ (R1num : ℝ) / R1den) ∧
  (∀ M k, k < cs.length →
      ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | 1000 < p ∧ p ≤ 3500})).filter
        (fun w => 10 ^ 13 < cs.getD k 0 * w), (1 : ℝ) / w ≤ (WI.getD k 0 : ℝ) / 2 ^ 60) ∧
  (∀ M, ∑ w ∈ (range (M + 1)).filter (fun w => w ∈ VS {p | 1000 < p ∧ p ≤ 3500}),
        (1 : ℝ) / w ≤ (E2num : ℝ) / E2den)

namespace TLData

variable {ι' : Type} (T : TLData ι')

/-- The mass `r = sf · Σ_{v > 10¹³} 1/v ≤ sf₁₆ · 0.00249`. -/
theorem mass_le (hT : T.Valid) (hBC : BCData) :
    ∀ s : Finset ι', ∑ i ∈ s, T.a i ≤ 502737 / 500000 * (249 / 100000) := by
  intro s
  obtain ⟨h1, h2, h3, h4⟩ := hBC
  have hbc := Erdos417.Tail.bc_3500_1e13 h1 h2 h3 h4 T.V hT.hV
  have hnn : 0 ≤ ∑ v ∈ T.V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v :=
    Finset.sum_nonneg fun v _ => by positivity
  calc ∑ i ∈ s, T.a i ≤ T.sf * ∑ v ∈ T.V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v := hT.hmass s
    _ ≤ 502737 / 500000 * (249 / 100000) := mul_le_mul hT.hsf hbc hnn (by norm_num)

/-- **tb at `k = 0`** (PROVED from the inputs): `‖tb₀(ρ)‖ ≤ sf₁₆ · 0.00249 · 0.8481 = cT0`. -/
theorem tb0_bound (hT : T.Valid) (hBC : BCData) (hNumA : NumA) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖T.tb 0 (fun _ => 0) ρ‖ ≤
      502737 / 500000 * (249 / 100000) * (8481 / 10000 + 0 * 0) := by
  intro ρ hρ
  have hS : ∀ σ, sigStar lamC gamC T.rho T.a1 T.uc T.vmin ≤ σ → ‖Xi bC lamC 0 σ‖ ≤ 8481 / 10000 :=
    fun σ hσ => (norm_Xi_le_Xi0 bC lamC lamC_pos 0 σ).trans (X0_le_8481 hNumA σ (hT.hσ0.trans hσ))
  exact Erdos417.TailFMLink.tl_k1_factM T.a T.f (fun i => Kk bC lamC gamC (sigV lamC gamC T.rho (T.v0 i)) 0)
    T.q T.dep (fun i => T.uc - T.a1 * T.v0 i) T.d (fun _ => 0) (8481 / 10000) 0 0 _ ρ hT.ha hT.hf
    (fun i => integrableOn_Kk lamC_pos gamC_pos _ 0 (hT.hwc i)) hT.hdep hT.hdd hT.hq hT.hq0 hT.hq1
    (fun i => hT_of_sup lamC_pos gamC_pos 0 hT.hρ hT.hvmin hT.ha1 hS (hT.hv i) (hT.hwc i))
    (fun _ => by simp) (by norm_num) (by norm_num) hT.hsum (T.mass_le hT hBC) hρ

/-- **tb at `k = 1`** (PROVED from the inputs): `‖tb₁(ρ)‖ ≤ sf₁₆ · 0.00249 · (Ŝ₁ + P₁/20) = cT1`. -/
theorem tb1_bound (hT : T.Valid) (hBC : BCData) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖T.tb 1 T.e ρ‖ ≤
      502737 / 500000 * (249 / 100000) * (299 / 250000000 + 1 / 20 * (1789 / 100000000)) := by
  intro ρ hρ
  exact tl_k1_kernels lamC_pos gamC_pos hT.hρ hT.hvmin hT.ha1 T.v0 hT.hv hT.hwc T.a T.f T.q T.dep T.d T.e
    (299 / 250000000) (1789 / 100000000) (1 / 20) _ ρ hT.ha hT.hf hT.hdep hT.hdd hT.hq hT.hq0 hT.hq1 hT.hS1
    hT.he (by norm_num) hT.hsum (T.mass_le hT hBC) hρ

end TLData

end TB

/-! ## 4. I8 with rooms (worst CertI8S scenario `ScenCB23_h16_bootlo`) -/

namespace I8Room

open TestData.ScenCB23_h16_bootlo

/-- room for the `k = 0` tail beyond tb (tc₀ + ts₀ + td₀) -/
def roomT0 : ℚ := 5 / 10 ^ 4
/-- room for the `k = 1` tail beyond tb (tc₁ + ts₁ + td₁) -/
def roomT1 : ℚ := 4 / 10 ^ 10
/-- room for each δ-structure term `Str₁`, `Str₀` -/
def roomStr : ℚ := 1 / 10 ^ 11
/-- room for `e₀ SA₀` and `e₀ S_w` -/
def roomB : ℚ := 1 / 10 ^ 6

/-- (★★_ε) for `ScenCB23_h16_bootlo` with the rooms, exactly over `ℚ`. -/
theorem arith_room :
    roomStr + roomStr + cAdvhat + ((roomB + cAdv0hat + (cT0 + roomT0)) / (cW - roomB - cAdv0one)) * cAdvone
      + (cT1 + roomT1) + cKappa * (cT0 + roomT0) < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - roomB - cAdv0one := by
  unfold roomT0 roomT1 roomStr roomB cAdvhat cAdv0hat cT0 cW cAdv0one cAdvone cT1 cKappa cNormD
  norm_num

theorem cT0_eq : (cT0 : ℝ) = 502737 / 500000 * (249 / 100000) * (8481 / 10000 + 0 * 0) := by
  unfold cT0; norm_num

theorem cT1_eq : (cT1 : ℝ) = 502737 / 500000 * (249 / 100000) * (299 / 250000000 + 1 / 20 * (1789 / 100000000)) := by
  unfold cT1; norm_num

theorem cNormD_pos : (0 : ℝ) < cNormD := by unfold cNormD; norm_num
theorem cW_pos : (0 : ℝ) < cW := by unfold cW; norm_num

/-- **I8 with rooms.** -/
theorem i8_room (d : TestData)
    (h1 : d.Str₁ ≤ (roomStr : ℝ)) (h2 : d.Str₀ ≤ (roomStr : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + roomT1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + roomT0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (roomB : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (roomB : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hq, hq4, hq9⟩ := arith_room
  have hfin : (roomStr : ℝ) + roomStr + cAdvhat
      + (((roomB : ℝ) + cAdv0hat + ((cT0 : ℝ) + roomT0)) / ((cW : ℝ) - roomB - cAdv0one)) * cAdvone
      + ((cT1 : ℝ) + roomT1) + cKappa * ((cT0 : ℝ) + roomT0) < cNormD := by exact_mod_cast hq
  have hden : (0 : ℝ) < (cW : ℝ) - roomB - cAdv0one := by exact_mod_cast hq9
  exact TestData.i8_of_consts d roomStr roomStr cAdvhat cAdvone ((cT1 : ℝ) + roomT1) cKappa ((cT0 : ℝ) + roomT0)
    roomB cAdv0hat cW roomB cAdv0one cNormD h1 h2 h3 h4 (by exact_mod_cast hq4) h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1
    hden hD hfin

end I8Room

/-! ## 5. The remaining inputs as named `Prop`s -/

open I8Room TestData.ScenCB23_h16_bootlo

/-- Parameters of the parity families: Lemma-4 configurations and the HL boxes. -/
structure FamParams (J P : Type) where
  fam : P → J
  φ : P → ℝ
  c0 : P → ℂ
  c1 : P → ℂ
  bb : P → ℝ
  lam : P → ℝ
  σ : P → ℝ → ℝ
  Dσ : P → ℝ
  s : P → ℝ
  t : P → ℝ
  Nm : J → Measure ℝ
  Hm : J → Measure ℝ
  a : J → ℝ
  b : J → ℝ
  ε : ℝ
  δ : ℝ

/-- **Inputs (c1)+(c2)**: KREG data of the configurations and the family setup. -/
structure FamParams.Valid {J P : Type} (Φ : FamParams J P) : Prop where
  hK : Lemma4Valid Φ.fam Φ.lam Φ.σ Φ.Dσ Φ.s Φ.t Φ.a Φ.b
  hF : FamValid Φ.Nm Φ.Hm Φ.a Φ.b Φ.ε Φ.δ

variable {ι J P : Type} [Fintype ι] [Fintype J] [Fintype P] [DecidableEq J]

/-- The atom data used: `X` rotated (`ω = S₁/‖S₁‖`, `κ = ‖S₁‖/W`) with `T₀ = cT0 + roomT0`, `T₁ = cT1 + roomT1`. -/
noncomputable def finalData (X : I6Data ι) : I6Data ι :=
  X.rotT ((cT0 : ℝ) + roomT0) ((cT1 : ℝ) + roomT1)

/-- The parity families of the Lemma-4 configurations. -/
noncomputable def finalFam (X : I6Data ι) (Φ : FamParams J P) : I6Families J :=
  (lemma4Configs Φ.fam Φ.φ Φ.c0 Φ.c1 Φ.bb Φ.lam Φ.σ Φ.Dσ Φ.s Φ.t).toFamilies Φ.Nm Φ.Hm Φ.a Φ.b Φ.ε Φ.δ
    (finalData X).κ (finalData X).ρhat

/-- The linked data (LINK by construction). -/
noncomputable def finalLink (X : I6Data ι) (Φ : FamParams J P) : I6Data ι := (finalData X).link (finalFam X Φ)

/-- **Input (c5), DELTA** (piece DELTA, paper C1–C3): per-atom `‖δ_{a,k}‖ ≤ e_k` (PROVED-EXT on paper: 21B Lemma 3.1
(Lean: `Erdos417C1G.box2_general` from `DusartHyp`), 21B Lemma 5.2 (Lean: `Erdos417SL.lemma52_concrete`, see
`delta_of_shiftlaw`), Lemma U2, Kubilius), and the δ-structure terms within their rooms (computed: at `h₀ ≥ 8` the
`e_k` are below `10^{-500}`, 21B_L6 §7, so these hold with any positive rooms). -/
structure DeltaInput (L : I6Data ι) : Prop where
  he0 : 0 ≤ L.e0
  he1 : 0 ≤ L.e1
  hδ0 : ∀ i, ‖L.del0 i‖ ≤ L.e0
  hδ1 : ∀ i, ‖L.del1 i‖ ≤ L.e1
  hStr1 : L.Str1 ≤ (roomStr : ℝ)
  hStr0 : L.Str0 ≤ (roomStr : ℝ)
  hBS : L.e0 * L.SA0 ≤ (roomB : ℝ)
  hBw : L.e0 * L.Sw ≤ (roomB : ℝ)

/-- **Input (c6), I8 data** (computed: the constants of `CertI8S_bootlo`, LEP-86 / CB-23 nominal at `h₀ = 16`;
model EVIDENCE, float evaluations rounded the safe way). -/
structure I8Computed (L : I6Data ι) : Prop where
  hAdvhat : L.Advhat ≤ (cAdvhat : ℝ)
  hAdvone : L.Advone ≤ (cAdvone : ℝ)
  hAdv0hat : L.Adv0hat ≤ (cAdv0hat : ℝ)
  hAdv0one : L.Adv0one ≤ (cAdv0one : ℝ)
  hW : (cW : ℝ) ≤ L.W
  hκ : |L.κ| ≤ (cKappa : ℝ)
  hD : (cNormD : ℝ) ≤ ‖L.D L.ρhat‖

/-- Configuration data of the re-split piece `ts` (I6TS_Bound): configurations `K` with weights `p`, 1/Q-measures `μ`,
lower values `v`, windows `TX`, `T3`, pair events `E`, `M_{A,C}` values `M`, bad sets, case-S sets, masses `ετ, εS`. -/
structure TSData (ι : Type) where
  K : Type
  Ω : Type
  mΩ : MeasurableSpace Ω
  C : ι → Finset K
  p : ι → K → ℝ
  μ : K → @Measure Ω mΩ
  fin : ∀ c, @IsFiniteMeasure Ω mΩ (μ c)
  u0 : ℝ
  v : K → ℕ
  TX : K → ℕ
  T3 : K → ℕ
  E : K → ℕ → ℕ → Set Ω
  M : K → ℕ → ℕ → ℝ
  Bad : K → Set Ω
  ES : K → Set Ω
  ετ : ℝ
  εS : ℝ

attribute [instance] TSData.mΩ

instance TSData.instFin {ι : Type} (D : TSData ι) (c : D.K) : IsFiniteMeasure (D.μ c) := D.fin c

/-- **Input (c7), ts** (paper: I6_STATUS §4.3, 21B_L6 §6b, ID9 §§2, 4b, R5.3, R4.2). Status:
`hu1, hu2` (`u₀ = 0.9 P(16) = 155962.1`, computed); `hTX, hT3` (choice of windows, by construction);
`hL64X, hL643` (21B Lemma 6.4, Brun sieve, PROVED-EXT); `hL62X, hL623` (21B Lemma 6.2, PROVED-EXT);
`hcov` (Lemma CS for τ-good configurations, PROVED on paper); `hS` (case S `≤ exp(−e^{150})`, PROVED on paper);
`hεS`; `hτ` (τ-bad configurations' weighted mass, ID9 R5.3 `≤ 1.16·10⁻⁷` at `U = u₀`, PROVED in model M1–M4 + H_W,
OPEN outside the model); `hp, hp1` (configuration weights, by construction); `hw, hf` (H_pos, H_f, ID9 R7.2);
`hred` (atom reduction `ts = Σ A_a(f_a − ρ) m_a`, ID9 R4.2, PROVED on paper given H_fc). -/
structure TSData.Valid (D : TSData ι) (w f : ι → ℝ) (ts : ℝ → ℂ) : Prop where
  hu1 : 155962 ≤ D.u0
  hu2 : D.u0 ≤ 155963
  hεS : 0 ≤ D.εS
  hTX : ∀ c, (D.TX c : ℝ) ≤ exp (D.u0 / 2)
  hT3 : ∀ c, Real.log (D.T3 c) ≤ exp ((1 - 0.95) * D.u0 - 116)
  hL64X : ∀ c, ∀ g ∈ (D.v c).divisors.filter (· ≤ D.TX c), ∀ A ∈ Finset.Icc 1 (D.TX c / g),
    (D.μ c).real (D.E c g A) ≤ 26501 * (D.M c g A / A) * exp (-D.u0) * (D.u0 ^ 2 + 2 * D.u0 + 2)
  hL62X : ∀ c, ∀ g ∈ (D.v c).divisors.filter (· ≤ D.TX c), ∀ A ∈ Finset.Icc 1 (D.TX c / g),
    D.M c g A ≤ Erdos417TS.Mbar D.u0
  hL643 : ∀ c, ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0) → ∀ g ∈ (D.v c).divisors,
    ∀ A ∈ Finset.Icc 1 (D.T3 c),
    (D.μ c).real (D.E c g A) ≤ 26501 * (D.M c g A / A) * exp (-D.u0) * (D.u0 ^ 2 + 2 * D.u0 + 2)
  hL623 : ∀ c, ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0) → ∀ g ∈ (D.v c).divisors,
    ∀ A ∈ Finset.Icc 1 (D.T3 c), D.M c g A ≤ Erdos417TS.Mbar D.u0
  hcov : ∀ c, ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0) →
    D.Bad c ⊆ (⋃ g ∈ (D.v c).divisors.filter (· ≤ D.TX c), ⋃ A ∈ Finset.Icc 1 (D.TX c / g), D.E c g A) ∪
      (⋃ g ∈ (D.v c).divisors, ⋃ A ∈ Finset.Icc 1 (D.T3 c), D.E c g A) ∪ D.ES c
  hS : ∀ c, ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0) → (D.μ c).real (D.ES c) ≤ D.εS
  hτ : ∀ a, ∑ c ∈ (D.C a).filter (fun c => ¬ ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0)),
    D.p a c * (D.μ c).real (D.Bad c) ≤ D.ετ
  hp : ∀ a, ∀ c ∈ D.C a, 0 ≤ D.p a c
  hp1 : ∀ a, ∑ c ∈ D.C a, D.p a c = 1
  hw : ∀ a, 0 ≤ w a
  hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1
  hred : ∀ ρ ∈ Icc (0 : ℝ) 1,
    ‖ts ρ‖ ≤ ∑ a, w a * |f a - ρ| * ∑ c ∈ D.C a, D.p a c * (D.μ c).real (D.Bad c)

/-- ts bound from `TSData.Valid` (`Erdos417TS.ts_bound_h016`). -/
theorem TSData.bound (D : TSData ι) (w f : ι → ℝ) (ts : ℝ → ℂ) (hD : D.Valid w f ts) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ (1e-100 + 1e-30 + D.εS + D.ετ) * ∑ a, w a := by
  classical
  exact Erdos417TS.ts_bound_h016 Finset.univ D.C D.p D.μ ts w f _ D.u0 D.ετ D.εS hD.hu1 hD.hu2 hD.hεS D.v D.TX D.T3
    D.E D.M D.Bad D.ES hD.hTX hD.hT3 hD.hL64X hD.hL62X hD.hL643 hD.hL623 hD.hcov hD.hS
    (fun a _ => by convert hD.hτ a) (fun a _ => hD.hp a) (fun a _ => hD.hp1 a) (fun a _ => hD.hw a)
    (fun a _ => hD.hf a) rfl hD.hred

/-- Box data of the deep-collision piece `td` (I6TD_Alloc). -/
structure TDData where
  α : Type
  β : Type
  boxes : Finset β
  Bx : β → Finset α
  N : α → ℕ
  c : ℝ → α → ℝ
  cB : β → ℝ
  K : β → ℝ
  σ : β → ℝ

/-- The td bound `Σ_b c_b #B_b min(1, K_b e^{−σ_b})`. -/
noncomputable def TDData.Td (D : TDData) : ℝ := ∑ b ∈ D.boxes, D.cB b * (D.Bx b).card * min 1 (D.K b * exp (-D.σ b))

/-- **Input (c8), td** (MSE6_b1 Steps 2b, 3, 5): `h2b` (Step 2b reduction, PROVED on paper), `hc0, hcB, hcB0`
(witness weights, by construction), `hsieve` (pair sieve per box, Selberg / BT-1 Lemma E2: the count input, PROVED on
paper modulo Selberg's inequality; Lean core `SieveCore`). The law of the slack `σ_b` and of `L_m` (EVIDENCE) enters
only through the numbers in `Budget`. -/
structure TDData.Valid (D : TDData) (td : ℝ → ℂ) : Prop where
  h2b : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td ρ‖ ≤ ∑ b ∈ D.boxes, ∑ η ∈ (D.Bx b).filter (fun η => 1 ≤ D.N η), D.c ρ η
  hc0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ D.boxes, ∀ η ∈ D.Bx b, 0 ≤ D.c ρ η
  hcB : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ D.boxes, ∀ η ∈ D.Bx b, D.c ρ η ≤ D.cB b
  hcB0 : ∀ b ∈ D.boxes, 0 ≤ D.cB b
  hsieve : ∀ b ∈ D.boxes, ∑ η ∈ D.Bx b, (D.N η : ℝ) ≤ D.K b * exp (-D.σ b) * (D.Bx b).card

theorem TDData.bound (D : TDData) (td : ℝ → ℂ) (hD : D.Valid td) : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td ρ‖ ≤ D.Td :=
  td_bound_of_boxes td D.boxes D.Bx D.N D.c D.cB D.K D.σ hD.h2b hD.hc0 hD.hcB hD.hcB0 hD.hsieve

/-- **(b) O2** (OPEN, the core of I6): the fixed-cut representation error `tc_k`, DEFINED as the tail minus the three
other sources, is bounded by `Tc_k` on `[0,1]`; and the γ conditions of piece ROT (γ_k come from C5/O2). -/
structure O2Input (L : I6Data ι) {ι' : Type} (T : TLData ι') (ts0 ts1 td0 td1 : ℝ → ℂ) (Tc0 Tc1 : ℝ) : Prop where
  hγ0 : L.γ₀ ≠ -1
  hγ1 : 1 + L.γ₁ ≠ 0
  htc0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖L.t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ‖ ≤ Tc0
  htc1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖L.t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ‖ ≤ Tc1

/-- **Input (c9), budget** (numeric): `tc + ts + td` fit the rooms of `arith_room`. -/
structure Budget (W : ℝ) (DS0 DS1 : TSData ι) (DD0 DD1 : TDData) (Tc0 Tc1 : ℝ) : Prop where
  h0 : Tc0 + (1e-100 + 1e-30 + DS0.εS + DS0.ετ) * W + DD0.Td ≤ (roomT0 : ℝ)
  h1 : Tc1 + (1e-100 + 1e-30 + DS1.εS + DS1.ετ) * W + DD1.Td ≤ (roomT1 : ℝ)

/-! ## 6. DELTA, C2′: a ratio of union weights -/

/-- If `1 + δ = PW t / PW t'` (21B: the δ of an atom as a ratio of union weights at perturbed thresholds) and the
thresholds move by at most `D_h`, then `|δ| ≤ e^{Σ D_h} − 1` (from `lemma52_concrete`). -/
theorem delta_of_shiftlaw {H W : Type} [Fintype H] [Fintype W] [Nonempty W] (t t' : H → W → ℝ) (D : H → ℝ)
    (hD0 : ∀ h, 0 ≤ D h) (hD : ∀ h η, |t h η - t' h η| ≤ D h) (δ : ℝ)
    (hδ : 1 + δ = Erdos417SL.PW t / Erdos417SL.PW t') : |δ| ≤ exp (∑ h, D h) - 1 := by
  have h52 := Erdos417SL.lemma52_concrete t t' D hD0 hD
  have hp := Erdos417SL.PW_pos t
  have hp' := Erdos417SL.PW_pos t'
  set S := ∑ h, D h
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => hD0 h
  have hq : 0 < Erdos417SL.PW t / Erdos417SL.PW t' := div_pos hp hp'
  have hlog : |Real.log (Erdos417SL.PW t / Erdos417SL.PW t')| ≤ S := by
    rw [Real.log_div hp.ne' hp'.ne']; exact h52
  rw [abs_le] at hlog
  have hup : Erdos417SL.PW t / Erdos417SL.PW t' ≤ exp S := by
    rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr hlog.2
  have hlo : exp (-S) ≤ Erdos417SL.PW t / Erdos417SL.PW t' := by
    rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr hlog.1
  have h1 : 1 - exp (-S) ≤ exp S - 1 := by
    have := Real.add_one_le_exp (-S)
    have h2 : exp S * exp (-S) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos S, Real.exp_pos (-S), Real.add_one_le_exp S]
  rw [abs_le]; constructor <;> linarith

/-! ## 7. The final theorem -/

/-- **Theorem 1 (Erdős #417, "no limit"), final wiring.** The ONLY hypotheses are
(a) `hHL`: HL_∪⁺ for the parity families; (b) `hO2`: the O2 bound on `tc` (and the γ conditions);
(c) the named inputs `hΦ` (KREG data, family setup), `hDelta` (DELTA), `hI8` (I8 certificate data), `hTS0, hTS1` (ts),
`hTD0, hTD1` (td), `hTL` (Lemma TL data, incl. Ŝ₁ and P₁), `hNumA` (X₀ ≤ 0.8481), `hBC` (Lemma BC bucket data),
`hbud` (the rooms). ROT, LINK, KREG, POS, the I8 arithmetic, ts/td/tb assembly and the tail sum are PROVED here. -/
theorem theorem1_final {ι' : Type} (X : I6Data ι) (Φ : FamParams J P) (T : TLData ι')
    (DS0 DS1 : TSData ι) (DD0 DD1 : TDData) (ts0 ts1 td0 td1 : ℝ → ℂ) (Tc0 Tc1 : ℝ)
    -- (a) HL
    (hHL : (finalFam X Φ).HL)
    -- (b) O2
    (hO2 : O2Input (finalLink X Φ) T ts0 ts1 td0 td1 Tc0 Tc1)
    -- (c) named inputs
    (hΦ : Φ.Valid) (hDelta : DeltaInput (finalLink X Φ)) (hI8 : I8Computed (finalLink X Φ))
    (hTS0 : DS0.Valid X.w X.f ts0) (hTS1 : DS1.Valid X.w X.f ts1)
    (hTD0 : DD0.Valid td0) (hTD1 : DD1.Valid td1)
    (hTL : T.Valid) (hNumA : Erdos417.I6Lip.TailKSNum.NumA) (hBC : BCData)
    (hbud : Budget X.W DS0 DS1 DD0 DD1 Tc0 Tc1) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  set Y := finalData X with hY
  set F := finalFam X Φ with hF
  have hYW : Y.W = X.W := rfl
  -- POS and ROT
  have hW : 0 < X.W := lt_of_lt_of_le cW_pos hI8.hW
  have hS1 : X.S1 ≠ 0 := by
    intro h
    have h0 := hI8.hD
    have hz : (finalLink X Φ).D (finalLink X Φ).ρhat = 0 :=
      X.rotT_D_zero ((cT0 : ℝ) + roomT0) ((cT1 : ℝ) + roomT1) h _
    rw [hz, norm_zero] at h0
    linarith [cNormD_pos]
  have hω : ‖Y.ω‖ = 1 := X.rotT_norm ((cT0 : ℝ) + roomT0) ((cT1 : ℝ) + roomT1) hS1
  have hrot : Y.S1 = Y.ω * ((Y.κ * Y.W : ℝ) : ℂ) :=
    X.rotT_rot ((cT0 : ℝ) + roomT0) ((cT1 : ℝ) + roomT1) hS1 hW.ne'
  -- KREG
  have hreg : F.Regular Y.ω Y.κ Y.ρhat :=
    regular_lemma4 Φ.fam Φ.φ Φ.c0 Φ.c1 Φ.bb Φ.lam Φ.σ Φ.Dσ Φ.s Φ.t Φ.Nm Φ.Hm Φ.a Φ.b Φ.ε Φ.δ Y.ω Y.κ Y.ρhat
      hω hΦ.hK hΦ.hF
  -- the three bounded tail sources
  have hWsum : ∑ a, X.w a = X.W := rfl
  have hts0 := DS0.bound X.w X.f ts0 hTS0
  have hts1 := DS1.bound X.w X.f ts1 hTS1
  rw [hWsum] at hts0 hts1
  have htd0 := DD0.bound td0 hTD0
  have htd1 := DD1.bound td1 hTD1
  have htb0 := T.tb0_bound hTL hBC hNumA
  have htb1 := T.tb1_bound hTL hBC
  rw [← cT0_eq] at htb0
  rw [← cT1_eq] at htb1
  -- TAIL
  have ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(Y.link F).t0 ρ‖ ≤ Y.T0 := by
    intro ρ hρ
    have e : (Y.link F).t0 ρ = ((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ + td0 ρ +
        T.tb 0 (fun _ => 0) ρ := by ring
    rw [e]
    have a1 := norm_add_le (((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ + td0 ρ)
      (T.tb 0 (fun _ => 0) ρ)
    have a2 := norm_add_le (((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ) (td0 ρ)
    have a3 := norm_add_le ((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) (ts0 ρ)
    have hY0 : Y.T0 = (cT0 : ℝ) + roomT0 := rfl
    have hc : ‖(Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ‖ ≤ Tc0 := hO2.htc0 ρ hρ
    linarith [hts0 ρ hρ, htd0 ρ hρ, htb0 ρ hρ, hbud.h0]
  have ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(Y.link F).t1 ρ‖ ≤ Y.T1 := by
    intro ρ hρ
    have e : (Y.link F).t1 ρ = ((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ + td1 ρ +
        T.tb 1 T.e ρ := by ring
    rw [e]
    have a1 := norm_add_le (((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ + td1 ρ) (T.tb 1 T.e ρ)
    have a2 := norm_add_le (((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ) (td1 ρ)
    have a3 := norm_add_le ((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) (ts1 ρ)
    have hY1 : Y.T1 = (cT1 : ℝ) + roomT1 := rfl
    have hc : ‖(Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ‖ ≤ Tc1 := hO2.htc1 ρ hρ
    linarith [hts1 ρ hρ, htd1 ρ hρ, htb1 ρ hρ, hbud.h1]
  -- POS: the denominator
  have hq9 : (0 : ℝ) < (cW : ℝ) - roomB - cAdv0one := by exact_mod_cast arith_room.2.2
  have hden : 0 < Y.W - Y.e0 * Y.Sw - F.adv0one := by
    have h1 := hI8.hW; have h2 := hDelta.hBw; have h3 := hI8.hAdv0one
    change (cW : ℝ) ≤ Y.W at h1
    change Y.e0 * Y.Sw ≤ (roomB : ℝ) at h2
    change F.adv0one ≤ (cAdv0one : ℝ) at h3
    linarith
  -- I8
  have hT0nn : (0 : ℝ) ≤ (cT0 : ℝ) + roomT0 := by unfold cT0 roomT0; norm_num
  have hSA0 : 0 ≤ Y.SA0 := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hA0nn : 0 ≤ F.adv0hat Y.ρhat :=
    Finset.sum_nonneg fun j _ => F.bnd_nonneg hreg j _ _ (hreg.2.2.2.2.2.1 j).1
  have h8 : (Y.link F).toTestData.I8 := by
    refine i8_room _ hDelta.hStr1 hDelta.hStr0 hI8.hAdvhat hI8.hAdvone le_rfl hI8.hκ le_rfl hT0nn ?_
      hDelta.hBS hI8.hAdv0hat hI8.hW hDelta.hBw hI8.hAdv0one hI8.hD
    change 0 ≤ Y.e0 * Y.SA0 + F.adv0hat Y.ρhat + ((cT0 : ℝ) + roomT0)
    have he0 : 0 ≤ Y.e0 := hDelta.he0
    have := mul_nonneg he0 hSA0
    linarith
  exact Y.theorem1_of_I6pieces_linked F hO2.hγ0 hO2.hγ1 hω hrot hDelta.he0 hDelta.he1 hDelta.hδ0 hDelta.hδ1
    ht0 ht1 hden hW hreg hHL h8

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.regular_lemma4
#print axioms OAI.TotientAsymptotic.Erdos417F.TLData.tb0_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.TLData.tb1_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.I8Room.arith_room
#print axioms OAI.TotientAsymptotic.Erdos417F.I8Room.i8_room
#print axioms OAI.TotientAsymptotic.Erdos417F.TSData.bound
#print axioms OAI.TotientAsymptotic.Erdos417F.TDData.bound
#print axioms OAI.TotientAsymptotic.Erdos417F.delta_of_shiftlaw
#print axioms OAI.TotientAsymptotic.Erdos417F.theorem1_final
