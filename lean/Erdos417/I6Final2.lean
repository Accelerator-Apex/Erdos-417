import Erdos417.I6Budget

/-!
# Final wiring of Theorem 1, round 3 (helper BD-72, 26 Dec 2026)

`theorem1_final2`: Erdős #417 "no limit" (`¬ RConst ∧ ¬ ∃ L, V/V' → L`), for any room certificate `C : RoomCert`
(instances `certD200`, `certD400`, `certD800`: HL tolerance 1/200, 1/400, 1/800 on the worst nominal) and any
numeric model inputs `N : BudNums` (instance `numS8`), from
* **(a) HL** `hHL`: HL_∪⁺ for the parity families (at the certificate's tolerance);
* **(b) O2** `hO2`: `‖tc₀‖ ≤ Tc0 := roomT0 − Ts0 − Td0` on `[0,1]`, `‖tc₁‖ ≤ Tc1 := roomT1 − Ts1 − Td1` ONLY on the
  window `|ρ − ρ̂| ≤ ē` (ID9 R7.3), and `γ₀ ≠ −1`, `1 + γ₁ ≠ 0`;
* **(c)** the named not-yet-in-Lean inputs (`hΦ`, `hDelta`, `hI8`, `hTS0/1`, `hTD0/1`, `hTL`, `hBC`, `hM`).

Changes from `theorem1_final` (I6Final):
* the `k = 1` tail is needed only on the window (`Theorem1LogicV3.theorem1_of_I6pieces_linked_V3`), and the ts bound
  there is the near-`ρ̂` form (Lemma MAD, `ts_bound_near`): `Ts1 = F̄(2ρ_lo(1−ρ_lo) + ē)W_up`;
* `hNumA` is GONE (`X0_le_8481_uncond`, TailKS_NumA2: `X₀ ≤ 0.8481` is PROVED in Lean);
* `hbud` is GONE: the O2 budget `Tc` is DEFINED as room minus the other sources, so `Tc + Ts + Td = room` is an
  identity (`BudNums.budget0/1`), and the size of the free budget is certified by `norm_num` (`ts1_d200/400/800`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory Real
open scoped Topology

variable {ι J P : Type} [Fintype ι] [Fintype J] [Fintype P] [DecidableEq J]

/-- The atom data used: `X` rotated with `T₀ = tbT0 + roomT0`, `T₁ = tbT1 + roomT1`. -/
noncomputable def finalData2 (X : I6Data ι) (C : RoomCert) : I6Data ι :=
  X.rotT ((tbT0 : ℝ) + C.roomT0) ((tbT1 : ℝ) + C.roomT1)

/-- The parity families of the Lemma-4 configurations. -/
noncomputable def finalFam2 (X : I6Data ι) (Φ : FamParams J P) (C : RoomCert) : I6Families J :=
  (lemma4Configs Φ.fam Φ.φ Φ.c0 Φ.c1 Φ.bb Φ.lam Φ.σ Φ.Dσ Φ.s Φ.t).toFamilies Φ.Nm Φ.Hm Φ.a Φ.b Φ.ε Φ.δ
    (finalData2 X C).κ (finalData2 X C).ρhat

/-- The linked data (LINK by construction). -/
noncomputable def finalLink2 (X : I6Data ι) (Φ : FamParams J P) (C : RoomCert) : I6Data ι :=
  (finalData2 X C).link (finalFam2 X Φ C)

/-- **Input DELTA** (as `DeltaInput`, rooms of `C`): per-atom `‖δ_{a,k}‖ ≤ e_k` (PROVED-EXT on paper: 21B L3.1, L5.2,
U2, Kubilius) and the δ-structure terms within the rooms (computed: `e_k ≤ 10⁻⁵⁰⁰` at `h₀ ≥ 8`). -/
structure DeltaInput2 (L : I6Data ι) (C : RoomCert) : Prop where
  he0 : 0 ≤ L.e0
  he1 : 0 ≤ L.e1
  hδ0 : ∀ i, ‖L.del0 i‖ ≤ L.e0
  hδ1 : ∀ i, ‖L.del1 i‖ ≤ L.e1
  hStr1 : L.Str1 ≤ (C.roomStr : ℝ)
  hStr0 : L.Str0 ≤ (C.roomStr : ℝ)
  hBS : L.e0 * L.SA0 ≤ (C.roomB : ℝ)
  hBw : L.e0 * L.Sw ≤ (C.roomB : ℝ)

/-- **Input I8 data** (computed: the constants of `C`, model EVIDENCE). NOTE (CB-23): Lean's `bnd` contains, per family,
a box-width term `4(1+ε)δ_box M H(box)` that the model functional sets to 0; `hAdvhat` must hold WITH it. -/
structure I8Computed2 (L : I6Data ι) (C : RoomCert) : Prop where
  hAdvhat : L.Advhat ≤ (C.cAdvhat : ℝ)
  hAdvone : L.Advone ≤ (C.cAdvone : ℝ)
  hAdv0hat : L.Adv0hat ≤ (C.cAdv0hat : ℝ)
  hAdv0one : L.Adv0one ≤ (C.cAdv0one : ℝ)
  hW : (C.cW : ℝ) ≤ L.W
  hκ : |L.κ| ≤ (C.cKappa : ℝ)
  hD : (C.cNormD : ℝ) ≤ ‖L.D L.ρhat‖

/-- **Input: model numbers of the budget** (computed / model): `ρ̂ ≥ ρ_lo`, `W ≤ W_up` (nominal values),
`ετ ≤ ετ̄` (ID9 R6: τ-bad mass `≤ 7.56·10⁻⁸` at `U = u₀`, PROVED in model M1–M4 + H_W), `εS ≤ εS̄` (case S),
`Td_k ≤ Td_k` (the td box sums of I6TD_Alloc; their size is EVIDENCE). -/
structure ModelNums (X : I6Data ι) (N : BudNums) (DS0 DS1 : TSData ι) (DD0 DD1 : TDData) (Td0 Td1 : ℚ) : Prop where
  hrho : (N.rlo : ℝ) ≤ X.ρhat
  hWup : X.W ≤ N.Wup
  hτ0 : DS0.ετ ≤ N.etau
  hτ1 : DS1.ετ ≤ N.etau
  hS0 : DS0.εS ≤ N.eS
  hS1 : DS1.εS ≤ N.eS
  hTd0 : DD0.Td ≤ Td0
  hTd1 : DD1.Td ≤ Td1

/-- **(b) O2** (OPEN, the core of I6): the fixed-cut error `tc_k = t_k − ts_k − td_k − tb_k` within its budget,
`k = 0` on `[0,1]`, `k = 1` only on the window `|ρ − ρ̂| ≤ ē`; and the γ conditions. -/
structure O2Input2 (L : I6Data ι) (C : RoomCert) {ι' : Type} (T : TLData ι') (ts0 ts1 td0 td1 : ℝ → ℂ)
    (Tc0 Tc1 : ℝ) : Prop where
  hγ0 : L.γ₀ ≠ -1
  hγ1 : 1 + L.γ₁ ≠ 0
  htc0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖L.t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ‖ ≤ Tc0
  htc1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - L.ρhat| ≤ (C.ebar : ℝ) →
    ‖L.t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ‖ ≤ Tc1

/-- `ρ̂ ≤ 1` and `Σ w f = ρ̂ W` (from `w ≥ 0`, `f ∈ [0,1]`, `W > 0`). -/
theorem rhohat_facts (X : I6Data ι) (hw : ∀ a, 0 ≤ X.w a) (hf : ∀ a, 0 ≤ X.f a ∧ X.f a ≤ 1) (hW : 0 < X.W) :
    X.ρhat ≤ 1 ∧ ∑ a, X.w a * X.f a = X.ρhat * X.W := by
  have hsum : ∑ a, X.w a * X.f a = ∑ i, X.f i * X.w i := Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨?_, ?_⟩
  · unfold I6Data.ρhat
    rw [div_le_one hW]
    unfold I6Data.W
    exact Finset.sum_le_sum fun i _ => by nlinarith [hw i, (hf i).2]
  · rw [hsum]; unfold I6Data.ρhat; rw [div_mul_cancel₀ _ hW.ne']

/-- **Theorem 1 (Erdős #417, "no limit"), round-3 wiring.** Hypotheses: (a) `hHL`; (b) `hO2` with the explicit
budgets `Tc0 = roomT0 − Ts0 − Td0`, `Tc1 = roomT1 − Ts1 − Td1` (k = 1 on the window only); (c) the named inputs.
PROVED here: ROT, LINK, KREG, POS, the I8 arithmetic (certificate `C`), ts (re-splits, near-ρ̂ form at k = 1), td, tb
(with `X₀ ≤ 0.8481` unconditional), the tail sums, the window `e₀** ≤ ē`, and the budget identities. -/
theorem theorem1_final2 {ι' : Type} (C : RoomCert) (N : BudNums) (Td0 Td1 : ℚ)
    (X : I6Data ι) (Φ : FamParams J P) (T : TLData ι')
    (DS0 DS1 : TSData ι) (DD0 DD1 : TDData) (ts0 ts1 td0 td1 : ℝ → ℂ)
    -- (a) HL
    (hHL : (finalFam2 X Φ C).HL)
    -- (b) O2
    (hO2 : O2Input2 (finalLink2 X Φ C) C T ts0 ts1 td0 td1 (N.Tc0 C Td0) (N.Tc1 C Td1))
    -- (c) named inputs, not yet in Lean
    (hΦ : Φ.Valid) (hDelta : DeltaInput2 (finalLink2 X Φ C) C) (hI8 : I8Computed2 (finalLink2 X Φ C) C)
    (hTS0 : DS0.Valid X.w X.f ts0) (hTS1 : DS1.Valid X.w X.f ts1)
    (hTD0 : DD0.Valid td0) (hTD1 : DD1.Valid td1)
    (hTL : T.Valid) (hBC : BCData) (hM : ModelNums X N DS0 DS1 DD0 DD1 Td0 Td1) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  set Y := finalData2 X C with hY
  set F := finalFam2 X Φ C with hF
  -- POS and ROT
  have hCW : (0 : ℝ) < C.cW := by exact_mod_cast C.hW
  have hCN : (0 : ℝ) < C.cNormD := by exact_mod_cast C.hNormD
  have hW : 0 < X.W := lt_of_lt_of_le hCW hI8.hW
  have hS1 : X.S1 ≠ 0 := by
    intro h
    have h0 := hI8.hD
    have hz : (finalLink2 X Φ C).D (finalLink2 X Φ C).ρhat = 0 :=
      X.rotT_D_zero ((tbT0 : ℝ) + C.roomT0) ((tbT1 : ℝ) + C.roomT1) h _
    rw [hz, norm_zero] at h0
    linarith
  have hω : ‖Y.ω‖ = 1 := X.rotT_norm ((tbT0 : ℝ) + C.roomT0) ((tbT1 : ℝ) + C.roomT1) hS1
  have hrot : Y.S1 = Y.ω * ((Y.κ * Y.W : ℝ) : ℂ) :=
    X.rotT_rot ((tbT0 : ℝ) + C.roomT0) ((tbT1 : ℝ) + C.roomT1) hS1 hW.ne'
  -- KREG
  have hreg : F.Regular Y.ω Y.κ Y.ρhat :=
    regular_lemma4 Φ.fam Φ.φ Φ.c0 Φ.c1 Φ.bb Φ.lam Φ.σ Φ.Dσ Φ.s Φ.t Φ.Nm Φ.Hm Φ.a Φ.b Φ.ε Φ.δ Y.ω Y.κ Y.ρhat
      hω hΦ.hK hΦ.hF
  -- numbers
  have hFb := N.Fb_nonneg
  have hFbe : (N.Fb : ℝ) = 1 / 10 ^ 100 + 1 / 10 ^ 30 + N.eS + N.etau := by unfold BudNums.Fb; push_cast; ring
  have hFle0 : (1e-100 : ℝ) + 1e-30 + DS0.εS + DS0.ετ ≤ N.Fb := by
    rw [hFbe]; norm_num; linarith [hM.hS0, hM.hτ0]
  have hFle1 : (1e-100 : ℝ) + 1e-30 + DS1.εS + DS1.ετ ≤ N.Fb := by
    rw [hFbe]; norm_num; linarith [hM.hS1, hM.hτ1]
  have hWup := hM.hWup
  have hrlo : (1 / 2 : ℝ) ≤ N.rlo := by
    have h : (((1 / 2 : ℚ)) : ℝ) ≤ N.rlo := by exact_mod_cast N.hrlo
    simpa using h
  have hρlo := hM.hrho
  obtain ⟨hρ1, hρW⟩ := rhohat_facts X hTS1.hw hTS1.hf hW
  have hρ0 : 0 ≤ X.ρhat := by linarith
  -- ts at k = 0 on [0,1]
  have hTs0e : ((N.Ts0 : ℚ) : ℝ) = (N.Fb : ℝ) * N.Wup := by unfold BudNums.Ts0; push_cast; ring
  have hts0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts0 ρ‖ ≤ ((N.Ts0 : ℚ) : ℝ) := by
    intro ρ hρ
    have h := DS0.bound X.w X.f ts0 hTS0 ρ hρ
    have hWs : ∑ a, X.w a = X.W := rfl
    rw [hWs] at h
    rw [hTs0e]
    calc ‖ts0 ρ‖ ≤ (1e-100 + 1e-30 + DS0.εS + DS0.ετ) * X.W := h
      _ ≤ (N.Fb : ℝ) * X.W := mul_le_mul_of_nonneg_right hFle0 hW.le
      _ ≤ (N.Fb : ℝ) * N.Wup := mul_le_mul_of_nonneg_left hWup hFb
  -- ts at k = 1 on the window (Lemma MAD, near-ρ̂ form)
  have hebar : ((C.ebar : ℚ) : ℝ) = ((C.roomB : ℝ) + C.cAdv0hat + ((tbT0 : ℝ) + C.roomT0)) /
      ((C.cW : ℝ) - C.roomB - C.cAdv0one) := by unfold RoomCert.ebar; push_cast; ring
  have hTs1e : ((N.Ts1 C : ℚ) : ℝ) =
      (N.Fb : ℝ) * ((2 * (N.rlo : ℝ) * (1 - N.rlo) + (C.ebar : ℝ)) * N.Wup) := by
    unfold BudNums.Ts1; push_cast; ring
  have hts1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ (C.ebar : ℝ) → ‖ts1 ρ‖ ≤ ((N.Ts1 C : ℚ) : ℝ) := by
    intro ρ hρ hwin
    have hnear := Erdos417TS.ts_bound_near Finset.univ ts1 X.w X.f
      (fun a => ∑ c ∈ DS1.C a, DS1.p a c * (DS1.μ c).real (DS1.Bad c)) X.W X.ρhat (N.Fb : ℝ)
      (fun a _ => hTS1.hw a) (fun a _ => hTS1.hf a) hρ0 hρ1 rfl hρW
      (fun a _ => (DS1.atom_le X.w X.f ts1 hTS1 a).trans hFle1) hFb ρ (hTS1.hred ρ hρ)
    have hq : 2 * X.ρhat * (1 - X.ρhat) ≤ 2 * (N.rlo : ℝ) * (1 - N.rlo) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hρlo) (by linarith : (0 : ℝ) ≤ X.ρhat + N.rlo - 1)]
    have hA0 : 0 ≤ 2 * X.ρhat * (1 - X.ρhat) + |ρ - X.ρhat| := by
      have := mul_nonneg hρ0 (sub_nonneg.mpr hρ1); positivity
    have hAB : 2 * X.ρhat * (1 - X.ρhat) + |ρ - X.ρhat| ≤ 2 * (N.rlo : ℝ) * (1 - N.rlo) + (C.ebar : ℝ) := by
      linarith
    rw [hTs1e]
    refine hnear.trans (mul_le_mul_of_nonneg_left ?_ hFb)
    exact mul_le_mul hAB hWup hW.le (hA0.trans hAB)
  -- td and tb
  have htd0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td0 ρ‖ ≤ (Td0 : ℝ) := fun ρ hρ =>
    (DD0.bound td0 hTD0 ρ hρ).trans hM.hTd0
  have htd1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td1 ρ‖ ≤ (Td1 : ℝ) := fun ρ hρ =>
    (DD1.bound td1 hTD1 ρ hρ).trans hM.hTd1
  have htb0 := T.tb0_bound_uncond hTL hBC
  have htb1 := T.tb1_bound hTL hBC
  have etb0 : ((tbT0 : ℚ) : ℝ) = 502737 / 500000 * (249 / 100000) * (8481 / 10000 + 0 * 0) := by
    unfold tbT0; push_cast; ring
  have etb1 : ((tbT1 : ℚ) : ℝ) =
      502737 / 500000 * (249 / 100000) * (299 / 250000000 + 1 / 20 * (1789 / 100000000)) := by
    unfold tbT1; push_cast; ring
  rw [← etb0] at htb0
  rw [← etb1] at htb1
  -- budget identities (PROVED)
  have hb0 : ((N.Tc0 C Td0 : ℚ) : ℝ) + N.Ts0 + Td0 = C.roomT0 := by exact_mod_cast N.budget0 C Td0
  have hb1 : ((N.Tc1 C Td1 : ℚ) : ℝ) + N.Ts1 C + Td1 = C.roomT1 := by exact_mod_cast N.budget1 C Td1
  -- TAIL, k = 0
  have ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(Y.link F).t0 ρ‖ ≤ Y.T0 := by
    intro ρ hρ
    have e : (Y.link F).t0 ρ = ((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ + td0 ρ +
        T.tb 0 (fun _ => 0) ρ := by ring
    rw [e]
    have a1 := norm_add_le (((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ + td0 ρ)
      (T.tb 0 (fun _ => 0) ρ)
    have a2 := norm_add_le (((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) + ts0 ρ) (td0 ρ)
    have a3 := norm_add_le ((Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ) (ts0 ρ)
    have hY0 : Y.T0 = (tbT0 : ℝ) + C.roomT0 := rfl
    have hc : ‖(Y.link F).t0 ρ - ts0 ρ - td0 ρ - T.tb 0 (fun _ => 0) ρ‖ ≤ ((N.Tc0 C Td0 : ℚ) : ℝ) :=
      hO2.htc0 ρ hρ
    linarith [hts0 ρ hρ, htd0 ρ hρ, htb0 ρ hρ]
  -- POS: the denominator
  have hq9 : (0 : ℝ) < (C.cW : ℝ) - C.roomB - C.cAdv0one := by exact_mod_cast C.arith.2.2
  have hden : 0 < Y.W - Y.e0 * Y.Sw - F.adv0one := by
    have h1 := hI8.hW; have h2 := hDelta.hBw; have h3 := hI8.hAdv0one
    change (C.cW : ℝ) ≤ Y.W at h1
    change Y.e0 * Y.Sw ≤ (C.roomB : ℝ) at h2
    change F.adv0one ≤ (C.cAdv0one : ℝ) at h3
    linarith
  -- the window: e₀** ≤ ē
  have hT0nn : (0 : ℝ) ≤ (tbT0 : ℝ) + C.roomT0 := by
    have : (0 : ℚ) ≤ tbT0 + C.roomT0 := by have := C.hroomT0; unfold tbT0; linarith
    exact_mod_cast this
  have hSA0 : 0 ≤ Y.SA0 := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hA0nn : 0 ≤ F.adv0hat Y.ρhat :=
    Finset.sum_nonneg fun j _ => F.bnd_nonneg hreg j _ _ (hreg.2.2.2.2.2.1 j).1
  have he0s : (Y.link F).e0s ≤ (C.ebar : ℝ) := by
    rw [hebar]
    have h1 := hI8.hW; have h2 := hDelta.hBw; have h3 := hI8.hAdv0one
    have h4 := hDelta.hBS; have h5 := hI8.hAdv0hat
    change (C.cW : ℝ) ≤ Y.W at h1
    change Y.e0 * Y.Sw ≤ (C.roomB : ℝ) at h2
    change F.adv0one ≤ (C.cAdv0one : ℝ) at h3
    change Y.e0 * Y.SA0 ≤ (C.roomB : ℝ) at h4
    change F.adv0hat Y.ρhat ≤ (C.cAdv0hat : ℝ) at h5
    have hn0 : 0 ≤ Y.e0 * Y.SA0 + F.adv0hat Y.ρhat + ((tbT0 : ℝ) + C.roomT0) := by
      have := mul_nonneg (show 0 ≤ Y.e0 from hDelta.he0) hSA0; linarith
    show (Y.e0 * Y.SA0 + F.adv0hat Y.ρhat + ((tbT0 : ℝ) + C.roomT0)) / (Y.W - Y.e0 * Y.Sw - F.adv0one) ≤ _
    rw [div_le_div_iff₀ hden hq9]
    have hnum : Y.e0 * Y.SA0 + F.adv0hat Y.ρhat + ((tbT0 : ℝ) + C.roomT0) ≤
        (C.roomB : ℝ) + C.cAdv0hat + ((tbT0 : ℝ) + C.roomT0) := by linarith
    have hdd : (C.cW : ℝ) - C.roomB - C.cAdv0one ≤ Y.W - Y.e0 * Y.Sw - F.adv0one := by linarith
    have hnum2 : 0 ≤ (C.roomB : ℝ) + C.cAdv0hat + ((tbT0 : ℝ) + C.roomT0) := hn0.trans hnum
    nlinarith [mul_le_mul hnum hdd hq9.le hnum2]
  -- TAIL, k = 1, on the window only
  have ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - Y.ρhat| ≤ (Y.link F).e0s → ‖(Y.link F).t1 ρ‖ ≤ Y.T1 := by
    intro ρ hρ hwin0
    have hwin : |ρ - X.ρhat| ≤ (C.ebar : ℝ) := hwin0.trans he0s
    have e : (Y.link F).t1 ρ = ((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ + td1 ρ +
        T.tb 1 T.e ρ := by ring
    rw [e]
    have a1 := norm_add_le (((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ + td1 ρ) (T.tb 1 T.e ρ)
    have a2 := norm_add_le (((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) + ts1 ρ) (td1 ρ)
    have a3 := norm_add_le ((Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ) (ts1 ρ)
    have hY1 : Y.T1 = (tbT1 : ℝ) + C.roomT1 := rfl
    have hc : ‖(Y.link F).t1 ρ - ts1 ρ - td1 ρ - T.tb 1 T.e ρ‖ ≤ ((N.Tc1 C Td1 : ℚ) : ℝ) :=
      hO2.htc1 ρ hρ hwin
    linarith [hts1 ρ hρ hwin, htd1 ρ hρ, htb1 ρ hρ]
  -- I8
  have h8 : (Y.link F).toTestData.I8 := by
    refine C.i8_room _ hDelta.hStr1 hDelta.hStr0 hI8.hAdvhat hI8.hAdvone le_rfl hI8.hκ le_rfl hT0nn ?_
      hDelta.hBS hI8.hAdv0hat hI8.hW hDelta.hBw hI8.hAdv0one hI8.hD
    change 0 ≤ Y.e0 * Y.SA0 + F.adv0hat Y.ρhat + ((tbT0 : ℝ) + C.roomT0)
    have he0 : 0 ≤ Y.e0 := hDelta.he0
    have := mul_nonneg he0 hSA0
    linarith
  exact Y.theorem1_of_I6pieces_linked_V3 F hO2.hγ0 hO2.hγ1 hω hrot hDelta.he0 hDelta.he1 hDelta.hδ0 hDelta.hδ1
    ht0 ht1 hden hW hreg hHL h8

/-- The free O2 budget at `δ = 1/800` (numS8): `Tc1 ≥ 1.201·10⁻⁸ − Td1`, `Tc0 ≥ 4.998·10⁻⁴ − Td0`;
window `ē ≤ 1.830·10⁻³`. -/
theorem budget_d800 (Td0 Td1 : ℚ) : 1201 / 10 ^ 11 - Td1 ≤ numS8.Tc1 certD800 Td1 ∧
    4998 / 10 ^ 7 - Td0 ≤ numS8.Tc0 certD800 Td0 ∧ certD800.ebar ≤ 1830 / 10 ^ 6 := by
  obtain ⟨-, h1, h2⟩ := ts1_d800
  refine ⟨?_, ?_, ebar_vals.2.2⟩
  · unfold BudNums.Tc1; linarith
  · unfold BudNums.Tc0; linarith

/-- The free O2 budget at `δ = 1/400` (numS8): `Tc1 ≥ 9.34·10⁻⁹ − Td1`. -/
theorem budget_d400 (Td0 Td1 : ℚ) : 934 / 10 ^ 11 - Td1 ≤ numS8.Tc1 certD400 Td1 ∧
    4998 / 10 ^ 7 - Td0 ≤ numS8.Tc0 certD400 Td0 ∧ certD400.ebar ≤ 1898 / 10 ^ 6 := by
  obtain ⟨-, h1, h2⟩ := ts1_d400
  refine ⟨?_, ?_, ebar_vals.2.1⟩
  · unfold BudNums.Tc1; linarith
  · unfold BudNums.Tc0; linarith

/-- The free O2 budget at `δ = 1/200` (numS8): `Tc1 ≥ 3.99·10⁻⁹ − Td1`. -/
theorem budget_d200 (Td0 Td1 : ℚ) : 399 / 10 ^ 11 - Td1 ≤ numS8.Tc1 certD200 Td1 ∧
    4998 / 10 ^ 7 - Td0 ≤ numS8.Tc0 certD200 Td0 ∧ certD200.ebar ≤ 2033 / 10 ^ 6 := by
  obtain ⟨-, h1, h2⟩ := ts1_d200
  refine ⟨?_, ?_, ebar_vals.1⟩
  · unfold BudNums.Tc1; linarith
  · unfold BudNums.Tc0; linarith

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.rhohat_facts
#print axioms OAI.TotientAsymptotic.Erdos417F.theorem1_final2
#print axioms OAI.TotientAsymptotic.Erdos417F.budget_d800
#print axioms OAI.TotientAsymptotic.Erdos417F.budget_d400
#print axioms OAI.TotientAsymptotic.Erdos417F.budget_d200
