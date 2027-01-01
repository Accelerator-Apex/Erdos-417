import Erdos417.I6Final
import Erdos417.Theorem1LogicV3
import Erdos417.TailKS_NumA2
import Erdos417.CertI8R_200
import Erdos417.CertI8R_400
import Erdos417.CertI8R_800

/-!
# The budget of the `k = 0, 1` tails at smaller HL tolerance (helper BD-72, round 3, 26 Dec 2026)

* `RoomCert`: an I8 certificate with rooms (structure of `I6Final` §4) whose tail constants are EXACTLY the Lean tb
  values `tbT0 = sf·r·X₀`, `tbT1 = sf·r·(Ŝ₁ + P₁/20)`. Instances `certD200`, `certD400`, `certD800` from CB-23's
  `CertI8R_{200,400,800}` (worst nominal `corner_bootlo_s8`, HL tolerance `δ = 1/200, 1/400, 1/800`).
* `RoomCert.ebar`: the window radius `ē = (roomB + Adv₀hat + tbT0 + roomT0)/(W − roomB − Adv₀one)` (`e₀** ≤ ē`).
* `BudNums`: the numeric model inputs of the ts bound (`ρ̂ ≥ ρ_lo ≥ 1/2`, `W ≤ W_up`, `ετ ≤ ετ̄`, `εS ≤ εS̄`).
* `Ts1 = F̄ (2ρ_lo(1−ρ_lo) + ē) W_up` (ts at `k = 1` on the window, Lemma MAD, ID9 R7.3), `Ts0 = F̄ W_up`
  (ts at `k = 0` on `[0,1]`), `F̄ = 10⁻¹⁰⁰ + 10⁻³⁰ + εS̄ + ετ̄`.
* **The O2 budget** `Tc1 := roomT1 − Ts1 − Td1`, `Tc0 := roomT0 − Ts0 − Td0` (explicit rationals once `Td` is fixed):
  the budget identity `Tc + Ts + Td = room` holds by definition (`budget1`, `budget0`), and the numbers are
  certified by `norm_num` (`ts1_d200`, `ts1_d400`, `ts1_d800`).
* `TSData.atom_le`: the per-atom relative re-split mass `≤ F̄` (from `TSData.Valid`, as in `ts_bound_full`).
* `TLData.tb0_bound_uncond`: tb at `k = 0` WITHOUT the `NumA` hypothesis (`X0_le_8481_uncond`, TailKS_NumA2).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory Real
open scoped Topology

/-- tb₀ constant (= `TLData.tb0_bound`'s right side). -/
def tbT0 : ℚ := 502737 / 500000 * (249 / 100000) * (8481 / 10000)
/-- tb₁ constant (= `TLData.tb1_bound`'s right side). -/
def tbT1 : ℚ := 502737 / 500000 * (249 / 100000) * (299 / 250000000 + 1 / 20 * (1789 / 100000000))

/-- An I8 certificate with rooms whose tail constants are the Lean tb values. -/
structure RoomCert where
  delta : ℚ
  roomStr : ℚ
  roomB : ℚ
  roomT0 : ℚ
  roomT1 : ℚ
  cAdvhat : ℚ
  cAdvone : ℚ
  cAdv0hat : ℚ
  cAdv0one : ℚ
  cKappa : ℚ
  cW : ℚ
  cNormD : ℚ
  arith : roomStr + roomStr + cAdvhat + ((roomB + cAdv0hat + (tbT0 + roomT0)) / (cW - roomB - cAdv0one)) * cAdvone
      + (tbT1 + roomT1) + cKappa * (tbT0 + roomT0) < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - roomB - cAdv0one
  hroomT0 : 0 ≤ roomT0
  hroomB : 0 ≤ roomB
  hNormD : 0 < cNormD
  hW : 0 < cW

namespace RoomCert

variable (C : RoomCert)

/-- The window radius: an upper bound for `e₀**`. -/
def ebar : ℚ := (C.roomB + C.cAdv0hat + (tbT0 + C.roomT0)) / (C.cW - C.roomB - C.cAdv0one)

/-- **I8 with rooms** for a `RoomCert`. -/
theorem i8_room (d : TestData)
    (h1 : d.Str₁ ≤ (C.roomStr : ℝ)) (h2 : d.Str₀ ≤ (C.roomStr : ℝ)) (h3 : d.Advhat ≤ (C.cAdvhat : ℝ))
    (h4 : d.Advone ≤ (C.cAdvone : ℝ)) (h5 : d.T₁ ≤ (tbT1 : ℝ) + C.roomT1) (h6 : |d.κ| ≤ (C.cKappa : ℝ))
    (h7 : d.T₀ ≤ (tbT0 : ℝ) + C.roomT0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (C.roomB : ℝ)) (hA0 : d.Adv₀hat ≤ (C.cAdv0hat : ℝ)) (hW : (C.cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (C.roomB : ℝ)) (hA1 : d.Adv₀one ≤ (C.cAdv0one : ℝ))
    (hD : (C.cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hq, hq4, hq9⟩ := C.arith
  have hfin : (C.roomStr : ℝ) + C.roomStr + C.cAdvhat
      + (((C.roomB : ℝ) + C.cAdv0hat + ((tbT0 : ℝ) + C.roomT0)) / ((C.cW : ℝ) - C.roomB - C.cAdv0one)) * C.cAdvone
      + ((tbT1 : ℝ) + C.roomT1) + C.cKappa * ((tbT0 : ℝ) + C.roomT0) < C.cNormD := by exact_mod_cast hq
  have hden : (0 : ℝ) < (C.cW : ℝ) - C.roomB - C.cAdv0one := by exact_mod_cast hq9
  exact TestData.i8_of_consts d C.roomStr C.roomStr C.cAdvhat C.cAdvone ((tbT1 : ℝ) + C.roomT1) C.cKappa
    ((tbT0 : ℝ) + C.roomT0) C.roomB C.cAdv0hat C.cW C.roomB C.cAdv0one C.cNormD h1 h2 h3 h4
    (by exact_mod_cast hq4) h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hden hD hfin

end RoomCert

/-! ## The three certificates of CB-23 (worst nominal `corner_bootlo_s8`) -/

theorem tbT0_eq : tbT0 = 1061664411753 / 500000000000000 := by unfold tbT0; norm_num
theorem tbT1_eq : tbT1 = 523383905853 / 100000000000000000000 := by unfold tbT1; norm_num

section Inst
open TestData

/-- HL tolerance `δ = 1/200`. -/
def certD200 : RoomCert where
  delta := RoomS8_d200.delta
  roomStr := RoomS8_d200.roomStr
  roomB := RoomS8_d200.roomB
  roomT0 := RoomS8_d200.roomT0
  roomT1 := RoomS8_d200.roomT1
  cAdvhat := RoomS8_d200.cAdvhat
  cAdvone := RoomS8_d200.cAdvone
  cAdv0hat := RoomS8_d200.cAdv0hat
  cAdv0one := RoomS8_d200.cAdv0one
  cKappa := RoomS8_d200.cKappa
  cW := RoomS8_d200.cW
  cNormD := RoomS8_d200.cNormD
  arith := by
    have h := RoomS8_d200.arith_room
    have e0 : RoomS8_d200.cT0 = tbT0 := by rw [tbT0_eq]; unfold RoomS8_d200.cT0; norm_num
    have e1 : RoomS8_d200.cT1 = tbT1 := by rw [tbT1_eq]; unfold RoomS8_d200.cT1; norm_num
    rwa [e0, e1] at h
  hroomT0 := by unfold RoomS8_d200.roomT0; norm_num
  hroomB := by unfold RoomS8_d200.roomB; norm_num
  hNormD := by unfold RoomS8_d200.cNormD; norm_num
  hW := by unfold RoomS8_d200.cW; norm_num

/-- HL tolerance `δ = 1/400`. -/
def certD400 : RoomCert where
  delta := RoomS8_d400.delta
  roomStr := RoomS8_d400.roomStr
  roomB := RoomS8_d400.roomB
  roomT0 := RoomS8_d400.roomT0
  roomT1 := RoomS8_d400.roomT1
  cAdvhat := RoomS8_d400.cAdvhat
  cAdvone := RoomS8_d400.cAdvone
  cAdv0hat := RoomS8_d400.cAdv0hat
  cAdv0one := RoomS8_d400.cAdv0one
  cKappa := RoomS8_d400.cKappa
  cW := RoomS8_d400.cW
  cNormD := RoomS8_d400.cNormD
  arith := by
    have h := RoomS8_d400.arith_room
    have e0 : RoomS8_d400.cT0 = tbT0 := by rw [tbT0_eq]; unfold RoomS8_d400.cT0; norm_num
    have e1 : RoomS8_d400.cT1 = tbT1 := by rw [tbT1_eq]; unfold RoomS8_d400.cT1; norm_num
    rwa [e0, e1] at h
  hroomT0 := by unfold RoomS8_d400.roomT0; norm_num
  hroomB := by unfold RoomS8_d400.roomB; norm_num
  hNormD := by unfold RoomS8_d400.cNormD; norm_num
  hW := by unfold RoomS8_d400.cW; norm_num

/-- HL tolerance `δ = 1/800`. -/
def certD800 : RoomCert where
  delta := RoomS8_d800.delta
  roomStr := RoomS8_d800.roomStr
  roomB := RoomS8_d800.roomB
  roomT0 := RoomS8_d800.roomT0
  roomT1 := RoomS8_d800.roomT1
  cAdvhat := RoomS8_d800.cAdvhat
  cAdvone := RoomS8_d800.cAdvone
  cAdv0hat := RoomS8_d800.cAdv0hat
  cAdv0one := RoomS8_d800.cAdv0one
  cKappa := RoomS8_d800.cKappa
  cW := RoomS8_d800.cW
  cNormD := RoomS8_d800.cNormD
  arith := by
    have h := RoomS8_d800.arith_room
    have e0 : RoomS8_d800.cT0 = tbT0 := by rw [tbT0_eq]; unfold RoomS8_d800.cT0; norm_num
    have e1 : RoomS8_d800.cT1 = tbT1 := by rw [tbT1_eq]; unfold RoomS8_d800.cT1; norm_num
    rwa [e0, e1] at h
  hroomT0 := by unfold RoomS8_d800.roomT0; norm_num
  hroomB := by unfold RoomS8_d800.roomB; norm_num
  hNormD := by unfold RoomS8_d800.cNormD; norm_num
  hW := by unfold RoomS8_d800.cW; norm_num

end Inst

/-! ## Budget numbers -/

/-- Numeric model inputs of the ts bound. -/
structure BudNums where
  rlo : ℚ
  Wup : ℚ
  etau : ℚ
  eS : ℚ
  hrlo : 1 / 2 ≤ rlo
  hrlo1 : rlo ≤ 1
  hetau : 0 ≤ etau
  heS : 0 ≤ eS

namespace BudNums

variable (N : BudNums)

/-- `F̄ = 10⁻¹⁰⁰ + 10⁻³⁰ + εS̄ + ετ̄`. -/
def Fb : ℚ := 1 / 10 ^ 100 + 1 / 10 ^ 30 + N.eS + N.etau

theorem Fb_nonneg : (0 : ℝ) ≤ (N.Fb : ℝ) := by
  have := N.hetau; have := N.heS
  have h : (0 : ℚ) ≤ N.Fb := by unfold Fb; positivity
  exact_mod_cast h

/-- ts at `k = 1` on the window. -/
def Ts1 (C : RoomCert) : ℚ := N.Fb * ((2 * N.rlo * (1 - N.rlo) + C.ebar) * N.Wup)
/-- ts at `k = 0` on `[0,1]`. -/
def Ts0 : ℚ := N.Fb * N.Wup

/-- **The free O2 budget at `k = 1`.** -/
def Tc1 (C : RoomCert) (Td1 : ℚ) : ℚ := C.roomT1 - N.Ts1 C - Td1
/-- **The free O2 budget at `k = 0`.** -/
def Tc0 (C : RoomCert) (Td0 : ℚ) : ℚ := C.roomT0 - N.Ts0 - Td0

/-- **hbud at `k = 1`, PROVED**: `Tc1 + Ts1 + Td1 = roomT1`. -/
theorem budget1 (C : RoomCert) (Td1 : ℚ) : N.Tc1 C Td1 + N.Ts1 C + Td1 = C.roomT1 := by unfold Tc1; ring
/-- **hbud at `k = 0`, PROVED**: `Tc0 + Ts0 + Td0 = roomT0`. -/
theorem budget0 (C : RoomCert) (Td0 : ℚ) : N.Tc0 C Td0 + N.Ts0 + Td0 = C.roomT0 := by unfold Tc0; ring

end BudNums

/-- The numbers used (ID9 R6 worst-U bound `ετ ≤ 7.56·10⁻⁸`, PROVED in model M1–M4 + H_W; `εS ≤ 10⁻¹⁰⁰`
(case S, `exp(−e^{150})`); `ρ̂ ≥ 0.8869` and `W ≤ 1.4895` for the nominal `corner_bootlo_s8`
(`ρ̂ = 0.886958…`, `W = 1.489435…`, computed)). -/
def numS8 : BudNums where
  rlo := 8869 / 10000
  Wup := 14895 / 10000
  etau := 756 / 10 ^ 10
  eS := 1 / 10 ^ 100
  hrlo := by norm_num
  hrlo1 := by norm_num
  hetau := by norm_num
  heS := by norm_num

/-- `δ = 1/200`: `Ts1 ≤ 2.2820·10⁻⁸`, free O2 budget `roomT1 − Ts1 ≥ 3.99·10⁻⁹`; `k = 0`: `roomT0 − Ts0 ≥ 4.998·10⁻⁴`. -/
theorem ts1_d200 : numS8.Ts1 certD200 ≤ 22820 / 10 ^ 12 ∧ 399 / 10 ^ 11 ≤ certD200.roomT1 - numS8.Ts1 certD200 ∧
    4998 / 10 ^ 7 ≤ certD200.roomT0 - numS8.Ts0 := by
  simp only [BudNums.Ts1, BudNums.Ts0, BudNums.Fb, RoomCert.ebar, numS8, certD200, tbT0,
    TestData.RoomS8_d200.roomB, TestData.RoomS8_d200.cAdv0hat, TestData.RoomS8_d200.roomT0,
    TestData.RoomS8_d200.cW, TestData.RoomS8_d200.cAdv0one, TestData.RoomS8_d200.roomT1]
  norm_num

/-- `δ = 1/400`: `Ts1 ≤ 2.2805·10⁻⁸`, free O2 budget `≥ 9.34·10⁻⁹`. -/
theorem ts1_d400 : numS8.Ts1 certD400 ≤ 22805 / 10 ^ 12 ∧ 934 / 10 ^ 11 ≤ certD400.roomT1 - numS8.Ts1 certD400 ∧
    4998 / 10 ^ 7 ≤ certD400.roomT0 - numS8.Ts0 := by
  simp only [BudNums.Ts1, BudNums.Ts0, BudNums.Fb, RoomCert.ebar, numS8, certD400, tbT0,
    TestData.RoomS8_d400.roomB, TestData.RoomS8_d400.cAdv0hat, TestData.RoomS8_d400.roomT0,
    TestData.RoomS8_d400.cW, TestData.RoomS8_d400.cAdv0one, TestData.RoomS8_d400.roomT1]
  norm_num

/-- `δ = 1/800`: `Ts1 ≤ 2.2797·10⁻⁸`, free O2 budget `≥ 1.201·10⁻⁸`. -/
theorem ts1_d800 : numS8.Ts1 certD800 ≤ 22797 / 10 ^ 12 ∧ 1201 / 10 ^ 11 ≤ certD800.roomT1 - numS8.Ts1 certD800 ∧
    4998 / 10 ^ 7 ≤ certD800.roomT0 - numS8.Ts0 := by
  simp only [BudNums.Ts1, BudNums.Ts0, BudNums.Fb, RoomCert.ebar, numS8, certD800, tbT0,
    TestData.RoomS8_d800.roomB, TestData.RoomS8_d800.cAdv0hat, TestData.RoomS8_d800.roomT0,
    TestData.RoomS8_d800.cW, TestData.RoomS8_d800.cAdv0one, TestData.RoomS8_d800.roomT1]
  norm_num

/-- The window radii `ē` (so the `k = 1` tail is needed only on `|ρ − ρ̂| ≤ ē`). -/
theorem ebar_vals : certD200.ebar ≤ 2033 / 10 ^ 6 ∧ certD400.ebar ≤ 1898 / 10 ^ 6 ∧ certD800.ebar ≤ 1830 / 10 ^ 6 := by
  simp only [RoomCert.ebar, certD200, certD400, certD800, tbT0,
    TestData.RoomS8_d200.roomB, TestData.RoomS8_d200.cAdv0hat, TestData.RoomS8_d200.roomT0,
    TestData.RoomS8_d200.cW, TestData.RoomS8_d200.cAdv0one,
    TestData.RoomS8_d400.roomB, TestData.RoomS8_d400.cAdv0hat, TestData.RoomS8_d400.roomT0,
    TestData.RoomS8_d400.cW, TestData.RoomS8_d400.cAdv0one,
    TestData.RoomS8_d800.roomB, TestData.RoomS8_d800.cAdv0hat, TestData.RoomS8_d800.roomT0,
    TestData.RoomS8_d800.cW, TestData.RoomS8_d800.cAdv0one]
  norm_num

/-! ## ts per atom, tb₀ without NumA -/

variable {ι : Type} [Fintype ι]

open Erdos417TS in
/-- The per-atom relative re-split mass is `≤ 10⁻¹⁰⁰ + 10⁻³⁰ + εS + ετ` (from `TSData.Valid`). -/
theorem TSData.atom_le (D : TSData ι) (w f : ι → ℝ) (ts : ℝ → ℂ) (hD : D.Valid w f ts) (a : ι) :
    ∑ c ∈ D.C a, D.p a c * (D.μ c).real (D.Bad c) ≤ 1e-100 + 1e-30 + D.εS + D.ετ := by
  classical
  have hu : (585 : ℝ) ≤ D.u0 := by linarith [hD.hu1]
  have hu0 : (0 : ℝ) ≤ D.u0 := by linarith
  have hconf : ∀ c, ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0) →
      (D.μ c).real (D.Bad c) ≤ 1e-100 + 1e-30 + D.εS := by
    intro c hc
    refine (measureReal_mono (hD.hcov c hc)).trans ?_
    have a1 := measureReal_union_le (μ := D.μ c)
      ((⋃ g ∈ (D.v c).divisors.filter (· ≤ D.TX c), ⋃ A ∈ Finset.Icc 1 (D.TX c / g), D.E c g A) ∪
        (⋃ g ∈ (D.v c).divisors, ⋃ A ∈ Finset.Icc 1 (D.T3 c), D.E c g A)) (D.ES c)
    have a2 := measureReal_union_le (μ := D.μ c)
      (⋃ g ∈ (D.v c).divisors.filter (· ≤ D.TX c), ⋃ A ∈ Finset.Icc 1 (D.TX c / g), D.E c g A)
      (⋃ g ∈ (D.v c).divisors, ⋃ A ∈ Finset.Icc 1 (D.T3 c), D.E c g A)
    have hX := lemmaX_mass (D.μ c) D.u0 hu0 (D.v c) (D.TX c) (D.E c) (D.M c) (hD.hL64X c) (hD.hL62X c)
    have hcard : ((D.v c).divisors.filter (· ≤ D.TX c)).card ≤ D.TX c := (Erdos417LemmaX.card_le (D.v c) (D.TX c)).1
    have hXn := lemmaX_numeric D.u0 hu _ (D.TX c)
      ((by exact_mod_cast hcard : (((D.v c).divisors.filter (· ≤ D.TX c)).card : ℝ) ≤ D.TX c).trans (hD.hTX c))
      (hD.hTX c)
    have h3 := lemmaX3_mass (D.μ c) D.u0 hu0 (D.v c) (D.T3 c) (D.E c) (D.M c) (hD.hL643 c hc) (hD.hL623 c hc)
    have h3n := lemmaX3_h016 D.u0 hD.hu1 hD.hu2 _ (D.T3 c) hc (hD.hT3 c)
    linarith [hD.hS c hc]
  have := atom_split_le (D.C a) (D.p a) (fun c => (D.μ c).real (D.Bad c))
    (fun c => ((D.v c).divisors.card : ℝ) ≤ exp (0.95 * D.u0)) (1e-100 + 1e-30 + D.εS) D.ετ
    (by linarith [hD.hεS]) (hD.hp a) (hD.hp1 a) (fun c _ hc => hconf c hc) (by convert hD.hτ a)
  linarith

namespace TLData

open Erdos417.I6Lip Erdos417.TailKS Erdos417.I6Lip.TailKSNum

variable {ι' : Type} (T : TLData ι')

/-- **tb at `k = 0` WITHOUT NumA** (`X0_le_8481_uncond`): `‖tb₀(ρ)‖ ≤ tbT0`. -/
theorem tb0_bound_uncond (hT : T.Valid) (hBC : BCData) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖T.tb 0 (fun _ => 0) ρ‖ ≤
      502737 / 500000 * (249 / 100000) * (8481 / 10000 + 0 * 0) := by
  intro ρ hρ
  have hS : ∀ σ, sigStar lamC gamC T.rho T.a1 T.uc T.vmin ≤ σ → ‖Xi bC lamC 0 σ‖ ≤ 8481 / 10000 :=
    fun σ hσ => (norm_Xi_le_Xi0 bC lamC lamC_pos 0 σ).trans (X0_le_8481_uncond σ (hT.hσ0.trans hσ))
  exact Erdos417.TailFMLink.tl_k1_factM T.a T.f (fun i => Kk bC lamC gamC (sigV lamC gamC T.rho (T.v0 i)) 0)
    T.q T.dep (fun i => T.uc - T.a1 * T.v0 i) T.d (fun _ => 0) (8481 / 10000) 0 0 _ ρ hT.ha hT.hf
    (fun i => integrableOn_Kk lamC_pos gamC_pos _ 0 (hT.hwc i)) hT.hdep hT.hdd hT.hq hT.hq0 hT.hq1
    (fun i => hT_of_sup lamC_pos gamC_pos 0 hT.hρ hT.hvmin hT.ha1 hS (hT.hv i) (hT.hwc i))
    (fun _ => by simp) (by norm_num) (by norm_num) hT.hsum (T.mass_le hT hBC) hρ

end TLData

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.RoomCert.i8_room
#print axioms OAI.TotientAsymptotic.Erdos417F.certD200
#print axioms OAI.TotientAsymptotic.Erdos417F.certD400
#print axioms OAI.TotientAsymptotic.Erdos417F.certD800
#print axioms OAI.TotientAsymptotic.Erdos417F.BudNums.budget1
#print axioms OAI.TotientAsymptotic.Erdos417F.BudNums.budget0
#print axioms OAI.TotientAsymptotic.Erdos417F.ts1_d200
#print axioms OAI.TotientAsymptotic.Erdos417F.ts1_d400
#print axioms OAI.TotientAsymptotic.Erdos417F.ts1_d800
#print axioms OAI.TotientAsymptotic.Erdos417F.ebar_vals
#print axioms OAI.TotientAsymptotic.Erdos417F.TSData.atom_le
#print axioms OAI.TotientAsymptotic.Erdos417F.TLData.tb0_bound_uncond
