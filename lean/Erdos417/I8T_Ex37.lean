import Erdos417.CertI8
import Erdos417.Theorem1A

/-!
# I8 with the EXACT low-U level-2 merge mass (R2-Q5, 1 Jan 2027). NEW file; nothing else changed.

Source: `erdos417/LEP86_mass/lowU_exact/R2Q5/I8_ex37.json` (generator `erdos417/R2Q5_FR/gen_i8t_ex37.py`,
a copy of `gen_i8t.py` with this header). Nominals: the tail-fixed A and N nominals of `I8T_Tailfix.lean`
with the level-2 deletion cells at U ≤ 2.91 of the 37 heaviest bottoms replaced by the EXACT merged
fraction (true merge inequality, all Q in (3500, 2.5e8], `lowU_exact/cmerge.c`); those cells carry no HL
error (per-cell classes, `lowU_exact/i8_cls.py`), so the Adv constants sum only over the other cells.
Each instance: `arith` (★★_ε) by `norm_num` over ℚ, `i8`, `theorem1A_numeric`, and the room part
(as `CertI8Room`): `arith_d100`, `arith_d200` certify the half-plane `Tc1 + S·Tc0 ≤ R` at δ = 1/100, 1/200.

## CAVEATS (numeric instances for a MODEL, not a proof of I8 for the true primes)
1. The nominal is EVIDENCE (Monte-Carlo merges, calibration tables, family constant c = 0.72, family tail
   in the pure K = 1 model; LEP-86's exact family shows K = 2 share 0.16-0.24 falling with p).
2. Kernel sums are floating point; the I8 quantities are float evaluations rounded the safe way to
   rationals. Lean checks only the final rational inequalities.
3. B₀ = SA₀ = Sw = Str₀ = Str₁ = 0 (e_bin = 0).
4. The Hardy–Littlewood input enters through `HLBoundsV2`; the parity constants at tolerance δ are the
   certificate's scaled by δ/epsCert (a MODELLING input, as in `CertI8Room`).
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace TestData

/-! ## Ex37_A_h28: nominal `cfam_A_ex37.npz`, walls `rel_h28_c1.00_yK.npy`; certificate ε = 6254599162492145/288230376151711744; float δ_max with tail ≈ 0.022146222461835112; room δ=1/100: R = 3.0320e-08, S = 7.9950e-07; δ=1/200: R = 4.2700e-08, S = 7.4100e-07 -/
namespace Ex37_A_h28

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 10564409 / 200000000000000
def cAdvone : ℚ := 402899307 / 1000000000000000
def cT1 : ℚ := 520537623207 / 100000000000000000000
def cKappa : ℚ := 6448227353174715 / 9444732965739290427392
def cT0 : ℚ := 1055890835307 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 269511390197 / 125000000000000
def cW : ℚ := 319769081915481 / 200000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 2031835118407 / 125000000000000
def cNormD : ℚ := 4818438858177857 / 78125000000000000000000
def epsCert : ℚ := 6254599162492145 / 288230376151711744

theorem arith :
    cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + cT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - cB0Sw - cAdv0one := by
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem i8 (d : TestData)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hq, hq4, hq9⟩ := arith
  have hfin : (cStr1 : ℝ) + cStr0 + cAdvhat
      + (((cB0SA0 : ℝ) + cAdv0hat + cT0) / ((cW : ℝ) - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD := by exact_mod_cast hq
  have hden : (0 : ℝ) < (cW : ℝ) - cB0Sw - cAdv0one := by exact_mod_cast hq9
  exact i8_of_consts d _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (by exact_mod_cast hq4) h5 h6 h7 hT0
    hnum0 hBS hA0 hW hBw hA1 hden hD hfin

/-- Theorem 1 for OpenAI's true `A`-functions with this numeric I8. -/
theorem theorem1A_numeric (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-! ### Room (as `CertI8Room`) -/
def aAdvhat (δ : ℚ) : ℚ := δ / epsCert * cAdvhat
def aAdvone (δ : ℚ) : ℚ := δ / epsCert * cAdvone
def aAdv0hat (δ : ℚ) : ℚ := δ / epsCert * cAdv0hat
def aAdv0one (δ : ℚ) : ℚ := δ / epsCert * cAdv0one

def ArithOK (δ R S : ℚ) : Prop :=
  0 < cW - cB0Sw - aAdv0one δ ∧ 0 ≤ aAdvone δ ∧
  cKappa + aAdvone δ / (cW - cB0Sw - aAdv0one δ) ≤ S ∧
  cStr1 + cStr0 + aAdvhat δ + ((cB0SA0 + aAdv0hat δ + cT0) / (cW - cB0Sw - aAdv0one δ)) * aAdvone δ
    + cT1 + cKappa * cT0 + R < cNormD

theorem arith_d100 : ArithOK (1 / 100) (379 / 12500000000) (1599 / 2000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem arith_d200 : ArithOK (1 / 200) (427 / 10000000000) (741 / 1000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem room_hfin (Str1 Str0 A1 B1 A0 B0SA0 B0Sw B0 T1 κ T0 W N Tc1 Tc0 R S : ℝ)
    (hTc0 : 0 ≤ Tc0) (hS : κ + B1 / (W - B0Sw - B0) ≤ S)
    (hR : Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0 + R < N)
    (hroom : Tc1 + S * Tc0 ≤ R) :
    Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
      + κ * (T0 + Tc0) < N := by
  have h3 : Tc0 * (κ + B1 / (W - B0Sw - B0)) ≤ S * Tc0 := by
    rw [mul_comm S]; exact mul_le_mul_of_nonneg_left hS hTc0
  calc Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
        + κ * (T0 + Tc0)
      = (Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0)
        + Tc1 + Tc0 * (κ + B1 / (W - B0Sw - B0)) := by ring
    _ < N := by linarith

theorem i8_room (d : TestData) (δ R S : ℚ) (hq : ArithOK δ R S) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (S : ℝ) * Tc0 ≤ (R : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat δ : ℝ))
    (h4 : d.Advone ≤ (aAdvone δ : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat δ : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (aAdv0one δ : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hden, ha4, hS, hR⟩ := hq
  have hdenR : (0 : ℝ) < (cW : ℝ) - cB0Sw - aAdv0one δ := by exact_mod_cast hden
  have ha4R : (0 : ℝ) ≤ (aAdvone δ : ℝ) := by exact_mod_cast ha4
  have hSR : (cKappa : ℝ) + (aAdvone δ : ℝ) / ((cW : ℝ) - cB0Sw - aAdv0one δ) ≤ (S : ℝ) := by
    exact_mod_cast hS
  have hRR : (cStr1 : ℝ) + cStr0 + aAdvhat δ
      + (((cB0SA0 : ℝ) + aAdv0hat δ + cT0) / ((cW : ℝ) - cB0Sw - aAdv0one δ)) * aAdvone δ
      + cT1 + cKappa * cT0 + R < cNormD := by exact_mod_cast hR
  have hfin := room_hfin (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) (aAdv0hat δ) cB0SA0 cB0Sw
    (aAdv0one δ) cT1 cKappa cT0 cW cNormD Tc1 Tc0 R S hTc0 hSR hRR hroom
  exact i8_of_consts d (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) ((cT1 : ℝ) + Tc1) cKappa
    ((cT0 : ℝ) + Tc0) cB0SA0 (aAdv0hat δ) cW cB0Sw (aAdv0one δ) cNormD h1 h2 h3 h4 ha4R h5 h6 h7
    hT0 hnum0 hBS hA0 hW hBw hA1 hdenR hD hfin

/-- Theorem 1 at HL tolerance `δ = 1/100` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d100 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((1599 / 2000000000) : ℚ) : ℝ) * Tc0 ≤ (((379 / 12500000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/100) (379 / 12500000000) (1599 / 2000000000) arith_d100 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-- Theorem 1 at HL tolerance `δ = 1/200` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d200 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((741 / 1000000000) : ℚ) : ℝ) * Tc0 ≤ (((427 / 10000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/200) (427 / 10000000000) (741 / 1000000000) arith_d200 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end Ex37_A_h28

/-! ## Ex37_N_h28: nominal `cfam_N_ex37.npz`, walls `rel_h28_c1.00_yK.npy`; certificate ε = 7782220156096217/576460752303423488; float δ_max with tail ≈ 0.013870532697296739; room δ=1/100: R = 1.1260e-08, S = 9.0350e-07; δ=1/200: R = 2.5740e-08, S = 8.3190e-07 -/
namespace Ex37_N_h28

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 19185887 / 500000000000000
def cAdvone : ℚ := 1169799 / 4000000000000
def cT1 : ℚ := 520537623207 / 100000000000000000000
def cKappa : ℚ := 7184601744920075 / 9444732965739290427392
def cT0 : ℚ := 1055890835307 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1475445954669 / 1000000000000000
def cW : ℚ := 1525991935634877 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 1109588093967 / 100000000000000
def cNormD : ℚ := 3668473490497351 / 78125000000000000000000
def epsCert : ℚ := 7782220156096217 / 576460752303423488

theorem arith :
    cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + cT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - cB0Sw - cAdv0one := by
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem i8 (d : TestData)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hq, hq4, hq9⟩ := arith
  have hfin : (cStr1 : ℝ) + cStr0 + cAdvhat
      + (((cB0SA0 : ℝ) + cAdv0hat + cT0) / ((cW : ℝ) - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD := by exact_mod_cast hq
  have hden : (0 : ℝ) < (cW : ℝ) - cB0Sw - cAdv0one := by exact_mod_cast hq9
  exact i8_of_consts d _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (by exact_mod_cast hq4) h5 h6 h7 hT0
    hnum0 hBS hA0 hW hBw hA1 hden hD hfin

/-- Theorem 1 for OpenAI's true `A`-functions with this numeric I8. -/
theorem theorem1A_numeric (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-! ### Room (as `CertI8Room`) -/
def aAdvhat (δ : ℚ) : ℚ := δ / epsCert * cAdvhat
def aAdvone (δ : ℚ) : ℚ := δ / epsCert * cAdvone
def aAdv0hat (δ : ℚ) : ℚ := δ / epsCert * cAdv0hat
def aAdv0one (δ : ℚ) : ℚ := δ / epsCert * cAdv0one

def ArithOK (δ R S : ℚ) : Prop :=
  0 < cW - cB0Sw - aAdv0one δ ∧ 0 ≤ aAdvone δ ∧
  cKappa + aAdvone δ / (cW - cB0Sw - aAdv0one δ) ≤ S ∧
  cStr1 + cStr0 + aAdvhat δ + ((cB0SA0 + aAdv0hat δ + cT0) / (cW - cB0Sw - aAdv0one δ)) * aAdvone δ
    + cT1 + cKappa * cT0 + R < cNormD

theorem arith_d100 : ArithOK (1 / 100) (563 / 50000000000) (1807 / 2000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem arith_d200 : ArithOK (1 / 200) (1287 / 50000000000) (8319 / 10000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem room_hfin (Str1 Str0 A1 B1 A0 B0SA0 B0Sw B0 T1 κ T0 W N Tc1 Tc0 R S : ℝ)
    (hTc0 : 0 ≤ Tc0) (hS : κ + B1 / (W - B0Sw - B0) ≤ S)
    (hR : Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0 + R < N)
    (hroom : Tc1 + S * Tc0 ≤ R) :
    Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
      + κ * (T0 + Tc0) < N := by
  have h3 : Tc0 * (κ + B1 / (W - B0Sw - B0)) ≤ S * Tc0 := by
    rw [mul_comm S]; exact mul_le_mul_of_nonneg_left hS hTc0
  calc Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
        + κ * (T0 + Tc0)
      = (Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0)
        + Tc1 + Tc0 * (κ + B1 / (W - B0Sw - B0)) := by ring
    _ < N := by linarith

theorem i8_room (d : TestData) (δ R S : ℚ) (hq : ArithOK δ R S) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (S : ℝ) * Tc0 ≤ (R : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat δ : ℝ))
    (h4 : d.Advone ≤ (aAdvone δ : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat δ : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (aAdv0one δ : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hden, ha4, hS, hR⟩ := hq
  have hdenR : (0 : ℝ) < (cW : ℝ) - cB0Sw - aAdv0one δ := by exact_mod_cast hden
  have ha4R : (0 : ℝ) ≤ (aAdvone δ : ℝ) := by exact_mod_cast ha4
  have hSR : (cKappa : ℝ) + (aAdvone δ : ℝ) / ((cW : ℝ) - cB0Sw - aAdv0one δ) ≤ (S : ℝ) := by
    exact_mod_cast hS
  have hRR : (cStr1 : ℝ) + cStr0 + aAdvhat δ
      + (((cB0SA0 : ℝ) + aAdv0hat δ + cT0) / ((cW : ℝ) - cB0Sw - aAdv0one δ)) * aAdvone δ
      + cT1 + cKappa * cT0 + R < cNormD := by exact_mod_cast hR
  have hfin := room_hfin (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) (aAdv0hat δ) cB0SA0 cB0Sw
    (aAdv0one δ) cT1 cKappa cT0 cW cNormD Tc1 Tc0 R S hTc0 hSR hRR hroom
  exact i8_of_consts d (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) ((cT1 : ℝ) + Tc1) cKappa
    ((cT0 : ℝ) + Tc0) cB0SA0 (aAdv0hat δ) cW cB0Sw (aAdv0one δ) cNormD h1 h2 h3 h4 ha4R h5 h6 h7
    hT0 hnum0 hBS hA0 hW hBw hA1 hdenR hD hfin

/-- Theorem 1 at HL tolerance `δ = 1/100` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d100 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((1807 / 2000000000) : ℚ) : ℝ) * Tc0 ≤ (((563 / 50000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/100) (563 / 50000000000) (1807 / 2000000000) arith_d100 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-- Theorem 1 at HL tolerance `δ = 1/200` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d200 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((8319 / 10000000000) : ℚ) : ℝ) * Tc0 ≤ (((1287 / 50000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/200) (1287 / 50000000000) (8319 / 10000000000) arith_d200 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end Ex37_N_h28

end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_A_h28.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_A_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_A_h28.theorem1A_room_d200
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_N_h28.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_N_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_N_h28.theorem1A_room_d200
