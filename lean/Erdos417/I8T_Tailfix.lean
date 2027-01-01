import Erdos417.CertI8
import Erdos417.Theorem1A

/-!
# I8 with the empty-bottom family TAIL u > 40 included (R2-Q5, 31 Dec 2026). NEW file; nothing else changed.

Source: `erdos417/LEP86_mass/I8_z3500_tailfix.json` and `I8_z3500_tailfix_band.json` (generator
`erdos417/R2Q5_FR/gen_i8t.py`). The nominals are the cut-Z = 3500 nominals of `I8_z3500_final.json`
(LEP-86 level-2 calibration table, level-3 rows × F3 table, N1 family c = 0.72) with the family integral
extended from u ≤ 40 to u ≤ 1e8 (`LEP86_mass/add_family_tail.py`; remainder beyond 1e8 ≤ 7e-27, PROVED
bound). The tails T₀, T₁ are the PROVED `R_3500(1e13)` constants times the soft-wall factor, as before.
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

/-! ## Tailfix_A_h28: nominal `cfam_A_tailfix.npz`, walls `rel_h28_c1.00_yK.npy`; certificate ε = 2622896422980577/144115188075855872; float δ_max with tail ≈ 0.018608956292107466; room δ=1/100: R = 2.2620e-08, S = 8.1980e-07; δ=1/200: R = 3.5650e-08, S = 7.5850e-07 -/
namespace Tailfix_A_h28

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 2324847 / 50000000000000
def cAdvone : ℚ := 88455543 / 250000000000000
def cT1 : ℚ := 520537623207 / 100000000000000000000
def cKappa : ℚ := 6587442609502351 / 9444732965739290427392
def cT0 : ℚ := 1055890835307 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 2463379452001 / 1000000000000000
def cW : ℚ := 79994732347527 / 50000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 18227839200847 / 1000000000000000
def cNormD : ℚ := 2159352429181891 / 39062500000000000000000
def epsCert : ℚ := 2622896422980577 / 144115188075855872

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

theorem arith_d100 : ArithOK (1 / 100) (1131 / 50000000000) (4099 / 5000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem arith_d200 : ArithOK (1 / 200) (713 / 20000000000) (1517 / 2000000000) := by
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
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((4099 / 5000000000) : ℚ) : ℝ) * Tc0 ≤ (((1131 / 50000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/100) (1131 / 50000000000) (4099 / 5000000000) arith_d100 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-- Theorem 1 at HL tolerance `δ = 1/200` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d200 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((1517 / 2000000000) : ℚ) : ℝ) * Tc0 ≤ (((713 / 20000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/200) (713 / 20000000000) (1517 / 2000000000) arith_d200 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end Tailfix_A_h28

/-! ## Tailfix_N_h28: nominal `cfam_N_tailfix.npz`, walls `rel_h28_c1.00_yK.npy`; certificate ε = 6052837899185947/576460752303423488; float δ_max with tail ≈ 0.010801054906829836; room δ=1/100: R = 2.4380e-09, S = 9.2950e-07; δ=1/200: R = 1.7590e-08, S = 8.5470e-07 -/
namespace Tailfix_N_h28

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 31150253 / 1000000000000000
def cAdvone : ℚ := 11841613 / 50000000000000
def cT1 : ℚ := 520537623207 / 100000000000000000000
def cKappa : ℚ := 3685687883710971 / 4722366482869645213696
def cT0 : ℚ := 1055890835307 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 766169229949 / 500000000000000
def cW : ℚ := 381245209201811 / 250000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 11302656027411 / 1000000000000000
def cNormD : ℚ := 385651049906323 / 9765625000000000000000
def epsCert : ℚ := 6052837899185947 / 576460752303423488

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

theorem arith_d100 : ArithOK (1 / 100) (1219 / 500000000000) (1859 / 2000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem arith_d200 : ArithOK (1 / 200) (1759 / 100000000000) (8547 / 10000000000) := by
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
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((1859 / 2000000000) : ℚ) : ℝ) * Tc0 ≤ (((1219 / 500000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/100) (1219 / 500000000000) (1859 / 2000000000) arith_d100 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

/-- Theorem 1 at HL tolerance `δ = 1/200` for every fixed-cut error inside the room. -/
theorem theorem1A_room_d200 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2)
    (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0) (hroom : Tc1 + (((8547 / 10000000000) : ℚ) : ℝ) * Tc0 ≤ (((1759 / 100000000000) : ℚ) : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room d (1/200) (1759 / 100000000000) (8547 / 10000000000) arith_d200 Tc1 Tc0 hTc0 hroom
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end Tailfix_N_h28

end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_A_h28.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_A_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_A_h28.theorem1A_room_d200
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_N_h28.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_N_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_N_h28.theorem1A_room_d200
