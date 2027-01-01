import Erdos417.CertI8
import Erdos417.Theorem1A

/-!
# I8 for ONE consistent nominal, tails included (coordinator, 25 Dec 2026)

Source: `erdos417/DO_I6/I8_z3500.json` (agent D-O). Each certificate uses ONE nominal (cut Z = 3500, exact
atoms to 1e13 plus LEP-86's empty-bottom family at c = 0.72; soft walls applied) for BOTH the I8 numbers
and the PROVED tail constants (`R_3500(1e13) ≤ 0.00249`, times the soft-wall factor). This removes the
inconsistency of `CertI8V2` (cut-1e8 numbers mixed with cut-3500 tails).

For each certificate: `arith` is the scalar inequality (★★_ε), checked exactly over `ℚ` by `norm_num`;
`i8` gives `d.I8` from field bounds; `theorem1A_numeric` gives Theorem 1 for OpenAI's true `A`-functions
(`Theorem1A.theorem1A`) with this numeric I8.

## CAVEATS (these are numeric instances for a MODEL, not a proof of I8 for the true primes)
1. The nominal is EVIDENCE (Monte-Carlo merges, sampled tail atoms beyond 1e11, family constant c = 0.72).
   It does not yet include LEP-86's level-2/level-3 calibration or the K = 2 part of the empty-bottom
   family.
2. The kernel sups are floating point (1% inflation); the I8 quantities are float evaluations rounded the
   safe way to rationals. Lean checks only the final rational inequality.
3. B₀ = SA₀ = Sw = Str₀ = Str₁ = 0 (e_bin = 0).
4. The Hardy–Littlewood input enters through `HLBoundsV2` (via HL_∪⁺); the tails are PROVED.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace TestData

/-! ## Z3500_h16_s1: h0 = 16, seed 1; nominal `cfam_s1_c0.72.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.012949957982305955 -/
namespace Z3500_h16_s1

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 5378079 / 500000000000000
def cAdvone : ℚ := 82246971 / 1000000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 1294377233086287 / 9444732965739290427392
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1317201534763 / 1000000000000000
def cW : ℚ := 455707962733077 / 250000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 4967836551893 / 500000000000000
def cNormD : ℚ := 5231841992728353 / 312500000000000000000000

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

end Z3500_h16_s1

/-! ## Z3500_h16_s2: h0 = 16, seed 2; nominal `cfam_s2_c0.72.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.005531118361170162 -/
namespace Z3500_h16_s2

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 93713 / 20000000000000
def cAdvone : ℚ := 4375047 / 125000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 2830494616128587 / 18889465931478580854784
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 574883033611 / 1000000000000000
def cW : ℚ := 461221029172797 / 250000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 4139063378429 / 1000000000000000
def cNormD : ℚ := 6502660699454159 / 625000000000000000000000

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

end Z3500_h16_s2

/-! ## Z3500_h16_s3: h0 = 16, seed 3; nominal `cfam_s3_c0.72.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.005331903066225283 -/
namespace Z3500_h16_s3

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 471093 / 100000000000000
def cAdvone : ℚ := 35500287 / 1000000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 5791131931375705 / 37778931862957161709568
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 145082306331 / 250000000000000
def cW : ℚ := 1801228563421587 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 2106386808163 / 500000000000000
def cNormD : ℚ := 6528011076193499 / 625000000000000000000000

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

end Z3500_h16_s3

/-! ## Z3500_h16_s4: h0 = 16, seed 4; nominal `cfam_s4_c0.72.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.013417585517252252 -/
namespace Z3500_h16_s4

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 2211133 / 200000000000000
def cAdvone : ℚ := 16980709 / 200000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 5481829042558043 / 37778931862957161709568
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 678828957917 / 500000000000000
def cW : ℚ := 1838288405256689 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 10127464980301 / 1000000000000000
def cNormD : ℚ := 266137508284891 / 15625000000000000000000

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

end Z3500_h16_s4

/-! ## Z3500_h16_s5: h0 = 16, seed 5; nominal `cfam_s5_c0.72.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.0036172630157366324 -/
namespace Z3500_h16_s5

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 824947 / 250000000000000
def cAdvone : ℚ := 1534281 / 62500000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 5966117113264145 / 37778931862957161709568
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 210363030603 / 500000000000000
def cW : ℚ := 2739081174797 / 1562500000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 1502139423551 / 500000000000000
def cNormD : ℚ := 2817684745022309 / 312500000000000000000000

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

end Z3500_h16_s5

/-! ## Z3500_h12_s1: h0 = 12, seed 1; nominal `cfam_s1_c0.72.npz`, walls `rel_h12_c1.00_yK.npy`; float δ_max with tail ≈ 0.017356609344184634 -/
namespace Z3500_h12_s1

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 72291 / 7812500000000
def cAdvone : ℚ := 70801049 / 1000000000000000
def cT1 : ℚ := 109498596351 / 20000000000000000000
def cKappa : ℚ := 7633882022516503 / 75557863725914323419136
def cT0 : ℚ := 222113751651 / 100000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1845683878473 / 1000000000000000
def cW : ℚ := 117750773845409 / 62500000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 13941074750683 / 1000000000000000
def cNormD : ℚ := 4782941568752431 / 312500000000000000000000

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

end Z3500_h12_s1

/-! ## Z3500_h12_s2: h0 = 12, seed 2; nominal `cfam_s2_c0.72.npz`, walls `rel_h12_c1.00_yK.npy`; float δ_max with tail ≈ 0.012957675425518806 -/
namespace Z3500_h12_s2

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 6860639 / 1000000000000000
def cAdvone : ℚ := 5196431 / 100000000000000
def cT1 : ℚ := 109498596351 / 20000000000000000000
def cKappa : ℚ := 3997627529909983 / 37778931862957161709568
def cT0 : ℚ := 222113751651 / 100000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 348293396731 / 250000000000000
def cW : ℚ := 1906997617671123 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 627698912419 / 62500000000000
def cNormD : ℚ := 8042688827698637 / 625000000000000000000000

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

end Z3500_h12_s2

/-! ## Z3500_h12_s3: h0 = 12, seed 3; nominal `cfam_s3_c0.72.npz`, walls `rel_h12_c1.00_yK.npy`; float δ_max with tail ≈ 0.0060438761073727575 -/
namespace Z3500_h12_s3

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 131907 / 40000000000000
def cAdvone : ℚ := 5041893 / 200000000000000
def cT1 : ℚ := 109498596351 / 20000000000000000000
def cKappa : ℚ := 8313783105977277 / 75557863725914323419136
def cT0 : ℚ := 222113751651 / 100000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 342058162681 / 500000000000000
def cW : ℚ := 46535337787659 / 25000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 2485853168747 / 500000000000000
def cNormD : ℚ := 2855645477005229 / 312500000000000000000000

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

end Z3500_h12_s3

/-! ## Z3500_h12_s4: h0 = 12, seed 4; nominal `cfam_s4_c0.72.npz`, walls `rel_h12_c1.00_yK.npy`; float δ_max with tail ≈ 0.017616117103958804 -/
namespace Z3500_h12_s4

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 4641327 / 500000000000000
def cAdvone : ℚ := 71271893 / 1000000000000000
def cT1 : ℚ := 109498596351 / 20000000000000000000
def cKappa : ℚ := 4016043354360659 / 37778931862957161709568
def cT0 : ℚ := 222113751651 / 100000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1850894208473 / 1000000000000000
def cW : ℚ := 950087110277289 / 500000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 13827103757967 / 1000000000000000
def cNormD : ℚ := 4805502751614273 / 312500000000000000000000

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

end Z3500_h12_s4

/-! ## Z3500_h12_s5: h0 = 12, seed 5; nominal `cfam_s5_c0.72.npz`, walls `rel_h12_c1.00_yK.npy`; float δ_max with tail ≈ 0.008281140526521623 -/
namespace Z3500_h12_s5

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 4624147 / 1000000000000000
def cAdvone : ℚ := 17578999 / 500000000000000
def cT1 : ℚ := 109498596351 / 20000000000000000000
def cKappa : ℚ := 2176283766165665 / 18889465931478580854784
def cT0 : ℚ := 222113751651 / 100000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 505675371961 / 500000000000000
def cW : ℚ := 3621943829237 / 2000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 3617069940439 / 500000000000000
def cNormD : ℚ := 1644259186599177 / 156250000000000000000000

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

end Z3500_h12_s5

end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h16_s1.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h16_s2.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h16_s3.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h16_s4.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h16_s5.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h12_s1.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h12_s2.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h12_s3.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h12_s4.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Z3500_h12_s5.theorem1A_numeric
