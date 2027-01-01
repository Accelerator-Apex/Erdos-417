import Erdos417.CertI8
import Erdos417.Theorem1A

/-!
# I8 at every tested corner of the model box, tails included (coordinator, 25 Dec 2026)

Source: `erdos417/LEP86_mass/I8_corners.json` (agent LEP-86): the EXACT empty-bottom-family nominal at each tested CORNER of the model-uncertainty box (F3 flat or per cell, level-2 CI, K2 extrapolation forms A/B/C/D), h0 = 16, with the Z = 3500 PROVED tails. (Template text below, from D-O.s file: ONE nominal (cut Z = 3500, exact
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

/-! ## Corner_h16_s1: h0 = 16, seed 1; nominal `corr_exact_worst_s1.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.02266275060017219 -/
namespace Corner_h16_s1

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 10204057 / 250000000000000
def cAdvone : ℚ := 154167929 / 500000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 3620986841081353 / 9444732965739290427392
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1514260661081 / 1000000000000000
def cW : ℚ := 97963317441443 / 62500000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 5602172716873 / 500000000000000
def cNormD : ℚ := 946429000245839 / 19531250000000000000000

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

end Corner_h16_s1

/-! ## Corner_h16_s2: h0 = 16, seed 2; nominal `corner_s2.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.02355006570809832 -/
namespace Corner_h16_s2

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 42285087 / 1000000000000000
def cAdvone : ℚ := 159719697 / 500000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 1845094234345593 / 4722366482869645213696
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 784227592253 / 500000000000000
def cW : ℚ := 1565245332403937 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 2321590045111 / 200000000000000
def cNormD : ℚ := 7835167779074099 / 156250000000000000000000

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

end Corner_h16_s2

/-! ## Corner_h16_s3: h0 = 16, seed 3; nominal `corner_s3.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.025706128370467214 -/
namespace Corner_h16_s3

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 23068831 / 500000000000000
def cAdvone : ℚ := 348573517 / 1000000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 8024520754914509 / 18889465931478580854784
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 171019850749 / 100000000000000
def cW : ℚ := 778676604780303 / 500000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 6333651907609 / 500000000000000
def cNormD : ℚ := 1060221931687749 / 19531250000000000000000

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

end Corner_h16_s3

/-! ## Corner_h16_s4: h0 = 16, seed 4; nominal `corner_s4.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.029480895104621187 -/
namespace Corner_h16_s4

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 61523423 / 1000000000000000
def cAdvone : ℚ := 232460171 / 500000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 5800993879084021 / 9444732965739290427392
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 2061916022901 / 1000000000000000
def cW : ℚ := 771406055978219 / 500000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 609754996641 / 40000000000000
def cNormD : ℚ := 2767006753002789 / 39062500000000000000000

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

end Corner_h16_s4

/-! ## Corner_h16_s5: h0 = 16, seed 5; nominal `corner_s5.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.026039740304605975 -/
namespace Corner_h16_s5

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 24538013 / 500000000000000
def cAdvone : ℚ := 370749513 / 1000000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 4609770584634419 / 9444732965739290427392
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 439954276817 / 250000000000000
def cW : ℚ := 1561584116687573 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 13018494785013 / 1000000000000000
def cNormD : ℚ := 1791987784466003 / 31250000000000000000000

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

end Corner_h16_s5

/-! ## Corner_h16_s6: h0 = 16, seed 6; nominal `corner_s6.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.026826297701734742 -/
namespace Corner_h16_s6

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 403367 / 8000000000000
def cAdvone : ℚ := 9522987 / 25000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 2345342881089773 / 4722366482869645213696
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 903847739727 / 500000000000000
def cW : ℚ := 1559416370028423 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 2675137640933 / 200000000000000
def cNormD : ℚ := 1150729343558089 / 19531250000000000000000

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

end Corner_h16_s6

/-! ## Corner_h16_s8: h0 = 16, seed 8; nominal `corner_s8.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.02662148718949703 -/
namespace Corner_h16_s8

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 9564049 / 200000000000000
def cAdvone : ℚ := 72241979 / 200000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 5906219813474573 / 18889465931478580854784
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 1774568032379 / 1000000000000000
def cW : ℚ := 1572741026239379 / 1000000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 3280824897479 / 250000000000000
def cNormD : ℚ := 8718068441709489 / 156250000000000000000000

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

end Corner_h16_s8

end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s1.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s2.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s3.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s4.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s5.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s6.theorem1A_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Corner_h16_s8.theorem1A_numeric
