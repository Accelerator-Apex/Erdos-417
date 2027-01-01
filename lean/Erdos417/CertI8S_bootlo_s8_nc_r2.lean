import Erdos417.CertI8
import Erdos417.Theorem1A

/-!
# I8 at one more scenario of the model box, tails included (CB-23, 25 Dec 2026; template: coordinator's CertI8C)

Source: `duet_25dec/C/scen/runs/depth449/I8_nc.json` (CB-23 round 2: seed-8 bootlo nominal rebuilt with the 4.49 stored-label clip of merge-row sigma REMOVED) (agent CB-23, Duet REBUILD of LEP-86's nominal: deterministic part reproduced to the printed digits; family bands and WAC-47 patch rows are a NEW Monte Carlo realisation). Template text from CertI8C: the EXACT empty-bottom-family nominal at each tested CORNER of the model-uncertainty box (F3 flat or per cell, level-2 CI, K2 extrapolation forms A/B/C/D), h0 = 16, with the Z = 3500 PROVED tails. (Template text below, from D-O.s file: ONE nominal (cut Z = 3500, exact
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

/-! ## ScenCB23_h16_bootlo_s8_nc: h0 = 16, seed bootlo_s8_nc; nominal `corner_bootlo_s8_nc.npz`, walls `rel_h16_c1.00_yK.npy`; float δ_max with tail ≈ 0.017609286242907047 -/
namespace ScenCB23_h16_bootlo_s8_nc

def cStr1 : ℚ := 0
def cStr0 : ℚ := 0
def cAdvhat : ℚ := 18060391 / 500000000000000
def cAdvone : ℚ := 33973277 / 125000000000000
def cT1 : ℚ := 523383905853 / 100000000000000000000
def cKappa : ℚ := 694132405552355 / 2361183241434822606848
def cT0 : ℚ := 1061664411753 / 500000000000000
def cB0SA0 : ℚ := 0
def cAdv0hat : ℚ := 170827241333 / 125000000000000
def cW : ℚ := 372358737266287 / 250000000000000
def cB0Sw : ℚ := 0
def cAdv0one : ℚ := 10024221114383 / 1000000000000000
def cNormD : ℚ := 679702732173237 / 15625000000000000000000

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

end ScenCB23_h16_bootlo_s8_nc

end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ScenCB23_h16_bootlo_s8_nc.theorem1A_numeric
