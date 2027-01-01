import Erdos417.CertI8
import Erdos417.Theorem1LogicV2

/-!
# Numeric I8 with the V2 logic, and with D-O's real tails (agent Chopper, 25 Dec 2026)

1. `H16Union.theorem1V2_numeric`, `H12Mixed.theorem1V2_numeric`: Theorem 1 V2 (bounds on `ρ ∈ [0,1]`)
   with the numeric I8 of `CertI8.lean`. Same caveats as there: T0 = T1 = 0 (truncated nominal,
   real tails NOT included); B0 = SA0 = Sw = Str0 = Str1 = 0 from e_bin = 0; float evaluation with
   1e-8 inflation; model-dependent EVIDENCE (the k=1 signal can vanish within model uncertainty).
   These are numeric instances for the current nominal, NOT a proof of I8 for the true primes.
2. `H16UnionTail.arith_fails`, `H12MixedTail.arith_fails`: the same constants with D-O's tails
   (`DO_I6/T_corr.json`, Z = 3500: `T₀ = 2111769/10⁹`, `T₁ = 1041069/(2·10¹⁴)`, valid for ρ ∈ [0,1],
   δ ≤ 1/20). Then the scalar inequality (★★_ε) is FALSE (`norm_num`): lhs/rhs = 1.119 (h16 union)
   and 1.480 (h12 mixed). So I8 is NOT certified once tails are included.
   INCONSISTENT COMBINATION: `I8_corr.json` comes from `corr_final.npz` (cut XB = 1e8), while D-O's
   tails are for a cut-Z = 3500 rebuild. D-O notes that `corr_final.npz` as built has omitted mass
   ≥ 0.131 with no usable upper bound (T₁ ≳ 1e-7 ≫ ‖D‖). A consistent test needs W, Adv, ‖D‖ from the
   cut-3500 nominal together with these tails.
-/

namespace OAI.TotientAsymptotic.Erdos417F.TestData

namespace H16Union

/-- **Theorem 1 V2 with the numeric I8 for the current nominal** (h16 union, tails = 0). -/
theorem theorem1V2_numeric (d : TestData) (hR : d.RRep) (h6I : d.I6Rep) (hs : d.StructBoundsV2)
    (hHL : d.HLBoundsV2)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1V2 hR h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end H16Union

namespace H12Mixed

/-- **Theorem 1 V2 with the numeric I8 for the current nominal** (h12 mixed, tails = 0). -/
theorem theorem1V2_numeric (d : TestData) (hR : d.RRep) (h6I : d.I6Rep) (hs : d.StructBoundsV2)
    (hHL : d.HLBoundsV2)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1V2 hR h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end H12Mixed

/-- D-O's tail constants (Z = 3500, `DO_I6/T_corr.json`): upper bound for `T₀`. -/
def tailT0 : ℚ := 2111769 / 1000000000
/-- D-O's tail constants (Z = 3500, `DO_I6/T_corr.json`): upper bound for `T₁`. -/
def tailT1 : ℚ := 1041069 / 200000000000000

namespace H16UnionTail
open H16Union in
/-- With D-O's tails the h16-union scalar inequality FAILS (lhs/rhs ≈ 1.119). -/
theorem arith_fails :
    ¬ (cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + tailT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + tailT1 + cKappa * tailT0 < cNormD) := by
  unfold cStr1 cStr0 cAdvhat cAdvone cKappa cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD tailT0 tailT1
  norm_num
end H16UnionTail

namespace H12MixedTail
open H12Mixed in
/-- With D-O's tails the h12-mixed scalar inequality FAILS (lhs/rhs ≈ 1.480). -/
theorem arith_fails :
    ¬ (cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + tailT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + tailT1 + cKappa * tailT0 < cNormD) := by
  unfold cStr1 cStr0 cAdvhat cAdvone cKappa cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD tailT0 tailT1
  norm_num
end H12MixedTail

end OAI.TotientAsymptotic.Erdos417F.TestData

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.theorem1V2_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.theorem1V2_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16UnionTail.arith_fails
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12MixedTail.arith_fails
