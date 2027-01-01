import Erdos417.Theorem1Logic

/-!
# I8 from numerical bounds (agent Chopper, 25 Dec 2026)

* `i8_of_bounds` (generic, monotone): upper bounds `a1..a8` on the right side of (★★_ε), a lower bound
  `a9 > 0` on the denominator of `e₀**`, a lower bound `a10` on `‖D ρ̂₀‖`, and the scalar inequality
  `a1 + a2 + a3 + (a8/a9)·a4 + a5 + a6·a7 < a10` give `d.I8`.
* `i8_of_consts`: the same in terms of bounds on the individual fields of `TestData`.
* Two NUMERIC INSTANCES FOR THE CURRENT NOMINAL, with every constant copied as an exact rational from
  `erdos417/000_check/I8_corr.json` (0-0-0; mapping in `000_check/LEP_CHECK.md`, Task 5):
  `H16Union` (h0 = 16, union mode, δ ≈ 0.027) and `H12Mixed` (h0 = 12, mixed mode, δ ≈ 0.0148).
  In each, `arith` is the scalar inequality checked exactly by `norm_num`, `i8` gives `d.I8`, and
  `theorem1_numeric` gives Theorem 1's conclusion.

## MANDATORY CAVEATS (these instances are NOT a proof of I8 for the true primes)
1. `cT0 = cT1 = 0` because the nominal is truncated at XB = 1e8. The real tails are NOT included, so
   each instance proves I8 only for the truncated nominal's numbers. `cT0`, `cT1` are separate defs;
   D-O will supply real values (`DO_I6/T_corr.json`).
2. `cB0SA0 = cB0Sw = cStr0 = cStr1 = 0` (B0 = SA0 = Sw = Str0 = Str1 = 0) come from `e_bin = 0`.
3. The numbers are a FLOAT evaluation with relative inflation 1e-8 (plus an absolute allowance on |D|),
   not interval arithmetic. Lean checks only the final rational inequality.
4. 0-0-0 found that within model uncertainty the k = 1 signal can vanish (the K = 2 part of the
   empty-bottom family is missing from the nominal). These numbers are model-dependent EVIDENCE:
   each instance is a numeric instance for the current nominal, not a proof of I8.
The margins are small: lhs/rhs = 0.9930 (H16Union) and 0.9954 (H12Mixed).
-/

namespace OAI.TotientAsymptotic.Erdos417F.TestData

/-- **Generic monotone I8 lemma.** -/
theorem i8_of_bounds (d : TestData) (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ)
    (h1 : d.Str₁ ≤ a1) (h2 : d.Str₀ ≤ a2) (h3 : d.Advhat ≤ a3) (h4 : d.Advone ≤ a4) (ha4 : 0 ≤ a4)
    (h5 : d.T₁ ≤ a5) (h6 : |d.κ| ≤ a6) (h7 : d.T₀ ≤ a7) (hT0 : 0 ≤ d.T₀)
    (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (h8 : d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀ ≤ a8)
    (h9 : a9 ≤ d.W - d.B₀ * d.Sw - d.Adv₀one) (ha9 : 0 < a9)
    (h10 : a10 ≤ ‖d.D d.ρhat‖)
    (hfin : a1 + a2 + a3 + (a8 / a9) * a4 + a5 + a6 * a7 < a10) : d.I8 := by
  unfold I8
  have hden : 0 < d.W - d.B₀ * d.Sw - d.Adv₀one := lt_of_lt_of_le ha9 h9
  have he0 : 0 ≤ d.e₀ := by unfold e₀; exact div_nonneg hnum0 hden.le
  have he1 : d.e₀ ≤ a8 / a9 := by
    unfold e₀
    calc (d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀) / (d.W - d.B₀ * d.Sw - d.Adv₀one)
        ≤ (d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀) / a9 := div_le_div_of_nonneg_left hnum0 ha9 h9
      _ ≤ a8 / a9 := div_le_div_of_nonneg_right h8 ha9.le
  have hea : d.e₀ * d.Advone ≤ (a8 / a9) * a4 :=
    calc d.e₀ * d.Advone ≤ d.e₀ * a4 := mul_le_mul_of_nonneg_left h4 he0
      _ ≤ (a8 / a9) * a4 := mul_le_mul_of_nonneg_right he1 ha4
  have ha6 : 0 ≤ a6 := le_trans (abs_nonneg _) h6
  have hkt : |d.κ| * d.T₀ ≤ a6 * a7 :=
    calc |d.κ| * d.T₀ ≤ a6 * d.T₀ := mul_le_mul_of_nonneg_right h6 hT0
      _ ≤ a6 * a7 := mul_le_mul_of_nonneg_left h7 ha6
  linarith

/-- **I8 from bounds on the individual fields.** -/
theorem i8_of_consts (d : TestData)
    (cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD : ℝ)
    (h1 : d.Str₁ ≤ cStr1) (h2 : d.Str₀ ≤ cStr0) (h3 : d.Advhat ≤ cAdvhat) (h4 : d.Advone ≤ cAdvone)
    (ha4 : 0 ≤ cAdvone) (h5 : d.T₁ ≤ cT1) (h6 : |d.κ| ≤ cKappa) (h7 : d.T₀ ≤ cT0) (hT0 : 0 ≤ d.T₀)
    (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ cB0SA0) (hA0 : d.Adv₀hat ≤ cAdv0hat)
    (hW : cW ≤ d.W) (hBw : d.B₀ * d.Sw ≤ cB0Sw) (hA1 : d.Adv₀one ≤ cAdv0one)
    (hden : 0 < cW - cB0Sw - cAdv0one) (hD : cNormD ≤ ‖d.D d.ρhat‖)
    (hfin : cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + cT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD) : d.I8 :=
  i8_of_bounds d cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 (cB0SA0 + cAdv0hat + cT0)
    (cW - cB0Sw - cAdv0one) cNormD h1 h2 h3 h4 ha4 h5 h6 h7 hT0 hnum0 (by linarith) (by linarith)
    hden hD hfin

/-! ## H16Union: h0 = 16, mode union (none), epsilon·delta = 7782220156096217/288230376151711744
NUMERIC INSTANCE FOR THE CURRENT NOMINAL (see the caveats above). Source: `000_check/I8_corr.json`.
corr_final.npz sha256 250595dc00a0540d…. -/
namespace H16Union

/-- upper bound for `Str₁` (0: e_bin = 0) -/
def cStr1 : ℚ := 0
/-- upper bound for `Str₀` (0: e_bin = 0) -/
def cStr0 : ℚ := 0
/-- upper bound for `Advhat` -/
def cAdvhat : ℚ := 13535307 / 250000000000000
/-- upper bound for `Advone` -/
def cAdvone : ℚ := 409134441 / 1000000000000000
/-- upper bound for `T₁`: 0 = TRUNCATED NOMINAL, real tail NOT included (swap from DO_I6/T_corr.json) -/
def cT1 : ℚ := 0
/-- upper bound for `|κ|` -/
def cKappa : ℚ := 4960369153696469 / 9444732965739290427392
/-- upper bound for `T₀`: 0 = TRUNCATED NOMINAL, real tail NOT included (swap from DO_I6/T_corr.json) -/
def cT0 : ℚ := 0
/-- upper bound for `B₀·SA₀` (B0 = 0, SA0 = 0: e_bin = 0) -/
def cB0SA0 : ℚ := 0
/-- upper bound for `Adv₀hat` -/
def cAdv0hat : ℚ := 1973163778759 / 1000000000000000
/-- lower bound for `W` -/
def cW : ℚ := 2238009646113 / 1600000000000
/-- upper bound for `B₀·Sw` (B0 = 0, Sw = 0: e_bin = 0) -/
def cB0Sw : ℚ := 0
/-- upper bound for `Adv₀one` -/
def cAdv0one : ℚ := 14766241621619 / 1000000000000000
/-- lower bound for `‖D ρ̂₀‖` -/
def cNormD : ℚ := 4305618612273817 / 78125000000000000000000

/-- The scalar inequality (★★_ε) for these constants, exactly over `ℚ` (lhs/rhs ≈ 0.9930). -/
theorem arith :
    cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + cT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - cB0Sw - cAdv0one := by
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

/-- **I8, numeric instance for the current nominal** (H16Union). -/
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

/-- **Theorem 1 with the numeric I8 for the current nominal** (H16Union). -/
theorem theorem1_numeric (d : TestData) (hR : d.RRep) (h6I : d.I6Rep) (hs : d.StructBounds)
    (hHL : d.HLBounds)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1 hR h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end H16Union

/-! ## H12Mixed: h0 = 12, mode mixed (mm_mixed_final), epsilon·delta = 2132904783522667/144115188075855872
NUMERIC INSTANCE FOR THE CURRENT NOMINAL (see the caveats above). Source: `000_check/I8_corr.json`.
corr_final.npz sha256 250595dc00a0540d…. -/
namespace H12Mixed

/-- upper bound for `Str₁` (0: e_bin = 0) -/
def cStr1 : ℚ := 0
/-- upper bound for `Str₀` (0: e_bin = 0) -/
def cStr0 : ℚ := 0
/-- upper bound for `Advhat` -/
def cAdvhat : ℚ := 6494717 / 500000000000000
/-- upper bound for `Advone` -/
def cAdvone : ℚ := 50670451 / 500000000000000
/-- upper bound for `T₁`: 0 = TRUNCATED NOMINAL, real tail NOT included (swap from DO_I6/T_corr.json) -/
def cT1 : ℚ := 0
/-- upper bound for `|κ|` -/
def cKappa : ℚ := 8874279857710563 / 18889465931478580854784
/-- upper bound for `T₀`: 0 = TRUNCATED NOMINAL, real tail NOT included (swap from DO_I6/T_corr.json) -/
def cT0 : ℚ := 0
/-- upper bound for `B₀·SA₀` (B0 = 0, SA0 = 0: e_bin = 0) -/
def cB0SA0 : ℚ := 0
/-- upper bound for `Adv₀hat` -/
def cAdv0hat : ℚ := 34483448321 / 50000000000000
/-- lower bound for `W` -/
def cW : ℚ := 725900425452617 / 500000000000000
/-- upper bound for `B₀·Sw` (B0 = 0, Sw = 0: e_bin = 0) -/
def cB0Sw : ℚ := 0
/-- upper bound for `Adv₀one` -/
def cAdv0one : ℚ := 2660747107163 / 500000000000000
/-- lower bound for `‖D ρ̂₀‖` -/
def cNormD : ℚ := 8186250076428041 / 625000000000000000000000

/-- The scalar inequality (★★_ε) for these constants, exactly over `ℚ` (lhs/rhs ≈ 0.9954). -/
theorem arith :
    cStr1 + cStr0 + cAdvhat + ((cB0SA0 + cAdv0hat + cT0) / (cW - cB0Sw - cAdv0one)) * cAdvone
      + cT1 + cKappa * cT0 < cNormD ∧ 0 ≤ cAdvone ∧ 0 < cW - cB0Sw - cAdv0one := by
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

/-- **I8, numeric instance for the current nominal** (H12Mixed). -/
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

/-- **Theorem 1 with the numeric I8 for the current nominal** (H12Mixed). -/
theorem theorem1_numeric (d : TestData) (hR : d.RRep) (h6I : d.I6Rep) (hs : d.StructBounds)
    (hHL : d.HLBounds)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (cAdvhat : ℝ))
    (h4 : d.Advone ≤ (cAdvone : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ)) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ)) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (cAdv0hat : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (cAdv0one : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1 hR h6I hs hHL (i8 d h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD)

end H12Mixed

end OAI.TotientAsymptotic.Erdos417F.TestData

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.i8_of_bounds
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.i8_of_consts
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.arith
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.i8
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.theorem1_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.arith
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.i8
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.theorem1_numeric
