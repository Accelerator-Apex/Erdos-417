import OAI.NumberTheory.TotientAsymptotic.UnconditionalMain
import OAI.NumberTheory.TotientAsymptotic.BasicExceptionCount
import OAI.NumberTheory.TotientAsymptotic.LeastPrefix
import OAI.NumberTheory.TotientAsymptotic.FullPrefixRatio

/-!
# Lemma 7.3 of OpenAI's "An asymptotic formula for the number of totients"

For every `ε > 0` there is `C` such that, for all large `x`,
`#{v ≤ x totient : C v < ℓ(v)} ≤ ε V(x)`.

Proof, from OpenAI's (unconditional) Lean library:
* `basic_exception_values_negligible` with the proved inputs bounds the exceptional
  set by `(δ H + ε') · tupleNormalization x`, and `fordScaleBounds` turns that into
  `ε V(x)` for one fixed large cut `H`;
* off the exceptional set, the least preimage `n = ℓ(v)` induces a basic tuple `τ`
  with value `v` (`all_preimages_basic`, `all_preimages_tuple_value`), whose least
  candidate is a preimage of `v` (`basic_tuple_candidate_realizes`), so
  `ℓ(v) ≤ p · F(ζ)`, while `v = (p-1) · D(ζ)` and `F(ζ)/D(ζ) ≤ 2 T(H)`
  (`prefix_candidate_ratio_bounds`). Hence `ℓ(v) ≤ 4 T(H) v`.
-/

namespace OAI

noncomputable section
open scoped Topology Classical
open Filter

namespace TotientAsymptotic

/-- The count in Lemma 7.3 (identical to `Erdos417.bigRatio`). -/
def bigRatioCount (C x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
    IsTotient v ∧ C * (v : ℝ) < (ell v : ℝ)).card : ℝ)

/-- Off the basic exceptional set, `ℓ(v) ≤ 4 T(H) v`. -/
lemma ell_le_of_not_basic_exception : ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
    ∀ v ∈ totientValues x, v ∉ basicExceptionValues x H →
      (ell v : ℝ) ≤ 4 * (tailValueBound H : ℝ) * v := by
  filter_upwards [eventually_tail_cut_separated, prefix_candidate_ratio_bounds,
    basic_tuple_candidate_realizes] with H hH hratio hreal
  obtain ⟨hP, hcuts, -, -⟩ := hH
  have hPH : P H < H := by omega
  filter_upwards [all_preimages_basic hPH hP, all_preimages_tuple_value hPH hP, hreal,
    theta_eventually_mem, m_tendsto.eventually (eventually_ge_atTop H)]
    with x hbasic hval hreal hs hm
  intro v hv hout
  have hvt : IsTotient v := (Finset.mem_filter.mp hv).2
  obtain ⟨hn, hnv⟩ := ell_spec hvt
  have hτ : IsBasicTuple x H x
      (witnessTuple (fordPrime (ell v) 0) (fordRemainder x H (ell v))) :=
    (hbasic v hv hout (ell v) hn hnv).1
  have hτv : tupleValue
      (witnessTuple (fordPrime (ell v) 0) (fordRemainder x H (ell v))) = v :=
    (hval v hv hout (ell v) hn hnv).2
  generalize witnessTuple (fordPrime (ell v) 0) (fordRemainder x H (ell v)) = τ at hτ hτv
  have hcand : (tupleLeastCandidate τ).totient = v := (hreal x τ hτ).trans hτv
  have hvpos : 0 < v := isTotient_pos hvt
  have hcpos : 0 < tupleLeastCandidate τ := by
    rcases Nat.eq_zero_or_pos (tupleLeastCandidate τ) with h | h
    · rw [h, Nat.totient_zero] at hcand; omega
    · exact h
  have hle : ell v ≤ tupleLeastCandidate τ := ell_le hcpos hcand
  -- decompose along head and prefix
  set p := τ.head
  set ζ := τ.tail
  have hζ : IsPrefixDatum x H ζ := hτ.2.2.1
  have hp : p.Prime := hτ.1
  have hc : tupleLeastCandidate τ = p * prefixCandidateFactor ζ :=
    tupleLeastCandidate_eq_head (p := τ.head) τ.tail
  have hvv : tupleValue τ = (p - 1) * prefixDenominator ζ :=
    tupleValue_eq_head τ.head τ.tail
  have hD : 0 < prefixDenominator ζ := basic_prefix_denominator_pos hPH.le hζ
  have hb := (hratio x hs hm ζ hζ).2
  have hDR : (0 : ℝ) < prefixDenominator ζ := by exact_mod_cast hD
  have hF : (prefixCandidateFactor ζ : ℝ) ≤ 2 * tailValueBound H * prefixDenominator ζ :=
    (div_le_iff₀ hDR).mp hb
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hvR : (v : ℝ) = ((p : ℝ) - 1) * prefixDenominator ζ := by
    rw [← hτv, hvv, Nat.cast_mul, hp1]
  have hleR : (ell v : ℝ) ≤ (p : ℝ) * prefixCandidateFactor ζ := by
    have := hle
    rw [hc] at this
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ tailValueBound H := Nat.cast_nonneg _
  have hFn : (0 : ℝ) ≤ prefixCandidateFactor ζ := Nat.cast_nonneg _
  rw [hvR]
  calc (ell v : ℝ) ≤ (p : ℝ) * prefixCandidateFactor ζ := hleR
    _ ≤ (2 * ((p : ℝ) - 1)) * (2 * tailValueBound H * prefixDenominator ζ) :=
        mul_le_mul (by linarith) hF hFn (by linarith)
    _ = 4 * (tailValueBound H : ℝ) * (((p : ℝ) - 1) * prefixDenominator ζ) := by ring

/-- **Lemma 7.3** (OpenAI, Section 7.2): for every `ε > 0` there is `C` such that
`#{v ≤ x totient : C v < ℓ(v)} ≤ ε V(x)` for all sufficiently large `x`. -/
theorem lemma_7_3 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    bigRatioCount C x ≤ ε * V x := by
  intro ε hε
  obtain ⟨cm, cp, hcm, hscale⟩ := fordScaleBounds
  obtain ⟨δ, hδ, hexc⟩ := basic_exception_values_negligible fordScaleBounds
    extractedStructureInput fordUnitPrimeBoxInput fordRenewalInput mertensProductInput
  have hε' : 0 < ε * cm / 2 := by positivity
  obtain ⟨H, hHexc, hHδ, hHell⟩ := (hexc.and ((hδ.eventually (eventually_lt_nhds hε')).and
    ell_le_of_not_basic_exception)).exists
  refine ⟨4 * (tailValueBound H : ℝ), ?_⟩
  filter_upwards [hHexc (ε * cm / 2) hε', hHell, hscale] with x hx hell hsc
  -- the scale is positive
  have hV0 : 0 ≤ V x := by rw [← card_totientValues]; positivity
  have hN : normalizedCount V x = V x / tupleNormalization x := rfl
  have hpos : 0 < V x / tupleNormalization x := by rw [← hN]; exact hcm.trans_le hsc.1
  have htN : 0 < tupleNormalization x := by
    rcases (div_pos_iff.mp hpos) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.mpr hV0)
  have hcmV : cm * tupleNormalization x ≤ V x := by
    have := hsc.1
    rw [hN] at this
    exact (le_div_iff₀ htN).mp this
  -- the large-ratio set lies in the exceptional set
  have hcard : bigRatioCount (4 * (tailValueBound H : ℝ)) x ≤
      ((basicExceptionValues x H).card : ℝ) := by
    unfold bigRatioCount
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro v hv
    obtain ⟨hvI, hvt, hlt⟩ := Finset.mem_filter.mp hv
    by_contra hout
    have hvx : v ∈ totientValues x := Finset.mem_filter.mpr ⟨hvI, hvt⟩
    exact absurd (hell v hvx hout) (not_le.mpr hlt)
  calc bigRatioCount (4 * (tailValueBound H : ℝ)) x
      ≤ ((basicExceptionValues x H).card : ℝ) := hcard
    _ ≤ (δ H + ε * cm / 2) * tupleNormalization x := hx
    _ ≤ (ε * cm) * tupleNormalization x := by
        refine mul_le_mul_of_nonneg_right ?_ htN.le
        linarith
    _ = ε * (cm * tupleNormalization x) := by ring
    _ ≤ ε * V x := mul_le_mul_of_nonneg_left hcmV hε.le

end TotientAsymptotic

end

end OAI

#print axioms OAI.TotientAsymptotic.lemma_7_3
