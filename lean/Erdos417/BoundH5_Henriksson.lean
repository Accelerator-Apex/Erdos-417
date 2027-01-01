import Erdos417.AvgLossProof
import Erdos417.F0

/-!
# Henriksson's conjecture (H5): `W(x)/V(x) − V'(x)/V(x) → 0` (agent 4-LOM)

`W(x) = Σ_{v ≤ x totient} v/ℓ(v)`.  We follow OpenAI's proof of the `k = 0` weighted
asymptotic (`F0.lean`), replacing the indicator of the least-preimage window by the weight
`v/ℓ(v)`.  On a non-discarded tuple `τ` this weight is
`tupleValue τ / tupleLeastCandidate τ = (d/ℓ(d))·∏(1−1/pᵢ)`, which differs from
`fk 0 (ℓ(d)/d) = d/ℓ(d)` by at most `1/p_head + Σ 1/p_tail ≤ x^{-9/10} + prefixReciprocalError H`.
-/

namespace OAI

noncomputable section
open scoped BigOperators Topology Classical
open Filter

namespace TotientAsymptotic

/-- `Σ_{v ∈ totientValues x} v/ℓ(v)`. -/
def valueWeightSum (x : ℝ) : ℝ := ∑ v ∈ totientValues x, (v : ℝ) / ell v

/-- the weight `tupleValue τ / tupleLeastCandidate τ` of a tuple. -/
def tupleWeight {r : ℕ} (τ : TotientTuple r) : ℝ :=
  (tupleValue τ : ℝ) / tupleLeastCandidate τ

lemma fk_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : fk 0 r = 1 / r := by
  unfold fk
  have h1 : 1 / r ≤ 1 := (div_le_one (zero_lt_one.trans_le hr)).mpr hr
  simp only [Nat.cast_zero, zero_add, zero_div]
  rw [min_eq_right h1, min_eq_right (zero_le_one' ℝ), sub_zero]

lemma value_weight_bounds {v : ℕ} (hv : IsTotient v) :
    0 ≤ (v : ℝ) / ell v ∧ (v : ℝ) / ell v ≤ 1 := by
  have h1 : (v : ℝ) ≤ ell v := by exact_mod_cast le_ell hv
  have h0 : (0 : ℝ) < v := by exact_mod_cast isTotient_pos hv
  exact ⟨by positivity, (div_le_one (h0.trans_le h1)).mpr h1⟩

/-- Per-tuple comparison of the tuple weight with `fk 0 (ℓ(d)/d)`. -/
lemma tuple_weight_comparison {x t : ℝ} {H : ℕ} (hPH : P H ≤ H)
    {τ : TotientTuple (R x H)} (hτ : IsBasicTuple x H t τ) :
    0 ≤ tupleWeight τ ∧ tupleWeight τ ≤ 1 ∧
      0 ≤ fk 0 (max ((ell τ.tail.d : ℝ) / τ.tail.d) 0) - tupleWeight τ ∧
      fk 0 (max ((ell τ.tail.d : ℝ) / τ.tail.d) 0) - tupleWeight τ ≤
        1 / (τ.head : ℝ) + (1 - prefixQ τ.tail) := by
  have hζ := hτ.2.2.1
  have hpos := basic_prefix_data_positive hPH hζ
  have hhead : τ.head.Prime := hτ.1
  have hp : ∀ i, (tuplePrimes τ i).Prime := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tuplePrimes] using hhead
    · simpa [tuplePrimes] using hpos.2 j
  have hdT : IsTotient τ.tail.d := by
    obtain ⟨η, hη, hd, _⟩ := hζ
    exact ⟨remainderTail x H η, suffixPreimage_pos (i := R x H) hη, hd⟩
  have hratio : 1 ≤ (ell τ.tail.d : ℝ) / τ.tail.d := one_le_ell_ratio hdT
  have hd0 : (0 : ℝ) < τ.tail.d := by exact_mod_cast hpos.1
  have hl0 : (0 : ℝ) < ell τ.tail.d := hd0.trans_le (by exact_mod_cast le_ell hdT)
  set a : ℝ := (τ.tail.d : ℝ) / ell τ.tail.d with ha_def
  have ha0 : 0 < a := div_pos hd0 hl0
  have ha1 : a ≤ 1 := (div_le_one hl0).mpr (by exact_mod_cast le_ell hdT)
  have hf : fk 0 (max ((ell τ.tail.d : ℝ) / τ.tail.d) 0) = a := by
    rw [max_eq_left (zero_le_one.trans hratio), fk_zero_of_one_le hratio, one_div_div]
  -- the product formula
  have hq : (∏ i, (1 - (1 : ℝ) / tuplePrimes τ i)) =
      (∏ i, ((tuplePrimes τ i - 1 : ℕ) : ℝ)) / ∏ i, ((tuplePrimes τ i : ℕ) : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hpi : (0 : ℝ) < tuplePrimes τ i := by exact_mod_cast (hp i).pos
    rw [Nat.cast_sub (hp i).one_lt.le, Nat.cast_one]
    field_simp
  have hPpos : (0 : ℝ) < ∏ i, ((tuplePrimes τ i : ℕ) : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast (hp i).pos)
  have hw : tupleWeight τ = a * ∏ i, (1 - (1 : ℝ) / tuplePrimes τ i) := by
    rw [hq, ha_def]
    unfold tupleWeight tupleValue tupleLeastCandidate tuplePrimeProduct
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [div_mul_div_comm, mul_comm (ell τ.tail.d : ℝ)]
  have hsplit : (∏ i, (1 - (1 : ℝ) / tuplePrimes τ i)) =
      (1 - 1 / (τ.head : ℝ)) * prefixQ τ.tail := by
    rw [Fin.prod_univ_succ]
    simp only [tuplePrimes, Fin.cons_zero, Fin.cons_succ, prefixQ]
  have hQ := prefixQ_bounds hPH hζ
  have hh1 : (1 : ℝ) < τ.head := by exact_mod_cast hhead.one_lt
  have hh0 : 0 ≤ 1 / (τ.head : ℝ) := by positivity
  have hh : 1 / (τ.head : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans hh1)).mpr hh1.le
  rw [hw, hsplit, hf]
  set q := prefixQ τ.tail
  set h := 1 / (τ.head : ℝ)
  have hq0 := hQ.1
  have hq1 := hQ.2.1
  refine ⟨by have := mul_nonneg (sub_nonneg.mpr hh) hq0.le; positivity, ?_, ?_, ?_⟩
  · have h1 : (1 - h) * q ≤ 1 := by nlinarith
    have h2 : 0 ≤ (1 - h) * q := mul_nonneg (sub_nonneg.mpr hh) hq0.le
    nlinarith
  · have h2 : (1 - h) * q ≤ 1 := by nlinarith
    nlinarith
  · have e : a - a * ((1 - h) * q) = a * ((1 - q) + h * q) := by ring
    rw [e]
    have h3 : 0 ≤ (1 - q) + h * q := by nlinarith
    have h4 : (1 - q) + h * q ≤ (1 - q) + h := by nlinarith
    nlinarith


/-- Sum over all basic tuples: tuple weights versus `weightedTupleCount` with `f = fk 0 ∘ max · 0`. -/
lemma tuple_weight_sum_comparison : ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, 0 < x → 0 ≤ theta x → H ≤ m x →
    |(∑ τ ∈ tupleFinset x H x, tupleWeight τ) -
        weightedTupleCount x H x (fun r => fk 0 (max r 0))| ≤
      ((tupleFinset x H x).card : ℝ) * (1 / x ^ (9/10 : ℝ) + prefixReciprocalError H) := by
  filter_upwards [prefix_reciprocal_sum, eventually_ge_atTop 2] with H hsum hH
  intro x hx hs hm
  have hPH := (P_lt_self hH).le
  rw [weightedTupleCount, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb : ∀ τ ∈ tupleFinset x H x, |tupleWeight τ - fk 0 (max ((ell τ.tail.d : ℝ) / τ.tail.d) 0)| ≤
      1 / x ^ (9/10 : ℝ) + prefixReciprocalError H := by
    intro τ hτ
    have hb := (mem_tupleFinset hPH).mp hτ
    obtain ⟨_, _, h3, h4⟩ := tuple_weight_comparison hPH hb
    have hhead : 1 / (τ.head : ℝ) ≤ 1 / x ^ (9/10 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _) hb.2.1
    have hQ := (prefixQ_bounds hPH hb.2.2.1).2.2.trans (hsum x hs hm τ.tail hb.2.2.1)
    rw [abs_sub_comm, abs_of_nonneg h3]
    linarith
  calc _ ≤ ∑ τ ∈ tupleFinset x H x, (1 / x ^ (9/10 : ℝ) + prefixReciprocalError H) :=
        Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Values versus tuples: the weighted value sum equals the tuple-weight sum up to the
nonunique values and the discarded tuples. -/
lemma value_tuple_weight_comparison : ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
    |valueWeightSum x - ∑ τ ∈ tupleFinset x H x, tupleWeight τ| ≤
      (nonuniqueValues x H).card + (discardedTuples x H).card := by
  filter_upwards [unique_tuple_least_preimage, unique_prefix_finite_comparison,
    eventually_ge_atTop 2] with H hleast hbij hH
  have hPH := (P_lt_self hH).le
  filter_upwards [hleast, hbij] with x hleast hbij
  set T := tupleFinset x H x
  set D := discardedTuples x H
  set TV := totientValues x
  set NU := nonuniqueValues x H
  have hTV : ∀ v ∈ TV, IsTotient v := fun v hv => (Finset.mem_filter.mp hv).2
  -- split the value sum
  have e1 := Finset.sum_filter_add_sum_filter_not TV (fun v => v ∈ NU) (fun v => (v : ℝ) / ell v)
  have e2 := Finset.sum_filter_add_sum_filter_not T (fun τ => τ ∈ D) tupleWeight
  have hf1 : TV.filter (fun v => v ∉ NU) = TV \ NU := by ext v; simp [Finset.mem_sdiff]
  have hf2 : T.filter (fun τ => τ ∉ D) = T \ D := by ext τ; simp [Finset.mem_sdiff]
  rw [hf1] at e1
  rw [hf2] at e2
  have hmid : ∑ v ∈ TV \ NU, (v : ℝ) / ell v = ∑ τ ∈ T \ D, tupleWeight τ := by
    symm
    apply Finset.sum_nbij (fun τ => tupleValue τ) (fun τ hτ => hbij.2.2.mapsTo hτ)
      hbij.2.2.injOn hbij.2.2.surjOn
    intro τ hτ
    unfold tupleWeight
    rw [hleast τ hτ]
  have hB0 : 0 ≤ ∑ v ∈ TV.filter (fun v => v ∈ NU), (v : ℝ) / ell v :=
    Finset.sum_nonneg fun v hv => (value_weight_bounds (hTV v (Finset.mem_filter.mp hv).1)).1
  have hB1 : ∑ v ∈ TV.filter (fun v => v ∈ NU), (v : ℝ) / ell v ≤ NU.card := by
    calc _ ≤ ∑ v ∈ TV.filter (fun v => v ∈ NU), (1 : ℝ) :=
          Finset.sum_le_sum fun v hv => (value_weight_bounds (hTV v (Finset.mem_filter.mp hv).1)).2
      _ = ((TV.filter (fun v => v ∈ NU)).card : ℝ) := by simp
      _ ≤ NU.card := by exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
  have hwT : ∀ τ ∈ T, 0 ≤ tupleWeight τ ∧ tupleWeight τ ≤ 1 := fun τ hτ => by
    obtain ⟨h1, h2, _⟩ := tuple_weight_comparison hPH ((mem_tupleFinset hPH).mp hτ)
    exact ⟨h1, h2⟩
  have hC0 : 0 ≤ ∑ τ ∈ T.filter (fun τ => τ ∈ D), tupleWeight τ :=
    Finset.sum_nonneg fun τ hτ => (hwT τ (Finset.mem_filter.mp hτ).1).1
  have hC1 : ∑ τ ∈ T.filter (fun τ => τ ∈ D), tupleWeight τ ≤ D.card := by
    calc _ ≤ ∑ τ ∈ T.filter (fun τ => τ ∈ D), (1 : ℝ) :=
          Finset.sum_le_sum fun τ hτ => (hwT τ (Finset.mem_filter.mp hτ).1).2
      _ = ((T.filter (fun τ => τ ∈ D)).card : ℝ) := by simp
      _ ≤ D.card := by exact_mod_cast Finset.card_le_card (fun τ hτ => (Finset.mem_filter.mp hτ).2)
  have hV : valueWeightSum x = ∑ v ∈ TV, (v : ℝ) / ell v := rfl
  rw [hV, ← e1, ← e2, hmid, abs_le]
  constructor <;> linarith

/-- **Main comparison**: the weighted value sum, normalised, is close to `A_H(f₀; θ(x))`. -/
theorem value_weight_coefficient_approximation :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        |valueWeightSum x / tupleNormalization x - AH H (fk 0) (theta x)| ≤ δ H + ε := by
  obtain ⟨δe, hδe, he⟩ := basic_exception_values_negligible fordScaleBounds
    extractedStructureInput fordUnitPrimeBoxInput fordRenewalInput mertensProductInput
  obtain ⟨δd, hδd, hd⟩ := bad_tuple_discard fordUnitPrimeBoxInput fordRenewalInput
    mertensProductInput fordLemma26Input
  obtain ⟨δc, hδc, hc⟩ := good_collision_count fordLemma51Input mertensProductInput
    fordUnitPrimeBoxInput fordRenewalInput
  obtain ⟨δt, hδt, htup⟩ := tuple_finite_coefficient_approximation primeNumberTheoremInput
    fordUnitPrimeBoxInput mertensProductInput fordRenewalInput fordCoordinateConcentrationInput
    (a := 1) one_pos
  obtain ⟨C, hC, hupper⟩ := mass_upper fordUnitPrimeBoxInput fordRenewalInput mertensProductInput
  let K := fun H => C * Real.exp ((4 * (lam / rho)) * cofactorScale H)
  have hK (H : ℕ) : 0 < K H := mul_pos hC (Real.exp_pos _)
  refine ⟨fun H => 2 * |δe H| + 3 * |δd H| + 2 * |δc H| + δt H +
    (K H + 1) * prefixReciprocalError H, ?_, ?_⟩
  · have h1 := ((hδe.abs.const_mul 2).add (hδd.abs.const_mul 3)).add (hδc.abs.const_mul 2)
    have h3 : Tendsto (fun H => (K H + 1) * prefixReciprocalError H) atTop (nhds 0) := by
      have ha := (weighted_prefixReciprocalError_tendsto (4 * (lam / rho))).const_mul C
      have := ha.add prefixReciprocalError_tendsto
      simp only [mul_zero, add_zero] at this
      convert this using 1
      ext H
      dsimp [K]
      ring
    have := (h1.add hδt).add h3
    simpa only [abs_zero, mul_zero, add_zero] using this
  let f : ℝ → ℝ := fun r => fk 0 (max r 0)
  have hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1 := fun r =>
    ⟨fk_nonneg 0 (le_max_right _ _), fk_le_one 0 (le_max_right _ _)⟩
  have hsame (d : ℕ) : f ((ell d : ℝ) / d) = fk 0 ((ell d : ℝ) / d) := by
    dsimp [f]
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hcoeff (H : ℕ) (s : ℝ) : AH H f s = AH H (fk 0) s := by
    unfold AH
    simp only [hsame]
  filter_upwards [he, hd, hc, htup, hupper,
    tuple_mass_normalized_approximation primeNumberTheoremInput fordUnitPrimeBoxInput
      fordRenewalInput mertensProductInput (a := 1) one_pos,
    unique_prefix_finite_comparison, value_tuple_weight_comparison, tuple_weight_sum_comparison]
    with H he hd hc htup hupper hmass hfinite hvt hts
  intro ε hε
  have hpow : ∀ᶠ x : ℝ in atTop, (K H + 1) / (ε / 4) ≤ x ^ (9/10 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).eventually_ge_atTop _
  filter_upwards [he (ε / 8) (by positivity), hd, hc, htup f hf (ε / 4) (by positivity), hupper,
    hmass 1 one_pos, hfinite, hvt, theta_eventually_mem, m_tendsto.eventually (eventually_ge_atTop H),
    eventually_gt_atTop (1 : ℝ), B_tendsto.eventually (eventually_gt_atTop (0 : ℝ)), hpow]
    with x he hd hc htup hupper hmass hfinite hvt hs hm hx hB hpow
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hN := tupleNormalization_pos hx hB
  have hG := G_pos hB (m x)
  have hd := hd x le_rfl
  have hc := hc x le_rfl
  have htn : x / Real.log x * G x (m x) = tupleNormalization x := rfl
  rw [htn] at hd hc
  have hEc : ((basicExceptionValues x H).card : ℝ) ≤ (|δe H| + ε / 8) * tupleNormalization x :=
    he.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (δe H)]) hN.le)
  have hDc : ((badTupleFinset x H x).card : ℝ) ≤ |δd H| * tupleNormalization x :=
    hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)
  have hCc : ((goodCollisionPairs x H x).card : ℝ) ≤ |δc H| * tupleNormalization x :=
    hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)
  set S1 := ∑ τ ∈ tupleFinset x H x, tupleWeight τ
  set wT := weightedTupleCount x H x f
  set tn := tupleNormalization x
  -- (1) values versus tuples
  have e1 : |valueWeightSum x - S1| ≤ (2 * |δe H| + 3 * |δd H| + 2 * |δc H| + ε / 4) * tn := by
    have h1 := hfinite.1
    have h2 := hfinite.2.1
    have hC0 : (0 : ℝ) ≤ (goodCollisionPairs x H x).card := Nat.cast_nonneg _
    have hc0 : 0 ≤ |δc H| * tn := mul_nonneg (abs_nonneg _) hN.le
    nlinarith
  -- (2) tuple weights versus `weightedTupleCount`
  have hcard : ((tupleFinset x H x).card : ℝ) ≤ (K H + 1) * tn := by
    have h := hmass x (by linarith) le_rfl (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hw1 : weightedTupleCount x H x (fun _ => 1) = (tupleFinset x H x).card := by
      simp [weightedTupleCount]
    rw [hw1, div_self hx0.ne', one_mul] at h
    have hM := hupper (fun _ => 1) (fun _ => le_rfl)
    have hMG : M x H (fun _ => 1) / G x (m x) ≤ K H := (div_le_iff₀ hG).mpr hM
    have h' : ((tupleFinset x H x).card : ℝ) / tn ≤ K H + 1 := by
      have := (abs_le.mp h).2
      linarith
    exact (div_le_iff₀ hN).mp h'
  have hxp : 0 < x ^ (9/10 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsmall : (K H + 1) * (1 / x ^ (9/10 : ℝ)) ≤ ε / 4 := by
    rw [mul_one_div, div_le_iff₀ hxp]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp hpow
    linarith
  have e2 : |S1 - wT| ≤ ((K H + 1) * prefixReciprocalError H + ε / 4) * tn := by
    have h := hts x hx0 hs.1 hm
    have hpre := prefixReciprocalError_nonneg H
    have hpos : 0 ≤ 1 / x ^ (9/10 : ℝ) + prefixReciprocalError H := by positivity
    calc |S1 - wT| ≤ ((tupleFinset x H x).card : ℝ) * (1 / x ^ (9/10 : ℝ) + prefixReciprocalError H) := h
      _ ≤ (K H + 1) * tn * (1 / x ^ (9/10 : ℝ) + prefixReciprocalError H) :=
          mul_le_mul_of_nonneg_right hcard hpos
      _ = ((K H + 1) * (1 / x ^ (9/10 : ℝ)) + (K H + 1) * prefixReciprocalError H) * tn := by ring
      _ ≤ (ε / 4 + (K H + 1) * prefixReciprocalError H) * tn :=
          mul_le_mul_of_nonneg_right (by linarith) hN.le
      _ = _ := by ring
  -- (3) `weightedTupleCount` versus the coefficient
  have e3 : |wT / tn - AH H (fk 0) (theta x)| ≤ δt H + ε / 4 := by
    have h := htup x (by linarith) le_rfl
    rwa [div_self hx0.ne', one_mul, hcoeff] at h
  have q1 : |valueWeightSum x - S1| / tn ≤ 2 * |δe H| + 3 * |δd H| + 2 * |δc H| + ε / 4 :=
    (div_le_iff₀ hN).mpr e1
  have q2 : |S1 - wT| / tn ≤ (K H + 1) * prefixReciprocalError H + ε / 4 :=
    (div_le_iff₀ hN).mpr e2
  have key : valueWeightSum x / tn - AH H (fk 0) (theta x) =
      (valueWeightSum x - S1) / tn + ((S1 - wT) / tn + (wT / tn - AH H (fk 0) (theta x))) := by
    ring
  rw [key]
  calc _ ≤ |(valueWeightSum x - S1) / tn| + (|(S1 - wT) / tn| + |wT / tn - AH H (fk 0) (theta x)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ = |valueWeightSum x - S1| / tn + (|S1 - wT| / tn + |wT / tn - AH H (fk 0) (theta x)|) := by
        rw [abs_div, abs_div, abs_of_pos hN]
    _ ≤ _ := by linarith

/-- `W(x)/tupleNormalization(x) − A(f₀; θ(x)) → 0` (in OpenAI's normalisation). -/
theorem value_weight_asymptotic :
    Tendsto (fun x => valueWeightSum x / tupleNormalization x - A (fk 0) (theta x)) atTop (nhds 0) := by
  obtain ⟨δ, hδ, happ⟩ := value_weight_coefficient_approximation
  apply (coefficient_convergence_from_phase_comparison (fk 0)
    (fun x => valueWeightSum x / tupleNormalization x) ?_).2
  intro ε hε
  have he : ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      |valueWeightSum x / tupleNormalization x - AH H (fk 0) (theta x)| ≤ ε := by
    filter_upwards [happ, hδ.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))]
      with H hH hδH
    filter_upwards [hH (ε / 2) (by positivity)] with x hx
    exact hx.trans (by linarith)
  exact eventually_atTop.mp he

end TotientAsymptotic

end

end OAI

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

lemma W_eq_valueWeightSum (x : ℝ) : W x = valueWeightSum x := by
  unfold W valueWeightSum
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp [mem_S, totientValues]

/-- **Henriksson's conjecture (H5) holds**: `W(x)/V(x) − V'(x)/V(x) → 0`. -/
theorem henriksson5_holds : Henriksson5 := by
  have hTA : HypTA := totient_asymptotic_formula
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  have hD : Tendsto (fun x => W x / tupleNormalization x - V' x / tupleNormalization x)
      atTop (𝓝 0) := by
    have h := value_weight_asymptotic.sub A_f0_exists.2
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards with x
    rw [W_eq_valueWeightSum]
    ring
  have hV := Vtn_tendsto hTA
  have hlow : ∀ᶠ x in atTop, cm / 2 ≤ V x / tupleNormalization x := by
    filter_upwards [(Metric.tendsto_nhds.mp hV) (cm / 2) (by positivity), theta_mem] with x hd hx
    rw [Real.dist_eq] at hd
    have h1 := (hb _ hx).1
    have h2 := (abs_lt.mp hd).1
    linarith
  unfold Henriksson5
  apply squeeze_zero_norm'
    (a := fun x => (2 / cm) * |W x / tupleNormalization x - V' x / tupleNormalization x|)
  · filter_upwards [hlow, ev_pos hTA] with x hl hp
    obtain ⟨_, htn, hVp⟩ := hp
    rw [Real.norm_eq_abs]
    have e : W x / V x - V' x / V x =
        (W x / tupleNormalization x - V' x / tupleNormalization x) / (V x / tupleNormalization x) := by
      rw [div_sub_div_same, div_sub_div_same, div_div_div_cancel_right₀ htn.ne']
    have hq : 0 < V x / tupleNormalization x := div_pos hVp htn
    rw [e, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have h1 : 1 ≤ (2 / cm) * (V x / tupleNormalization x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
      linarith
    nlinarith [abs_nonneg (W x / tupleNormalization x - V' x / tupleNormalization x)]
  · simpa using hD.abs.const_mul (2 / cm)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.value_weight_coefficient_approximation
#print axioms OAI.TotientAsymptotic.value_weight_asymptotic
#print axioms OAI.TotientAsymptotic.Erdos417F.henriksson5_holds
