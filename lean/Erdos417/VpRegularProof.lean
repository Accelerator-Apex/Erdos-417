import Erdos417.F0
import Erdos417.LossLinkV2

/-!
# `V'Regular` proved (agent LEP-86, 25 Dec 2026)

`V′(cx)/V′(x) → c` for every `c > 0`, by OpenAI's common-endpoint argument (`Scaling.lean`,
`ValueMass.lean`), redone for the `k = 0` weighted count `N 0 = V′` UNIFORMLY in the endpoint
`t ∈ [a x, x]` (the copy of `candidate_value_comparison` / `candidate_mass_normalized_zero` in
`F0.lean` is stated only at `t = x`). The candidate tuples, their prime fibres and the PNT count are
taken at the scale `x`; only the window `ℓ ≤ t` moves.
-/

namespace OAI

noncomputable section
open scoped Topology Classical BigOperators
open Filter

namespace TotientAsymptotic

/-! ## 1. Candidate tuples with least candidate `≤ t` versus `N 0 t` -/

/-- basic tuples (built at the scale `x`) whose least candidate lies in `(0, t]` -/
def candT (x : ℝ) (H : ℕ) (t : ℝ) : Finset (TotientTuple (R x H)) :=
  (tupleFinset x H x).filter (fun τ => (0 : ℝ) < tupleLeastCandidate τ ∧
    (tupleLeastCandidate τ : ℝ) ≤ t)

lemma N0_values_eq {x t : ℝ} (htx : t ≤ x) :
    (((totientValues x).filter (fun v : ℕ => (0 : ℝ) < ell v ∧ (ell v : ℝ) ≤ t)).card : ℝ) =
      N 0 t := by
  have hs : (totientValues x).filter (fun v : ℕ => (0 : ℝ) < ell v ∧ (ell v : ℝ) ≤ t) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun v => IsTotient v ∧ ((0 : ℕ) : ℝ) * t < ell v ∧
        (ell v : ℝ) ≤ (((0 : ℕ) : ℝ) + 1) * t) := by
    ext v
    simp only [totientValues, Finset.mem_filter, Finset.mem_Icc, Nat.cast_zero, zero_mul,
      zero_add, one_mul]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hT⟩, h0, hle⟩
      refine ⟨⟨h1, Nat.le_floor ?_⟩, hT, h0, hle⟩
      exact (by exact_mod_cast le_ell hT : (v : ℝ) ≤ ell v).trans hle
    · rintro ⟨⟨h1, hvt⟩, hT, h0, hle⟩
      exact ⟨⟨⟨h1, hvt.trans (Nat.floor_le_floor htx)⟩, hT⟩, h0, hle⟩
  rw [hs]
  simp only [N]

lemma candT_count_comparison : ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, t ≤ x →
    |((candT x H t).card : ℝ) - N 0 t| ≤
      (discardedTuples x H).card + (nonuniqueValues x H).card := by
  filter_upwards [unique_tuple_least_preimage, unique_prefix_finite_comparison]
    with H hleast hbij
  filter_upwards [hleast, hbij] with x hleast hbij
  intro t htx
  have hh := FiniteMap.filtered_card_comparison (tupleFinset x H x) (discardedTuples x H)
    (totientValues x) (nonuniqueValues x H) tupleValue
    (fun τ => (0 : ℝ) < tupleLeastCandidate τ ∧ (tupleLeastCandidate τ : ℝ) ≤ t)
    (fun v : ℕ => (0 : ℝ) < ell v ∧ (ell v : ℝ) ≤ t)
    hbij.2.2 (fun τ hτ => by rw [hleast τ hτ])
  rw [← N0_values_eq htx]
  unfold candT
  convert hh

/-- `candidate_value_comparison` at `k = 0`, uniformly in the endpoint `t ≤ x`. -/
theorem candT_value_comparison (hscale : FordScaleBounds)
    (hstruct : ExtractedStructureInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    (h26 : FordLemma26Input) (h51 : FordLemma51Input) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, t ≤ x →
        |((candT x H t).card : ℝ) - N 0 t| ≤ (δ H + ε) * tupleNormalization x := by
  obtain ⟨δe,hδe,he⟩ := basic_exception_values_negligible hscale hstruct hbox hren hmertens
  obtain ⟨δd,hδd,hd⟩ := bad_tuple_discard hbox hren hmertens h26
  obtain ⟨δc,hδc,hc⟩ := good_collision_count h51 hmertens hbox hren
  refine ⟨fun H => 2*|δe H|+3*|δd H|+2*|δc H|,?_,?_⟩
  · simpa only [abs_zero,mul_zero,add_zero] using ((hδe.abs.const_mul 2).add
      (hδd.abs.const_mul 3)).add (hδc.abs.const_mul 2)
  filter_upwards [he,hd,hc,candT_count_comparison,unique_prefix_finite_comparison]
    with H he hd hc hcompare hfinite
  intro ε hε
  filter_upwards [he (ε/2) (by positivity),hd,hc,hcompare,hfinite,scale_eventually_pos]
    with x he hd hc hcompare hfinite hN
  intro t htx
  have hd := hd x le_rfl
  have hc := hc x le_rfl
  have hEc : ((basicExceptionValues x H).card : ℝ) ≤ (|δe H|+ε/2)*tupleNormalization x :=
    he.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (δe H)]) hN.le)
  have hDc : ((badTupleFinset x H x).card : ℝ) ≤ |δd H| *tupleNormalization x :=
    hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)
  have hCc : ((goodCollisionPairs x H x).card : ℝ) ≤ |δc H| *tupleNormalization x :=
    hc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN.le)
  have hh := hcompare t htx
  have hC0 : (0 : ℝ) ≤ (goodCollisionPairs x H x).card := Nat.cast_nonneg _
  nlinarith [hfinite.1,hfinite.2.1]

/-! ## 2. Prime fibres at the endpoint `t` -/

def candPrimeSetT (x : ℝ) (H : ℕ) (t : ℝ) (ζ : PrefixDatum (R x H)) : Finset ℕ :=
  (shiftedPrimeSet x x (prefixDenominator ζ)).filter (fun p : ℕ =>
    (0 : ℝ) < (p*prefixCandidateFactor ζ : ℕ) ∧ ((p*prefixCandidateFactor ζ : ℕ) : ℝ) ≤ t)

lemma candT_fiber_card {x t : ℝ} {H : ℕ} (hPH : P H ≤ H) (hx : 0 ≤ x)
    {ζ : PrefixDatum (R x H)} (hζ : IsPrefixDatum x H ζ) :
    ((candT x H t).filter (fun τ => τ.tail=ζ)).card=(candPrimeSetT x H t ζ).card := by
  apply Finset.card_bij (fun τ _ => τ.head)
  · intro τ hτ
    obtain ⟨hτ,htail⟩ := Finset.mem_filter.mp hτ
    obtain ⟨hb,hw⟩ := Finset.mem_filter.mp hτ
    have hb := (mem_tupleFinset hPH).mp hb
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_shiftedPrimeSet hx (basic_prefix_denominator_pos hPH hζ)).mpr
      refine ⟨hb.1,hb.2.1,?_⟩
      have hv := hb.2.2.2
      change ((tupleValue (TotientTuple.mk τ.head τ.tail) : ℕ) : ℝ) ≤ x at hv
      rw [tupleValue_eq_head,htail] at hv
      exact hv
    · have he : τ=TotientTuple.mk τ.head ζ := by cases τ; simp_all
      rw [he] at hw
      simpa only [tupleLeastCandidate_eq_head] using hw
  · intro τ hτ σ hσ he
    have ht := (Finset.mem_filter.mp hτ).2
    have hs := (Finset.mem_filter.mp hσ).2
    cases τ
    cases σ
    simp_all
  · intro p hp
    obtain ⟨hp,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hlo,hval⟩ := (mem_shiftedPrimeSet hx (basic_prefix_denominator_pos hPH hζ)).mp hp
    refine ⟨⟨p,ζ⟩,Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_tupleFinset hPH).mpr
      refine ⟨hp,hlo,hζ,?_⟩
      simpa only [tupleValue_eq_head,prefixDenominator] using hval
    · simpa only [tupleLeastCandidate_eq_head] using hw

lemma candT_count_eq_prime_fibers {x t : ℝ} {H : ℕ} (hPH : P H ≤ H) (hx : 0 ≤ x) :
    ((candT x H t).card : ℝ)=
      ∑ ζ ∈ prefixDataFinset x H, ((candPrimeSetT x H t ζ).card : ℝ) := by
  have hmap : ∀ τ ∈ candT x H t, τ.tail ∈ prefixDataFinset x H := by
    intro τ hτ
    exact mem_prefixDataFinset.mpr ((mem_tupleFinset hPH).mp (Finset.mem_filter.mp hτ).1).2.2.1
  have he := Finset.sum_card_fiberwise_eq_card_filter (candT x H t) (prefixDataFinset x H) TotientTuple.tail
  rw [Finset.filter_eq_self.mpr hmap] at he
  rw [← he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro ζ hζ
  rw [candT_fiber_card hPH hx (mem_prefixDataFinset.mp hζ)]

lemma fk_zero_eq {D A : ℝ} (hD : 0 < D) (hDA : D ≤ A) : fk 0 (A/D) = D/A := by
  have hA : 0 < A := hD.trans_le hDA
  have h1 : (1 : ℝ)/(A/D) ≤ 1 := by
    rw [one_div_div]; exact (div_le_one hA).mpr hDA
  simp only [fk, Nat.cast_zero, zero_add, zero_div]
  rw [min_eq_right h1, min_eq_right zero_le_one, one_div_div]; ring

set_option maxHeartbeats 1000000 in
/-- `weighted_prime_count_zero`, uniformly in the endpoint `t ∈ [a₀ x, x]` (window `p A ≤ t`). -/
theorem prime_count_zero_t (hpnt : PrimeNumberTheoremInput)
    {C ε a0 : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (ha0 : 0 < a0) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, a0*x ≤ t → t ≤ x → ∀ D A : ℕ, 0 < D → D ≤ A →
      (A : ℝ) ≤ C*D → Real.log (D : ℝ) ≤ (Real.log x)^(4/5 : ℝ) →
      |(((shiftedPrimeSet x x D).filter (fun p : ℕ =>
          (0 : ℝ) < (p*A : ℕ) ∧ ((p*A : ℕ) : ℝ) ≤ t)).card : ℝ)-
        (t/(D*Real.log x))*fk 0 ((A : ℝ)/D)| ≤ ε*(x/(D*Real.log x)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set a : ℝ := min (ε/36) (a0/C) with ha_def
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haC : a ≤ a0/C := min_le_right _ _
  have haε : a ≤ ε/36 := min_le_left _ _
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hpnt 1 one_pos)
  have hsqrt : Tendsto (fun x : ℝ => a*x^(1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop ha
  have hlogev : ∀ᶠ x : ℝ in atTop, (1/4 : ℝ)*Real.log x ≤ Real.log a+(1/2)*Real.log x := by
    have : Tendsto (fun x : ℝ => (1/4 : ℝ)*Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
    filter_upwards [this.eventually_ge_atTop (-Real.log a)] with x hx
    linarith
  filter_upwards [prime_interval_uniform hpnt (a := a) ha
      (b := 2) (by norm_num) (show 0 < ε/4 by positivity),
    lower_prime_cutoff_negligible (a := 1) (by norm_num) (show 0 < ε/4 by positivity),
    small_denominator_window (a := 1) (by norm_num) (δ := 1/4) (by norm_num) le_rfl,
    eventually_gt_atTop (Real.exp 1), hsqrt.eventually_ge_atTop (max Y₀ 2), hlogev]
    with x hint hcut hwindow hx hxY hxlog
  intro t hat htx D A hD hDA hAC hlogD
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := he1.trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx.le
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDA' : (D : ℝ) ≤ A := by exact_mod_cast hDA
  have hA0 : (0 : ℝ) < A := hD0.trans_le hDA'
  have ht0 : 0 < t := (mul_pos ha0 hx0).trans_le hat
  set X : ℝ := x/(D*Real.log x) with hX_def
  have hXpos : 0 < X := div_pos hx0 (mul_pos hD0 hL)
  set u : ℝ := t/A with hu_def
  have hu0 : 0 ≤ u := (div_pos ht0 hA0).le
  have hwin := hwindow D x hD1 hlogD (by simp) le_rfl
  have hsq : x^(1/2 : ℝ) ≤ x/D := hwin.1
  -- the set is the cut-off prime interval `(0, t/A]`
  have hset : (shiftedPrimeSet x x D).filter (fun p : ℕ =>
        (0 : ℝ) < (p*A : ℕ) ∧ ((p*A : ℕ) : ℝ) ≤ t) =
      (primeInterval 0 u).filter (fun p : ℕ => x^(9/10 : ℝ) ≤ p) := by
    ext p
    simp only [Finset.mem_filter, mem_shiftedPrimeSet hx0.le hD, mem_primeInterval hu0,
      Nat.cast_mul]
    constructor
    · rintro ⟨⟨hp, hcut', _⟩, _, hle⟩
      refine ⟨⟨hp, by exact_mod_cast hp.pos, ?_⟩, hcut'⟩
      rw [hu_def, le_div_iff₀ hA0]; exact hle
    · rintro ⟨⟨hp, _, hpu⟩, hcut'⟩
      have hpA : (p : ℝ)*A ≤ t := by rw [hu_def, le_div_iff₀ hA0] at hpu; exact hpu
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      refine ⟨⟨hp, hcut', ?_⟩, mul_pos hp0 hA0, hpA⟩
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      calc ((p : ℝ)-1)*D ≤ (p : ℝ)*A := by nlinarith
        _ ≤ t := hpA
        _ ≤ x := htx
  rw [hset]
  -- endpoints
  set l' : ℝ := a*x/D with hl'_def
  have hl'pos : 0 < l' := div_pos (mul_pos ha hx0) hD0
  have hu_lo : a*x/D ≤ u := by
    have h1 : a*x/D ≤ (a0/C)*x/D := by
      apply div_le_div_of_nonneg_right _ hD0.le
      exact mul_le_mul_of_nonneg_right haC hx0.le
    refine h1.trans ?_
    rw [show (a0/C)*x/D = (a0*x)/(C*D) by field_simp]
    calc (a0*x)/(C*D) ≤ t/(C*D) := div_le_div_of_nonneg_right hat (by positivity)
      _ ≤ t/A := div_le_div_of_nonneg_left ht0.le hA0 hAC
  have hu_hi : u ≤ 2*x/D := by
    calc u ≤ x/A := div_le_div_of_nonneg_right htx hA0.le
      _ ≤ x/D := div_le_div_of_nonneg_left hx0.le hD0 hDA'
      _ ≤ 2*x/D := by rw [mul_div_assoc]; linarith [div_pos hx0 hD0]
  have hl'u : l' ≤ u := hu_lo
  have hc := finite_prime_cutoff_error hx0.le (primeInterval 0 u)
  have hc' := hcut D x hD1 hlogD (by simp)
  have hsplit : ((primeInterval 0 u).card : ℝ) =
      (primeInterval l' u).card + Nat.primeCounting ⌊l'⌋₊ := by
    rw [primeInterval_card le_rfl hu0, primeInterval_card hl'pos.le hu0,
      min_eq_left hl'u, min_eq_left hu0]
    simp only [Nat.floor_zero, Nat.primeCounting_zero, Nat.cast_zero]
    ring
  have hi := hint D l' u hD1 hlogD le_rfl hu_lo hu_hi
  rw [min_eq_left hl'u] at hi
  have hl'big : max Y₀ 2 ≤ l' := by
    refine hxY.trans ?_
    rw [hl'_def, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsq ha.le
  have hlogl' : (1/4 : ℝ)*Real.log x ≤ Real.log l' := by
    refine hxlog.trans ?_
    have h1 : a*x^(1/2 : ℝ) ≤ l' := by
      rw [hl'_def, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsq ha.le
    have h2 := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hx0 _)) h1
    rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h2
    linarith
  have hpi : (Nat.primeCounting ⌊l'⌋₊ : ℝ) ≤ 8*a*X := by
    have h := hY₀ l' ((le_max_left _ _).trans hl'big)
    have h' := (abs_le.mp h).2
    have hb : (Nat.primeCounting ⌊l'⌋₊ : ℝ) ≤ 2*(l'/Real.log l') := by linarith
    refine hb.trans ?_
    have : l'/Real.log l' ≤ l'/((1/4)*Real.log x) :=
      div_le_div_of_nonneg_left hl'pos.le (mul_pos (by norm_num) hL) hlogl'
    calc 2*(l'/Real.log l') ≤ 2*(l'/((1/4)*Real.log x)) := by linarith
      _ = 8*a*X := by rw [hX_def, hl'_def]; ring
  have hl'X : l'/Real.log x = a*X := by rw [hX_def, hl'_def]; ring
  have hmain : (t/(D*Real.log x))*fk 0 ((A : ℝ)/D) = u/Real.log x := by
    rw [fk_zero_eq hD0 hDA', hu_def]; field_simp
  rw [hmain]
  have hi2 : |((primeInterval l' u).card : ℝ) - (u-l')/Real.log x| ≤ (ε/4)*X := by
    convert hi using 1; rw [hX_def]; ring
  have hpi0 : (0 : ℝ) ≤ Nat.primeCounting ⌊l'⌋₊ := Nat.cast_nonneg _
  have hmid : |((primeInterval 0 u).card : ℝ) - u/Real.log x| ≤ (ε/4)*X + 9*a*X := by
    have hsplit2 : ((primeInterval 0 u).card : ℝ) - u/Real.log x =
        (((primeInterval l' u).card : ℝ) - (u-l')/Real.log x) + Nat.primeCounting ⌊l'⌋₊
          - l'/Real.log x := by rw [hsplit]; ring
    rw [hsplit2, hl'X]
    have := abs_le.mp hi2
    rw [abs_le]; constructor <;> linarith
  have haX : 9*a*X ≤ (ε/4)*X := by
    have := mul_le_mul_of_nonneg_right haε hXpos.le
    linarith
  have hc2 : |(((primeInterval 0 u).filter (fun p : ℕ => x^(9/10 : ℝ) ≤ p)).card : ℝ) -
      (primeInterval 0 u).card| ≤ (ε/4)*X := hc.trans hc'
  calc _ ≤ |(((primeInterval 0 u).filter (fun p : ℕ => x^(9/10 : ℝ) ≤ p)).card : ℝ) -
        (primeInterval 0 u).card| + |((primeInterval 0 u).card : ℝ) - u/Real.log x| :=
        abs_sub_le _ _ _
    _ ≤ (ε/4)*X + ((ε/4)*X + 9*a*X) := add_le_add hc2 hmid
    _ ≤ ε*X := by linarith

/-! ## 3. Candidate mass at the endpoint `t` -/

/-- `candidate_prime_mass_relative_zero`, uniformly in `t ∈ [a₀ x, x]`. -/
theorem candT_prime_mass_relative (hpnt : PrimeNumberTheoremInput) {a0 : ℝ} (ha0 : 0 < a0) :
    ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, a0*x ≤ t → t ≤ x →
      |((candT x H t).card : ℝ)-(t/Real.log x)*candidateMass x H 0| ≤
        ε*(x/Real.log x)*M x H (fun _ => 1) := by
  filter_upwards [prefix_candidate_ratio_bounds,eventually_ge_atTop 2,
    P_tendsto.eventually (eventually_ge_atTop 1)] with H hratio hH hP
  intro ε hε
  let C : ℝ := max 1 (2*tailValueBound H)
  filter_upwards [prime_count_zero_t hpnt (C := C) (le_max_left _ _) hε ha0,
    basic_prefix_denominator_log_small (P_lt_self hH) hP,
    theta_eventually_mem,m_tendsto.eventually (eventually_ge_atTop H),
    eventually_gt_atTop (1 : ℝ)] with x hcount hlog hs hm hx
  intro t hat htx
  rw [candT_count_eq_prime_fibers (P_lt_self hH).le (zero_lt_one.trans hx).le,
    candidateMass,mass_eq_prefix_denominators,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro ζ hζ
  have hz := mem_prefixDataFinset.mp hζ
  have hd := basic_prefix_denominator_pos (P_lt_self hH).le hz
  have hdR : (0 : ℝ) < prefixDenominator ζ := by exact_mod_cast hd
  obtain ⟨hlo,hhi⟩ := hratio x hs hm ζ hz
  have hDA : prefixDenominator ζ ≤ prefixCandidateFactor ζ := by
    exact_mod_cast (one_le_div hdR).mp hlo
  have hAC : (prefixCandidateFactor ζ : ℝ) ≤ C*prefixDenominator ζ :=
    (div_le_iff₀ hdR).mp (hhi.trans (le_max_right _ _))
  have hc := hcount t hat htx (prefixDenominator ζ) (prefixCandidateFactor ζ) hd hDA hAC (hlog ζ hz)
  unfold candPrimeSetT
  have heq : (t/Real.log x)*(fk 0 ((prefixCandidateFactor ζ : ℝ)/prefixDenominator ζ)/
      (prefixDenominator ζ : ℝ))=
      (t/(prefixDenominator ζ*Real.log x))*fk 0 ((prefixCandidateFactor ζ : ℝ)/prefixDenominator ζ) := by ring
  rw [heq]
  convert hc using 1
  ring

/-- `candidate_mass_normalized_zero`, uniformly in `t ∈ [a₀ x, x]`. -/
theorem candT_mass_normalized (hpnt : PrimeNumberTheoremInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, a0*x ≤ t → t ≤ x →
        |((candT x H t).card : ℝ)/tupleNormalization x-(t/x)*(M x H (fk 0)/G x (m x))| ≤
          δ H+ε := by
  obtain ⟨C,hC,hupper⟩ := mass_upper hbox hren hmertens
  let K := fun H => C*Real.exp ((4*(lam/rho))*cofactorScale H)
  let δ := fun H => K H*prefixReciprocalError H
  have hK (H : ℕ) : 0 < K H := mul_pos hC (Real.exp_pos _)
  refine ⟨δ,?_,?_⟩
  · have ht := (weighted_prefixReciprocalError_tendsto (4*(lam/rho))).const_mul C
    simp only [mul_zero] at ht
    convert ht using 1
    ext H
    dsimp [δ,K]
    ring
  filter_upwards [candT_prime_mass_relative hpnt ha0,candidate_mass_perturbation,hupper]
    with H hprime hpert hupper
  intro ε hε
  filter_upwards [hprime (ε/K H) (div_pos hε (hK H)),hupper,theta_eventually_mem,
    m_tendsto.eventually (eventually_ge_atTop H),eventually_gt_atTop (1 : ℝ),
    B_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with x hp hu hs hm hx hB
  intro t hat htx
  have hG := G_pos hB (m x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hN := tupleNormalization_pos hx hB
  have hM : M x H (fun _ => 1) ≤ K H*G x (m x) := hu _ (fun _ => le_rfl)
  have ht0 : 0 ≤ t := (mul_pos ha0 hx0).le.trans hat
  have htx1 : t/x ≤ 1 := (div_le_one hx0).mpr htx
  have he : |((candT x H t).card : ℝ)/tupleNormalization x-
      (t/x)*(candidateMass x H 0/G x (m x))| ≤ ε := by
    rw [show ((candT x H t).card : ℝ)/tupleNormalization x-(t/x)*(candidateMass x H 0/G x (m x))=
      (((candT x H t).card : ℝ)-(t/Real.log x)*candidateMass x H 0)/tupleNormalization x by
        unfold tupleNormalization; field_simp,
      abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ (ε/K H)*(x/Real.log x)*M x H (fun _ => 1) := hp t hat htx
      _ ≤ (ε/K H)*(x/Real.log x)*(K H*G x (m x)) :=
        mul_le_mul_of_nonneg_left hM (by have := hK H; positivity)
      _ = ε*tupleNormalization x := by unfold tupleNormalization; field_simp [(hK H).ne']
  have h1 : |candidateMass x H 0/G x (m x)-M x H (fk 0)/G x (m x)| ≤ δ H := by
    rw [← sub_div,abs_div,abs_of_pos hG]
    apply (div_le_iff₀ hG).mpr
    have hpe := hpert x hs.1 hm 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at hpe
    exact hpe.trans ((mul_le_mul_of_nonneg_left hM (prefixReciprocalError_nonneg H)).trans_eq
      (by dsimp [δ]; ring))
  have hmerr : |(t/x)*(candidateMass x H 0/G x (m x))-(t/x)*(M x H (fk 0)/G x (m x))| ≤ δ H := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg ht0 hx0.le)]
    calc (t/x)*|candidateMass x H 0/G x (m x)-M x H (fk 0)/G x (m x)|
        ≤ 1*|candidateMass x H 0/G x (m x)-M x H (fk 0)/G x (m x)| :=
          mul_le_mul_of_nonneg_right htx1 (abs_nonneg _)
      _ ≤ δ H := by rw [one_mul]; exact h1
  exact (abs_sub_le _ _ _).trans ((add_le_add he hmerr).trans_eq (add_comm _ _))

/-- **Common-endpoint estimate for `N 0`**, uniformly in `t ∈ [a₀ x, x]`. -/
theorem N0_endpoint_approx (hscale : FordScaleBounds)
    (hstruct : ExtractedStructureInput) (hpnt : PrimeNumberTheoremInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    (h26 : FordLemma26Input) (h51 : FordLemma51Input) {a0 : ℝ} (ha0 : 0 < a0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, a0*x ≤ t → t ≤ x →
        |N 0 t/tupleNormalization x-(t/x)*(M x H (fk 0)/G x (m x))| ≤ δ H+ε := by
  obtain ⟨δv,hδv,hv⟩ := candT_value_comparison hscale hstruct hbox hren hmertens h26 h51
  obtain ⟨δm,hδm,hm⟩ := candT_mass_normalized hpnt hbox hren hmertens ha0
  refine ⟨fun H => δv H+δm H,by simpa using hδv.add hδm,?_⟩
  filter_upwards [hv,hm] with H hv hm
  intro ε hε
  filter_upwards [hv (ε/2) (by positivity),hm (ε/2) (by positivity),scale_eventually_pos]
    with x hv hm hN
  intro t hat htx
  change 0 < tupleNormalization x at hN
  have he : |N 0 t/tupleNormalization x-((candT x H t).card : ℝ)/tupleNormalization x| ≤
      δv H+ε/2 := by
    rw [← sub_div,abs_div,abs_of_pos hN,abs_sub_comm]
    exact (div_le_iff₀ hN).mpr (hv t htx)
  exact (abs_sub_le _ _ _).trans ((add_le_add he (hm t hat htx)).trans_eq (by ring))

end TotientAsymptotic

end

end OAI

/-! ## 4. Regular variation of `V′` -/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

/-- `V′(x/c)/V′(x) → 1/c` for `c ≥ 1` (OpenAI's `inverse_scaling_of_internal_comparison` for `V′`). -/
theorem vp_inverse_scaling {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun x => V' (x/c) / V' x) atTop (𝓝 (1/c)) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hci : 1/c ≤ 1 := (div_le_one hc0).mpr hc
  obtain ⟨δ, hδ, happ⟩ := N0_endpoint_approx fordScaleBounds extractedStructureInput
    primeNumberTheoremInput fordUnitPrimeBoxInput fordRenewalInput mertensProductInput
    fordLemma26Input fordLemma51Input (a0 := 1/c) (by positivity)
  have hdiff : Tendsto (fun x => N 0 (x/c)/tupleNormalization x -
      (1/c)*(N 0 x/tupleNormalization x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : ∀ᶠ H : ℕ in atTop, δ H < ε/4 := hδ.eventually (eventually_lt_nhds (by positivity))
    obtain ⟨H, hH, hδH⟩ := (happ.and he).exists
    filter_upwards [hH (ε/4) (by positivity), eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hcx : x/c ≤ x := div_le_self hx0.le hc
    have h1 := hx x (by nlinarith) le_rfl
    have h2 := hx (x/c) (by rw [one_div_mul_eq_div]) hcx
    rw [div_self hx0.ne', one_mul] at h1
    rw [show x/c/x = 1/c by field_simp] at h2
    rw [Real.dist_eq, sub_zero]
    set Mf := TotientAsymptotic.M x H (fk 0)/G x (m x)
    have hkey : N 0 (x/c)/tupleNormalization x - (1/c)*(N 0 x/tupleNormalization x) =
        (N 0 (x/c)/tupleNormalization x - (1/c)*Mf) - (1/c)*(N 0 x/tupleNormalization x - Mf) := by
      ring
    rw [hkey]
    calc _ ≤ |N 0 (x/c)/tupleNormalization x - (1/c)*Mf| +
          |(1/c)*(N 0 x/tupleNormalization x - Mf)| := abs_sub _ _
      _ = |N 0 (x/c)/tupleNormalization x - (1/c)*Mf| +
          (1/c)*|N 0 x/tupleNormalization x - Mf| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1/c)]
      _ ≤ (δ H + ε/4) + 1*(δ H + ε/4) :=
          add_le_add h2 (mul_le_mul hci h1 (abs_nonneg _) zero_le_one)
      _ < ε := by linarith
  obtain ⟨r0, hr0, hlow⟩ := ev_lower totient_asymptotic_formula hypL73
  obtain ⟨aF, bF, haF, hbF⟩ := fordScaleBounds
  have hκ : 0 < r0*aF := mul_pos hr0 haF
  have hq : ∀ᶠ x : ℝ in atTop, r0*aF ≤ N 0 x / tupleNormalization x := by
    filter_upwards [hlow, hbF, eventually_ge_atTop (0 : ℝ), scale_eventually_pos]
      with x hl hb hx0 hN
    change 0 < tupleNormalization x at hN
    rw [N_zero_eq_V' hx0]
    have hV : aF ≤ V x / tupleNormalization x := hb.1
    have h1 : r0 * V x ≤ V' x := (le_div_iff₀ hl.2.2).mp hl.1
    calc r0*aF ≤ r0*(V x/tupleNormalization x) := mul_le_mul_of_nonneg_left hV hr0.le
      _ = (r0 * V x)/tupleNormalization x := by ring
      _ ≤ V' x/tupleNormalization x := div_le_div_of_nonneg_right h1 hN.le
  have hsmall : Tendsto (fun x => (N 0 (x/c)/tupleNormalization x -
      (1/c)*(N 0 x/tupleNormalization x)) / (N 0 x/tupleNormalization x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => |N 0 (x/c)/tupleNormalization x -
      (1/c)*(N 0 x/tupleNormalization x)| / (r0*aF))
    · filter_upwards [hq] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hκ.trans_le hx)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hκ hx
    · simpa using hdiff.abs.div_const (r0*aF)
  have hlim := hsmall.add_const (1/c)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hq, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hq0 : 0 < N 0 x / tupleNormalization x := hκ.trans_le hx
  have hT : tupleNormalization x ≠ 0 := by
    intro h; rw [h, div_zero] at hq0; exact lt_irrefl _ hq0
  have hNx : N 0 x ≠ 0 := by
    intro h; rw [h, zero_div] at hq0; exact lt_irrefl _ hq0
  rw [← N_zero_eq_V' (div_pos hx0 hc0).le, ← N_zero_eq_V' hx0.le]
  field_simp
  ring

/-- **`V'Regular` PROVED**: `V′(cx)/V′(x) → c` for every `c > 0`. -/
theorem V'Regular_holds : V'Regular := by
  intro c hc
  by_cases hc1 : 1 ≤ c
  · have ht := (vp_inverse_scaling hc1).inv₀ (one_div_ne_zero hc.ne')
    have hmul : Tendsto (fun x : ℝ => c*x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
    have hh := ht.comp hmul
    simpa [Function.comp_def, inv_div, hc.ne'] using hh
  · have hi : 1 ≤ 1/c := (one_le_div hc).mpr (le_of_not_ge hc1)
    have ht := vp_inverse_scaling hi
    simpa [div_div, mul_comm] using ht

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.V'Regular_holds
