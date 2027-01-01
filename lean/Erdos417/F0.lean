import OAI.NumberTheory.TotientAsymptotic.UnconditionalMain
import OAI.NumberTheory.TotientAsymptotic.WeightedPrimeCount
import Erdos417.Unconditional

/-!
# Gap (c): the `k = 0` weight `f₀ = fk 0` (agent R2-Q5)

OpenAI's `weighted_prime_count` is stated for `1 ≤ k` only (the lower endpoint `k x / A` of the
prime window must be `≫ x / D`).  Here we prove the `k = 0` case, where the window is
`[x^{9/10}, min (1 + x/D) (x/A)]`, by splitting off the primes below `a x / D` (bounded by the
prime number theorem, `primeNumberTheoremInput`) and applying `prime_interval_uniform` to the rest.
-/

namespace OAI

noncomputable section
open scoped Topology Classical
open Filter
namespace TotientAsymptotic

set_option maxHeartbeats 1000000 in
/-- `weighted_prime_count` at `k = 0`. -/
theorem weighted_prime_count_zero (hpnt : PrimeNumberTheoremInput)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ D A : ℕ, 0 < D → D ≤ A →
      (A : ℝ) ≤ C*D → Real.log (D : ℝ) ≤ (Real.log x)^(4/5 : ℝ) →
      |((intervalHeads x 0 D A).card : ℝ)-
        (x/(D*Real.log x))*fk 0 ((A : ℝ)/D)| ≤ ε*(x/(D*Real.log x)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set a : ℝ := min (ε/36) (1/C) with ha_def
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haC : a ≤ 1/C := min_le_right _ _
  have haε : a ≤ ε/36 := min_le_left _ _
  -- PNT with ε = 1 : π(y) ≤ 2 y / log y for large y
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hpnt 1 one_pos)
  -- eventually a x^{1/2} ≥ max Y₀ 2 and log (a x^{1/2}) ≥ (1/4) log x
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
  intro D A hD hDA hAC hlogD
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := he1.trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx.le
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDA' : (D : ℝ) ≤ A := by exact_mod_cast hDA
  have hA0 : (0 : ℝ) < A := hD0.trans_le hDA'
  set X : ℝ := x/(D*Real.log x) with hX_def
  have hXpos : 0 < X := div_pos hx0 (mul_pos hD0 hL)
  have haX0 : 0 ≤ a*X := (mul_pos ha hXpos).le
  let l : ℝ := ((0 : ℕ) : ℝ)*x/A
  let u : ℝ := min (1+x/D) ((((0 : ℕ) : ℝ)+1)*x/A)
  have hl0 : l = 0 := by simp [l]
  have hwin := hwindow D x hD1 hlogD (by simp) le_rfl
  have hT : 1 ≤ x/D := (Real.one_le_rpow hx1.le (by norm_num : (0 : ℝ)≤1/2)).trans hwin.1
  have hsq : x^(1/2 : ℝ) ≤ x/D := hwin.1
  -- the endpoints
  have hu_eq : u = min (1+x/D) (x/A) := by simp [u]
  have hxA : (1/C)*(x/D) ≤ x/A := by
    rw [show (1/C)*(x/D) = x/(C*D) by rw [div_mul_div_comm, one_mul]]
    exact div_le_div_of_nonneg_left hx0.le hA0 hAC
  have hu_lo : a*x/D ≤ u := by
    rw [hu_eq, mul_div_assoc]
    refine le_min ?_ ?_
    · have ha1 : a ≤ 1 := haC.trans ((div_le_one hC0).mpr hC)
      have : a*(x/D) ≤ x/D := mul_le_of_le_one_left (div_pos hx0 hD0).le ha1
      linarith
    · exact (mul_le_mul_of_nonneg_right haC (by positivity)).trans hxA
  have hu_hi : u ≤ 2*x/D := by
    rw [hu_eq]; apply (min_le_left _ _).trans
    rw [show 2*x/D=2*(x/D) by ring]; linarith
  have hu0 : 0 ≤ u := (div_pos (mul_pos ha hx0) hD0).le.trans hu_lo
  set l' : ℝ := a*x/D with hl'_def
  have hl'pos : 0 < l' := div_pos (mul_pos ha hx0) hD0
  have hl'u : l' ≤ u := hu_lo
  -- cutoff
  have hc := finite_prime_cutoff_error hx0.le (primeInterval l u)
  rw [← intervalHeads_eq_cutoff hx0.le hD (hD.trans_le hDA)] at hc
  have hc' := hcut D x hD1 hlogD (by simp)
  -- split primeInterval 0 u = primeInterval l' u + primes ≤ l'
  have hsplit : ((primeInterval l u).card : ℝ) =
      (primeInterval l' u).card + Nat.primeCounting ⌊l'⌋₊ := by
    rw [primeInterval_card (le_of_eq hl0.symm) hu0, primeInterval_card hl'pos.le hu0,
      min_eq_left hl'u, hl0, min_eq_left hu0]
    simp only [Nat.floor_zero, Nat.primeCounting_zero, Nat.cast_zero]
    ring
  have hi := hint D l' u hD1 hlogD le_rfl hu_lo hu_hi
  rw [min_eq_left hl'u] at hi
  -- Chebyshev-type bound for π(l')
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
  have hlogl'pos : 0 < Real.log l' := lt_of_lt_of_le (mul_pos (by norm_num) hL) hlogl'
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
  -- interval length
  have hg := shifted_interval_length (div_pos hx0 hD0) (div_pos hx0 hA0).le
    (div_pos hA0 hD0) (show x/(A : ℝ)=(x/D)/((A : ℝ)/D) by field_simp) 0
  have hg' : |(u-min l u)-(x/D)*fk 0 ((A : ℝ)/D)| ≤ 1 := by
    simpa only [l,u,add_comm,mul_div_assoc] using hg
  rw [hl0, min_eq_left hu0, sub_zero] at hg'
  have he : |u/Real.log x-X*fk 0 ((A : ℝ)/D)| ≤ 1/Real.log x := by
    rw [hX_def, show u/Real.log x-(x/(D*Real.log x))*fk 0 ((A : ℝ)/D)=
      (u-(x/D)*fk 0 ((A : ℝ)/D))/Real.log x by ring, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hg' hL.le
  have hsmall : 1/Real.log x ≤ (ε/4)*X := by
    exact ((div_le_one hL).mpr hL1).trans ((by linarith [Real.rpow_nonneg hx0.le (9/10 : ℝ)] :
      (1 : ℝ) ≤ x^(9/10 : ℝ)+1).trans hc')
  have hc2 : |((intervalHeads x 0 D A).card : ℝ)-(primeInterval l u).card| ≤ (ε/4)*X :=
    hc.trans hc'
  have hi2 : |((primeInterval l' u).card : ℝ) - (u-l')/Real.log x| ≤ (ε/4)*X := by
    convert hi using 1; rw [hX_def]; ring
  have hpi0 : (0 : ℝ) ≤ Nat.primeCounting ⌊l'⌋₊ := Nat.cast_nonneg _
  have hsplit2 : ((primeInterval l u).card : ℝ) - u/Real.log x =
      (((primeInterval l' u).card : ℝ) - (u-l')/Real.log x) + Nat.primeCounting ⌊l'⌋₊
        - l'/Real.log x := by
    rw [hsplit]; ring
  have hmid : |((primeInterval l u).card : ℝ) - u/Real.log x| ≤ (ε/4)*X + 9*a*X := by
    rw [hsplit2, hl'X]
    have := abs_le.mp hi2
    rw [abs_le]; constructor <;> linarith
  have haX : 9*a*X ≤ (ε/4)*X := by
    have := mul_le_mul_of_nonneg_right haε hXpos.le
    linarith
  calc |((intervalHeads x 0 D A).card : ℝ) - X*fk 0 ((A : ℝ)/D)|
      ≤ |((intervalHeads x 0 D A).card : ℝ)-(primeInterval l u).card| +
        (|((primeInterval l u).card : ℝ) - u/Real.log x| +
          |u/Real.log x-X*fk 0 ((A : ℝ)/D)|) := by
        refine (abs_sub_le _ ((primeInterval l u).card : ℝ) _).trans ?_
        gcongr
        exact abs_sub_le _ _ _
    _ ≤ (ε/4)*X + (((ε/4)*X + 9*a*X) + (ε/4)*X) :=
        add_le_add hc2 (add_le_add hmid (he.trans hsmall))
    _ ≤ ε*X := by linarith

/-- `weighted_prime_count_zero` in the shape of `weighted_prime_count` (with `k = 0`). -/
theorem weighted_prime_count_zero' (hpnt : PrimeNumberTheoremInput)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k D A : ℕ, k = 0 → 0 < D → D ≤ A →
      (A : ℝ) ≤ C*D → Real.log (D : ℝ) ≤ (Real.log x)^(4/5 : ℝ) →
      |((intervalHeads x k D A).card : ℝ)-
        (x/(D*Real.log x))*fk k ((A : ℝ)/D)| ≤ ε*(x/(D*Real.log x)) := by
  filter_upwards [weighted_prime_count_zero hpnt hC hε] with x hx
  intro k D A hk hD hDA hAC hlogD
  subst hk
  exact hx D A hD hDA hAC hlogD

/-- `candidate_prime_mass_relative` at `k = 0` (proof copied from OpenAI's `WeightedMass.lean`,
with `weighted_prime_count_zero'` in place of `weighted_prime_count`). -/
theorem candidate_prime_mass_relative_zero (hpnt : PrimeNumberTheoremInput) :
    ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∀ k : ℕ, k = 0 →
      |((candidateTuples x H k).card : ℝ)-(x/Real.log x)*candidateMass x H k| ≤
        ε*(x/Real.log x)*M x H (fun _ => 1) := by
  filter_upwards [prefix_candidate_ratio_bounds,eventually_ge_atTop 2,
    P_tendsto.eventually (eventually_ge_atTop 1)] with H hratio hH hP
  intro ε hε
  let C : ℝ := max 1 (2*tailValueBound H)
  filter_upwards [weighted_prime_count_zero' hpnt (C := C) (le_max_left _ _) hε,
    basic_prefix_denominator_log_small (P_lt_self hH) hP,
    theta_eventually_mem,m_tendsto.eventually (eventually_ge_atTop H),
    eventually_gt_atTop (1 : ℝ)] with x hcount hlog hs hm hx
  intro k hk
  rw [candidate_count_eq_prime_fibers (P_lt_self hH).le (zero_lt_one.trans hx).le,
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
  have hc := hcount k (prefixDenominator ζ) (prefixCandidateFactor ζ) hk hd hDA hAC (hlog ζ hz)
  change |((candidatePrimeSet x H k ζ).card : ℝ)-_| ≤ _
  change |((intervalHeads x k (prefixDenominator ζ) (prefixCandidateFactor ζ)).card : ℝ)-_| ≤ _
  have heq : (x/Real.log x)*(fk k ((prefixCandidateFactor ζ : ℝ)/prefixDenominator ζ)/
      (prefixDenominator ζ : ℝ))=
      (x/(prefixDenominator ζ*Real.log x))*fk k ((prefixCandidateFactor ζ : ℝ)/prefixDenominator ζ) := by ring
  rw [heq]
  convert hc using 1
  ring

/-- `candidate_mass_normalized` at `k = 0` (proof copied from OpenAI's `WeightedMass.lean`). -/
theorem candidate_mass_normalized_zero (hpnt : PrimeNumberTheoremInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    (k : ℕ) (hk : k = 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        |((candidateTuples x H k).card : ℝ)/tupleNormalization x-
          M x H (fk k)/G x (m x)| ≤ δ H+ε := by
  obtain ⟨C,hC,hupper⟩ := mass_upper hbox hren hmertens
  let K := fun H => C*Real.exp ((4*(lam/rho))*cofactorScale H)
  let δ := fun H => (2*(k : ℝ)+1)*K H*prefixReciprocalError H
  have hK (H : ℕ) : 0 < K H := mul_pos hC (Real.exp_pos _)
  refine ⟨δ,?_,?_⟩
  · have ht := (weighted_prefixReciprocalError_tendsto (4*(lam/rho))).const_mul ((2*(k : ℝ)+1)*C)
    simp only [mul_zero] at ht
    convert ht using 1
    ext H
    dsimp [δ,K]
    ring
  filter_upwards [candidate_prime_mass_relative_zero hpnt,candidate_mass_perturbation,hupper]
    with H hprime hpert hupper
  intro ε hε
  filter_upwards [hprime (ε/K H) (div_pos hε (hK H)),hupper,theta_eventually_mem,
    m_tendsto.eventually (eventually_ge_atTop H),eventually_gt_atTop (1 : ℝ),
    B_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with x hp hu hs hm hx hB
  have hG := G_pos hB (m x)
  have ht : 0 < x/Real.log x := div_pos (zero_lt_one.trans hx) (Real.log_pos hx)
  have hN := tupleNormalization_pos hx hB
  have hM : M x H (fun _ => 1) ≤ K H*G x (m x) := hu _ (fun _ => le_rfl)
  have he : |((candidateTuples x H k).card : ℝ)/tupleNormalization x-
      candidateMass x H k/G x (m x)| ≤ ε := by
    rw [show ((candidateTuples x H k).card : ℝ)/tupleNormalization x-candidateMass x H k/G x (m x)=
      (((candidateTuples x H k).card : ℝ)-(x/Real.log x)*candidateMass x H k)/tupleNormalization x by
        unfold tupleNormalization; field_simp [(Real.log_pos hx).ne',hG.ne'],
      abs_div,abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ (ε/K H)*(x/Real.log x)*M x H (fun _ => 1) := hp k hk
      _ ≤ (ε/K H)*(x/Real.log x)*(K H*G x (m x)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = ε*tupleNormalization x := by unfold tupleNormalization; field_simp [(hK H).ne']
  have hmerr : |candidateMass x H k/G x (m x)-M x H (fk k)/G x (m x)| ≤ δ H := by
    rw [← sub_div,abs_div,abs_of_pos hG]
    apply (div_le_iff₀ hG).mpr
    exact (hpert x hs.1 hm k).trans ((mul_le_mul_of_nonneg_left hM
      (mul_nonneg (by positivity) (prefixReciprocalError_nonneg H))).trans_eq (by dsimp [δ]; ring))
  exact (abs_sub_le _ _ _).trans ((add_le_add he hmerr).trans_eq (add_comm _ _))

/-- `weighted_value_mass_approximation` at `k = 0` (proof copied from `WeightedCoefficient.lean`). -/
theorem weighted_value_mass_approximation_zero (hscale : FordScaleBounds)
    (hstruct : ExtractedStructureInput) (hpnt : PrimeNumberTheoremInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    (h26 : FordLemma26Input) (h51 : FordLemma51Input) (k : ℕ) (hk : k = 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        |normalizedCount (N k) x-M x H (fk k)/G x (m x)| ≤ δ H+ε := by
  obtain ⟨δv,hδv,hv⟩ := candidate_value_comparison hscale hstruct hbox hren hmertens h26 h51
  obtain ⟨δm,hδm,hm⟩ := candidate_mass_normalized_zero hpnt hbox hren hmertens k hk
  refine ⟨fun H => δv H+δm H,by simpa using hδv.add hδm,?_⟩
  filter_upwards [hv,hm] with H hv hm
  intro ε hε
  filter_upwards [hv (ε/2) (by positivity),hm (ε/2) (by positivity),scale_eventually_pos]
    with x hv hm hN
  change 0 < tupleNormalization x at hN
  have he : |normalizedCount (N k) x-((candidateTuples x H k).card : ℝ)/tupleNormalization x| ≤ δv H+ε/2 := by
    change |N k x/tupleNormalization x-_| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hN,abs_sub_comm]
    exact (div_le_iff₀ hN).mpr (hv k)
  exact (abs_sub_le _ _ _).trans ((add_le_add he hm).trans_eq (by ring))

/-- `weighted_value_coefficient_approximation` at `k = 0`. -/
theorem weighted_value_coefficient_approximation_zero (hscale : FordScaleBounds)
    (hstruct : ExtractedStructureInput) (hpnt : PrimeNumberTheoremInput)
    (hbox : FordUnitPrimeBoxInput) (hren : FordRenewalInput) (hmertens : MertensProductInput)
    (h26 : FordLemma26Input) (h51 : FordLemma51Input) (hconc : FordCoordinateConcentrationInput)
    (k : ℕ) (hk : k = 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ H : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        |normalizedCount (N k) x-AH H (fk k) (theta x)| ≤ δ H+ε := by
  obtain ⟨δv,hδv,hv⟩ := weighted_value_mass_approximation_zero hscale hstruct hpnt hbox hren hmertens h26 h51 k hk
  obtain ⟨δm,hδm,hm⟩ := mass_finite_coefficient_approximation hbox hmertens hren hconc
  refine ⟨fun H => δv H+δm H,by simpa using hδv.add hδm,?_⟩
  let f : ℝ → ℝ := fun r => fk k (max r 0)
  have hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1 := fun r =>
    ⟨fk_nonneg k (le_max_right _ _),fk_le_one k (le_max_right _ _)⟩
  have hsame (d : ℕ) : f ((ell d : ℝ)/d)=fk k ((ell d : ℝ)/d) := by
    dsimp [f]
    rw [max_eq_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hmass (x : ℝ) (H : ℕ) : M x H f=M x H (fk k) := by
    simp only [mass_eq_prefix_denominators,hsame]
  have hcoeff (H : ℕ) (s : ℝ) : AH H f s=AH H (fk k) s := by
    unfold AH
    simp only [hsame]
  filter_upwards [hv,hm] with H hv hm
  intro ε hε
  filter_upwards [hv (ε/2) (by positivity),hm f hf (ε/2) (by positivity)] with x hv hm
  rw [hmass,hcoeff] at hm
  exact (abs_sub_le _ _ _).trans ((add_le_add hv hm).trans_eq (by ring))

/-- **OpenAI Lemma 7.1 / Theorem 2.2 (additive part) at `k = 0`**, unconditional:
`A_H(f₀;·) → A(f₀;·)` uniformly on `[0,1)`, and `N₀(x)·log x/(x G_m) − A(f₀;θ(x)) → 0`. -/
theorem weighted_totient_asymptotic_zero :
    TendstoUniformlyOn (fun H => AH H (fk 0)) (A (fk 0)) atTop (Set.Ico (0 : ℝ) 1) ∧
      Tendsto (fun x => normalizedCount (N 0) x-A (fk 0) (theta x)) atTop (nhds 0) := by
  obtain ⟨δ,hδ,happ⟩ := weighted_value_coefficient_approximation_zero fordScaleBounds
    extractedStructureInput primeNumberTheoremInput fordUnitPrimeBoxInput fordRenewalInput
    mertensProductInput fordLemma26Input fordLemma51Input fordCoordinateConcentrationInput 0 rfl
  apply coefficient_convergence_from_phase_comparison
  intro ε hε
  have he : ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      |normalizedCount (N 0) x-AH H (fk 0) (theta x)| ≤ ε := by
    filter_upwards [happ,hδ.eventually (eventually_lt_nhds (show (0 : ℝ)<ε/2 by positivity))]
      with H hH hδH
    filter_upwards [hH (ε/2) (by positivity)] with x hx
    exact hx.trans (by linarith)
  exact eventually_atTop.mp he

end TotientAsymptotic

end

end OAI

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

local notation "A₁" => A (fun _ => (1 : ℝ))

/-- `N₀(x) = V′(x)` for `x ≥ 0` (since `φ(n) ≤ n`, i.e. `ℓ(v) ≥ 1`). -/
lemma N_zero_eq_V' {x : ℝ} (hx : 0 ≤ x) : N 0 x = V' x := by
  classical
  rw [N_eq_M 0 hx, V'_eq_M]
  have h0 : M x ((0 : ℕ) * x) = 0 := by
    unfold M
    simp only [Nat.cast_zero, zero_mul, Nat.cast_eq_zero, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro v hv
    have hT := (mem_S.mp hv).2
    have := (ell_spec hT).1.1
    have : (0 : ℝ) < ell v := by exact_mod_cast this
    exact not_le.mpr this
  rw [h0]; simp

/-- **Existence of `A(f₀; s)`** in OpenAI's sense (`f₀ = fk 0`, `f₀(r) = min 1 (1/r)`):
`A_H(f₀; ·)` converges uniformly on `[0,1)` to `A(f₀; ·)`, and `V′(x)·log x/(x G_m) − A(f₀; θ(x)) → 0`. -/
theorem A_f0_exists :
    TendstoUniformlyOn (fun H => AH H (fk 0)) (A (fk 0)) atTop (Set.Ico (0 : ℝ) 1) ∧
      Tendsto (fun x => V' x / tupleNormalization x - A (fk 0) (theta x)) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := weighted_totient_asymptotic_zero
  refine ⟨h1, h2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  show N 0 x / tupleNormalization x - _ = _
  rw [N_zero_eq_V' hx]

/-- **Gap (c) closed**: for every phase `s ∈ [0,1)`, `R s = A(f₀; s) / A(1; s)`. -/
theorem R_eq_A_f0_div (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    R s = A (fk 0) s / A₁ s := by
  have hTA := totient_asymptotic_formula
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  have hA1 : 0 < A₁ s := lt_of_lt_of_le hcm (hb s hs).1
  let F : Filter ℝ := atTop ⊓ 𝓟 {x | theta x = s}
  have : F.NeBot := frequently_iff_neBot.mp (phase_of_lam lam_pos s hs)
  have hθ : ∀ᶠ x in F, theta x = s := mem_inf_of_right (mem_principal_self _)
  have hF : F ≤ atTop := inf_le_left
  -- V'/V → R s along F
  have e1 : Tendsto (fun x => V' x / V x) F (𝓝 (R s)) := by
    have h := (erdos417_unconditional.1).mono_left hF
    have h' := h.add (tendsto_const_nhds (x := R s))
    simp only [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hθ] with x hx
    rw [hx]; ring
  -- V'/n → A(f₀;s) and V/n → A(1;s) along F
  have e2 : Tendsto (fun x => V' x / tupleNormalization x) F (𝓝 (A (fk 0) s)) := by
    have h := (A_f0_exists.2.mono_left hF).add (tendsto_const_nhds (x := A (fk 0) s))
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hθ] with x hx
    rw [hx]; ring
  have e3 : Tendsto (fun x => V x / tupleNormalization x) F (𝓝 (A₁ s)) := by
    have h := ((Vtn_tendsto hTA).mono_left hF).add (tendsto_const_nhds (x := A₁ s))
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hθ] with x hx
    rw [hx]; ring
  have e4 := e2.div e3 hA1.ne'
  have e5 : Tendsto (fun x => V' x / V x) F (𝓝 (A (fk 0) s / A₁ s)) := by
    refine e4.congr' ?_
    filter_upwards [(ev_pos hTA).filter_mono hF] with x hx
    show V' x / tupleNormalization x / (V x / tupleNormalization x) = V' x / V x
    rw [div_div_div_cancel_right₀ (ne_of_gt hx.2.1)]
  exact tendsto_nhds_unique e1 e5

/-- Equivalent form: `S(s) = Σ_{k≥1} A(f_k; s) = A(1; s) − A(f₀; s)`. -/
theorem Ssum_eq (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Ssum s = A₁ s - A (fk 0) s := by
  have h := R_eq_A_f0_div s hs
  obtain ⟨cm, cp, hcm, hb⟩ := totient_asymptotic_formula.2.1
  have hA1 : 0 < A₁ s := lt_of_lt_of_le hcm (hb s hs).1
  have hne := hA1.ne'
  unfold R at h
  have e : Ssum s / A₁ s = (A₁ s - A (fk 0) s) / A₁ s := by
    rw [sub_div, div_self hne]; linarith
  exact (div_left_inj' hne).mp e

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.weighted_totient_asymptotic_zero
#print axioms OAI.TotientAsymptotic.Erdos417F.A_f0_exists
#print axioms OAI.TotientAsymptotic.Erdos417F.R_eq_A_f0_div
#print axioms OAI.TotientAsymptotic.Erdos417F.Ssum_eq
