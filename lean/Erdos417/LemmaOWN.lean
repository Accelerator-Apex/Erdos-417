import Mathlib

/-!
# R3-S6 round 5 cores (Lemma OWN partition, Lemma C / OWN identity, Z_K union bound), formalised by R1-J5 (round 6, 26 Dec 2026)

Mathlib only. Source: D/R3S6/NOTES.md Round 5 (R5.1, R5.2), scripts r5_own.py, r5_Z.py.

* Part 1 (`firstFail`, `firstFail_unique`, `exists_firstFail_iff`, `sum_fail_partition`, `measure_fail_partition`):
  the classes "lowest failing level = k" (k in Icc c K) are pairwise disjoint and cover the configurations with
  some failure in Icc c K; hence any finite sum, and any measure (measurable failure events), splits exactly over k.
* Part 2 (`lemmaC`, `own_hasSum`, `own_identity`, `own_exp`): Lemma C as an algebraic identity for any a, rho, u
  with t_l = u_l - sum_{i<l} a_{l-i} u_i; Lemma OWN: sum_{l>k} rho^l C_l (an infinite series, C_l = sum_{i<=k} a_{l-i} u_i)
  has sum sum_{i<=k} rho^i T_{k-i} u_i, and with sum_{j>=1} a_j rho^j = 1 this equals sum_{l<=k} rho^l t_l;
  exponential form: prod_l (rho^l e^{-rho^l t_l}) * exp(sum_{l>k} rho^l C_l) = prod_l rho^l.
* Part 3 (`union_bound_ordering`, `union_bound_real`, `Z16_numeric`): Z_K >= 1 - sum_l P(F_l) for any probability
  measure and ANY events with ordering = complement of the union; and the rational arithmetic
  1 - sum_{l=1}^{16} p_l >= 0.2462098 for the upward-rounded p_l of r6_pf16.out.
  1-D ingredients of the closed form also proved: `laplace_exp` (int r e^{-rt} e^{-st} = r/(r+s)), `exp_tail`.
  NOT captured: the product/independence (Fubini) step and that the p_l bound the true P(F_l) (Laplace-transform closed form, sign facts w_j <= 0) -- those are
  mpmath computations (r5_Z.py, r6_pf16.py), EVIDENCE-grade in Lean terms.
-/

open Finset BigOperators

namespace Erdos417LemmaOWN

/-! ## Part 1: partition by the lowest failing level -/

section Partition
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {Ω : Type*} (fail : ℕ → Ω → Prop) [∀ l ω, Decidable (fail l ω)] (c K : ℕ)

/-- `ω` first fails at level `k` (counting from `c`): `c ≤ k ≤ K`, level `k` fails, levels `c..k-1` hold. -/
def firstFail (k : ℕ) (ω : Ω) : Prop :=
  c ≤ k ∧ k ≤ K ∧ fail k ω ∧ ∀ l, c ≤ l → l < k → ¬ fail l ω

instance (k : ℕ) (ω : Ω) : Decidable (firstFail fail c K k ω) := by
  unfold firstFail; infer_instance

theorem firstFail_unique {k k' : ℕ} {ω : Ω}
    (h : firstFail fail c K k ω) (h' : firstFail fail c K k' ω) : k = k' := by
  obtain ⟨hc, -, hf, hlow⟩ := h
  obtain ⟨hc', -, hf', hlow'⟩ := h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd hf (hlow' k hc hlt)
  · exact heq
  · exact absurd hf' (hlow k' hc' hgt)

theorem exists_firstFail_iff (ω : Ω) :
    (∃ l ∈ Icc c K, fail l ω) ↔ ∃ k ∈ Icc c K, firstFail fail c K k ω := by
  constructor
  · rintro ⟨l, hl, hfl⟩
    classical
    have hex : ∃ n, c ≤ n ∧ n ≤ K ∧ fail n ω := ⟨l, (mem_Icc.mp hl).1, (mem_Icc.mp hl).2, hfl⟩
    refine ⟨Nat.find hex, ?_, ?_⟩
    · obtain ⟨h1, h2, -⟩ := Nat.find_spec hex
      exact mem_Icc.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
      refine ⟨h1, h2, h3, fun m hm hmk hfm => ?_⟩
      exact Nat.find_min hex hmk ⟨hm, le_trans hmk.le h2, hfm⟩
  · rintro ⟨k, hk, -, -, hf, -⟩
    exact ⟨k, hk, hf⟩

/-- Exact partition of a finite sum by the lowest failing level. -/
theorem sum_fail_partition {β : Type*} [AddCommMonoid β] (S : Finset Ω) (μ : Ω → β) :
    ∑ ω ∈ S.filter (fun ω => ∃ l ∈ Icc c K, fail l ω), μ ω
      = ∑ k ∈ Icc c K, ∑ ω ∈ S.filter (fun ω => firstFail fail c K k ω), μ ω := by
  classical
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hS, hex⟩
      obtain ⟨k, hk, hff⟩ := (exists_firstFail_iff fail c K ω).mp hex
      exact ⟨k, hk, hS, hff⟩
    · rintro ⟨k, hk, hS, hff⟩
      exact ⟨hS, (exists_firstFail_iff fail c K ω).mpr ⟨k, hk, hff⟩⟩
  · intro k _ k' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact hne (firstFail_unique fail c K (mem_filter.mp h1).2 (mem_filter.mp h2).2)

/-- Measure version: for measurable failure events the measure of "some failure in [c, K]" is the sum over k of the
measures of "first failure at k". -/
theorem measure_fail_partition [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (hm : ∀ l, MeasurableSet {ω | fail l ω}) :
    μ {ω | ∃ l ∈ Icc c K, fail l ω} = ∑ k ∈ Icc c K, μ {ω | firstFail fail c K k ω} := by
  have hset : {ω | ∃ l ∈ Icc c K, fail l ω} = ⋃ k ∈ Icc c K, {ω | firstFail fail c K k ω} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    exact exists_firstFail_iff fail c K ω
  rw [hset, MeasureTheory.measure_biUnion_finset]
  · intro k _ k' _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (firstFail_unique fail c K h1 h2)
  · intro k _
    have : {ω | firstFail fail c K k ω} =
        {ω | c ≤ k ∧ k ≤ K} ∩ ({ω | fail k ω} ∩ ⋂ l ∈ Finset.range k, {ω | c ≤ l → ¬ fail l ω}) := by
      ext ω
      simp only [firstFail, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, fun l hl hcl => h4 l hcl hl⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, fun l hcl hl => h4 l hl hcl⟩
    rw [this]
    refine MeasurableSet.inter ?_ ((hm k).inter ?_)
    · by_cases h : c ≤ k ∧ k ≤ K
      · simp [h]
      · simp [h]
    · refine Finset.measurableSet_biInter _ (fun l _ => ?_)
      by_cases h : c ≤ l
      · have he : {ω | c ≤ l → ¬ fail l ω} = {ω | fail l ω}ᶜ := by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_setOf_eq]; exact ⟨fun hh => hh h, fun hh _ => hh⟩
        rw [he]; exact (hm l).compl
      · have he : {ω | c ≤ l → ¬ fail l ω} = Set.univ := by
          ext ω; simp only [Set.mem_univ, Set.mem_setOf_eq, iff_true]; exact fun hh => absurd hh h
        rw [he]; exact MeasurableSet.univ

end Partition

/-! ## Part 2: Lemma C and Lemma OWN -/

section Identities
variable (a : ℕ → ℝ) (ρ : ℝ) (u : ℕ → ℝ)

/-- slacks from levels: t_l = u_l - sum_{i<l} a_{l-i} u_i (the unit lower-triangular map, inverted). -/
def slack (l : ℕ) : ℝ := u l - ∑ i ∈ range l, a (l - i) * u i

/-- The recursion u_l = t_l + sum_{i<l} a_{l-i} u_i (R3-S6's model) gives t = slack a u, so Lemma C/OWN apply. -/
theorem slack_of_recursion (t : ℕ → ℝ) (ht : ∀ l, u l = t l + ∑ i ∈ range l, a (l - i) * u i) (l : ℕ) :
    t l = slack a u l := by
  unfold slack; linarith [ht l]

/-- Lemma C coefficient: c_i = rho^i (1 - sum_{j=1}^{k-i} a_j rho^j). -/
def cC (k i : ℕ) : ℝ := ρ ^ i * (1 - ∑ j ∈ range (k - i), a (j + 1) * ρ ^ (j + 1))

lemma cC_succ (k i : ℕ) (hi : i < k + 1) :
    cC a ρ (k + 1) i = cC a ρ k i - ρ ^ (k + 1) * a (k + 1 - i) := by
  unfold cC
  have h1 : k + 1 - i = (k - i) + 1 := by omega
  rw [h1, Finset.sum_range_succ]
  have h2 : ρ ^ i * ρ ^ (k - i + 1) = ρ ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  have h3 : k - i + 1 = k + 1 - i := by omega
  rw [h3]
  have h4 : ρ ^ i * (a (k + 1 - i) * ρ ^ (k + 1 - i)) = ρ ^ (k + 1) * a (k + 1 - i) := by
    rw [← h3, ← h2]; ring
  linear_combination (-1 : ℝ) * h4

/-- Lemma C (round 1, R3-S6): sum_{l<=k} rho^l t_l = sum_{i<=k} c_i u_i, for ANY a, rho, u. -/
theorem lemmaC (k : ℕ) :
    ∑ l ∈ range (k + 1), ρ ^ l * slack a u l = ∑ i ∈ range (k + 1), cC a ρ k i * u i := by
  induction k with
  | zero => simp [slack, cC]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => cC a ρ (k + 1) i * u i)]
    have hsum : ∑ i ∈ range (k + 1), cC a ρ (k + 1) i * u i
        = ∑ i ∈ range (k + 1), cC a ρ k i * u i - ρ ^ (k + 1) * ∑ i ∈ range (k + 1), a (k + 1 - i) * u i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [cC_succ a ρ k i (Finset.mem_range.mp hi)]; ring
    rw [hsum]
    simp only [slack, cC, Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, mul_one]
    ring

/-- tail T_n = sum_{j>n} a_j rho^j, from HasSum (j>=1) = 1: T_n = 1 - sum_{j=1}^{n} a_j rho^j. -/
lemma tail_hasSum (h1 : HasSum (fun j => a (j + 1) * ρ ^ (j + 1)) 1) (n : ℕ) :
    HasSum (fun m => a (m + n + 1) * ρ ^ (m + n + 1))
      (1 - ∑ j ∈ range n, a (j + 1) * ρ ^ (j + 1)) := by
  have := (hasSum_nat_add_iff' (f := fun j => a (j + 1) * ρ ^ (j + 1)) n).mpr h1
  simpa using this

/-- Lemma OWN (series form). The own-walls shift C_l = sum_{i<=k} a_{l-i} u_i (l > k, written l = k+1+m) gives
sum_{l>k} rho^l C_l = sum_{i<=k} c_i u_i  (c_i = rho^i T_{k-i} = Lemma C coefficient, using T_0 = 1). -/
theorem own_hasSum (h1 : HasSum (fun j => a (j + 1) * ρ ^ (j + 1)) 1) (k : ℕ) :
    HasSum (fun m => ρ ^ (k + 1 + m) * ∑ i ∈ range (k + 1), a (k + 1 + m - i) * u i)
      (∑ i ∈ range (k + 1), cC a ρ k i * u i) := by
  have hfun : (fun m => ρ ^ (k + 1 + m) * ∑ i ∈ range (k + 1), a (k + 1 + m - i) * u i)
      = fun m => ∑ i ∈ range (k + 1), (ρ ^ i * u i) * (a (m + (k - i) + 1) * ρ ^ (m + (k - i) + 1)) := by
    funext m
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : k + 1 + m - i = m + (k - i) + 1 := by omega
    have e2 : ρ ^ (k + 1 + m) = ρ ^ i * ρ ^ (m + (k - i) + 1) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  rw [hfun]
  apply hasSum_sum
  intro i _
  have := (tail_hasSum a ρ h1 (k - i)).mul_left (ρ ^ i * u i)
  convert this using 1
  unfold cC; ring

/-- Lemma OWN + Lemma C: sum_{l>k} rho^l C_l = sum_{l<=k} rho^l t_l. -/
theorem own_identity (h1 : HasSum (fun j => a (j + 1) * ρ ^ (j + 1)) 1) (k : ℕ) :
    ∑' m, ρ ^ (k + 1 + m) * ∑ i ∈ range (k + 1), a (k + 1 + m - i) * u i
      = ∑ l ∈ range (k + 1), ρ ^ l * slack a u l := by
  rw [(own_hasSum a ρ u h1 k).tsum_eq, lemmaC]

/-- Exponential form (R5.1 consequence): the own-walls factor exp(sum_{l>k} rho^l C_l) turns every bottom renewal
weight rho^l e^{-rho^l t_l} into rho^l:  prod_l (rho^l e^{-rho^l t_l}) * exp(...) = prod_l rho^l. -/
theorem own_exp (h1 : HasSum (fun j => a (j + 1) * ρ ^ (j + 1)) 1) (k : ℕ) :
    (∏ l ∈ range (k + 1), ρ ^ l * Real.exp (-(ρ ^ l * slack a u l)))
        * Real.exp (∑' m, ρ ^ (k + 1 + m) * ∑ i ∈ range (k + 1), a (k + 1 + m - i) * u i)
      = ∏ l ∈ range (k + 1), ρ ^ l := by
  rw [own_identity a ρ u h1 k, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  rw [mul_assoc, ← Real.exp_add]; simp

end Identities

/-! ## Part 3: Z_K >= 1 - sum P(F_l) -/

section Union
open MeasureTheory

/-- Abstract union bound: if every outcome is ordered or in some F_l, then 1 <= P(ordered) + sum_l P(F_l). -/
theorem union_bound_ordering {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I : Finset ι) (F : ι → Set Ω) (Ord : Set Ω) (hcov : ∀ ω, ω ∉ Ord → ∃ l ∈ I, ω ∈ F l) :
    (1 : ENNReal) ≤ P Ord + ∑ l ∈ I, P (F l) := by
  have hsub : (Set.univ : Set Ω) ⊆ Ord ∪ ⋃ l ∈ I, F l := by
    intro ω _
    by_cases h : ω ∈ Ord
    · exact Or.inl h
    · obtain ⟨l, hl, hF⟩ := hcov ω h
      exact Or.inr (Set.mem_biUnion hl hF)
  calc (1 : ENNReal) = P Set.univ := measure_univ.symm
    _ ≤ P (Ord ∪ ⋃ l ∈ I, F l) := measure_mono hsub
    _ ≤ P Ord + P (⋃ l ∈ I, F l) := measure_union_le _ _
    _ ≤ P Ord + ∑ l ∈ I, P (F l) := by gcongr; exact measure_biUnion_finset_le I F

/-- Real form: P(ordered) >= 1 - sum_l P(F_l)  (probabilities as reals via `measureReal`). -/
theorem union_bound_real {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I : Finset ι) (F : ι → Set Ω) (Ord : Set Ω) (hcov : ∀ ω, ω ∉ Ord → ∃ l ∈ I, ω ∈ F l) :
    1 - ∑ l ∈ I, P.real (F l) ≤ P.real Ord := by
  have h := union_bound_ordering P I F Ord hcov
  have hfin : ∀ l ∈ I, P (F l) ≠ ⊤ := fun l _ => measure_ne_top P _
  have h2 : (1 : ℝ) ≤ P.real Ord + ∑ l ∈ I, P.real (F l) := by
    have := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, ENNReal.sum_ne_top.mpr hfin⟩) h
    rw [ENNReal.toReal_add (measure_ne_top P _) (ENNReal.sum_ne_top.mpr hfin),
      ENNReal.toReal_sum hfin] at this
    simpa [Measure.real] using this
  linarith

/-- The ordering event u_0 <= ... <= u_K fails iff some F_l = {u_l < u_{l-1}}, l = 1..K, holds (any real sequence). -/
theorem not_ordered_iff (v : ℕ → ℝ) (K : ℕ) :
    ¬ (∀ l ∈ Icc 1 K, v (l - 1) ≤ v l) ↔ ∃ l ∈ Icc 1 K, v l < v (l - 1) := by
  simp only [not_forall, not_le, exists_prop]

/-- One-dimensional Laplace transform of Exp(r) (the factor of R5.2's closed form):
int_0^inf r e^{-r t} e^{-s t} dt = r/(r+s), r > 0, s >= 0. -/
theorem laplace_exp (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ t in Set.Ioi (0 : ℝ), r * Real.exp (-r * t) * Real.exp (-s * t) = r / (r + s) := by
  have hfun : (fun t : ℝ => r * Real.exp (-r * t) * Real.exp (-s * t))
      = fun t => r * Real.exp ((-(r + s)) * t) := by
    funext t; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have : r + s ≠ 0 := by linarith
  field_simp

/-- Exponential tail: P(Y > b) for Y ~ Exp(lam): int_b^inf lam e^{-lam y} dy = e^{-lam b} (any real b, lam > 0).
With b = X/(1 - a_1) this is the inner integral of P(F_l) = E[exp(-rho^{l-1} X/(1 - a_1))]. -/
theorem exp_tail (lam b : ℝ) (hl : 0 < lam) :
    ∫ y in Set.Ioi b, lam * Real.exp (-lam * y) = Real.exp (-lam * b) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) b]
  have : lam ≠ 0 := by linarith
  field_simp

/-- Upward-rounded P(F_l) for l = 1..16 (units 1e-7), from r6_pf16.out (= R3-S6 r5_Z.py closed form). -/
def pUp : List ℚ := [2498101, 1566645, 1075855, 743906, 514908, 356481, 246813, 170886, 118317, 81920,
  56720, 39272, 27191, 18827, 13035, 9025].map (fun n => (n : ℚ) / 10 ^ 7)

/-- Numeric check (arithmetic only): 1 - sum_{l=1}^{16} pUp_l = 0.2462098 >= 0.2462. -/
theorem Z16_numeric : (1 : ℚ) - pUp.sum = 2462098 / 10 ^ 7 ∧ (2462 / 10 ^ 4 : ℚ) ≤ 1 - pUp.sum := by
  constructor <;> norm_num [pUp]

/-- pUp as a real-valued level function: pR l = pUp_l for l = 1..16 (0 elsewhere). -/
noncomputable def pR (l : ℕ) : ℝ := ((pUp.getD (l - 1) 0 : ℚ) : ℝ)

theorem pR_sum : ∑ l ∈ Icc 1 16, pR l = 0.7537902 := by
  have h : ∑ l ∈ Icc 1 16, pR l = ((∑ l ∈ Icc 1 16, pUp.getD (l - 1) 0 : ℚ) : ℝ) := by
    simp only [pR]; push_cast; rfl
  have hq : (∑ l ∈ Icc 1 16, pUp.getD (l - 1) 0 : ℚ) = 7537902 / 10 ^ 7 := by
    simp [Finset.sum_Icc_succ_top, pUp]; norm_num
  rw [h, hq]; norm_num

/-- Combined: any probability model whose events F_1..F_16 cover the non-ordered outcomes and satisfy
P(F_l) <= pUp_l (the upward-rounded closed forms) has P(ordered) >= 0.2462098 (R5.2's Z_16 >= 0.246211 rounded down). -/
theorem Z16_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Set Ω) (Ord : Set Ω) (hcov : ∀ ω, ω ∉ Ord → ∃ l ∈ Icc 1 16, ω ∈ F l)
    (hp : ∀ l ∈ Icc 1 16, P.real (F l) ≤ pR l) :
    (0.2462098 : ℝ) ≤ P.real Ord := by
  have h := union_bound_real P (Icc 1 16) F Ord hcov
  have hle : ∑ l ∈ Icc 1 16, P.real (F l) ≤ ∑ l ∈ Icc 1 16, pR l := Finset.sum_le_sum hp
  rw [pR_sum] at hle
  linarith

end Union

end Erdos417LemmaOWN

#print axioms Erdos417LemmaOWN.firstFail_unique
#print axioms Erdos417LemmaOWN.exists_firstFail_iff
#print axioms Erdos417LemmaOWN.sum_fail_partition
#print axioms Erdos417LemmaOWN.measure_fail_partition
#print axioms Erdos417LemmaOWN.slack_of_recursion
#print axioms Erdos417LemmaOWN.cC_succ
#print axioms Erdos417LemmaOWN.lemmaC
#print axioms Erdos417LemmaOWN.tail_hasSum
#print axioms Erdos417LemmaOWN.own_hasSum
#print axioms Erdos417LemmaOWN.own_identity
#print axioms Erdos417LemmaOWN.own_exp
#print axioms Erdos417LemmaOWN.union_bound_ordering
#print axioms Erdos417LemmaOWN.union_bound_real
#print axioms Erdos417LemmaOWN.not_ordered_iff
#print axioms Erdos417LemmaOWN.laplace_exp
#print axioms Erdos417LemmaOWN.exp_tail
#print axioms Erdos417LemmaOWN.Z16_numeric
#print axioms Erdos417LemmaOWN.pR_sum
#print axioms Erdos417LemmaOWN.Z16_bound
