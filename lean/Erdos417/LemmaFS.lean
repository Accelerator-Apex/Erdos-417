import Mathlib

/-!
# Finite combinatorial cores of round 6 (R3-S6 Lemma 2F; EV-9D9 Lemma DT''), formalised by R1-J5 (round 7, 26 Dec 2026)

Mathlib only. Sources: D/R3S6/NOTES.md Round 6 R6.1; D/EV9D9/NOTES.md Round 6 R6.1.

* Part 1 (Lemma 2F partition): `highestFail` (k = highest failing wall in [Lam, K]), `window k m = Icc (k+1-m) (k-1)`,
  `failSet` (failing walls in the window). `sum_2F_partition`: any finite sum over the highest-failure-k class splits
  exactly as a sum over F in powerset(window) of the classes C(F) = {failSet = F}; `measure_2F_partition`: same for any
  measure (classes measurable). `class2F_disjoint`, `failSet_empty_iff` (F = empty is class (a)).
  Also the two 1-D facts of the enlargement step: `free_level_integral` (int_{X}^inf e^{-r t} dt = e^{-r X}/r) and
  `rate_update` (e^{-r sum_j w_j t_j} prod_j e^{-rho_j t_j} = prod_j e^{-(rho_j + r w_j) t_j}).
  NOT captured: the iterated (Fubini) integration over the enlarged region R(F), the containment C(F) in R(F) (modelling
  step), and all numbers of R6.2/R6.4.
* Part 2 (Lemma DT'' combinatorial step): for reals r_0 <= ... <= r_{k-1}, all >= 1, with prod < P, kk >= 1, k' = k - kk >= 1:
  `dt_top_pow` r_{k'-1}^kk < P; `dt_subset_prod` every S in range k' with |S| = j >= 1 and j/kk <= theta has
  prod_S r < P^theta; `ceil_ratio_le` j/ceil(j/theta) <= theta; `dt_count` C(k', j) <= #{j-subsets of range k with
  prod < P^theta}. Markov in finite-sum form: `markov_count` (c * sum_{good} w <= sum_{S} sum_{p : S rel p} w),
  `esymm_le_pow_div_factorial` (sum over j-subsets of prod a <= (sum a)^j / j!, a >= 0), and `dt_markov`
  (the assembled bound: C(k',j) * sum_{good} w <= C W S1^j / j!).
  NOT captured: the passage from the finset of T1-primes dividing p-1 to the sorted sequence r (we take the sorted
  sequence as given, which is the statement asked for), the BT hypothesis H2 itself (it is the hypothesis `hH2`),
  and the layer-cake sum over k.
-/

open Finset BigOperators

namespace Erdos417LemmaFS

/-! ## Part 1: Lemma 2F partition -/

section TwoF
set_option linter.unusedSectionVars false
variable {Ω : Type*} (fail : ℕ → Ω → Prop) [∀ l ω, Decidable (fail l ω)]

/-- `k` is the highest failing wall in `[Lam, K]`. -/
def highestFail (Lam K k : ℕ) (ω : Ω) : Prop :=
  Lam ≤ k ∧ k ≤ K ∧ fail k ω ∧ ∀ l, k < l → l ≤ K → ¬ fail l ω

noncomputable instance (Lam K k : ℕ) (ω : Ω) : Decidable (highestFail fail Lam K k ω) :=
  Classical.dec _

theorem highestFail_unique {Lam K k k' : ℕ} {ω : Ω}
    (h : highestFail fail Lam K k ω) (h' : highestFail fail Lam K k' ω) : k = k' := by
  obtain ⟨-, hK, hf, hup⟩ := h
  obtain ⟨-, hK', hf', hup'⟩ := h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd hf' (hup k' hlt hK')
  · exact heq
  · exact absurd hf (hup' k hgt hK)

/-- The window `[k - m + 1, k - 1]` (natural-number subtraction: `k + 1 - m`). -/
def window (k m : ℕ) : Finset ℕ := Icc (k + 1 - m) (k - 1)

/-- The set `F` of failing walls in the window. -/
def failSet (k m : ℕ) (ω : Ω) : Finset ℕ := (window k m).filter (fun l => fail l ω)

theorem failSet_mem_powerset (k m : ℕ) (ω : Ω) : failSet fail k m ω ∈ (window k m).powerset :=
  mem_powerset.mpr (filter_subset _ _)

theorem failSet_empty_iff (k m : ℕ) (ω : Ω) :
    failSet fail k m ω = ∅ ↔ ∀ l ∈ window k m, ¬ fail l ω := by
  unfold failSet; rw [filter_eq_empty_iff]

theorem class2F_disjoint {k m : ℕ} {F F' : Finset ℕ} (hFF : F ≠ F') (ω : Ω)
    (h : failSet fail k m ω = F) (h' : failSet fail k m ω = F') : False :=
  hFF (h.symm.trans h')

/-- Lemma 2F (finite-sum form): the highest-failure-k class splits exactly over `F ⊆ window`. -/
theorem sum_2F_partition {M : Type*} [AddCommMonoid M] (Lam K k m : ℕ) (S : Finset Ω) (f : Ω → M) :
    ∑ ω ∈ S.filter (highestFail fail Lam K k), f ω =
      ∑ F ∈ (window k m).powerset,
        ∑ ω ∈ S.filter (fun ω => highestFail fail Lam K k ω ∧ failSet fail k m ω = F), f ω := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := S.filter (highestFail fail Lam K k))
    (t := (window k m).powerset) (g := failSet fail k m)
    (fun ω _ => failSet_mem_powerset fail k m ω)]
  refine sum_congr rfl (fun F _ => ?_)
  rw [filter_filter]

/-- Lemma 2F (measure form). -/
theorem measure_2F_partition [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Lam K k m : ℕ)
    (hmeas : ∀ F : Finset ℕ,
      MeasurableSet {ω | highestFail fail Lam K k ω ∧ failSet fail k m ω = F}) :
    μ {ω | highestFail fail Lam K k ω} =
      ∑ F ∈ (window k m).powerset, μ {ω | highestFail fail Lam K k ω ∧ failSet fail k m ω = F} := by
  have hU : {ω | highestFail fail Lam K k ω} =
      ⋃ F ∈ (window k m).powerset, {ω | highestFail fail Lam K k ω ∧ failSet fail k m ω = F} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h; exact ⟨_, failSet_mem_powerset fail k m ω, h, rfl⟩
    · rintro ⟨F, -, h, -⟩; exact h
  rw [hU, MeasureTheory.measure_biUnion_finset]
  · intro F _ F' _ hFF
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h⟩ ⟨-, h'⟩
    exact hFF (h.symm.trans h')
  · intro F _; exact hmeas F

/-- Free failing level: `∫_{X}^∞ e^{-r t} dt = e^{-r X} / r` for `r > 0`, any real `X`. -/
theorem free_level_integral (r X : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioi X, Real.exp (-r * t) = Real.exp (-r * X) / r := by
  rw [integral_exp_mul_Ioi (by linarith) X]
  have : r ≠ 0 := by linarith
  field_simp

/-- Rate update: the factor `e^{-r X_l}`, `X_l = ∑_j w_j t_j`, adds `r w_j` to the running rate of level `j`. -/
theorem rate_update (s : Finset ℕ) (r : ℝ) (w ρ t : ℕ → ℝ) :
    Real.exp (-r * ∑ j ∈ s, w j * t j) * ∏ j ∈ s, Real.exp (-ρ j * t j) =
      ∏ j ∈ s, Real.exp (-(ρ j + r * w j) * t j) := by
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl (fun j _ => ?_)
  rw [← Real.exp_add]; congr 1; ring

end TwoF

/-! ## Part 2: Lemma DT'' combinatorial step and Markov in finite-sum form -/

section DT

/-- The top `kk` terms dominate: `r_{k'-1}^kk < P`, `k' = k - kk`. -/
theorem dt_top_pow (r : ℕ → ℝ) (k kk : ℕ) (hkk : 1 ≤ kk) (hk : kk < k)
    (hmono : ∀ i l, i ≤ l → l < k → r i ≤ r l) (hone : ∀ i, i < k → 1 ≤ r i) (P : ℝ)
    (hprod : ∏ i ∈ range k, r i < P) : r (k - kk - 1) ^ kk < P := by
  set k' := k - kk with hk'
  have hk'le : k' ≤ k := Nat.sub_le _ _
  have hk'pos : 1 ≤ k' := by omega
  rw [← prod_range_mul_prod_Ico r hk'le] at hprod
  have h1 : 1 ≤ ∏ i ∈ range k', r i :=
    one_le_prod₀ (fun i hi => hone i (by have := mem_range.mp hi; omega))
  have hc0 : 0 ≤ r (k' - 1) := by linarith [hone (k' - 1) (by omega)]
  have h2 : r (k' - 1) ^ kk ≤ ∏ i ∈ Ico k' k, r i := by
    have hcard : (Ico k' k).card = kk := by rw [Nat.card_Ico]; omega
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => hc0) (fun i hi => ?_)
    have := mem_Ico.mp hi
    exact hmono (k' - 1) i (by omega) this.2
  have h3 : 0 ≤ ∏ i ∈ Ico k' k, r i := le_trans (pow_nonneg hc0 _) h2
  nlinarith

/-- `j / ⌈j/θ⌉ ≤ θ`. -/
theorem ceil_ratio_le (j : ℕ) (hj : 1 ≤ j) (θ : ℝ) (hθ : 0 < θ) :
    (j : ℝ) / (⌈(j : ℝ) / θ⌉₊ : ℕ) ≤ θ := by
  have hc : (j : ℝ) / θ ≤ (⌈(j : ℝ) / θ⌉₊ : ℝ) := Nat.le_ceil _
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hpos : (0 : ℝ) < (⌈(j : ℝ) / θ⌉₊ : ℝ) := lt_of_lt_of_le (div_pos hjpos hθ) hc
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hθ] at hc
  linarith

/-- Every `j`-subset of the `k'` smallest has product `< P^θ`. -/
theorem dt_subset_prod (r : ℕ → ℝ) (k kk : ℕ) (hkk : 1 ≤ kk) (hk : kk < k)
    (hmono : ∀ i l, i ≤ l → l < k → r i ≤ r l) (hone : ∀ i, i < k → 1 ≤ r i) (P : ℝ)
    (hprod : ∏ i ∈ range k, r i < P) (j : ℕ) (hj : 1 ≤ j) (θ : ℝ) (hθ : (j : ℝ) / kk ≤ θ)
    (S : Finset ℕ) (hS : S ⊆ range (k - kk)) (hcard : S.card = j) :
    ∏ i ∈ S, r i < P ^ θ := by
  set c := r (k - kk - 1) with hcdef
  have hc1 : 1 ≤ c := hone _ (by omega)
  have hc0 : 0 ≤ c := by linarith
  have htop : c ^ kk < P := dt_top_pow r k kk hkk hk hmono hone P hprod
  have hP1 : 1 ≤ P := le_trans (one_le_pow₀ hc1) htop.le
  have hS1 : ∏ i ∈ S, r i ≤ c ^ j := by
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · have := mem_range.mp (hS hi); linarith [hone i (by omega)]
    · have := mem_range.mp (hS hi); exact hmono i _ (by omega) (by omega)
  have hkkpos : (0 : ℝ) < kk := by exact_mod_cast hkk
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hcj : c ^ j = (c ^ kk) ^ ((j : ℝ) / kk) := by
    rw [← Real.rpow_natCast c kk, ← Real.rpow_mul hc0, ← Real.rpow_natCast c j]
    congr 1; field_simp
  have h4 : (c ^ kk) ^ ((j : ℝ) / kk) < P ^ ((j : ℝ) / kk) :=
    Real.rpow_lt_rpow (pow_nonneg hc0 _) htop (div_pos hjpos hkkpos)
  have h5 : P ^ ((j : ℝ) / kk) ≤ P ^ θ := Real.rpow_le_rpow_of_exponent_le hP1 hθ
  linarith

/-- The count `N_j ≥ C(k', j)`. -/
theorem dt_count (r : ℕ → ℝ) (k kk : ℕ) (hkk : 1 ≤ kk) (hk : kk < k)
    (hmono : ∀ i l, i ≤ l → l < k → r i ≤ r l) (hone : ∀ i, i < k → 1 ≤ r i) (P : ℝ)
    (hprod : ∏ i ∈ range k, r i < P) (j : ℕ) (hj : 1 ≤ j) (θ : ℝ) (hθ : (j : ℝ) / kk ≤ θ) :
    (k - kk).choose j ≤
      ((range k).powersetCard j |>.filter (fun S => ∏ i ∈ S, r i < P ^ θ)).card := by
  rw [← card_range (k - kk), ← card_powersetCard]
  refine card_le_card (fun S hS => ?_)
  rw [mem_powersetCard] at hS
  rw [mem_filter, mem_powersetCard]
  refine ⟨⟨hS.1.trans (range_subset_range.mpr (Nat.sub_le _ _)), hS.2⟩, ?_⟩
  exact dt_subset_prod r k kk hkk hk hmono hone P hprod j hj θ hθ S hS.1 hS.2

/-- Markov / counting in finite-sum form. -/
theorem markov_count {ι σ : Type*} (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ Ω, 0 ≤ w p)
    (𝒮 : Finset σ) (rel : σ → ι → Prop) [∀ S p, Decidable (rel S p)]
    (good : ι → Prop) [DecidablePred good] (c : ℕ)
    (hc : ∀ p ∈ Ω, good p → c ≤ (𝒮.filter (fun S => rel S p)).card) :
    (c : ℝ) * ∑ p ∈ Ω.filter good, w p ≤ ∑ S ∈ 𝒮, ∑ p ∈ Ω.filter (rel S), w p := by
  have hR : ∑ S ∈ 𝒮, ∑ p ∈ Ω.filter (rel S), w p =
      ∑ p ∈ Ω, ((𝒮.filter (fun S => rel S p)).card : ℝ) * w p := by
    simp_rw [sum_filter, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun S _ => ?_))
    split_ifs <;> simp
  rw [hR, mul_sum]
  calc ∑ p ∈ Ω.filter good, (c : ℝ) * w p
      ≤ ∑ p ∈ Ω.filter good, ((𝒮.filter (fun S => rel S p)).card : ℝ) * w p := by
        refine sum_le_sum (fun p hp => ?_)
        have hp' := mem_filter.mp hp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc p hp'.1 hp'.2) (hw p hp'.1)
    _ ≤ ∑ p ∈ Ω, ((𝒮.filter (fun S => rel S p)).card : ℝ) * w p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p hp _ => mul_nonneg (by positivity) (hw p hp))

theorem pow_add_bernoulli (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (n : ℕ) :
    s ^ (n + 1) + (n + 1) * a * s ^ n ≤ (s + a) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : 0 ≤ s ^ n := pow_nonneg hs n
    have e1 : (s + a) ^ (n + 1 + 1) = (s + a) * (s + a) ^ (n + 1) := by ring
    rw [e1]
    have h2 : (s + a) * (s ^ (n + 1) + (n + 1) * a * s ^ n) ≤ (s + a) * (s + a) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h3 : s ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * a * s ^ (n + 1) ≤
        (s + a) * (s ^ (n + 1) + (n + 1) * a * s ^ n) := by
      push_cast
      have : 0 ≤ (n + 1) * a * a * s ^ n := by positivity
      have key : (s + a) * (s ^ (n + 1) + (n + 1) * a * s ^ n) =
          s ^ (n + 1 + 1) + (n + 1 + 1) * a * s ^ (n + 1) + (n + 1) * a * a * s ^ n := by ring
      linarith
    push_cast at h3 ⊢
    linarith

/-- Elementary symmetric bound: `∑_{|S| = j} ∏_{q ∈ S} a_q ≤ (∑ a)^j / j!` for `a ≥ 0`. -/
theorem esymm_le_pow_div_factorial {α : Type*} [DecidableEq α] (A : Finset α) (a : α → ℝ)
    (ha : ∀ q ∈ A, 0 ≤ a q) (j : ℕ) :
    ∑ S ∈ A.powersetCard j, ∏ q ∈ S, a q ≤ (∑ q ∈ A, a q) ^ j / j.factorial := by
  induction A using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x A hx ih =>
    have haA : ∀ q ∈ A, 0 ≤ a q := fun q hq => ha q (mem_insert_of_mem hq)
    have hax : 0 ≤ a x := ha x (mem_insert_self x A)
    have hs : 0 ≤ ∑ q ∈ A, a q := sum_nonneg haA
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_succ_insert hx, sum_union]
      · rw [sum_image]
        · have hins : ∑ T ∈ A.powersetCard j, ∏ q ∈ insert x T, a q =
              a x * ∑ T ∈ A.powersetCard j, ∏ q ∈ T, a q := by
            rw [mul_sum]
            refine sum_congr rfl (fun T hT => ?_)
            have hxT : x ∉ T := fun h => hx ((mem_powersetCard.mp hT).1 h)
            rw [prod_insert hxT]
          rw [hins, sum_insert hx]
          have i1 := ih haA (j + 1)
          have i2 := ih haA j
          set s := ∑ q ∈ A, a q
          have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
          have hf1 : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by
            push_cast [Nat.factorial_succ]; ring
          have hb := pow_add_bernoulli s (a x) hs hax j
          have i2' : a x * ∑ T ∈ A.powersetCard j, ∏ q ∈ T, a q ≤ a x * (s ^ j / j.factorial) :=
            mul_le_mul_of_nonneg_left i2 hax
          have key : s ^ (j + 1) / ((j + 1).factorial : ℝ) + a x * (s ^ j / j.factorial) ≤
              (a x + s) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
            rw [hf1]
            have hpos : (0 : ℝ) < (j + 1) * j.factorial := by positivity
            have this : s ^ (j + 1) + (j + 1) * a x * s ^ j ≤ (a x + s) ^ (j + 1) := by
              rw [add_comm (a x) s]; exact hb
            have e : s ^ (j + 1) / ((j + 1) * (j.factorial : ℝ)) + a x * (s ^ j / j.factorial) =
                (s ^ (j + 1) + (j + 1) * a x * s ^ j) / ((j + 1) * (j.factorial : ℝ)) := by
              field_simp
            rw [e]
            exact div_le_div_of_nonneg_right this hpos.le
          linarith
        · intro T hT T' hT' h
          have hxT : x ∉ (T : Finset α) := fun h' => hx ((mem_powersetCard.mp hT).1 h')
          have hxT' : x ∉ (T' : Finset α) := fun h' => hx ((mem_powersetCard.mp hT').1 h')
          have := congrArg (fun U => Finset.erase U x) h
          simpa [erase_insert hxT, erase_insert hxT'] using this
      · rw [disjoint_left]
        intro U hU hU'
        obtain ⟨T, -, rfl⟩ := mem_image.mp hU'
        exact hx ((mem_powersetCard.mp hU).1 (mem_insert_self x T))

/-- Lemma DT'' assembled (measure-free): if every `good` point has at least `C(k',j)` admissible `j`-sets `S ⊆ T`
dividing it (`rel S p`), and (H2) each `S` has `∑_{p : rel S p} w ≤ Cθ W ∏_{q∈S} a_q` (`a_q = 1/(q-1)`), then
`C(k',j) ∑_{good} w ≤ Cθ W S1^j / j!` with `S1 = ∑_{q∈T} a_q`. -/
theorem dt_markov {ι : Type*} (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ Ω, 0 ≤ w p)
    (T : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ q ∈ T, 0 ≤ a q) (j : ℕ)
    (𝒮 : Finset (Finset ℕ)) (h𝒮 : 𝒮 ⊆ T.powersetCard j)
    (rel : Finset ℕ → ι → Prop) [∀ S p, Decidable (rel S p)]
    (good : ι → Prop) [DecidablePred good] (c : ℕ)
    (hc : ∀ p ∈ Ω, good p → c ≤ (𝒮.filter (fun S => rel S p)).card)
    (Cθ W : ℝ) (hCW : 0 ≤ Cθ * W)
    (hH2 : ∀ S ∈ 𝒮, ∑ p ∈ Ω.filter (rel S), w p ≤ Cθ * W * ∏ q ∈ S, a q) :
    (c : ℝ) * ∑ p ∈ Ω.filter good, w p ≤ Cθ * W * ((∑ q ∈ T, a q) ^ j / j.factorial) := by
  refine (markov_count Ω w hw 𝒮 rel good c hc).trans ?_
  calc ∑ S ∈ 𝒮, ∑ p ∈ Ω.filter (rel S), w p ≤ ∑ S ∈ 𝒮, Cθ * W * ∏ q ∈ S, a q := sum_le_sum hH2
    _ = Cθ * W * ∑ S ∈ 𝒮, ∏ q ∈ S, a q := by rw [mul_sum]
    _ ≤ Cθ * W * ∑ S ∈ T.powersetCard j, ∏ q ∈ S, a q := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h𝒮 (fun S hS _ => ?_)) hCW
        exact prod_nonneg (fun q hq => ha q ((mem_powersetCard.mp hS).1 hq))
    _ ≤ Cθ * W * ((∑ q ∈ T, a q) ^ j / j.factorial) :=
        mul_le_mul_of_nonneg_left (esymm_le_pow_div_factorial T a ha j) hCW

end DT

end Erdos417LemmaFS

#print axioms Erdos417LemmaFS.highestFail_unique
#print axioms Erdos417LemmaFS.failSet_empty_iff
#print axioms Erdos417LemmaFS.sum_2F_partition
#print axioms Erdos417LemmaFS.measure_2F_partition
#print axioms Erdos417LemmaFS.free_level_integral
#print axioms Erdos417LemmaFS.rate_update
#print axioms Erdos417LemmaFS.dt_top_pow
#print axioms Erdos417LemmaFS.ceil_ratio_le
#print axioms Erdos417LemmaFS.dt_subset_prod
#print axioms Erdos417LemmaFS.dt_count
#print axioms Erdos417LemmaFS.markov_count
#print axioms Erdos417LemmaFS.pow_add_bernoulli
#print axioms Erdos417LemmaFS.esymm_le_pow_div_factorial
#print axioms Erdos417LemmaFS.dt_markov
