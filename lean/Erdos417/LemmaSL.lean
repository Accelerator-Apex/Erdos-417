import Mathlib

/-!
# BB-9E Lemma SL, arithmetic core (R1-J5, round 3, 25 Dec 2026)

If `n` has at least 17 distinct prime factors then `φ n ≥ 257227791764815872000` (about 2.5723e20),
the product of `p - 1` over the first 17 primes 2, 3, 5, ..., 59 (2 included; these are the first
`h0 + 1 = 17` primes of BB-9E's R2.1). Over the first 17 ODD primes 3..61 the product is larger
(15433667505888952320000), so the bound stated here is the weaker, correct one for distinct primes
that may include 2.
-/

namespace Erdos417LemmaSL

open Finset Nat

/-- The first 17 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

lemma P_prime : ∀ i < 17, (P.getD i 0).Prime := by
  intro i hi
  interval_cases i <;> norm_num [P]

/-- Exactly `k` primes lie below the `k`-th entry of `P` (k = 0..16), so `P` lists the first 17 primes. -/
lemma card_primes_below (k : ℕ) (hk : k < 17) :
    ((range (P.getD k 0)).filter Nat.Prime).card = k := by
  interval_cases k <;> decide

/-- Any `k ≤ 17` distinct primes have `∏ (p - 1)` at least the product over the first `k` primes. -/
theorem prod_ge_first (k : ℕ) (hk : k ≤ 17) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = k →
      ∏ i ∈ range k, (P.getD i 0 - 1) ≤ ∏ p ∈ S, (p - 1) := by
  induction k with
  | zero =>
    intro S _ hS
    rw [Finset.card_eq_zero] at hS
    simp [hS]
  | succ k ih =>
    intro S hpr hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; omega
    set m := S.max' hne with hm
    have hmS : m ∈ S := S.max'_mem hne
    have hcard' : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmS, hS]; rfl
    have hIH := ih (by omega) (S.erase m) (fun p hp => hpr p (Finset.mem_of_mem_erase hp)) hcard'
    -- the largest element is at least the k-th prime
    have hmge : P.getD k 0 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hsub : S ⊆ (range (P.getD k 0)).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (S.le_max' p hp) hlt, hpr p hp⟩
      have := Finset.card_le_card hsub
      rw [card_primes_below k (by omega), hS] at this
      omega
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase S (fun p => p - 1) hmS, mul_comm]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hmge 1) hIH

lemma prod_first17 : ∏ i ∈ range 17, (P.getD i 0 - 1) = 257227791764815872000 := by
  decide

/-- At least 17 distinct primes: `∏ (p - 1) ≥ 257227791764815872000`. -/
theorem prod_ge_of_card (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime) (hS : 17 ≤ S.card) :
    257227791764815872000 ≤ ∏ p ∈ S, (p - 1) := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  have h1 := prod_ge_first 17 le_rfl T (fun p hp => hpr p (hTS hp)) hT
  rw [prod_first17] at h1
  refine le_trans h1 ?_
  apply Finset.prod_le_prod_of_subset_of_one_le hTS
  intro p hp _
  have := (hpr p hp).two_le
  omega

/-- `φ n ≥ ∏_{p ∣ n} (p - 1)` for every `n > 0` (false at `n = 0`: `1 ≤ 0`). -/
theorem prod_sub_one_le_totient (n : ℕ) (hn : 0 < n) : ∏ p ∈ n.primeFactors, (p - 1) ≤ φ n := by
  have key := Nat.totient_mul_prod_primeFactors n
  have hrad : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hradpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have : (∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)
      ≤ φ n * ∏ p ∈ n.primeFactors, p := by
    rw [key]; exact Nat.mul_le_mul_right _ hrad
  rw [mul_comm (φ n)] at this
  exact Nat.le_of_mul_le_mul_left this hradpos

/-- **Lemma SL, arithmetic core.** If `ω(n) ≥ 17` (at least 17 distinct prime factors) then
`φ n ≥ 257227791764815872000 > 2.57e20`. -/
theorem totient_ge_of_card_primeFactors (n : ℕ) (h : 17 ≤ n.primeFactors.card) :
    257227791764815872000 ≤ φ n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    · exact hn
  exact le_trans (prod_ge_of_card n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) h)
    (prod_sub_one_le_totient n hn)

/-- In real form: `φ n ≥ 2.57e20`, so `φ n > 10^11` (BB-9E's X ≤ 1e11). -/
theorem totient_gt_X (n : ℕ) (h : 17 ≤ n.primeFactors.card) :
    (2.57e20 : ℝ) ≤ φ n ∧ (10 ^ 11 : ℝ) < φ n := by
  have h1 : ((257227791764815872000 : ℕ) : ℝ) ≤ φ n := by
    exact_mod_cast totient_ge_of_card_primeFactors n h
  constructor <;> [skip; skip] <;> norm_num at h1 ⊢ <;> linarith

end Erdos417LemmaSL

#print axioms Erdos417LemmaSL.prod_ge_first
#print axioms Erdos417LemmaSL.prod_first17
#print axioms Erdos417LemmaSL.totient_ge_of_card_primeFactors
#print axioms Erdos417LemmaSL.totient_gt_X
