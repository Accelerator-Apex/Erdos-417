import Mathlib

/-!
# Elementary core of Lemma S2 (two-form Selberg bound), WED-15, 24 Dec 2026

Formalised (GAPS3 Step 3, items (1)-(5)):
* (2) reduction: `n` with `An+1`, `A'n+1` both prime, `n ≥ ξ`, survives sifting by all primes `≤ ξ`;
  hence the prime-pair count is at most the sifted count.
* (1) local data: the number of roots of `(a x + 1)(b x + 1)` in `ZMod l` is `1` if exactly one of
  `a, b` vanishes or `a = b ≠ 0`, and `2` if `a, b ≠ 0`, `a ≠ b` (so `ν(l) ∈ {1, 2}` when `l ∤ gcd`).
* (3) remainder: `∑∑ |λ_{d1} λ_{d2}| |r_{d1 d2}| ≤ (∑ c_d)^2` when `|λ| ≤ 1`, `|r_{d1 d2}| ≤ c_{d1} c_{d2}`.
* (4) Rankin tail: `∑_{d ∈ D, d > T} h(d) ≤ T^{-1/2} ∑_{d ∈ D} h(d) √d`.
* (4) partial-summation identity `(L-k)k + ((L-k)^2 - k^2)/2 = L^2/2 - k^2`.
* the final combination with Selberg's quadratic-form inequality as a NAMED HYPOTHESIS
  (`hSelberg`; textbook: Halberstam-Richert Thm 3.2), not proved here.
-/

namespace Erdos417.Sieve

/-- (2) Prime pairs with `n ≥ ξ` are not divisible by any prime `l ≤ ξ`. -/
theorem pair_subset_sifted (A A' ξ : ℕ) (I : Finset ℕ) (hA : 1 ≤ A) (hA' : 1 ≤ A')
    (hI : ∀ n ∈ I, ξ ≤ n) :
    I.filter (fun n => (A * n + 1).Prime ∧ (A' * n + 1).Prime) ⊆
      I.filter (fun n => ∀ l ∈ Finset.range (ξ + 1), l.Prime → ¬ l ∣ (A * n + 1) * (A' * n + 1)) := by
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  obtain ⟨hnI, hp1, hp2⟩ := hn
  refine ⟨hnI, fun l hlr hl hdvd => ?_⟩
  have hlξ : l ≤ ξ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlr)
  have hξn := hI n hnI
  rcases (Nat.Prime.dvd_mul hl).mp hdvd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hl hp1).mp h
    have : n < A * n + 1 := by nlinarith
    linarith
  · have := (Nat.prime_dvd_prime_iff_eq hl hp2).mp h
    have : n < A' * n + 1 := by nlinarith
    linarith

/-- (2) card form: prime-pair count `≤` sifted count. -/
theorem pair_card_le_sifted (A A' ξ : ℕ) (I : Finset ℕ) (hA : 1 ≤ A) (hA' : 1 ≤ A')
    (hI : ∀ n ∈ I, ξ ≤ n) :
    (I.filter (fun n => (A * n + 1).Prime ∧ (A' * n + 1).Prime)).card ≤
      (I.filter (fun n => ∀ l ∈ Finset.range (ξ + 1), l.Prime → ¬ l ∣ (A * n + 1) * (A' * n + 1))).card :=
  Finset.card_le_card (pair_subset_sifted A A' ξ I hA hA' hI)

section Local

variable {l : ℕ} [Fact l.Prime]

theorem lin_root_iff (a x : ZMod l) (ha : a ≠ 0) : a * x + 1 = 0 ↔ x = -a⁻¹ := by
  constructor
  · intro h
    have : a * x = -1 := by linear_combination h
    calc x = a⁻¹ * (a * x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = -a⁻¹ := by rw [this]; ring
  · rintro rfl
    rw [mul_neg, mul_inv_cancel₀ ha]; ring

/-- (1) two nonzero distinct coefficients: exactly two roots. -/
theorem roots_card_two (a b : ZMod l) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (b * x + 1) = 0)).card = 2 := by
  have hset : Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (b * x + 1) = 0) =
      {-a⁻¹, -b⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, lin_root_iff a x ha, lin_root_iff b x hb]
  rw [hset, Finset.card_pair]
  intro h
  apply hab
  have : a⁻¹ = b⁻¹ := neg_injective h
  exact inv_injective this

/-- (1) equal nonzero coefficients (`l ∣ A - A'`): one root. -/
theorem roots_card_eq (a : ZMod l) (ha : a ≠ 0) :
    (Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (a * x + 1) = 0)).card = 1 := by
  have hset : Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (a * x + 1) = 0) =
      {-a⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      mul_self_eq_zero, lin_root_iff a x ha]
  rw [hset, Finset.card_singleton]

/-- (1) one coefficient vanishes (`l ∣ A`, `l ∤ A'`): one root. -/
theorem roots_card_zero_left (b : ZMod l) (hb : b ≠ 0) :
    (Finset.univ.filter (fun x : ZMod l => ((0 : ZMod l) * x + 1) * (b * x + 1) = 0)).card = 1 := by
  have hset : Finset.univ.filter (fun x : ZMod l => ((0 : ZMod l) * x + 1) * (b * x + 1) = 0) =
      {-b⁻¹} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zero_mul,
      zero_add, one_mul, lin_root_iff b x hb]
  rw [hset, Finset.card_singleton]

/-- (1) `ν(l) ≤ 2` always. -/
theorem roots_card_le_two (a b : ZMod l) :
    (Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (b * x + 1) = 0)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun x : ZMod l => (a * x + 1) * (b * x + 1) = 0) ⊆
      {-a⁻¹, -b⁻¹} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with h | h
    · by_cases ha : a = 0
      · subst ha; simp at h
      · exact Or.inl ((lin_root_iff a x ha).mp h)
    · by_cases hb : b = 0
      · subst hb; simp at h
      · exact Or.inr ((lin_root_iff b x hb).mp h)
  calc _ ≤ ({-a⁻¹, -b⁻¹} : Finset (ZMod l)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

end Local

/-- (3) remainder bound: `|λ| ≤ 1` and `|r_{ij}| ≤ c_i c_j` give `(∑ c)^2`. -/
theorem remainder_le {ι : Type*} (D : Finset ι) (lam : ι → ℝ) (r : ι → ι → ℝ) (c : ι → ℝ)
    (hlam : ∀ d ∈ D, |lam d| ≤ 1) (hr : ∀ i ∈ D, ∀ j ∈ D, |r i j| ≤ c i * c j) :
    ∑ i ∈ D, ∑ j ∈ D, |lam i * lam j| * |r i j| ≤ (∑ d ∈ D, c d) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have h1 : |lam i * lam j| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hlam i hi) (abs_nonneg _) (hlam j hj)
  calc |lam i * lam j| * |r i j| ≤ 1 * |r i j| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ c i * c j := by rw [one_mul]; exact hr i hi j hj

/-- (4) Rankin tail: `∑_{d > T} h d ≤ (∑ h d √d) / √T`. -/
theorem rankin_tail (D : Finset ℕ) (h : ℕ → ℝ) (hh : ∀ d, 0 ≤ h d) (T : ℝ) (hT : 0 < T) :
    ∑ d ∈ D.filter (fun d : ℕ => T < (d : ℝ)), h d ≤ (∑ d ∈ D, h d * Real.sqrt d) / Real.sqrt T := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  rw [Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with hd
  · rw [le_div_iff₀ hsT]
    have : Real.sqrt T ≤ Real.sqrt d := Real.sqrt_le_sqrt hd.le
    exact mul_le_mul_of_nonneg_left this (hh d)
  · exact div_nonneg (mul_nonneg (hh d) (Real.sqrt_nonneg _)) hsT.le

/-- (4) partial-summation identity used for `S_q(w) ≥ (φ(q)/q)^2 (ln^2 w / 2 - ln^2 K_q)`. -/
theorem partial_summation_identity (L k : ℝ) :
    (L - k) * k + ((L - k) ^ 2 - k ^ 2) / 2 = L ^ 2 / 2 - k ^ 2 := by ring

/-- (5) final combination, with Selberg's inequality `S ≤ N/G + R` as a NAMED HYPOTHESIS. -/
theorem selberg_combination {S N G G0 R R0 : ℝ} (hSelberg : S ≤ N / G + R)
    (hN : 0 ≤ N) (hG0 : 0 < G0) (hG : G0 ≤ G) (hR : R ≤ R0) : S ≤ N / G0 + R0 := by
  have : N / G ≤ N / G0 := div_le_div_of_nonneg_left hN hG0 hG
  linarith

end Erdos417.Sieve

#print axioms Erdos417.Sieve.pair_card_le_sifted
#print axioms Erdos417.Sieve.roots_card_two
#print axioms Erdos417.Sieve.roots_card_eq
#print axioms Erdos417.Sieve.roots_card_zero_left
#print axioms Erdos417.Sieve.roots_card_le_two
#print axioms Erdos417.Sieve.remainder_le
#print axioms Erdos417.Sieve.rankin_tail
#print axioms Erdos417.Sieve.partial_summation_identity
#print axioms Erdos417.Sieve.selberg_combination
