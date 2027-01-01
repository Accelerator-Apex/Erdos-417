import Mathlib

/-!
# 21B Lemma 6.2 in Lean: the size of `M_{A,C}` (helper IT-O, round 3, 26 Dec 2026)

Paper source: DUET_23Dec/21B_L6/NOTES.md §6, "Lemma 6.2 (size of M_c)", and §6b (the general family
`M_{A,C} = Π_{l odd prime, l ∣ AC(C−A)} l/(l−1)`).

PROVED here (standard axioms only), from ONE cited published input:
* `DusartProdHyp` — **CITED (Dusart, arXiv:1002.0442v1 (2010), Theorem 6.12, second half; read on page 11
  per 21B_L6/NOTES.md §1):** for `x ≥ 2973`, `(e^{−γ}/ln x)(1 − 0.2/ln² x) < Π_{p ≤ x} (1 − 1/p)`.
* `Modd_le_split`: for any `y ≥ 2` and `m ≥ 1`,
  `M_m ≤ ½ Π_{p ≤ y} p/(p−1) · exp(k/(y−1))` with `k` the number of odd prime factors `> y` and `y^k ≤ m`.
* `lemma62`: **21B Lemma 6.2 in the form the ts wiring uses.** With `DusartProdHyp`, for every `m ≥ 1` and
  `u₀ ≥ 12` with `ln m ≤ 3 e^{u₀}`: `M_m ≤ 1.0124 (u₀ + 1.8)` (`= Mbar u₀` of I6TS_Bound).
  (The paper splits at `ln m = 2973`; here `y = max(ln m, 2973)` gives one uniform bound, using only `γ < 2/3`.)
* `lemma62_AC`: the same for `M_{A,C}` with `m = A·C·|C − A|`, `A ≠ C`, `A, C ≥ 1`.
-/

namespace Erdos417Paper

open Real Finset

/-- `M_m = Π_{l odd prime, l ∣ m} l/(l−1)`. -/
noncomputable def Modd (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors.filter (· ≠ 2), (p : ℝ) / (p - 1)

/-- `M_{A,C}` of 21B §6b: `M_m` with `m = A C |C − A|`. -/
noncomputable def MAC (A C : ℕ) : ℝ := Modd (A * C * Int.natAbs ((C : ℤ) - A))

/-- the primes `p ≤ x` -/
noncomputable def primesLe (x : ℝ) : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime

/-- **CITED HYPOTHESIS (Dusart, arXiv:1002.0442v1 (2010), Theorem 6.12, lower bound valid for `x ≥ 2973`).**
`(e^{−γ}/ln x)(1 − 0.2/ln² x) < Π_{p ≤ x}(1 − 1/p)`, `γ` the Euler–Mascheroni constant. -/
def DusartProdHyp : Prop :=
  ∀ x : ℝ, 2973 ≤ x →
    exp (-eulerMascheroniConstant) / log x * (1 - 1 / 5 / (log x) ^ 2) < ∏ p ∈ primesLe x, (1 - 1 / (p : ℝ))

theorem mem_primesLe {x : ℝ} (hx : 0 ≤ x) {p : ℕ} : p ∈ primesLe x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  unfold primesLe
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]
  tauto

theorem ratio_eq {p : ℕ} (hp : 2 ≤ p) : (p : ℝ) / (p - 1) = (1 - 1 / (p : ℝ))⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  field_simp

theorem one_le_ratio {p : ℕ} (hp : 2 ≤ p) : 1 ≤ (p : ℝ) / (p - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

theorem ratio_le {p : ℕ} {y : ℝ} (hy : 2 ≤ y) (hp : y < p) : (p : ℝ) / (p - 1) ≤ 1 + 1 / (y - 1) := by
  have h1 : 0 < y - 1 := by linarith
  have h2 : 0 < (p : ℝ) - 1 := by linarith
  rw [div_le_iff₀ h2]
  have : (p : ℝ) = 1 + ((p : ℝ) - 1) := by ring
  have h3 : 1 / (y - 1) * ((p : ℝ) - 1) ≥ 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ h1]; linarith
  nlinarith

/-- `Π_{p ≤ y} p/(p−1) = (Π_{p ≤ y} (1 − 1/p))⁻¹`. -/
theorem prod_ratio_eq (y : ℝ) :
    ∏ p ∈ primesLe y, (p : ℝ) / (p - 1) = (∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ratio_eq ?_
  unfold primesLe at hp
  exact (Finset.mem_filter.mp hp).2.two_le

/-- small odd prime factors: `Π_{p ∣ m, p odd, p ≤ y} ≤ ½ Π_{p ≤ y} p/(p−1)` -/
theorem small_le (m : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    ∏ p ∈ (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => (p : ℝ) ≤ y), (p : ℝ) / (p - 1) ≤
      1 / 2 * ∏ p ∈ primesLe y, (p : ℝ) / (p - 1) := by
  set S := (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => (p : ℝ) ≤ y)
  set T := primesLe y
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have h2T : 2 ∈ T := (mem_primesLe hy0).mpr ⟨Nat.prime_two, by push_cast; linarith⟩
  have hsub : S ⊆ T.erase 2 := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact Finset.mem_erase.mpr ⟨hp.1.2, (mem_primesLe hy0).mpr ⟨hp.1.1.1, hp.2⟩⟩
  have hTprime : ∀ p ∈ T, 2 ≤ p := fun p hp => ((mem_primesLe hy0).mp hp).1.two_le
  have hsplit : ∏ p ∈ T, (p : ℝ) / (p - 1) = 2 * ∏ p ∈ T.erase 2, (p : ℝ) / (p - 1) := by
    rw [← Finset.mul_prod_erase T _ h2T]; norm_num
  have hsd := Finset.prod_sdiff hsub (f := fun p : ℕ => (p : ℝ) / (p - 1))
  have hge : 1 ≤ ∏ p ∈ T.erase 2 \ S, (p : ℝ) / (p - 1) :=
    Finset.one_le_prod₀ fun p hp =>
      one_le_ratio (hTprime p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1))
  have hS0 : 0 ≤ ∏ p ∈ S, (p : ℝ) / (p - 1) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have := one_le_ratio (hTprime p (Finset.mem_of_mem_erase (hsub hp))); linarith
  rw [hsplit, ← hsd]
  nlinarith

/-- large odd prime factors: `Π_{p ∣ m, p > y} p/(p−1) ≤ exp(k/(y−1))`, `y^k ≤ m`. -/
theorem large_le (m : ℕ) (hm : m ≠ 0) {y : ℝ} (hy : 2 ≤ y) :
    let L := (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)
    ∏ p ∈ L, (p : ℝ) / (p - 1) ≤ exp (L.card / (y - 1)) ∧ y ^ L.card ≤ m := by
  intro L
  have hL : ∀ p ∈ L, p.Prime ∧ y < p := by
    intro p hp
    simp only [L, Finset.mem_filter, Nat.mem_primeFactors, not_le] at hp
    exact ⟨hp.1.1.1, hp.2⟩
  constructor
  · calc ∏ p ∈ L, (p : ℝ) / (p - 1) ≤ ∏ _p ∈ L, (1 + 1 / (y - 1)) :=
          Finset.prod_le_prod₀ (fun p hp => by have := one_le_ratio (hL p hp).1.two_le; linarith)
            (fun p hp => ratio_le hy (hL p hp).2)
      _ = (1 + 1 / (y - 1)) ^ L.card := Finset.prod_const _
      _ ≤ (exp (1 / (y - 1))) ^ L.card := by
          gcongr
          · have : 0 < y - 1 := by linarith
            positivity
          · linarith [Real.add_one_le_exp (1 / (y - 1))]
      _ = exp (L.card / (y - 1)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  · have hsub : L ⊆ m.primeFactors := fun p hp => by
      simp only [L, Finset.mem_filter] at hp; exact hp.1.1
    have hdvd : ∏ p ∈ L, p ∣ m :=
      (Finset.prod_dvd_prod_of_subset L m.primeFactors (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd m)
    have hle : ∏ p ∈ L, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    calc y ^ L.card = ∏ _p ∈ L, y := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ L, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => (hL p hp).2.le)
      _ = ((∏ p ∈ L, p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ m := by exact_mod_cast hle

/-- **The split of Lemma 6.2's proof.** -/
theorem Modd_le_split (m : ℕ) (hm : m ≠ 0) {y : ℝ} (hy : 2 ≤ y) :
    ∃ k : ℕ, y ^ k ≤ m ∧
      Modd m ≤ 1 / 2 * (∏ p ∈ primesLe y, (p : ℝ) / (p - 1)) * exp (k / (y - 1)) := by
  obtain ⟨h1, h2⟩ := large_le m hm hy
  refine ⟨_, h2, ?_⟩
  unfold Modd
  rw [← Finset.prod_filter_mul_prod_filter_not (m.primeFactors.filter (· ≠ 2)) (fun p : ℕ => (p : ℝ) ≤ y)]
  have hs := small_le m hy
  have h0 : 0 ≤ ∏ p ∈ (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => (p : ℝ) ≤ y), (p : ℝ) / (p - 1) := by
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := one_le_ratio hp.1.1.1.two_le; linarith
  have h0' : 0 ≤ ∏ p ∈ (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), (p : ℝ) / (p - 1) := by
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := one_le_ratio hp.1.1.1.two_le; linarith
  calc _ ≤ (1 / 2 * ∏ p ∈ primesLe y, (p : ℝ) / (p - 1)) *
        ∏ p ∈ (m.primeFactors.filter (· ≠ 2)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), (p : ℝ) / (p - 1) :=
        mul_le_mul_of_nonneg_right hs h0'
    _ ≤ _ := by
        have hP : 0 ≤ 1 / 2 * ∏ p ∈ primesLe y, (p : ℝ) / (p - 1) := by
          refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun p hp => ?_)
          have := one_le_ratio ((mem_primesLe (by linarith)).mp hp).1.two_le; linarith
        exact mul_le_mul_of_nonneg_left h1 hP

/-! ## Numbers -/

theorem exp_two_thirds_le : exp (2 / 3 : ℝ) ≤ 1.948 := by
  have h : exp (2 / 3 : ℝ) ^ 3 = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : exp (2 : ℝ) ≤ 7.3891 := by
    have := Real.exp_one_lt_d9
    have e : exp (2 : ℝ) = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; nlinarith [Real.exp_pos 1]
  have hpos := Real.exp_pos (2 / 3 : ℝ)
  by_contra hc
  push Not at hc
  have : (1.948 : ℝ) ^ 3 < exp (2 / 3) ^ 3 := by gcongr
  rw [h] at this; norm_num at this; linarith

theorem exp_gamma_le : exp eulerMascheroniConstant ≤ 1.948 :=
  (Real.exp_le_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds.le).trans exp_two_thirds_le

theorem log_2973_ge : (7 : ℝ) ≤ log 2973 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  have e : exp (7 : ℝ) = exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := by gcongr
    _ ≤ 2973 := by norm_num

theorem log_2973_le : log 2973 ≤ (8 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  have e : exp (8 : ℝ) = exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (2973 : ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := by gcongr

theorem log_three_le : log 3 ≤ (1.1 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1)
  have e : exp (1.1 : ℝ) = exp 1 * exp 0.1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

/-- the final polynomial inequality -/
theorem final_ineq (L s a : ℝ) (hL : 7 ≤ L) (hs : L + 0.7 ≤ s) (hs2 : 13.8 ≤ s) (ha : a ≤ 1.001) :
    0.974 * L ^ 4 ≤ 1.0124 * s * (L ^ 2 - 0.2) * (L - a) := by
  have hq : 0 < (L ^ 2 - 0.2) * (L - 1.001) := by
    have : 0 < L ^ 2 - 0.2 := by nlinarith
    have : 0 < L - 1.001 := by linarith
    positivity
  have hqa : (L ^ 2 - 0.2) * (L - 1.001) ≤ (L ^ 2 - 0.2) * (L - a) := by
    have : 0 < L ^ 2 - 0.2 := by nlinarith
    nlinarith
  rcases le_total L 13.1 with h | h
  · -- s ≥ 13.8
    have key : 0.974 * L ^ 4 ≤ 1.0124 * 13.8 * ((L ^ 2 - 0.2) * (L - 1.001)) := by
      have h0 : 0 ≤ L - 7 := by linarith
      have h1 : 0 ≤ 13.1 - L := by linarith
      nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h0, mul_nonneg (mul_nonneg h0 h1) h1,
        mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h0) h0, mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h1) h1,
        mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h0) h1, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
    calc 0.974 * L ^ 4 ≤ 1.0124 * 13.8 * ((L ^ 2 - 0.2) * (L - 1.001)) := key
      _ ≤ 1.0124 * s * ((L ^ 2 - 0.2) * (L - 1.001)) := by gcongr
      _ ≤ 1.0124 * s * ((L ^ 2 - 0.2) * (L - a)) := by gcongr
      _ = _ := by ring
  · have key : 0.974 * L ^ 4 ≤ 1.0124 * (L + 0.7) * ((L ^ 2 - 0.2) * (L - 1.001)) := by
      have h0 : 0 ≤ L - 13.1 := by linarith
      nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, mul_nonneg h0 (by linarith : (0:ℝ) ≤ L)]
    calc 0.974 * L ^ 4 ≤ 1.0124 * (L + 0.7) * ((L ^ 2 - 0.2) * (L - 1.001)) := key
      _ ≤ 1.0124 * s * ((L ^ 2 - 0.2) * (L - 1.001)) := by gcongr
      _ ≤ 1.0124 * s * ((L ^ 2 - 0.2) * (L - a)) := by gcongr
      _ = _ := by ring

/-- **21B Lemma 6.2 (PROVED from Dusart Thm 6.12).** For `m ≥ 1`, `u₀ ≥ 12`, `ln m ≤ 3 e^{u₀}`:
`M_m ≤ 1.0124 (u₀ + 1.8)`. -/
theorem lemma62 (hD : DusartProdHyp) (m : ℕ) (hm : m ≠ 0) (u0 : ℝ) (hu : 12 ≤ u0)
    (hlog : log m ≤ 3 * exp u0) : Modd m ≤ 1.0124 * (u0 + 1.8) := by
  set y : ℝ := max (log m) 2973 with hydef
  have hy : 2973 ≤ y := le_max_right _ _
  have hy2 : (2 : ℝ) ≤ y := by linarith
  obtain ⟨k, hk, hM⟩ := Modd_le_split m hm hy2
  set L := log y with hLdef
  have hL7 : 7 ≤ L := log_2973_ge.trans (Real.log_le_log (by norm_num) hy)
  have hLpos : 0 < L := by linarith
  -- L ≤ u₀ + 1.1
  have hLu : L ≤ u0 + 1.1 := by
    rcases le_total (log m) 2973 with h | h
    · have : y = 2973 := max_eq_right h
      rw [hLdef, this]; linarith [log_2973_le]
    · have hy' : y = log m := max_eq_left h
      have hlm : 0 < log (m : ℝ) := by linarith
      calc L = log (log m) := by rw [hLdef, hy']
        _ ≤ log (3 * exp u0) := Real.log_le_log hlm hlog
        _ = log 3 + u0 := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ u0 + 1.1 := by linarith [log_three_le]
  -- k L ≤ ln m ≤ y
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hkL : k * L ≤ y := by
    have h1 : log (y ^ k) ≤ log m := Real.log_le_log (by positivity) hk
    rw [Real.log_pow] at h1
    exact h1.trans (le_max_left _ _)
  -- t := k/(y−1) ≤ a/L with a = y/(y−1) ≤ 1.001
  set a := y / (y - 1) with hadef
  have hy1 : 0 < y - 1 := by linarith
  have ha : a ≤ 1.001 := by rw [hadef, div_le_iff₀ hy1]; linarith
  have ha0 : 0 ≤ a := by positivity
  have ht : (k : ℝ) / (y - 1) ≤ a / L := by
    rw [hadef, div_div, div_le_div_iff₀ hy1 (by positivity)]
    have : (k : ℝ) * L ≤ y := hkL
    nlinarith
  have haL : a / L < 1 := by rw [div_lt_one hLpos]; linarith
  -- exp t ≤ 1/(1 − a/L)
  have hexp : exp ((k : ℝ) / (y - 1)) * (1 - a / L) ≤ 1 := by
    have h1 : exp ((k : ℝ) / (y - 1)) ≤ exp (a / L) := Real.exp_le_exp.mpr ht
    have h2 : exp (a / L) * (1 - a / L) ≤ 1 := by
      have := Real.add_one_le_exp (-(a / L))
      have h3 : exp (a / L) * exp (-(a / L)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (a / L)]
    have : 0 ≤ 1 - a / L := by linarith
    nlinarith
  -- Dusart: P · (e^{-γ}/L)(1 − 0.2/L²) < 1
  have hPd := hD y hy
  have hP : (∏ p ∈ primesLe y, (p : ℝ) / (p - 1)) * (exp (-eulerMascheroniConstant) / L * (1 - 1 / 5 / L ^ 2))
      ≤ 1 := by
    rw [prod_ratio_eq]
    have hpos : 0 < ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have := ((mem_primesLe (by linarith)).mp hp).1.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
      linarith
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact hPd.le
  set P := ∏ p ∈ primesLe y, (p : ℝ) / (p - 1)
  set G := exp eulerMascheroniConstant
  have hG : G ≤ 1.948 := exp_gamma_le
  have hG0 : 0 < G := Real.exp_pos _
  have hGinv : exp (-eulerMascheroniConstant) = G⁻¹ := Real.exp_neg _
  set E := exp ((k : ℝ) / (y - 1))
  have hE0 : 0 < E := Real.exp_pos _
  have hP0 : 0 ≤ P := by
    refine Finset.prod_nonneg fun p hp => ?_
    have := one_le_ratio ((mem_primesLe (by linarith)).mp hp).1.two_le; linarith
  -- combine: M ≤ P E / 2, P ≤ G L³/(L² − 0.2) and E ≤ L/(L − a)
  have hL2 : 0 < L ^ 2 - 0.2 := by nlinarith
  have hLa : 0 < L - a := by linarith
  have hPb : P * (L ^ 2 - 0.2) ≤ G * L ^ 3 := by
    rw [hGinv] at hP
    have e : P * (G⁻¹ / L * (1 - 1 / 5 / L ^ 2)) = P * (L ^ 2 - 0.2) / (G * L ^ 3) := by
      field_simp; ring
    rw [e, div_le_one (by positivity)] at hP; exact hP
  have hEb : E * (L - a) ≤ L := by
    have e : 1 - a / L = (L - a) / L := by field_simp
    rw [e, mul_div_assoc', div_le_one hLpos] at hexp; exact hexp
  have hfin := final_ineq L (u0 + 1.8) a hL7 (by linarith) (by linarith) ha
  -- M ≤ ½ P E ≤ ½ G L⁴ /((L² − 0.2)(L − a)) ≤ 1.0124 (u₀ + 1.8)
  have hPE : P * E * ((L ^ 2 - 0.2) * (L - a)) ≤ G * L ^ 4 := by
    calc P * E * ((L ^ 2 - 0.2) * (L - a)) = (P * (L ^ 2 - 0.2)) * (E * (L - a)) := by ring
      _ ≤ (G * L ^ 3) * L := mul_le_mul hPb hEb (by positivity) (by positivity)
      _ = G * L ^ 4 := by ring
  have hden : 0 < (L ^ 2 - 0.2) * (L - a) := by positivity
  have hPE2 : 1 / 2 * P * E * ((L ^ 2 - 0.2) * (L - a)) ≤ 1.0124 * (u0 + 1.8) * ((L ^ 2 - 0.2) * (L - a)) := by
    have h4 : G * L ^ 4 ≤ 1.948 * L ^ 4 := by gcongr
    nlinarith
  have hME : Modd m ≤ 1 / 2 * P * E := hM
  have := le_of_mul_le_mul_right hPE2 hden
  linarith

/-- **21B Lemma 6.2 for `M_{A,C}`** (`m = A C |C − A|`). -/
theorem lemma62_AC (hD : DusartProdHyp) (A C : ℕ) (hA : A ≠ 0) (hC : C ≠ 0) (hAC : A ≠ C) (u0 : ℝ)
    (hu : 12 ≤ u0) (hlog : log ((A * C * Int.natAbs ((C : ℤ) - A) : ℕ) : ℝ) ≤ 3 * exp u0) :
    MAC A C ≤ 1.0124 * (u0 + 1.8) := by
  unfold MAC
  refine lemma62 hD _ ?_ u0 hu hlog
  have : Int.natAbs ((C : ℤ) - A) ≠ 0 := by
    intro h; apply hAC; have := Int.natAbs_eq_zero.mp h; omega
  positivity

end Erdos417Paper

#print axioms Erdos417Paper.Modd_le_split
#print axioms Erdos417Paper.lemma62
#print axioms Erdos417Paper.lemma62_AC
