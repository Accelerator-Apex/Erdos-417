import Erdos417.LemmaBC

/-!
# Lemma M (cut matching), arithmetic form, WED-15, 24 Dec 2026  (GAPS2 Step 5)

* (M2) for thresholds `Z < Q`, every positive `n` is `n_b * n_c * n_w` UNIQUELY with the primes of
  `n_b` `≤ Z` (the LVL2 atom), of `n_c` in `(Z, Q)`, of `n_w` `≥ Q` (the walled witness part).
* (M3) the bookkeeping identities of finite sums: for configuration sets `A ⊆ B`
  (the more-walled class inside the less-walled one) and a value map `g`,
  `∑_B = ∑_A + ∑_{B \ A}` over configurations, and over DISTINCT values
  `∑_{g(B)} f = ∑_{g(A)} f + ∑_{g(B \ A)} f - ∑_{g(A) ∩ g(B \ A)} f` (the collision correction).
-/

namespace Erdos417.MatchingM

open Erdos417.BC

/-- Uniqueness of a split along `S`, `Sᶜ`. -/
theorem split_unique {S : Set ℕ} {a b a' b' : ℕ} (hpos : 0 < a * b)
    (ha : PrimesIn S a) (hb : PrimesIn Sᶜ b) (ha' : PrimesIn S a') (hb' : PrimesIn Sᶜ b')
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have hcab' : Nat.Coprime a b' := coprime_of_primesIn_compl ha hb'
  have hca'b : Nat.Coprime a' b := coprime_of_primesIn_compl ha' hb
  have h1 : a ∣ a' := hcab'.dvd_of_dvd_mul_right ⟨b, by rw [← h]⟩
  have h2 : a' ∣ a := hca'b.dvd_of_dvd_mul_right ⟨b', by rw [h]⟩
  have haa : a = a' := Nat.dvd_antisymm h1 h2
  refine ⟨haa, ?_⟩
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right hpos
  subst haa
  exact Nat.eq_of_mul_eq_mul_left ha0 h

/-- (M2) existence of the three-way size factorisation. -/
theorem M2_exists (Z Q n : ℕ) (hn : 0 < n) :
    ∃ nb nc nw, nb * nc * nw = n ∧ PrimesIn {p | p ≤ Z} nb ∧
      PrimesIn {p | Z < p ∧ p < Q} nc ∧ PrimesIn {p | Q ≤ p} nw := by
  obtain ⟨nb, r, h1, hb, hr⟩ := split_exists {p | p ≤ Z} n hn
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
  obtain ⟨nc, nw, h2, hc, hw⟩ := split_exists {p | p < Q} r hr0
  refine ⟨nb, nc, nw, by rw [mul_assoc, h2, h1], hb, ?_, ?_⟩
  · intro p hp hpd
    have hpr : p ∣ r := h2 ▸ Dvd.dvd.mul_right hpd nw
    exact ⟨by simpa using hr p hp hpr, hc p hp hpd⟩
  · intro p hp hpd
    simpa using hw p hp hpd

/-- (M2) uniqueness of the three-way size factorisation (`Z < Q`). -/
theorem M2_unique {Z Q nb nc nw nb' nc' nw' : ℕ} (hZQ : Z < Q) (hpos : 0 < nb * nc * nw)
    (hb : PrimesIn {p | p ≤ Z} nb) (hc : PrimesIn {p | Z < p ∧ p < Q} nc)
    (hw : PrimesIn {p | Q ≤ p} nw)
    (hb' : PrimesIn {p | p ≤ Z} nb') (hc' : PrimesIn {p | Z < p ∧ p < Q} nc')
    (hw' : PrimesIn {p | Q ≤ p} nw')
    (h : nb * nc * nw = nb' * nc' * nw') : nb = nb' ∧ nc = nc' ∧ nw = nw' := by
  have s1 : {p : ℕ | Z < p ∧ p < Q} ⊆ {p | p ≤ Z}ᶜ := by
    intro p hp; simp only [Set.mem_setOf_eq] at hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]; omega
  have s2 : {p : ℕ | Q ≤ p} ⊆ {p | p ≤ Z}ᶜ := by
    intro p hp; simp only [Set.mem_setOf_eq] at hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]; omega
  have s3 : {p : ℕ | Z < p ∧ p < Q} ⊆ {p | p < Q} := fun p hp => hp.2
  have s4 : {p : ℕ | Q ≤ p} ⊆ {p | p < Q}ᶜ := by
    intro p hp; simp only [Set.mem_setOf_eq] at hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]; omega
  have hpos' : 0 < nb * (nc * nw) := by rwa [← mul_assoc]
  have h' : nb * (nc * nw) = nb' * (nc' * nw') := by rw [← mul_assoc, ← mul_assoc, h]
  obtain ⟨e1, e2⟩ := split_unique hpos' hb
    (primesIn_mul (primesIn_mono s1 hc) (primesIn_mono s2 hw)) hb'
    (primesIn_mul (primesIn_mono s1 hc') (primesIn_mono s2 hw')) h'
  have hpos2 : 0 < nc * nw := Nat.pos_of_mul_pos_left hpos'
  obtain ⟨e3, e4⟩ := split_unique hpos2 (primesIn_mono s3 hc) (primesIn_mono s4 hw)
    (primesIn_mono s3 hc') (primesIn_mono s4 hw') e2
  exact ⟨e1, e3, e4⟩

/-- (M3) configuration identity: `∑_B = ∑_A + ∑_{B \ A}` for `A ⊆ B`. -/
theorem M3_configs {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) (F : α → ℝ) :
    ∑ x ∈ B, F x = ∑ x ∈ A, F x + ∑ x ∈ B \ A, F x := by
  rw [add_comm, Finset.sum_sdiff hAB]

/-- (M3) value identity with the collision correction. -/
theorem M3_values {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) (g : α → ℕ)
    (f : ℕ → ℝ) :
    ∑ v ∈ B.image g, f v = ∑ v ∈ A.image g, f v + ∑ v ∈ (B \ A).image g, f v -
      ∑ v ∈ A.image g ∩ (B \ A).image g, f v := by
  have hB : B.image g = A.image g ∪ (B \ A).image g := by
    rw [← Finset.image_union, Finset.union_sdiff_of_subset hAB]
  rw [hB, eq_sub_iff_add_eq, Finset.sum_union_inter]

end Erdos417.MatchingM

#print axioms Erdos417.MatchingM.split_unique
#print axioms Erdos417.MatchingM.M2_exists
#print axioms Erdos417.MatchingM.M2_unique
#print axioms Erdos417.MatchingM.M3_configs
#print axioms Erdos417.MatchingM.M3_values
