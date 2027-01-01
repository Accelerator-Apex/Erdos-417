import Mathlib

/-!
# Lemma BC (block convolution), WED-15, 24 Dec 2026

`V_S := {φ(n) : n ≥ 1, every prime factor of n lies in S}`.
For any two sets of primes `S1`, `S2`, every value in `V_{S1 ∪ S2}` is a product `u * w` with
`u ∈ V_{S1}`, `w ∈ V_{S2}` (no disjointness or least-preimage argument needed): split any preimage
into its `S1`-part and the rest. Consequently, for finite truncations, sums of nonnegative weights
over distinct values are bounded by the double sum over pairs (the form used by `o3b_block*.py`).
-/

namespace Erdos417.BC

/-- every prime factor of `n` lies in `S` -/
def PrimesIn (S : Set ℕ) (n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p ∈ S

/-- `V_S`: totients of positive `S`-composed integers -/
def VS (S : Set ℕ) : Set ℕ := {v | ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = v}

/-- `V_Z`: totients of positive `Z`-smooth integers -/
def VZ (Z : ℕ) : Set ℕ := VS {p | p ≤ Z}

theorem primesIn_one (S : Set ℕ) : PrimesIn S 1 := fun p hp hd =>
  absurd hd hp.not_dvd_one

theorem primesIn_mul {S : Set ℕ} {a b : ℕ} (ha : PrimesIn S a) (hb : PrimesIn S b) :
    PrimesIn S (a * b) := fun p hp hd => by
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact ha p hp h
  · exact hb p hp h

theorem primesIn_mono {S T : Set ℕ} (hST : S ⊆ T) {n : ℕ} (h : PrimesIn S n) : PrimesIn T n :=
  fun p hp hd => hST (h p hp hd)

theorem primesIn_inter {S T : Set ℕ} {n : ℕ} (hS : PrimesIn S n) (hT : PrimesIn T n) :
    PrimesIn (S ∩ T) n := fun p hp hd => ⟨hS p hp hd, hT p hp hd⟩

theorem primesIn_of_dvd {S : Set ℕ} {m n : ℕ} (h : PrimesIn S n) (hmn : m ∣ n) : PrimesIn S m :=
  fun p hp hd => h p hp (dvd_trans hd hmn)

theorem primesIn_prime {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) : PrimesIn S p :=
  fun q hq hd => by
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    subst this; exact hpS

/-- Numbers whose prime factors lie in complementary sets are coprime. -/
theorem coprime_of_primesIn_compl {S : Set ℕ} {a b : ℕ} (ha : PrimesIn S a)
    (hb : PrimesIn Sᶜ b) : Nat.Coprime a b :=
  Nat.coprime_of_dvd fun p hp hpa hpb => (hb p hp hpb) (ha p hp hpa)

/-- Split lemma: every positive `n` is `a * b` with the primes of `a` in `S` and those of `b`
outside `S`. -/
theorem split_exists (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    ∃ a b, a * b = n ∧ PrimesIn S a ∧ PrimesIn Sᶜ b := by
  induction n using Nat.recOnMul with
  | zero => exact absurd hn (lt_irrefl 0)
  | one => exact ⟨1, 1, rfl, primesIn_one _, primesIn_one _⟩
  | prime p hp =>
    by_cases hpS : p ∈ S
    · exact ⟨p, 1, mul_one p, primesIn_prime hp hpS, primesIn_one _⟩
    · exact ⟨1, p, one_mul p, primesIn_one _, primesIn_prime hp hpS⟩
  | mul a b iha ihb =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨a1, a2, h1, ha1, ha2⟩ := iha ha
    obtain ⟨b1, b2, h2, hb1, hb2⟩ := ihb hb
    refine ⟨a1 * b1, a2 * b2, ?_, primesIn_mul ha1 hb1, primesIn_mul ha2 hb2⟩
    rw [← h1, ← h2]; ring

/-- Split with totient: `φ n = φ a * φ b`. -/
theorem split_totient (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    ∃ a b, a * b = n ∧ 0 < a ∧ 0 < b ∧ PrimesIn S a ∧ PrimesIn Sᶜ b ∧
      n.totient = a.totient * b.totient := by
  obtain ⟨a, b, hab, ha, hb⟩ := split_exists S n hn
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
  refine ⟨a, b, hab, ha0, hb0, ha, hb, ?_⟩
  rw [← hab, Nat.totient_mul (coprime_of_primesIn_compl ha hb)]

/-- **Lemma BC** (product-set containment): `V_{S1 ∪ S2} ⊆ V_{S1} · V_{S2}`. -/
theorem lemmaBC (S1 S2 : Set ℕ) {v : ℕ} (hv : v ∈ VS (S1 ∪ S2)) :
    ∃ u ∈ VS S1, ∃ w ∈ VS S2, u * w = v := by
  obtain ⟨n, hn, hP, rfl⟩ := hv
  obtain ⟨a, b, hab, ha0, hb0, ha, hb, hphi⟩ := split_totient S1 n hn
  refine ⟨a.totient, ⟨a, ha0, ha, rfl⟩, b.totient, ⟨b, hb0, ?_, rfl⟩, hphi.symm⟩
  intro p hp hpb
  have hpn : p ∣ n := by rw [← hab]; exact Dvd.dvd.mul_left hpb a
  rcases hP p hp hpn with h | h
  · exact absurd h (hb p hp hpb)
  · exact h

/-- Lemma BC for the smooth cut: `V_Z ⊆ V_{≤ y0} · V_{(y0, Z]}`. -/
theorem lemmaBC_Z (y0 Z : ℕ) {v : ℕ} (hv : v ∈ VZ Z) :
    ∃ u ∈ VS {p | p ≤ y0}, ∃ w ∈ VS {p | y0 < p ∧ p ≤ Z}, u * w = v := by
  have hsub : {p : ℕ | p ≤ Z} ⊆ {p | p ≤ y0} ∪ {p | y0 < p ∧ p ≤ Z} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    by_cases h : p ≤ y0
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hp⟩
  obtain ⟨n, hn, hP, rfl⟩ := hv
  exact lemmaBC _ _ ⟨n, hn, primesIn_mono hsub hP, rfl⟩

/-- Values in `V_S` are positive. -/
theorem pos_of_mem_VS {S : Set ℕ} {v : ℕ} (hv : v ∈ VS S) : 0 < v := by
  obtain ⟨n, hn, -, rfl⟩ := hv
  exact Nat.totient_pos.mpr hn

/-- **BC sum inequality** (finite, abstract): if every value in `V` is a product of a member of
`U` and a member of `W`, nonnegative weights on `V` are bounded by the double sum over pairs. -/
theorem bc_sum_le {V U W : Finset ℕ} (hV : ∀ v ∈ V, ∃ u ∈ U, ∃ w ∈ W, u * w = v)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ v ∈ V, f v ≤ ∑ u ∈ U, ∑ w ∈ W, f (u * w) := by
  have hsub : V ⊆ (U ×ˢ W).image (fun x => x.1 * x.2) := by
    intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := hV v hv
    exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_product.mpr ⟨hu, hw⟩, rfl⟩
  calc ∑ v ∈ V, f v ≤ ∑ v ∈ (U ×ˢ W).image (fun x => x.1 * x.2), f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x)
    _ ≤ ∑ x ∈ U ×ˢ W, f (x.1 * x.2) :=
        Finset.sum_image_le_of_nonneg (fun x _ => hf _)
    _ = ∑ u ∈ U, ∑ w ∈ W, f (u * w) := Finset.sum_product U W _

/-- **BC tail bound, computable form**: let `V ⊆ V_{S1 ∪ S2}` be finite with all values `≤ M`,
and let `U ⊇ V_{S1} ∩ [1, M]`, `W ⊇ V_{S2} ∩ [1, M]` be finite. Then
`∑_{v ∈ V, X < v} 1/v ≤ ∑_{u ∈ U} (1/u) ∑_{w ∈ W, X < u w} 1/w`. -/
theorem bc_tail_le (S1 S2 : Set ℕ) (M X : ℕ) {V U W : Finset ℕ}
    (hV : ∀ v ∈ V, v ∈ VS (S1 ∪ S2) ∧ v ≤ M)
    (hU : ∀ u ∈ VS S1, u ≤ M → u ∈ U) (hW : ∀ w ∈ VS S2, w ≤ M → w ∈ W) :
    ∑ v ∈ V.filter (fun v => X < v), (1 : ℝ) / v ≤
      ∑ u ∈ U, (1 / (u : ℝ)) * ∑ w ∈ W.filter (fun w => X < u * w), (1 : ℝ) / w := by
  set f : ℕ → ℝ := fun v => if X < v then (1 : ℝ) / v else 0 with hfdef
  have hf : ∀ x, 0 ≤ f x := fun x => by
    simp only [hfdef]; split_ifs <;> positivity
  have hV' : ∀ v ∈ V, ∃ u ∈ U, ∃ w ∈ W, u * w = v := by
    intro v hv
    obtain ⟨hvS, hvM⟩ := hV v hv
    obtain ⟨u, hu, w, hw, huw⟩ := lemmaBC S1 S2 hvS
    have hu0 := pos_of_mem_VS hu
    have hw0 := pos_of_mem_VS hw
    refine ⟨u, hU u hu ?_, w, hW w hw ?_, huw⟩
    · calc u ≤ u * w := Nat.le_mul_of_pos_right u hw0
        _ ≤ M := huw ▸ hvM
    · calc w ≤ u * w := Nat.le_mul_of_pos_left w hu0
        _ ≤ M := huw ▸ hvM
  have h1 := bc_sum_le hV' f hf
  have hL : ∑ v ∈ V.filter (fun v => X < v), (1 : ℝ) / v = ∑ v ∈ V, f v := by
    rw [Finset.sum_filter]
  have hR : ∀ u ∈ U, ∑ w ∈ W, f (u * w) =
      (1 / (u : ℝ)) * ∑ w ∈ W.filter (fun w => X < u * w), (1 : ℝ) / w := by
    intro u _
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hfdef]
    split_ifs
    · push_cast; rw [one_div_mul_one_div]
    · simp
  rw [hL, ← Finset.sum_congr rfl hR]
  exact h1

end Erdos417.BC

#print axioms Erdos417.BC.lemmaBC
#print axioms Erdos417.BC.lemmaBC_Z
#print axioms Erdos417.BC.bc_sum_le
#print axioms Erdos417.BC.bc_tail_le
