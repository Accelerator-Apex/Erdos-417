import OAI.NumberTheory.TotientAsymptotic.Basic

/-!
# Pointwise lemmas behind the new upper bound (coordinator, 24 Dec 2026)

C-3PO's linear program (erdos417/C3PO_upper/NOTES.md) uses three pointwise facts besides the
doubling transport (`Bound.lean`):

* **Unitary membership.** If `ℓ(v) = a₁·r` with `gcd(a₁, r) = 1`, then `v = φ(a₁)·φ(r)` and `φ(r)` is
  a totient, so `v ∈ φ(a₁)·T`.
* **Pull-back.** In that situation, put `u = φ(r)`. If `gcd(ℓ(u), a₁) = 1`, then `ℓ(u) = r`.
* **Layers.** `2T ⊆ T`, and if `v ∉ 2^{j+1}T` then `2v ∉ 2^{j+2}T`.
-/

namespace OAI.TotientAsymptotic

/-- Unitary membership: `ℓ(v) = a₁ r` coprime ⇒ `v = φ(a₁) φ(r)` with `φ(r)` a totient. -/
theorem unitary_membership {v a₁ r : ℕ} (hv : IsTotient v) (hell : ell v = a₁ * r)
    (hcop : Nat.Coprime a₁ r) : v = a₁.totient * r.totient ∧ IsTotient r.totient := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [hell, h, mul_zero] at hpos; omega
    · exact h
  refine ⟨?_, ⟨r, hr0, rfl⟩⟩
  rw [← hspec, hell, Nat.totient_mul hcop]

/-- Pull-back: with `ℓ(v) = a₁ r` coprime and `u = φ(r)`, if `gcd(ℓ(u), a₁) = 1` then `ℓ(u) = r`. -/
theorem pull_back {v a₁ r : ℕ} (hv : IsTotient v) (hell : ell v = a₁ * r)
    (hcop : Nat.Coprime a₁ r) (hc : Nat.Coprime (ell r.totient) a₁) :
    ell r.totient = r := by
  obtain ⟨hvdecomp, hu⟩ := unitary_membership hv hell hcop
  obtain ⟨hpos, -⟩ := ell_spec hv
  obtain ⟨hcpos, hcspec⟩ := ell_spec hu
  have ha0 : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [hell, h, zero_mul] at hpos; omega
    · exact h
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [hell, h, mul_zero] at hpos; omega
    · exact h
  -- `ℓ(u) ≤ r`, since `r` is a preimage of `u`
  have h1 : ell r.totient ≤ r := ell_le hr0 rfl
  -- `a₁ · ℓ(u)` is a preimage of `v`, so `ℓ(v) = a₁ r ≤ a₁ ℓ(u)`
  have hphi : (a₁ * ell r.totient).totient = v := by
    rw [Nat.totient_mul hc.symm, hcspec, hvdecomp]
  have h2 : a₁ * r ≤ a₁ * ell r.totient := by
    rw [← hell]; exact ell_le (Nat.mul_pos ha0 hcpos) hphi
  have h3 : r ≤ ell r.totient := Nat.le_of_mul_le_mul_left h2 ha0
  omega

/-- `2T ⊆ T`: twice a totient is a totient. -/
theorem two_mul_isTotient {v : ℕ} (hv : IsTotient v) : IsTotient (2 * v) := by
  obtain ⟨n, hn, rfl⟩ := hv
  rcases Nat.even_or_odd n with he | ho
  · refine ⟨2 * n, by omega, ?_⟩
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.mp he)]
  · refine ⟨4 * n, by omega, ?_⟩
    have hcop : Nat.Coprime 4 n := by
      have : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr ho
      simpa using Nat.Coprime.pow_left 2 this
    rw [Nat.totient_mul hcop]
    rfl

/-- Layers: if `v ∉ 2^{j+1} T`, then `2v ∉ 2^{j+2} T`. -/
theorem layer_step {v j : ℕ} (h : ¬ ∃ w, IsTotient w ∧ v = 2 ^ (j + 1) * w) :
    ¬ ∃ w, IsTotient w ∧ 2 * v = 2 ^ (j + 2) * w := by
  rintro ⟨w, hw, hvw⟩
  apply h
  refine ⟨w, hw, ?_⟩
  have : 2 * v = 2 * (2 ^ (j + 1) * w) := by rw [hvw]; ring
  omega

end OAI.TotientAsymptotic

#print axioms OAI.TotientAsymptotic.unitary_membership
#print axioms OAI.TotientAsymptotic.pull_back
#print axioms OAI.TotientAsymptotic.two_mul_isTotient
#print axioms OAI.TotientAsymptotic.layer_step
