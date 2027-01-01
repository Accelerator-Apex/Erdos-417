import OAI.NumberTheory.TotientAsymptotic.Basic

/-!
# Rigidity and swap lemmas (K2SO_bound/NOTES Step 2; generalised competition lemma), WED-15

* every prime `q ∣ n` gives `q - 1 ∣ φ(n)` (a new competitor prime `q` of `2v` has `q - 1 ∣ 2v`);
* rigidity: if `n = q^(k+1) m`, `q ∤ m`, then `φ(n) = (q-1) · (q^k φ(m))`: the cofactor of `q - 1`
  is again a product of `q`-powers and a totient (no free factor);
* swap lemma (generalises `competition_lemma`): if `ℓ(v) = a c` with `a ⊥ c`, no `r < a` with
  `r ⊥ c`, `r > 0`, `φ(r) = φ(a)` exists;
* chain bounds: `ℓ(2v) ≤ 3 ℓ(v)` if `3 ∤ ℓ(v)`, `ℓ(2v) ≤ 2 ℓ(v)` if `ℓ(v)` is even,
  `ℓ(2v) ≤ 4 ℓ(v)` if `ℓ(v)` is odd (the doubling chain `3n, 4n, 6n`).
-/

namespace Erdos417.Rigidity

open OAI.TotientAsymptotic

theorem prime_sub_one_dvd_totient {q n : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    q - 1 ∣ n.totient := by
  have := Nat.totient_dvd_of_dvd hqn
  rwa [Nat.totient_prime hq] at this

theorem totient_rigidity {q k m : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) :
    (q ^ (k + 1) * m).totient = (q - 1) * (q ^ k * m.totient) := by
  have hcop : Nat.Coprime (q ^ (k + 1)) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hq (Nat.succ_pos k)]
  simp only [Nat.succ_sub_one, Nat.add_sub_cancel]
  ring

/-- Swap lemma: the least preimage admits no smaller coprime replacement of a coprime block. -/
theorem swap_lemma {v a c r : ℕ} (hv : IsTotient v) (hell : ell v = a * c)
    (hac : Nat.Coprime a c) (hrc : Nat.Coprime r c) (hr0 : 0 < r) (hra : r < a)
    (hphi : r.totient = a.totient) : False := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [hell, h, mul_zero] at hpos; omega
    · exact h
  have h1 : (r * c).totient = v := by
    rw [Nat.totient_mul hrc, hphi, ← Nat.totient_mul hac, ← hell, hspec]
  have hle := ell_le (Nat.mul_pos hr0 hc0) h1
  have hlt : r * c < a * c := Nat.mul_lt_mul_of_pos_right hra hc0
  omega

theorem ell_two_mul_le_three {v : ℕ} (hv : IsTotient v) (h3 : ¬ 3 ∣ ell v) :
    ell (2 * v) ≤ 3 * ell v := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  have hcop : Nat.Coprime 3 (ell v) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  apply ell_le (by omega)
  rw [Nat.totient_mul hcop, hspec, Nat.totient_prime Nat.prime_three]

theorem ell_two_mul_le_two {v : ℕ} (hv : IsTotient v) (h2 : 2 ∣ ell v) :
    ell (2 * v) ≤ 2 * ell v := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  apply ell_le (by omega)
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2, hspec]

theorem ell_two_mul_le_four {v : ℕ} (hv : IsTotient v) (h2 : ¬ 2 ∣ ell v) :
    ell (2 * v) ≤ 4 * ell v := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  have hcop : Nat.Coprime 4 (ell v) := by
    have : Nat.Coprime 2 (ell v) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
    simpa using Nat.Coprime.pow_left 2 this
  apply ell_le (by omega)
  rw [Nat.totient_mul hcop, hspec]
  have : (4 : ℕ).totient = 2 := by decide
  rw [this]

end Erdos417.Rigidity

#print axioms Erdos417.Rigidity.prime_sub_one_dvd_totient
#print axioms Erdos417.Rigidity.totient_rigidity
#print axioms Erdos417.Rigidity.swap_lemma
#print axioms Erdos417.Rigidity.ell_two_mul_le_three
#print axioms Erdos417.Rigidity.ell_two_mul_le_two
#print axioms Erdos417.Rigidity.ell_two_mul_le_four
