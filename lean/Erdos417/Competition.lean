import OAI.NumberTheory.TotientAsymptotic.Basic

/-!
# Competition lemma (coordinator, 24 Dec 2026)

If the least preimage of a totient `v` is `ℓ(v) = q·p·c` with primes `3 ≤ q < p` coprime to `c`,
then `r = (q-1)(p-1)+1` is not a prime coprime to `c`. Otherwise `r·c` would be a smaller preimage:
`φ(r·c) = (q-1)(p-1)·φ(c) = φ(q·p·c) = v`, and `r < q·p`.
-/

namespace OAI.TotientAsymptotic

theorem competition_lemma {v q p c : ℕ} (hv : IsTotient v) (hell : ell v = q * p * c)
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) (hq3 : 3 ≤ q)
    (hqc : Nat.Coprime q c) (hpc : Nat.Coprime p c)
    (hr : ((q - 1) * (p - 1) + 1).Prime) (hrc : Nat.Coprime ((q - 1) * (p - 1) + 1) c) :
    False := by
  obtain ⟨hpos, hspec⟩ := ell_spec hv
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [hell, h, mul_zero] at hpos; omega
    · exact h
  have hqpcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (Nat.ne_of_lt hqp)
  have hqpc : Nat.Coprime (q * p) c := Nat.coprime_mul_iff_left.mpr ⟨hqc, hpc⟩
  have hv_eq : v = (q - 1) * (p - 1) * c.totient := by
    rw [← hspec, hell, Nat.totient_mul hqpc, Nat.totient_mul hqpcop,
      Nat.totient_prime hq, Nat.totient_prime hp]
  have hphi : (((q - 1) * (p - 1) + 1) * c).totient = v := by
    rw [Nat.totient_mul hrc, Nat.totient_prime hr, hv_eq]
    simp
  have hrpos : 0 < ((q - 1) * (p - 1) + 1) * c := Nat.mul_pos (Nat.succ_pos _) hc0
  have hle := ell_le hrpos hphi
  have hlt : (q - 1) * (p - 1) + 1 < q * p := by
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hlt2 : ((q - 1) * (p - 1) + 1) * c < q * p * c := Nat.mul_lt_mul_of_pos_right hlt hc0
  omega

end OAI.TotientAsymptotic

#print axioms OAI.TotientAsymptotic.competition_lemma
