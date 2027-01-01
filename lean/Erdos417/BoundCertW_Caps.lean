import Erdos417.BoundCertW_Witness

/-!
# Witness-free caps `K_free(d) = {d/2^i}` (helper EV-9D9, round 3, 25 Dec 2026)

For any type `d` and any `K` with `K · 2^i = d`: `E_d ⊆ dT ⊆ K T` (`typ_dil_cap`), with no
knowledge of `mS d`. So the field `capin` of `RowHypNoSig` holds for every cap whose listed types
all satisfy `capK q · 2^i = d` for some `i` (`capin_of_pow`), a pure table fact.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Erdos417.BC

theorem typ_dil_cap {S : Set ℕ} {v d K i : ℕ} (hv : IsTotient v) (ht : typ S v = d)
    (hK : 0 < K) (hd : K * 2 ^ i = d) : dil K IsTotient v := by
  obtain ⟨-, hb0⟩ := pos_parts S hv
  have e : v = d * (bPart S (ell v)).totient := by
    have := v_eq_parts S hv
    unfold typ at ht
    rw [ht] at this
    exact this
  refine (dil_iff hK _ v).mpr ⟨2 ^ i * (bPart S (ell v)).totient,
    pow_two_mul_isTotient i ⟨_, hb0, rfl⟩, ?_⟩
  calc v = d * (bPart S (ell v)).totient := e
    _ = K * (2 ^ i * (bPart S (ell v)).totient) := by rw [← hd]; ring

namespace CertTable

variable {C : CertTable} {R : RowData C}

/-- `capin` from the table fact `capK q · 2^i = d` for every listed type `d` of cap `q`. -/
theorem capin_of_pow (hk : ∀ q, 0 < R.capK q)
    (hpow : ∀ q, ∀ d ∈ R.capKs q, ∃ i, R.capK q * 2 ^ i = d.1) :
    ∀ q, ∀ d ∈ R.capKs q, ∀ v, IsTotient v → typ C.S v = d.1 → dil (R.capK q) IsTotient v := by
  intro q d hd v hv ht
  obtain ⟨i, hi⟩ := hpow q d hd
  exact typ_dil_cap hv ht (hk q) hi

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.typ_dil_cap
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.capin_of_pow
