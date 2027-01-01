import Erdos417.BoundCertW_Caps

/-!
# `mlin` for witness and exact types, and the `k = 1` cap (helper EV-9D9, round 4, 26 Dec 2026)

* `typ_dil_pow2`: if `typ S v = 2^e` and `i ≤ e`, then `v ∈ 2^i T` (no `mS` fact).
* `mlin_of_cases`: the field `mlin` of `RowHypNoSig` from, per forced-layer row `q`, either
  (P) `mld q = 2^e` with `mli q ≤ e`, or (X) a unitary split `a₁ · r = mS (mld q)`,
  `gcd(a₁, r) = 1`, `φ(a₁) = 2^{mli q} · 2^i` (BT-16's `ML = min(mx[1], J)` for exact types).
* `dil_one`: every totient lies in `1 · T`, so a cap with `capK q = 1` (BT-16's patch at `k = 1`)
  satisfies `capin` with no fact at all.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Erdos417.BC

theorem typ_dil_pow2 {S : Set ℕ} {v e i : ℕ} (hv : IsTotient v) (ht : typ S v = 2 ^ e)
    (hi : i ≤ e) : dil (2 ^ i) IsTotient v :=
  typ_dil_cap hv ht (by positivity) (by rw [← pow_add, Nat.add_sub_cancel' hi])

theorem dil_one {v : ℕ} (hv : IsTotient v) : dil 1 IsTotient v :=
  ⟨one_dvd v, by simpa using hv⟩

namespace CertTable

variable {C : CertTable} {R : RowData C}

/-- `mlin` from per-row table cases (P: power of two; X: unitary split of the exact `mS`). -/
theorem mlin_of_cases
    (h : ∀ q, (∃ e, (R.mld q).1 = 2 ^ e ∧ R.mli q ≤ e) ∨
      (∃ a₁ r i, a₁ * r = mS C.S (R.mld q).1 ∧ Nat.Coprime a₁ r ∧
        a₁.totient = 2 ^ R.mli q * 2 ^ i)) :
    ∀ q, ∀ v, IsTotient v → typ C.S v = (R.mld q).1 → dil (2 ^ R.mli q) IsTotient v := by
  intro q v hv ht
  rcases h q with ⟨e, he, hi⟩ | ⟨a₁, r, i, hm, hc, hk⟩
  · exact typ_dil_pow2 hv (ht.trans he) hi
  · exact C.typ_dil_of_unitary hm hc hk hv ht

/-- `capin` for caps with `capK q = 1` (no fact needed). -/
theorem capin_one (q : R.capI) (h1 : R.capK q = 1) :
    ∀ d ∈ R.capKs q, ∀ v, IsTotient v → typ C.S v = d.1 → dil (R.capK q) IsTotient v := by
  intro d _ v hv _
  rw [h1]; exact dil_one hv

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.typ_dil_pow2
#print axioms OAI.TotientAsymptotic.Erdos417F.dil_one
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.mlin_of_cases
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.capin_one
