import Erdos417.MSU_LvlSound
import Erdos417.MSU_Glue
import Erdos417.MSU_Prod

namespace MSU

/-- the 65 primes of SF65 in ascending order -/
def L65 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,127,137,157,163,181,193,241,257,313,331,337,379,401,409,421,487,541,601,641,661,673,757,811,821,881,883,937,991,1009,1321,1361,1459,1471,1621,1801,1831,1861,2029,2053]

theorem L65_prime : ∀ q ∈ L65, q.Prime := by
  simp only [L65, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem L65_nodup : L65.Nodup := by decide

theorem L65_length : L65.length = 65 := rfl

theorem SF65_iff : ∀ p, p ∈ SF65 ↔ p ∈ L65 := by
  intro p; simp only [SF65, L65, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false]

/-- one chain step on suffixes of a list of distinct primes -/
theorem step (SC : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime) (hnd : L.Nodup) (i p : ℕ)
    (hp : L[i]? = some p) (cur t : Tr) (ht : NodeOK SC (L.drop (i + 1)) t)
    (hok : levelOKT p cur t SC = true) : NodeOK SC (L.drop i) cur := by
  have hi : i < L.length := by
    rcases Nat.lt_or_ge i L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hp; exact absurd hp (by simp)
  have hpi : L[i] = p := by rw [List.getElem?_eq_getElem hi] at hp; exact Option.some.inj hp
  have hd : L.drop i = p :: L.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, hpi]
  have hsub : ∀ q ∈ L.drop i, q ∈ L := fun q hq => List.mem_of_mem_drop hq
  rw [hd] at hsub ⊢
  exact levelT_sound SC p (L.drop (i + 1)) (fun q hq => hL q (hsub q hq))
    (hd ▸ hnd.sublist (List.drop_sublist i L)) cur t ht hok

end MSU
#print axioms MSU.step
#print axioms MSU.L65_prime
#print axioms MSU.SF65_iff
