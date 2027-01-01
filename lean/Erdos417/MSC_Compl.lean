import Erdos417.MSC_Fast
import Erdos417.MSU_ChainLem
/-! Completeness of a tagged totient tree from passed source checks (ZED-6-7 round 7). -/
namespace MSC
open Erdos417.BC

theorem tany_mono {P Q : Nat → Nat → Prop} (hPQ : ∀ k v, P k v → Q k v) : ∀ t : Tr, TAny P t → TAny Q t
  | .lf, h => h.elim
  | .nd l k v r, h => by
    rcases h with h | h | h
    · exact Or.inl (tany_mono hPQ l h)
    · exact Or.inr (Or.inl (hPQ k v h))
    · exact Or.inr (Or.inr (tany_mono hPQ r h))

theorem tany_node {P : Nat → Nat → Prop} : ∀ t : Tr, TAny P t →
    ∃ k v, P k v ∧ TAny (fun k' v' => k' = k ∧ v' = v) t
  | .lf, h => h.elim
  | .nd l k v r, h => by
    rcases h with h | h | h
    · obtain ⟨k', v', h1, h2⟩ := tany_node l h; exact ⟨k', v', h1, Or.inl h2⟩
    · exact ⟨k, v, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨k', v', h1, h2⟩ := tany_node r h; exact ⟨k', v', h1, Or.inr (Or.inr h2)⟩

/-- keys of a tree -/
def keys : Tr → List Nat
  | .lf => []
  | .nd l k _ r => keys l ++ k :: keys r

theorem mem_keys {P : Nat → Nat → Prop} {c : Nat} (hP : ∀ k v, P k v → k = c) : ∀ t : Tr, TAny P t → c ∈ keys t
  | .lf, h => h.elim
  | .nd l k v r, h => by
    simp only [keys, List.mem_append, List.mem_cons]
    rcases h with h | h | h
    · exact Or.inl (mem_keys hP l h)
    · exact Or.inr (Or.inl (hP k v h).symm)
    · exact Or.inr (Or.inr (mem_keys hP r h))

theorem CL_eq : CL = MSU.L65 := rfl

theorem CL_prime : ∀ q ∈ CL, q.Prime := MSU.L65_prime
theorem CL_nodup : CL.Nodup := MSU.L65_nodup

/-- completeness by induction on the prime prefix: every a > 0 whose primes lie in the first i primes of CL
    and with φ(a) ≤ X has φ(a) as a key of T with tag ≤ i -/
theorem compl_prefix (X : Nat) (T : Tr) (hall : allT1 (chk X T) T = true)
    (hone : TAny (fun k v => k = 1 ∧ v = 0) T) :
    ∀ i, i ≤ 65 → ∀ a, 0 < a → (∀ q, q.Prime → q ∣ a → q ∈ CL.take i) → a.totient ≤ X →
      TAny (fun k v => k = a.totient ∧ v ≤ i) T := by
  intro i
  induction i with
  | zero =>
    intro _ a ha hq _
    have ha1 : a = 1 := by
      by_contra hne
      obtain ⟨q, hqp, hqa⟩ := Nat.exists_prime_and_dvd hne
      have := hq q hqp hqa
      simp at this
    subst ha1
    exact tany_mono (fun k v h => ⟨by simp [h.1], by omega⟩) T hone
  | succ i ih =>
    intro hi a ha hq hX
    have hiL : i < CL.length := by rw [show CL.length = 65 from rfl]; omega
    set p := CL[i] with hpdef
    have hp : p.Prime := CL_prime p (List.getElem_mem _)
    set e := a.factorization p with he
    set b := a / p ^ e with hb
    have hab : p ^ e * b = a := Nat.ordProj_mul_ordCompl_eq_self a p
    have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hab; omega)
    have hcop : Nat.Coprime (p ^ e) b := (Nat.coprime_ordCompl hp ha.ne').pow_left e
    have htot : a.totient = (p ^ e).totient * b.totient := by
      rw [← hab]; exact Nat.totient_mul hcop
    have hbq : ∀ q, q.Prime → q ∣ b → q ∈ CL.take i := by
      intro q hqp hqb
      have hqa : q ∣ a := hqb.trans (Nat.ordCompl_dvd a p)
      have h1 := hq q hqp hqa
      have hne : q ≠ p := by
        intro heq
        rw [heq] at hqb
        have hcp : Nat.Coprime p b := Nat.coprime_ordCompl hp ha.ne'
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hqb)
      rw [List.take_add_one, List.getElem?_eq_getElem hiL] at h1
      simp only [List.mem_append, Option.toList_some, List.mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 hne
    have hpe1 : 1 ≤ (p ^ e).totient := Nat.totient_pos.mpr (Nat.pow_pos hp.pos)
    have hbX : b.totient ≤ X := by
      have : b.totient ≤ a.totient := by rw [htot]; exact Nat.le_mul_of_pos_left _ hpe1
      omega
    have IH := ih (by omega) b hbpos hbq hbX
    by_cases he0 : e = 0
    · have hba : b = a := by rw [← hab, he0]; simp
      rw [← hba]
      exact tany_mono (fun k v h => ⟨h.1, by omega⟩) T IH
    · obtain ⟨k, v, ⟨hk, hv⟩, hnode⟩ := tany_node T IH
      have hc := chk_spec (allT1_spec _ T hall k v hnode)
      have hcl := srcOK1_spec X T k v hc.1 hc.2.1 hc.2.2 i (by omega) hiL (e - 1)
      have hval : k * ((CL[i] - 1) * CL[i] ^ (e - 1)) = a.totient := by
        rw [htot, Nat.totient_prime_pow hp (Nat.pos_of_ne_zero he0), hk, ← hpdef]; ring
      rw [hval] at hcl
      exact hcl hX

/-- completeness for S65: every a > 0 with primes in SF65 and φ(a) ≤ X has φ(a) among the keys of T -/
theorem compl_S65 (X : Nat) (T : Tr) (hall : allT1 (chk X T) T = true)
    (hone : TAny (fun k v => k = 1 ∧ v = 0) T) :
    ∀ a, 0 < a → PrimesIn ↑MSU.SF65 a → a.totient ≤ X → a.totient ∈ (keys T).toFinset := by
  intro a ha hP hX
  have h := compl_prefix X T hall hone 65 le_rfl a ha (fun q hq hqa => by
    have := hP q hq hqa
    rw [Finset.mem_coe, MSU.SF65_iff] at this
    rw [show CL.take 65 = MSU.L65 from rfl]; exact this) hX
  rw [List.mem_toFinset]
  exact mem_keys (fun k v h => h.1) T h
end MSC
#print axioms MSC.compl_S65
