import Erdos417.BoundCertW_ChkCore

/-! Row-list driver for the core checker (helper EV-9D9, round 4, 26 Dec 2026): plain structural
recursion (as in ZED-6-7's `allSp`), and the lemma that `allOk = true` gives `ok` on every row. -/

namespace Erdos417Chk

def allOk (SC J nb : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int) :
    List TRow → Bool
  | [] => true
  | r :: t => r.ok SC J nb lamZ betaZ thrZ && allOk SC J nb lamZ betaZ thrZ t

theorem allOk_mem {SC J nb : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {thrZ : Nat → Int} : ∀ {l : List TRow}, allOk SC J nb lamZ betaZ thrZ l = true →
    ∀ r ∈ l, r.ok SC J nb lamZ betaZ thrZ = true
  | [], _, r, hr => absurd hr (List.not_mem_nil)
  | x :: t, h, r, hr => by
    simp only [allOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with e | e
    · rw [e]; exact h.1
    · exact allOk_mem h.2 r e

end Erdos417Chk

#print axioms Erdos417Chk.allOk_mem
