import Erdos417.MSU_TreeSpec
/-! Tree-form level check (core only): every node of `cur` passes the row check against `t`. -/
noncomputable def allT (f : Nat → Nat → Bool) (t : Tr) : Bool :=
  @Tr.rec (fun _ => Bool) true (fun _ k v _ il ir => il && f k v && ir) t
noncomputable def levelOKT (p : Nat) (cur t : Tr) (dflt : Nat) : Bool :=
  allT (fun x v => Nat.ble v (rowSum p x t dflt 64 1 true)) cur
theorem allT_spec (f : Nat → Nat → Bool) : ∀ t : Tr, allT f t = true → TAll (fun k v => f k v = true) t
  | .lf, _ => trivial
  | .nd l k v r, h => by
    have h' : ((allT f l && f k v) && allT f r) = true := h
    simp only [Bool.and_eq_true] at h'
    exact ⟨allT_spec f l h'.1.1, h'.1.2, allT_spec f r h'.2⟩
#print axioms allT_spec
