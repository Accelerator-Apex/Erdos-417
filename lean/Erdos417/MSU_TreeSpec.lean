set_option maxRecDepth 100000
inductive Tr where | lf | nd (l : Tr) (k v : Nat) (r : Tr)
/-- value of the largest key ≤ c on the search path, else dflt -/
noncomputable def flo (c : Nat) (t : Tr) (dflt : Nat) : Nat :=
  @Tr.rec (fun _ => Nat → Nat) (fun d => d)
    (fun _ k v _ ihl ihr => fun d => cond (Nat.ble k c) (ihr v) (ihl d)) t dflt
/-- Σ_e flo(x / f_e) / f_e over f_0 = 1, f_1 = p-1, f_{e+1} = p f_e while f ≤ x (fuel bounded) -/
noncomputable def rowSum (p x : Nat) (t : Tr) (dflt fuel : Nat) : Nat → Bool → Nat :=
  @Nat.rec (fun _ => Nat → Bool → Nat) (fun _ _ => 0)
    (fun _ ih => fun f first => cond (Nat.ble f x)
        (flo (x / f) t dflt / f + ih (cond first (p - 1) (f * p)) false) 0) fuel
noncomputable def allR (f : Nat → Nat → Bool) (l : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool) true (fun a _ ih => f a.1 a.2 && ih) l
noncomputable def levelOK (p : Nat) (cur : List (Nat × Nat)) (t : Tr) (dflt : Nat) : Bool :=
  allR (fun x v => Nat.ble v (rowSum p x t dflt 64 1 true)) cur

/-- every node satisfies P -/
def TAll (P : Nat → Nat → Prop) : Tr → Prop
  | .lf => True
  | .nd l k v r => TAll P l ∧ P k v ∧ TAll P r

theorem flo_nd (c : Nat) (l : Tr) (k v : Nat) (r : Tr) (d : Nat) :
    flo c (.nd l k v r) d = cond (Nat.ble k c) (flo c r v) (flo c l d) := rfl

/-- soundness of the floor lookup: the answer is `d` or the value of a node with key ≤ c -/
theorem flo_spec (R : Nat → Prop) (c : Nat) :
    ∀ (t : Tr) (d : Nat), R d → TAll (fun k v => k ≤ c → R v) t → R (flo c t d) := by
  intro t
  induction t with
  | lf => intro d hd _; exact hd
  | nd l k v r ihl ihr =>
    intro d hd ht
    rw [flo_nd]
    obtain ⟨hl, hkv, hr⟩ := ht
    cases h : Nat.ble k c with
    | true => exact ihr v (hkv (Nat.le_of_ble_eq_true h)) hr
    | false => exact ihl d hd hl

theorem allR_spec (f : Nat → Nat → Bool) (l : List (Nat × Nat)) (h : allR f l = true) :
    ∀ x ∈ l, f x.1 x.2 = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    have h' : (f a.1 a.2 && allR f t) = true := h
    rw [Bool.and_eq_true] at h'
    cases hx with
    | head => exact h'.1
    | tail _ hx => exact ih h'.2 x hx

/-- one row of a passed level: v ≤ rowSum -/
theorem levelOK_spec (p : Nat) (cur : List (Nat × Nat)) (t : Tr) (dflt : Nat)
    (h : levelOK p cur t dflt = true) :
    ∀ x ∈ cur, x.2 ≤ rowSum p x.1 t dflt 64 1 true := by
  intro x hx
  exact Nat.le_of_ble_eq_true (allR_spec _ cur h x hx)

#print axioms flo_spec
#print axioms levelOK_spec
