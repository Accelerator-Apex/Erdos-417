import Erdos417.MSC_Def
/-! Fast completeness checker (ZED-6-7 round 7), core only: Bool.rec form, floor-style exact lookup. -/
set_option maxRecDepth 100000
namespace MSC
/-- floor-style lookup carrying the last node with key ≤ c; answer = its value if its key is c, else 1000 -/
noncomputable def lookF (c : Nat) (t : Tr) : Nat → Nat → Nat :=
  @Tr.rec (fun _ => Nat → Nat → Nat) (fun ck cv => @Bool.rec (fun _ => Nat) 1000 cv (Nat.beq ck c))
    (fun _ k v _ ihl ihr => fun ck cv => @Bool.rec (fun _ => Nat) (ihl ck cv) (ihr k v) (Nat.ble k c)) t
noncomputable def look1 (c : Nat) (t : Tr) : Nat := lookF c t 0 1000
noncomputable def eLoop1 (X x p j : Nat) (T : Tr) (fuel : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun f => Nat.blt X (Nat.mul x f))
    (fun _ ih => fun f => @Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) false (ih (Nat.mul f p)) (Nat.ble (look1 (Nat.mul x f) T) (Nat.succ j))) (Nat.ble (Nat.mul x f) X)) fuel
noncomputable def pLoop1 (X x : Nat) (T : Tr) (L : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun _ => true)
    (fun p _ ih => fun j => @Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) false (ih (Nat.succ j)) (eLoop1 X x p j T 64 (Nat.sub p 1))) (Nat.ble (Nat.mul x (Nat.sub p 1)) X)) L
noncomputable def srcOK1 (X : Nat) (T : Tr) (x v : Nat) : Bool := pLoop1 X x T (sufAt v) v
noncomputable def allT1 (f : Nat → Nat → Bool) (t : Tr) : Bool :=
  @Tr.rec (fun _ => Bool) true (fun _ k v _ il ir => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false ir (f k v)) il) t

theorem allT1_nd (f : Nat → Nat → Bool) (l r : Tr) (k v : Nat) :
    allT1 f (Tr.nd l k v r) = ((allT1 f l && f k v) && allT1 f r) := by
  show @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (allT1 f r) (f k v)) (allT1 f l) = _
  cases allT1 f l <;> cases f k v <;> rfl

theorem allT1_spec (f : Nat → Nat → Bool) : ∀ t : Tr, allT1 f t = true →
    ∀ k v, TAny (fun k' v' => k' = k ∧ v' = v) t → f k v = true
  | .lf, _, _, _, h => h.elim
  | .nd l k' v' r, h, k, v, hk => by
    rw [allT1_nd] at h
    simp only [Bool.and_eq_true] at h
    rcases hk with hk | ⟨rfl, rfl⟩ | hk
    · exact allT1_spec f l h.1.1 k v hk
    · exact h.1.2
    · exact allT1_spec f r h.2 k v hk

theorem lookF_spec (c : Nat) : ∀ (t : Tr) (ck cv n : Nat), lookF c t ck cv = n → n ≠ 1000 →
    (ck = c ∧ cv = n) ∨ TAny (fun k v => k = c ∧ v = n) t
  | .lf, ck, cv, n, h, hn => by
    left
    have h' : @Bool.rec (fun _ => Nat) 1000 cv (Nat.beq ck c) = n := h
    cases hb : Nat.beq ck c with
    | false => rw [hb] at h'; exact absurd h'.symm hn
    | true => rw [hb] at h'; exact ⟨Nat.eq_of_beq_eq_true hb, h'⟩
  | .nd l k v r, ck, cv, n, h, hn => by
    have h' : @Bool.rec (fun _ => Nat) (lookF c l ck cv) (lookF c r k v) (Nat.ble k c) = n := h
    cases hb : Nat.ble k c with
    | false =>
      rw [hb] at h'
      rcases lookF_spec c l ck cv n h' hn with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    | true =>
      rw [hb] at h'
      rcases lookF_spec c r k v n h' hn with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))

theorem look1_spec (c : Nat) (t : Tr) (n : Nat) (h : look1 c t = n) (hn : n ≠ 1000) (hc : c ≠ 0) :
    TAny (fun k v => k = c ∧ v = n) t := by
  rcases lookF_spec c t 0 1000 n h hn with h1 | h1
  · exact absurd h1.1.symm hc
  · exact h1

theorem eLoop1_spec (X x p j : Nat) (T : Tr) (hp : 1 ≤ p) : ∀ (fuel f : Nat), eLoop1 X x p j T fuel f = true →
    ∀ i, x * (f * p ^ i) ≤ X → look1 (x * (f * p ^ i)) T ≤ j + 1
  | 0, f, h, i, hi => by
    have h' : Nat.blt X (x * f) = true := h
    have h1 : X + 1 ≤ x * f := Nat.le_of_ble_eq_true h'
    have h2 : x * f ≤ x * (f * p ^ i) :=
      Nat.mul_le_mul_left x (Nat.le_mul_of_pos_right f (Nat.pow_pos (n := i) hp))
    omega
  | fuel + 1, f, h, i, hi => by
    have h' : @Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) false (eLoop1 X x p j T fuel (f * p))
      (Nat.ble (look1 (x * f) T) (j + 1))) (Nat.ble (x * f) X) = true := h
    cases hb : Nat.ble (x * f) X with
    | false =>
      have h1 : ¬ x * f ≤ X := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hb; cases hb
      have h2 : x * f ≤ x * (f * p ^ i) :=
        Nat.mul_le_mul_left x (Nat.le_mul_of_pos_right f (Nat.pow_pos (n := i) hp))
      omega
    | true =>
      rw [hb] at h'
      cases hl : Nat.ble (look1 (x * f) T) (j + 1) with
      | false => rw [hl] at h'; cases h'
      | true =>
        rw [hl] at h'
        cases i with
        | zero => simpa using Nat.le_of_ble_eq_true hl
        | succ i =>
          have := eLoop1_spec X x p j T hp fuel (f * p) h' i
          have e : f * p ^ (i + 1) = (f * p) * p ^ i := by
            rw [Nat.pow_succ, Nat.mul_comm (p ^ i) p, Nat.mul_assoc]
          rw [e] at hi ⊢; exact this hi

theorem pLoop1_spec (X x : Nat) (T : Tr) : ∀ (L : List Nat), L.Pairwise (· ≤ ·) → (∀ q ∈ L, 1 ≤ q) →
    ∀ (j : Nat), pLoop1 X x T L j = true →
    ∀ (i : Nat) (h : i < L.length), x * (L[i] - 1) ≤ X → eLoop1 X x L[i] (j + i) T 64 (L[i] - 1) = true
  | [], _, _, j, _, i, h, _ => absurd h (Nat.not_lt_zero _)
  | p :: L, hs, h1, j, h, i, hi, hx => by
    have h' : @Bool.rec (fun _ => Bool) true (@Bool.rec (fun _ => Bool) false (pLoop1 X x T L (j + 1))
      (eLoop1 X x p j T 64 (p - 1))) (Nat.ble (x * (p - 1)) X) = true := h
    have hs' := List.pairwise_cons.mp hs
    cases hb : Nat.ble (x * (p - 1)) X with
    | false =>
      exfalso
      have hn : ¬ x * (p - 1) ≤ X := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hb; cases hb
      have hpq : p ≤ (p :: L)[i] := by
        cases i with
        | zero => exact Nat.le_refl _
        | succ i => exact hs'.1 _ (List.getElem_mem _)
      have : x * (p - 1) ≤ x * ((p :: L)[i] - 1) := Nat.mul_le_mul_left x (by omega)
      omega
    | true =>
      rw [hb] at h'
      cases he : eLoop1 X x p j T 64 (p - 1) with
      | false => rw [he] at h'; cases h'
      | true =>
        rw [he] at h'
        cases i with
        | zero => simpa using he
        | succ i =>
          have := pLoop1_spec X x T L hs'.2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (j + 1) h' i
            (by simpa using hi) (by simpa using hx)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- the closure fact delivered by a passed source check -/
theorem srcOK1_spec (X : Nat) (T : Tr) (x v : Nat) (hv : v < 66) (hx : 0 < x) (h : srcOK1 X T x v = true) :
    ∀ j, v ≤ j → (hj : j < CL.length) → ∀ i, x * ((CL[j] - 1) * CL[j] ^ i) ≤ X →
      TAny (fun k w => k = x * ((CL[j] - 1) * CL[j] ^ i) ∧ w ≤ j + 1) T := by
  intro j hvj hj i hi
  have hs : sufAt v = CL.drop v := sufAt_eq v hv
  unfold srcOK1 at h; rw [hs] at h
  have hsort : (CL.drop v).Pairwise (· ≤ ·) := List.Pairwise.sublist (List.drop_sublist _ _) CL_sorted
  have hpos : ∀ q ∈ CL.drop v, 1 ≤ q := fun q hq => CL_pos q (List.mem_of_mem_drop hq)
  have hlen : j - v < (CL.drop v).length := by simp; omega
  have hget : (CL.drop v)[j - v] = CL[j] := by simp; congr 1; omega
  have hp1 : 1 ≤ CL[j] := CL_pos _ (List.getElem_mem _)
  have hx1 : x * (CL[j] - 1) ≤ X := by
    have : x * (CL[j] - 1) ≤ x * ((CL[j] - 1) * CL[j] ^ i) :=
      Nat.mul_le_mul_left x (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := i) (by omega)))
    omega
  have hE := pLoop1_spec X x T (CL.drop v) hsort hpos v h (j - v) hlen (by rw [hget]; exact hx1)
  rw [hget, show v + (j - v) = j by omega] at hE
  have hL := eLoop1_spec X x CL[j] j T hp1 64 (CL[j] - 1) hE i hi
  have hc : x * ((CL[j] - 1) * CL[j] ^ i) ≠ 0 := by
    have hq : 2 ≤ CL[j] := by
      have : ∀ q ∈ CL, 2 ≤ q := by decide
      exact this _ (List.getElem_mem _)
    exact Nat.ne_of_gt (Nat.mul_pos hx (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
  have hCL : CL.length = 65 := rfl
  have := look1_spec _ T _ rfl (by omega) hc
  revert this
  generalize look1 (x * ((CL[j] - 1) * CL[j] ^ i)) T = n at hL ⊢
  intro this
  -- weaken value equality to ≤
  have mono : ∀ t : Tr, TAny (fun k w => k = x * ((CL[j] - 1) * CL[j] ^ i) ∧ w = n) t →
      TAny (fun k w => k = x * ((CL[j] - 1) * CL[j] ^ i) ∧ w ≤ j + 1) t := by
    intro t; induction t with
    | lf => intro h; exact h.elim
    | nd l k w r ihl ihr =>
      intro h; rcases h with h | h | h
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inl ⟨h.1, h.2 ▸ hL⟩)
      · exact Or.inr (Or.inr (ihr h))
  exact mono T this
/-- the full per-node check: tag < 66, key > 0, and the closure check -/
noncomputable def chk (X : Nat) (T : Tr) (k v : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (srcOK1 X T k v) (Nat.blt 0 k)) (Nat.blt v 66)

theorem chk_spec {X : Nat} {T : Tr} {k v : Nat} (h : chk X T k v = true) :
    v < 66 ∧ 0 < k ∧ srcOK1 X T k v = true := by
  unfold chk at h
  cases h1 : Nat.blt v 66 <;> rw [h1] at h
  · cases h
  · cases h2 : Nat.blt 0 k <;> rw [h2] at h
    · cases h
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, h⟩

/-- navigate a tree: false = left, true = right -/
def subT : Tr → List Bool → Tr
  | t, [] => t
  | .lf, _ :: _ => .lf
  | .nd l _ _ _, false :: p => subT l p
  | .nd _ _ _ r, true :: p => subT r p

/-- the check of the root node only -/
noncomputable def rootOK (f : Nat → Nat → Bool) : Tr → Bool
  | .lf => true
  | .nd _ k v _ => f k v

theorem subT_nil (t : Tr) : subT t [] = t := by cases t <;> rfl

theorem subT_append : ∀ (t : Tr) (p q : List Bool), subT t (p ++ q) = subT (subT t p) q
  | t, [], q => by simp [subT_nil]
  | .lf, _ :: p, q => by cases q <;> simp [subT] <;> (induction p <;> simp_all [subT])
  | .nd l _ _ _, false :: p, q => by simp [subT, subT_append l p q]
  | .nd _ _ _ r, true :: p, q => by simp [subT, subT_append r p q]

/-- split step: the check of subT t p follows from its two children and its root -/
theorem split_ok (f : Nat → Nat → Bool) (t : Tr) (p : List Bool)
    (hl : allT1 f (subT t (p ++ [false])) = true) (hr : rootOK f (subT t p) = true)
    (hrr : allT1 f (subT t (p ++ [true])) = true) : allT1 f (subT t p) = true := by
  rw [subT_append] at hl hrr
  generalize subT t p = s at hl hr hrr
  cases s with
  | lf => rfl
  | nd l k v r =>
    rw [allT1_nd]; simp only [subT, subT_nil, rootOK] at hl hr hrr
    simp [hl, hr, hrr]

end MSC
#print axioms MSC.allT1_spec
#print axioms MSC.split_ok
#print axioms MSC.srcOK1_spec
