import Erdos417.BoundCertW_ChkGrp

/-!
# Nat-only per-row check (helper EV-9D9, round 5, 26 Dec 2026). Core Lean only.

The kernel evaluates `Int` comparisons through constructor matches, but `Nat.ble`/`Nat.mul` by GMP.
`rowGN` is `rowG` with every per-row value a `Nat`: the coverage is stored shifted, `cv = cov + OFF`,
and the four group constants are `Nat`s `KPn` with `KP = KPn − 2·OFF` (group check `grpOk` on the
shifted `Int` values, once per group). `rowG_of_rowGN` and `typeRowOkE_of_grpN` give `typeRowOkE`
with `lossUp = lu`, `tUp = tu`, `cov = cv − OFF`.
-/

namespace Erdos417Chk.V2
open Erdos417Chk

def rowGN (SC ML KPn KSn KP0n KS0n d a a2 lu tu cv : Nat) : Bool :=
  decide (0 < a) && decide (0 < a2) &&
  decide (SC * a ≤ lu * a + SC * d) && decide (SC * a2 ≤ tu * a2 + 2 * SC * d) &&
  decide (KPn ≤ 2 * cv) && decide (tu + KSn ≤ 2 * cv) &&
  (decide (0 < ML) || (decide (KP0n + 2 * lu ≤ 2 * cv) && decide (tu + KS0n + 2 * lu ≤ 2 * cv)))

theorem rowG_of_rowGN {SC ML KPn KSn KP0n KS0n d a a2 lu tu cv OFF : Nat}
    (h : rowGN SC ML KPn KSn KP0n KS0n d a a2 lu tu cv = true) :
    rowG SC ML ((KPn : Int) - 2 * OFF) ((KSn : Int) - 2 * OFF) ((KP0n : Int) - 2 * OFF)
      ((KS0n : Int) - 2 * OFF) d a a2 (lu : Int) (tu : Int) ((cv : Int) - OFF) = true := by
  simp only [rowGN, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, ha2⟩, hl⟩, ht⟩, hKP⟩, hKS⟩, h0⟩ := h
  simp only [rowG, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  have hl' : ((SC * a : Nat) : Int) ≤ ((lu * a + SC * d : Nat) : Int) := Int.ofNat_le.mpr hl
  have ht' : ((SC * a2 : Nat) : Int) ≤ ((tu * a2 + 2 * SC * d : Nat) : Int) := Int.ofNat_le.mpr ht
  simp only [Int.natCast_mul, Int.natCast_add] at hl' ht'
  have e1 : (SC : Int) * ((a : Int) - (d : Int)) = (SC : Int) * a - (SC : Int) * d := Int.mul_sub _ _ _
  have e2 : (SC : Int) * ((a2 : Int) - 2 * (d : Int)) = (SC : Int) * a2 - 2 * ((SC : Int) * d) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have e3 : ((2 : Nat) : Int) * (SC : Int) * (d : Int) = 2 * ((SC : Int) * d) := by
    rw [Int.mul_assoc]; rfl
  rw [e3] at ht'
  refine ⟨⟨⟨⟨⟨⟨ha, ha2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [e1]; omega
  · rw [e2]; omega
  · omega
  · omega
  · rcases h0 with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, by omega⟩

theorem typeRowOkE_of_grpN {SC J nE : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {PRE SUF : Nat → Nat → Int} {bk ML idx KPn KSn KP0n KS0n OFF d a a2 lu tu cv : Nat}
    (hg : grpOk J nE lamZ betaZ PRE SUF bk ML idx ((KPn : Int) - 2 * OFF) ((KSn : Int) - 2 * OFF)
      ((KP0n : Int) - 2 * OFF) ((KS0n : Int) - 2 * OFF) = true)
    (hr : rowGN SC ML KPn KSn KP0n KS0n d a a2 lu tu cv = true) :
    typeRowOkE SC J nE lamZ betaZ PRE SUF d a a2 bk ML idx (lu : Int) (tu : Int)
      ((cv : Int) - OFF) = true :=
  typeRowOkE_of_grp hg (rowG_of_rowGN hr)

structure GRN where
  d : Nat
  a : Nat
  a2 : Nat
  lu : Nat
  tu : Nat
  cv : Nat

structure GrpN where
  bk : Nat
  ML : Nat
  idx : Nat
  KPn : Nat
  KSn : Nat
  KP0n : Nat
  KS0n : Nat
  rows : List GRN

def rowsGNOk (SC ML KPn KSn KP0n KS0n : Nat) : List GRN → Bool
  | [] => true
  | r :: rs => rowGN SC ML KPn KSn KP0n KS0n r.d r.a r.a2 r.lu r.tu r.cv &&
      rowsGNOk SC ML KPn KSn KP0n KS0n rs

def grpsNOk (SC J nE OFF : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int)
    (PRE SUF : Nat → Nat → Int) : List GrpN → Bool
  | [] => true
  | g :: gs => (grpOk J nE lamZ betaZ PRE SUF g.bk g.ML g.idx ((g.KPn : Int) - 2 * OFF)
      ((g.KSn : Int) - 2 * OFF) ((g.KP0n : Int) - 2 * OFF) ((g.KS0n : Int) - 2 * OFF) &&
      rowsGNOk SC g.ML g.KPn g.KSn g.KP0n g.KS0n g.rows) && grpsNOk SC J nE OFF lamZ betaZ PRE SUF gs

theorem rowsGNOk_mem {SC ML KPn KSn KP0n KS0n : Nat} {rs : List GRN}
    (h : rowsGNOk SC ML KPn KSn KP0n KS0n rs = true) {r : GRN} (hr : r ∈ rs) :
    rowGN SC ML KPn KSn KP0n KS0n r.d r.a r.a2 r.lu r.tu r.cv = true := by
  induction rs with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [rowsGNOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with e | e
    · subst e; exact h.1
    · exact ih h.2 e

/-- **every row of every Nat group passes `typeRowOkE`** (with `cov = cv − OFF`) -/
theorem grpsNOk_mem {SC J nE OFF : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {PRE SUF : Nat → Nat → Int} {gs : List GrpN}
    (h : grpsNOk SC J nE OFF lamZ betaZ PRE SUF gs = true) {g : GrpN} (hg : g ∈ gs) {r : GRN}
    (hr : r ∈ g.rows) :
    typeRowOkE SC J nE lamZ betaZ PRE SUF r.d r.a r.a2 g.bk g.ML g.idx (r.lu : Int) (r.tu : Int)
      ((r.cv : Int) - OFF) = true := by
  induction gs with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [grpsNOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with e | e
    · subst e; exact typeRowOkE_of_grpN h.1.1 (rowsGNOk_mem h.1.2 hr)
    · exact ih h.2 e

end Erdos417Chk.V2

#print axioms Erdos417Chk.V2.rowG_of_rowGN
#print axioms Erdos417Chk.V2.grpsNOk_mem
