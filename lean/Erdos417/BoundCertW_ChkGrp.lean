import Erdos417.BoundCertW_ChkEnv2

/-!
# Grouped per-row check (helper EV-9D9, round 5, 26 Dec 2026). Core Lean only.

Rows are grouped by `(bk, ML, idx)`. A group carries four folded constants
`KP ≥ PRE(j',idx) − 2λ_j − 2β_{bk,j}`, `KS ≥ SUF(j',idx) − 2λ_j − 2β_{bk,j}` (`j ∈ [max(ML,1), J]`)
and `KP0 ≥ PRE(min 1 J, idx) − 2λ_0`, `KS0 ≥ SUF(min 1 J, idx) − 2λ_0` (used when `ML = 0`),
checked once against the global tables (`grpOk`). A row then costs two products and at most four
comparisons with literal constants, no table lookup (`rowG`). `typeRowOkE_of_grp`: group check and
row check give `typeRowOkE`, hence `typeRowOk` by `typeRowOk_of_E`.
-/

namespace Erdos417Chk.V2
open Erdos417Chk

def grpOk (J nE : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (PRE SUF : Nat → Nat → Int)
    (bk ML idx : Nat) (KP KS KP0 KS0 : Int) : Bool :=
  decide (idx < nE) && (List.range (J + 1)).all fun j => decide (j < ML) ||
    (if j = 0 then
      decide (PRE (min (j + 1) J) idx - 2 * lamZ j ≤ KP0) &&
      decide (SUF (min (j + 1) J) idx - 2 * lamZ j ≤ KS0)
    else
      decide (PRE (min (j + 1) J) idx - 2 * lamZ j - 2 * betaZ bk j ≤ KP) &&
      decide (SUF (min (j + 1) J) idx - 2 * lamZ j - 2 * betaZ bk j ≤ KS))

def rowG (SC ML : Nat) (KP KS KP0 KS0 : Int) (d a a2 : Nat) (lossUp tUp cov : Int) : Bool :=
  decide (0 < a) && decide (0 < a2) &&
  decide ((SC : Int) * ((a : Int) - (d : Int)) ≤ lossUp * (a : Int)) &&
  decide ((SC : Int) * ((a2 : Int) - 2 * (d : Int)) ≤ tUp * (a2 : Int)) &&
  decide (KP ≤ 2 * cov) && decide (tUp + KS ≤ 2 * cov) &&
  (decide (0 < ML) || (decide (KP0 + 2 * lossUp ≤ 2 * cov) && decide (tUp + KS0 + 2 * lossUp ≤ 2 * cov)))

theorem typeRowOkE_of_grp {SC J nE : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {PRE SUF : Nat → Nat → Int} {bk ML idx : Nat} {KP KS KP0 KS0 : Int}
    {d a a2 : Nat} {lossUp tUp cov : Int}
    (hg : grpOk J nE lamZ betaZ PRE SUF bk ML idx KP KS KP0 KS0 = true)
    (hr : rowG SC ML KP KS KP0 KS0 d a a2 lossUp tUp cov = true) :
    typeRowOkE SC J nE lamZ betaZ PRE SUF d a a2 bk ML idx lossUp tUp cov = true := by
  simp only [grpOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hg
  simp only [rowG, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hr
  obtain ⟨hidx, hj⟩ := hg
  obtain ⟨⟨⟨⟨⟨⟨ha, ha2⟩, hl⟩, ht⟩, hKP⟩, hKS⟩, h0⟩ := hr
  simp only [typeRowOkE, layerOkE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨ha, ha2⟩, hidx⟩, hl⟩, ht⟩, fun j hjJ => ?_⟩
  by_cases hlt : j < ML
  · exact Or.inl hlt
  · right
    rcases hj j hjJ with h | hj'
    · exact absurd h hlt
    generalize PRE (min (j + 1) J) idx = P at hj' ⊢
    generalize SUF (min (j + 1) J) idx = Sf at hj' ⊢
    generalize lamZ j = lj at hj' ⊢
    generalize betaZ bk j = bj at hj' ⊢
    by_cases hj0 : j = 0
    · subst hj0
      have hML : ML = 0 := by omega
      simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at hj'
      rcases h0 with hM | ⟨h1, h2⟩
      · omega
      · simp only [if_true, Nat.lt_irrefl, Nat.not_succ_le_zero, if_false]
        constructor <;> omega
    · simp only [hj0, if_false, Bool.and_eq_true, decide_eq_true_eq] at hj'
      have h1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      simp only [hj0, if_false, h1, if_true]
      constructor <;> omega

structure GR where
  d : Nat
  a : Nat
  a2 : Nat
  lossUp : Int
  tUp : Int
  cov : Int

structure Grp where
  bk : Nat
  ML : Nat
  idx : Nat
  KP : Int
  KS : Int
  KP0 : Int
  KS0 : Int
  rows : List GR

def rowsGOk (SC ML : Nat) (KP KS KP0 KS0 : Int) : List GR → Bool
  | [] => true
  | r :: rs => rowG SC ML KP KS KP0 KS0 r.d r.a r.a2 r.lossUp r.tUp r.cov &&
      rowsGOk SC ML KP KS KP0 KS0 rs

def grpsOk (SC J nE : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (PRE SUF : Nat → Nat → Int) :
    List Grp → Bool
  | [] => true
  | g :: gs => (grpOk J nE lamZ betaZ PRE SUF g.bk g.ML g.idx g.KP g.KS g.KP0 g.KS0 &&
      rowsGOk SC g.ML g.KP g.KS g.KP0 g.KS0 g.rows) && grpsOk SC J nE lamZ betaZ PRE SUF gs

theorem rowsGOk_mem {SC ML : Nat} {KP KS KP0 KS0 : Int} {rs : List GR}
    (h : rowsGOk SC ML KP KS KP0 KS0 rs = true) {r : GR} (hr : r ∈ rs) :
    rowG SC ML KP KS KP0 KS0 r.d r.a r.a2 r.lossUp r.tUp r.cov = true := by
  induction rs with
  | nil => simp at hr
  | cons x xs ih =>
    simp only [rowsGOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with e | e
    · subst e; exact h.1
    · exact ih h.2 e

/-- **every row of every group passes `typeRowOkE`** -/
theorem grpsOk_mem {SC J nE : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {PRE SUF : Nat → Nat → Int} {gs : List Grp}
    (h : grpsOk SC J nE lamZ betaZ PRE SUF gs = true) {g : Grp} (hg : g ∈ gs) {r : GR}
    (hr : r ∈ g.rows) :
    typeRowOkE SC J nE lamZ betaZ PRE SUF r.d r.a r.a2 g.bk g.ML g.idx r.lossUp r.tUp r.cov = true := by
  induction gs with
  | nil => simp at hg
  | cons x xs ih =>
    simp only [grpsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with e | e
    · subst e; exact typeRowOkE_of_grp h.1.1 (rowsGOk_mem h.1.2 hr)
    · exact ih h.2 e

end Erdos417Chk.V2

#print axioms Erdos417Chk.V2.typeRowOkE_of_grp
#print axioms Erdos417Chk.V2.grpsOk_mem
