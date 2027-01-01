import Erdos417.BoundCertW_ChkEnv

/-!
# Envelope form v2: split by cost thresholds `thE i` (any order of classes) (helper EV-9D9, round 4, 26 Dec 2026)

Per layer only two comparisons: with a row index `idx` (data, any value `≤ nb + 1`) and global
tables `PRE j' i ≥ thr_b + β_{b,j'}` (`b < i`), `SUF j' i ≥ β_{b,j'}` (`b ≥ i`), checked once by
`envOk`, `PRE j' idx ≤ R` and `tUp + SUF j' idx ≤ R` give `min(thr_b, tUp) + β_{b,j'} ≤ R` for
every bucket `b`. `typeRowOk_of_E` turns the fast check into `typeRowOk` (core Lean, no Mathlib).
-/

namespace Erdos417Chk.V2
open Erdos417Chk

def envOk (J nb nE : Nat) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int) (thE : Nat → Int)
    (PRE SUF : Nat → Nat → Int) : Bool :=
  (List.range (J + 1)).all fun jp => (List.range nE).all fun i =>
    (List.range (nb + 1)).all fun b =>
      (decide (thE i < thrZ b) || decide (thrZ b + betaZ b jp ≤ PRE jp i)) &&
      (decide (thrZ b ≤ thE i) || decide (betaZ b jp ≤ SUF jp i))

def layerOkE (J : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (PRE SUF : Nat → Nat → Int)
    (bk idx : Nat) (lossUp tUp cov : Int) (j : Nat) : Bool :=
  decide (PRE (min (j + 1) J) idx ≤
      2 * (cov + lamZ j - (if j = 0 then lossUp else 0) + (if 1 ≤ j then betaZ bk j else 0))) &&
  decide (tUp + SUF (min (j + 1) J) idx ≤
      2 * (cov + lamZ j - (if j = 0 then lossUp else 0) + (if 1 ≤ j then betaZ bk j else 0)))

def typeRowOkE (SC J nE : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int)
    (PRE SUF : Nat → Nat → Int)
    (d a a2 bk ML idx : Nat) (lossUp tUp cov : Int) : Bool :=
  decide (0 < a) && decide (0 < a2) && decide (idx < nE) &&
  decide ((SC : Int) * ((a : Int) - (d : Int)) ≤ lossUp * (a : Int)) &&
  decide ((SC : Int) * ((a2 : Int) - 2 * (d : Int)) ≤ tUp * (a2 : Int)) &&
  (List.range (J + 1)).all fun j => decide (j < ML) || layerOkE J lamZ betaZ PRE SUF bk idx lossUp tUp cov j

theorem layerOk_of_E {J nb : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int} {thrZ : Nat → Int}
    {PRE SUF : Nat → Nat → Int} {bk idx : Nat} {lossUp tUp cov : Int} {j : Nat}
    {nE : Nat} {thE : Nat → Int}
    (henv : envOk J nb nE betaZ thrZ thE PRE SUF = true) (hidx : idx < nE) (_hjJ : j < J + 1)
    (h : layerOkE J lamZ betaZ PRE SUF bk idx lossUp tUp cov j = true) :
    layerOk J nb lamZ betaZ thrZ bk lossUp tUp cov j = true := by
  simp only [layerOkE, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [envOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at henv
  simp only [layerOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro b hb
  have hjp : min (j + 1) J < J + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
  obtain ⟨h1, h2⟩ := henv _ hjp idx hidx b hb
  rcases Int.lt_or_le (thE idx) (thrZ b) with hlt | hge
  · rcases h2 with h2 | h2
    · exact absurd h2 (Int.not_le.mpr hlt)
    · exact Int.le_trans (Int.add_le_add (Int.min_le_right _ _) h2) h.2
  · rcases h1 with h1 | h1
    · exact absurd h1 (Int.not_lt.mpr hge)
    · exact Int.le_trans (Int.add_le_add_right (Int.min_le_left _ _) _) (Int.le_trans h1 h.1)

theorem typeRowOk_of_E {SC J nb nE : Nat} {thE : Nat → Int} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {thrZ : Nat → Int} {PRE SUF : Nat → Nat → Int} {d a a2 bk ML idx : Nat} {lossUp tUp cov : Int}
    (henv : envOk J nb nE betaZ thrZ thE PRE SUF = true)
    (h : typeRowOkE SC J nE lamZ betaZ PRE SUF d a a2 bk ML idx lossUp tUp cov = true) :
    typeRowOk SC J nb lamZ betaZ thrZ d a a2 bk ML lossUp tUp cov = true := by
  simp only [typeRowOkE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, ha2⟩, hidx⟩, hl⟩, ht⟩, hj⟩ := h
  simp only [typeRowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨⟨⟨⟨ha, ha2⟩, hl⟩, ht⟩, fun j hjJ => ?_⟩
  rcases hj j hjJ with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (layerOk_of_E henv hidx hjJ h0)

def allOkE (SC J nE : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int)
    (PRE SUF : Nat → Nat → Int) : List ERow → Bool
  | [] => true
  | r :: t => typeRowOkE SC J nE lamZ betaZ PRE SUF r.d r.a r.a2 r.bk r.ML r.idx r.lossUp r.tUp r.cov
      && allOkE SC J nE lamZ betaZ PRE SUF t

theorem allOkE_mem {SC J nb nE : Nat} {lamZ : Nat → Int} {betaZ : Nat → Nat → Int}
    {thrZ : Nat → Int} {thE : Nat → Int}
    {PRE SUF : Nat → Nat → Int} (henv : envOk J nb nE betaZ thrZ thE PRE SUF = true) :
    ∀ {l : List ERow}, allOkE SC J nE lamZ betaZ PRE SUF l = true → ∀ r ∈ l,
      typeRowOk SC J nb lamZ betaZ thrZ r.d r.a r.a2 r.bk r.ML r.lossUp r.tUp r.cov = true
  | [], _, r, hr => absurd hr (List.not_mem_nil)
  | x :: t, h, r, hr => by
    simp only [allOkE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with e | e
    · rw [e]; exact typeRowOk_of_E henv h.1
    · exact allOkE_mem henv h.2 r e

end Erdos417Chk.V2

#print axioms Erdos417Chk.V2.layerOk_of_E
#print axioms Erdos417Chk.V2.typeRowOk_of_E
#print axioms Erdos417Chk.V2.allOkE_mem
