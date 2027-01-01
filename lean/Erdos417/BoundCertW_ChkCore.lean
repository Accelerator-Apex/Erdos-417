/-!
# Core-only integer checker for the per-type and sigma rows (helper EV-9D9, round 4, 26 Dec 2026)

No Mathlib: the definitions here are evaluated by the kernel (`decide +kernel`) on chunks of rows.
All values are integers at scale `SC` (a real `x` is `X / SC`).

* `typeRowOk SC J nb lamZ betaZ thrZ d a a2 bk ML lossUp tUp cov`: checks
  `0 < a`, `0 < a2`, `SC (a − d) ≤ lossUp · a`, `SC (a2 − 2d) ≤ tUp · a2` and, for every layer
  `j ∈ [ML, J]` and every bucket `b ≤ nb`,
  `min(thrZ b, tUp) + betaZ b (min(j+1, J)) ≤ 2 (cov + lamZ j − [j=0] lossUp + [j≥1] betaZ bk j)`.
* `sigmaRowOk SC J nb lamZ betaZ thrZ sigZ covN`: for every `j ≤ J`, `b ≤ nb`,
  `min(thrZ b, SC) + betaZ b (min(j+1, J)) ≤ 2 (sigZ + covN + lamZ j − [j=0] SC + [j≥1] betaZ nb j)`.
-/

namespace Erdos417Chk

def layerOk (J nb : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int)
    (bk : Nat) (lossUp tUp cov : Int) (j : Nat) : Bool :=
  (List.range (nb + 1)).all fun b =>
    decide (min (thrZ b) tUp + betaZ b (min (j + 1) J) ≤
      2 * (cov + lamZ j - (if j = 0 then lossUp else 0) + (if 1 ≤ j then betaZ bk j else 0)))

def typeRowOk (SC J nb : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int)
    (d a a2 bk ML : Nat) (lossUp tUp cov : Int) : Bool :=
  decide (0 < a) && decide (0 < a2) &&
  decide ((SC : Int) * ((a : Int) - (d : Int)) ≤ lossUp * (a : Int)) &&
  decide ((SC : Int) * ((a2 : Int) - 2 * (d : Int)) ≤ tUp * (a2 : Int)) &&
  (List.range (J + 1)).all fun j => decide (j < ML) || layerOk J nb lamZ betaZ thrZ bk lossUp tUp cov j

def sigmaRowOk (SC J nb : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int)
    (sigZ covN : Int) : Bool :=
  (List.range (J + 1)).all fun j =>
    (List.range (nb + 1)).all fun b =>
      decide (min (thrZ b) (SC : Int) + betaZ b (min (j + 1) J) ≤
        2 * (sigZ + covN + lamZ j - (if j = 0 then (SC : Int) else 0) +
          (if 1 ≤ j then betaZ nb j else 0)))

/-- a table row: `(d, a, a2, bk, ML, lossUp, tUp, cov)` -/
structure TRow where
  d : Nat
  a : Nat
  a2 : Nat
  bk : Nat
  ML : Nat
  lossUp : Int
  tUp : Int
  cov : Int

def TRow.ok (SC J nb : Nat) (lamZ : Nat → Int) (betaZ : Nat → Nat → Int) (thrZ : Nat → Int)
    (r : TRow) : Bool :=
  typeRowOk SC J nb lamZ betaZ thrZ r.d r.a r.a2 r.bk r.ML r.lossUp r.tUp r.cov

/-- list lookup helpers for literal globals -/
def getZ (l : List Int) (i : Nat) : Int := l.getD i 0
def getZ2 (l : List (List Int)) (i j : Nat) : Int := (l.getD i []).getD j 0

end Erdos417Chk
