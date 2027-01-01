/-! Computable least S-composed totient preimage (ZED-6-7, 25 Dec 2026). Core Lean only. -/
namespace Erdos417.MSK

/-- min where 0 means "none" -/
def optMin (a b : Nat) : Nat :=
  bif a == 0 then b else bif b == 0 then a else Nat.min a b

/-- scale a result (0 = none) by `pj` -/
def scl (pj r : Nat) : Nat := bif r == 0 then 0 else pj * r

/-- loop over exponents `e ≥ k+1`: `ph = φ(p^(k+1))`, `pj = p^(k+1)` -/
def loopE (p : Nat) (f : Nat → Nat) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, ph, pj =>
    bif Nat.blt d ph then 0 else
      bif d % ph == 0 then optMin (scl pj (f (d / ph))) (loopE p f d fuel (ph * p) (pj * p))
      else loopE p f d fuel (ph * p) (pj * p)

/-- least `n` with all prime factors in `ps` and `φ n = d`, or 0 -/
def mSList : List Nat → Nat → Nat
  | [], d => bif d == 1 then 1 else 0
  | p :: ps, d => optMin (mSList ps d) (loopE p (mSList ps) d d (p - 1) p)

def S65 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 41, 43, 61, 73, 79, 97, 101, 127, 137,
  157, 163, 181, 193, 241, 257, 313, 331, 337, 379, 401, 409, 421, 487, 541, 601, 641, 661, 673,
  757, 811, 821, 881, 883, 937, 991, 1009, 1321, 1361, 1459, 1471, 1621, 1801, 1831, 1861, 2029,
  2053, 23, 29, 47, 53, 59, 67, 71, 83, 89]

end Erdos417.MSK
