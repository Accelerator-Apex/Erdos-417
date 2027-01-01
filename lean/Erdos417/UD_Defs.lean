import Erdos417.BoundRB_Defs

/-!
# U(D) lower bound: shared definitions (Duet thread B, 26 Dec 2026)

`Tm ps x = Σ_{a ps-smooth, φ(a) ≤ x} 1/φ(a)`, written as the exact memoised recursion over the prime list
`ps` (head processed first):
  `Tm [] x = 1 if 1 ≤ x else 0`   (only `a = 1`),
  `Tm (p :: ps) x = Σ_{e ≤ x} Tm ps (x / φ(p^e)) / φ(p^e)`   (natural-number division `x / φ(p^e)`).
Exponents `e > x` contribute nothing (then `φ(p^e) ≥ 2^(e-1) > x` for prime `p`, so `x / φ(p^e) = 0`).
`S65desc`: the 65 primes of S65 in decreasing order (largest prime on top, as in RX-24's DP).
-/

namespace OAI.TotientAsymptotic.Erdos417F

/-- `Σ_{a ps-smooth, φ(a) ≤ x} 1/φ(a)` as a recursion over the prime list. -/
noncomputable def Tm : List ℕ → ℕ → ℝ
  | [], x => if 1 ≤ x then 1 else 0
  | p :: ps, x => ∑ e ∈ Finset.range (x + 1),
      Tm ps (x / (p ^ e).totient) / ((p ^ e).totient : ℝ)

/-- The 65 primes of `S65` in decreasing order. -/
def S65desc : List ℕ := [2053, 2029, 1861, 1831, 1801, 1621, 1471, 1459, 1361, 1321, 1009, 991, 937,
  883, 881, 821, 811, 757, 673, 661, 641, 601, 541, 487, 421, 409, 401, 379, 337, 331, 313, 257, 241,
  193, 181, 163, 157, 137, 127, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29,
  23, 19, 17, 13, 11, 7, 5, 3, 2]

theorem S65desc_perm : S65desc.Perm S65list := by decide

end OAI.TotientAsymptotic.Erdos417F
