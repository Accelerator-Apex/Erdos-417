import Erdos417.MS_Fun
/-! Positional witness rows, core Lean only (ZED-6-7, 25 Dec 2026).
A row is one numeral `x = d + 2^48 * m + 2^96 * c`; `c` holds one 6-bit exponent per prime of `ps`
(in list order). `vNP ps c = (∏ p^e, ∏ (p-1) p^(e-1))` over the primes with `e ≠ 0`. -/
namespace Erdos417.MSK

def vNP : List Nat → Nat → Nat × Nat
  | [], _ => (1, 1)
  | p :: ps, c =>
    bif Nat.beq (c % 64) 0 then vNP ps (c / 64) else
      ((p ^ (c % 64)) * (vNP ps (c / 64)).1, ((p - 1) * p ^ (c % 64 - 1)) * (vNP ps (c / 64)).2)

def rowV (ps : List Nat) (x : Nat) : Bool :=
  Nat.beq (vNP ps (x / 79228162514264337593543950336)).2 (x % 281474976710656) &&
    Nat.beq (vNP ps (x / 79228162514264337593543950336)).1 ((x / 281474976710656) % 281474976710656)

def allV (ps : List Nat) : List Nat → Bool
  | [] => true
  | x :: t => rowV ps x && allV ps t

end Erdos417.MSK
