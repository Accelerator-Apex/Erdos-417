import Erdos417.MS_Fun
/-! Sparse witness rows, core Lean only (ZED-6-7, 25 Dec 2026).
A row is one numeral `x = d + 2^48 * m + 2^96 * c`. `c` is a list of 13-bit entries `(k + 1) + 128 * j`
(lowest first): skip `k` primes of the list, take the next prime `p` with exponent `j + 1`.
`vSp` returns `(∏ p^(j+1), ∏ (p-1) p^j)`, or `(0, 0)` if the list runs out. -/
namespace Erdos417.MSK

def vSp : Nat → List Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, N, P => (N, P)
  | f + 1, ps, c, N, P =>
    bif Nat.beq c 0 then (N, P) else
    match ps.drop (c % 128 - 1) with
    | [] => (0, 0)
    | p :: ps' => vSp f ps' (c / 8192) (N * p ^ ((c / 128) % 64 + 1)) (P * ((p - 1) * p ^ ((c / 128) % 64)))

def rowSp (ps : List Nat) (x : Nat) : Bool :=
  match vSp 65 ps (x / 79228162514264337593543950336) 1 1 with
  | (N, P) => Nat.beq P (x % 281474976710656) && Nat.beq N ((x / 281474976710656) % 281474976710656)
      && !(Nat.beq P 0)

def allSp (ps : List Nat) : List Nat → Bool
  | [] => true
  | x :: t => rowSp ps x && allSp ps t

/-- the 65 primes of `S65` in increasing order -/
def S65s : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 127, 137, 157, 163, 181, 193, 241, 257, 313, 331, 337, 379, 401, 409, 421, 487,
  541, 601, 641, 661, 673, 757, 811, 821, 881, 883, 937, 991, 1009, 1321, 1361, 1459, 1471, 1621, 1801,
  1831, 1861, 2029, 2053]

end Erdos417.MSK
