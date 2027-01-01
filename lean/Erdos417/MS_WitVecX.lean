import Erdos417.MS_Fun
/-! Bench variants (no proofs), ZED-6-7. -/
namespace Erdos417.MSK
def vAcc : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, N, P => (N, P)
  | p :: ps, c, N, P =>
    bif Nat.beq c 0 then (N, P) else
    bif Nat.beq (c % 64) 0 then vAcc ps (c / 64) N P else
      vAcc ps (c / 64) (N * p ^ (c % 64)) (P * ((p - 1) * p ^ (c % 64 - 1)))
def rowA (ps : List Nat) (x : Nat) : Bool :=
  match vAcc ps (x / 79228162514264337593543950336) 1 1 with
  | (N, P) => Nat.beq P (x % 281474976710656) && Nat.beq N ((x / 281474976710656) % 281474976710656)
def allA (ps : List Nat) : List Nat → Bool
  | [] => true
  | x :: t => rowA ps x && allA ps t
-- sparse: entries (skip:7 bits, e:6 bits)
def vSp : Nat → List Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, N, P => (N, P)
  | f + 1, ps, c, N, P =>
    bif Nat.beq c 0 then (N, P) else
    match ps.drop (c % 128) with
    | [] => (0, 0)
    | p :: ps' => vSp f ps' (c / 8192) (N * p ^ ((c / 128) % 64)) (P * ((p - 1) * p ^ ((c / 128) % 64 - 1)))
def rowSp (ps : List Nat) (x : Nat) : Bool :=
  match vSp 65 ps (x / 79228162514264337593543950336) 1 1 with
  | (N, P) => Nat.beq P (x % 281474976710656) && Nat.beq N ((x / 281474976710656) % 281474976710656)
def allSp (ps : List Nat) : List Nat → Bool
  | [] => true
  | x :: t => rowSp ps x && allSp ps t
def S65s : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 127, 137, 157, 163, 181, 193, 241, 257, 313, 331, 337, 379, 401, 409, 421, 487, 541, 601, 641, 661, 673, 757, 811, 821, 881, 883, 937, 991, 1009, 1321, 1361, 1459, 1471, 1621, 1801, 1831, 1861, 2029, 2053]
end Erdos417.MSK
