import Erdos417.PointwiseLossProof

/-!
# Shared definitions for thread B (Duet, 25 Dec 2026)

* `TsumRough S = Σ_{p prime, p ∉ S} 1/(p-1)^2` (Henriksson's `T` for the prime set `S`).
* `S65`: the 65 primes of the jcert3 certificate (000_check/bp2/l7_S65_J3.json, key `S`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open scoped Classical

/-- Henriksson's rough-prime constant `T(S) = Σ_{p ∉ S} 1/(p-1)^2`. -/
noncomputable def TsumRough (S : Set ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ p ∉ S then 1 / ((p : ℝ) - 1) ^ 2 else 0

/-- The prime set of the jcert3 certificate (65 primes). -/
def S65list : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 41, 43, 61, 73, 79, 97, 101, 127,
  137, 157, 163, 181, 193, 241, 257, 313, 331, 337, 379, 401, 409, 421, 487, 541, 601, 641, 661,
  673, 757, 811, 821, 881, 883, 937, 991, 1009, 1321, 1361, 1459, 1471, 1621, 1801, 1831, 1861,
  2029, 2053, 23, 29, 47, 53, 59, 67, 71, 83, 89]

def S65 : Set ℕ := {p | p ∈ S65list}

example : S65list.length = 65 := by decide

end OAI.TotientAsymptotic.Erdos417F
