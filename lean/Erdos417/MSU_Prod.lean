import Mathlib

set_option maxRecDepth 10000
namespace MSU

/-- the 65 primes of BT-16 (S.txt) -/
def SF65 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,127,137,157,163,181,193,241,257,313,331,337,379,401,409,421,487,541,601,641,661,673,757,811,821,881,883,937,991,1009,1321,1361,1459,1471,1621,1801,1831,1861,2029,2053}

def qf (p : ℕ) : ℚ := 1 + (p : ℚ) / ((p : ℚ) - 1) ^ 2

theorem prodQ_le : (∏ p ∈ SF65, qf p) ≤ (178467650284383076603859570916400359616019 : ℚ) / 10 ^ 40 := by
  decide +kernel

/-- PROVED upper bound for the Euler product (prod_up of BT-16 globals.txt at scale 10^40). -/
theorem prod_le : ∏ p ∈ SF65, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
    (178467650284383076603859570916400359616019 : ℝ) / 10 ^ 40 := by
  have h : ∏ p ∈ SF65, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) = ((∏ p ∈ SF65, qf p : ℚ) : ℝ) := by
    rw [Rat.cast_prod]; refine Finset.prod_congr rfl (fun p _ => ?_); simp [qf]
  rw [h]
  have h2 := (Rat.cast_le (K := ℝ)).mpr prodQ_le
  have h3 : (((178467650284383076603859570916400359616019 : ℚ) / 10 ^ 40 : ℚ) : ℝ) =
      (178467650284383076603859570916400359616019 : ℝ) / 10 ^ 40 := by
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
  rw [h3] at h2
  exact h2

end MSU
#print axioms MSU.prod_le
