import Mathlib

/-!
# Fact M, discrete form: the layer (Abel) inequality (agent D-O, 25 Dec 2026)

On a grid `w_0 < w_1 < …`, an omitted atom's `k = 1` term with the HL model deletion is
`u = Σ_j (1 − q_j) K_j` (`K_j` = kernel times cell width). Fact M says `q^HL` is nonincreasing in `u`,
so `g_j = 1 − q_j` is NONDECREASING with values in `[0,1]`. `abel_layer` (PROVED) then gives
`‖u‖ ≤ max_j ‖Σ_{i ≥ j} K_i‖ =: Ŝ₁` (all truncated kernels), which is the hypothesis `hu` of
`Erdos417.Tail.tl_k1`. Statement: if `0 ≤ g_0 ≤ g_1 ≤ … ≤ g_{n−1} ≤ M` and every tail sum
`Σ_{i ∈ [j,n)} K_i` (`j ≤ n`) has norm `≤ H`, then `‖Σ_{j<n} g_j K_j‖ ≤ M H`.
-/

namespace Erdos417.Tail

open Finset

theorem sum_Ico_shift (K : ℕ → ℂ) (j n : ℕ) :
    ∑ i ∈ Ico j n, K (i + 1) = ∑ i ∈ Ico (j + 1) (n + 1), K i :=
  (Finset.sum_Ico_add' K j n 1)

theorem abel_layer (n : ℕ) : ∀ (K : ℕ → ℂ) (g : ℕ → ℝ) (M H : ℝ),
    0 ≤ M → 0 ≤ H → (∀ j, j < n → 0 ≤ g j) → (∀ j, j + 1 < n → g j ≤ g (j + 1)) →
    (∀ j, j < n → g j ≤ M) → (∀ j, j ≤ n → ‖∑ i ∈ Ico j n, K i‖ ≤ H) →
    ‖∑ j ∈ range n, (g j : ℂ) * K j‖ ≤ M * H := by
  induction n with
  | zero =>
    intro K g M H hM hH _ _ _ _
    simp only [range_zero, sum_empty, norm_zero]
    exact mul_nonneg hM hH
  | succ n ih =>
    intro K g M H hM hH hg0 hmono hgM hT
    have hg00 : 0 ≤ g 0 := hg0 0 (Nat.succ_pos n)
    have hg0M : g 0 ≤ M := hgM 0 (Nat.succ_pos n)
    have hge : ∀ j, j < n → g 0 ≤ g (j + 1) := by
      intro j hj
      induction j with
      | zero => exact hmono 0 (by omega)
      | succ j ihj => exact le_trans (ihj (by omega)) (hmono (j + 1) (by omega))
    have hrest := ih (fun i => K (i + 1)) (fun j => g (j + 1) - g 0) (M - g 0) H (by linarith) hH
      (fun j hj => by have := hge j hj; linarith)
      (fun j hj => by have := hmono (j + 1) (by omega); linarith)
      (fun j hj => by have := hgM (j + 1) (by omega); linarith)
      (fun j hj => by rw [sum_Ico_shift]; exact hT (j + 1) (by omega))
    have hdecomp : ∑ j ∈ range (n + 1), (g j : ℂ) * K j =
        (g 0 : ℂ) * ∑ i ∈ Ico 0 (n + 1), K i +
          ∑ j ∈ range n, ((g (j + 1) - g 0 : ℝ) : ℂ) * K (j + 1) := by
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ', Finset.sum_range_succ', mul_add,
        Finset.mul_sum]
      have : ∑ j ∈ range n, ((g (j + 1) - g 0 : ℝ) : ℂ) * K (j + 1) =
          ∑ j ∈ range n, ((g (j + 1) : ℂ) * K (j + 1) - (g 0 : ℂ) * K (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [this, Finset.sum_sub_distrib]
      ring
    have h0term : ‖(g 0 : ℂ) * ∑ i ∈ Ico 0 (n + 1), K i‖ ≤ g 0 * H := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg00]
      exact mul_le_mul_of_nonneg_left (hT 0 (Nat.zero_le _)) hg00
    rw [hdecomp]
    calc ‖(g 0 : ℂ) * ∑ i ∈ Ico 0 (n + 1), K i +
            ∑ j ∈ range n, ((g (j + 1) - g 0 : ℝ) : ℂ) * K (j + 1)‖
        ≤ g 0 * H + (M - g 0) * H := le_trans (norm_add_le _ _) (add_le_add h0term hrest)
      _ = M * H := by ring

/-- **Fact M ⇒ `‖u‖ ≤ Ŝ₁`**: `g = 1 − q` with `q` nonincreasing, `q ∈ [0,1]` (so `g` nondecreasing in
`[0,1]`), every truncated kernel `‖Σ_{i ≥ j} K_i‖ ≤ Ŝ₁`: then `‖Σ_j (1 − q_j) K_j‖ ≤ Ŝ₁`. -/
theorem factM_discrete (n : ℕ) (K : ℕ → ℂ) (q : ℕ → ℝ) (S1 : ℝ) (hS1 : 0 ≤ S1)
    (hq0 : ∀ j, j < n → 0 ≤ q j) (hq1 : ∀ j, j < n → q j ≤ 1)
    (hmono : ∀ j, j + 1 < n → q (j + 1) ≤ q j)
    (hT : ∀ j, j ≤ n → ‖∑ i ∈ Ico j n, K i‖ ≤ S1) :
    ‖∑ j ∈ range n, ((1 - q j : ℝ) : ℂ) * K j‖ ≤ S1 := by
  have := abel_layer n K (fun j => 1 - q j) 1 S1 zero_le_one hS1
    (fun j hj => by have := hq1 j hj; linarith) (fun j hj => by have := hmono j hj; linarith)
    (fun j hj => by have := hq0 j hj; linarith) hT
  simpa using this

end Erdos417.Tail

#print axioms Erdos417.Tail.abel_layer
#print axioms Erdos417.Tail.factM_discrete
