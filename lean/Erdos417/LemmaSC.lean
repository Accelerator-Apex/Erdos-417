import Mathlib

/-!
# BB-9E's Lemma SC (exact mixture of cuts), formalised (R1-J5, 25 Dec 2026)

Source: D/BB9E/NOTES.md sec. 1. For cuts `h` in a window `H = {lo, ..., hi}`, a weight `ψ` with
`ψ(t) ≠ 0 ⇒ lo ≤ t < hi + 1` and the partition of unity `∑_{h ∈ ℤ} ψ(h + t) = 1` (BB-9E writes
`∑_j ψ(t − j) = 1`; the same sum with `h = −j`), the mixed representation `Ā(s) = ∑_{h ∈ H} ψ(h+s) A_h(s)`
satisfies, for `s ∈ [0,1)`,
  `Ā(s) − A(s) = ∑_{h ∈ H} ψ(h+s) (A_h(s) − A(s))`    (`lemmaSC`),
and, for `ψ ≥ 0` and `‖A_h(s) − A(s)‖ ≤ ε` on `H`, `‖Ā(s) − A(s)‖ ≤ ε`   (`lemmaSC_bound`).
`A_h, A` take values in any real normed space (for us `ℂ`; the `f`-dependence is a parameter).
The finite-weights core is `mix_sub` / `mix_bound` (weights summing to 1 over any finset).
-/

namespace Erdos417LemmaSC

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixing with weights that sum to 1: the error of the mix is the mix of the errors. -/
theorem mix_sub {ι : Type*} (H : Finset ι) (w : ι → ℝ) (hw : ∑ h ∈ H, w h = 1) (Ah : ι → E) (A : E) :
    ∑ h ∈ H, w h • Ah h - A = ∑ h ∈ H, w h • (Ah h - A) := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw, one_smul]

/-- With nonnegative weights summing to 1, the mix error is at most the worst cut error. -/
theorem mix_bound {ι : Type*} (H : Finset ι) (w : ι → ℝ) (hw0 : ∀ h ∈ H, 0 ≤ w h)
    (hw : ∑ h ∈ H, w h = 1) (Ah : ι → E) (A : E) (ε : ℝ) (he : ∀ h ∈ H, ‖Ah h - A‖ ≤ ε) :
    ‖∑ h ∈ H, w h • Ah h - A‖ ≤ ε := by
  rw [mix_sub H w hw]
  calc ‖∑ h ∈ H, w h • (Ah h - A)‖ ≤ ∑ h ∈ H, ‖w h • (Ah h - A)‖ := norm_sum_le _ _
    _ = ∑ h ∈ H, w h * ‖Ah h - A‖ := by
        refine sum_congr rfl fun h hh => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 h hh)]
    _ ≤ ∑ h ∈ H, w h * ε := sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (he h hh) (hw0 h hh)
    _ = ε := by rw [← sum_mul, hw, one_mul]

/-- For `s ∈ [0,1)` only the cuts `h ∈ [lo, hi]` carry weight. -/
theorem support_window (ψ : ℝ → ℝ) (lo hi : ℤ)
    (hsupp : ∀ t, ψ t ≠ 0 → (lo : ℝ) ≤ t ∧ t < (hi : ℝ) + 1) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (h : ℤ) (hh : h ∉ Icc lo hi) : ψ ((h : ℝ) + s) = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := hsupp _ hne
  obtain ⟨hs0, hs1⟩ := hs
  apply hh
  rw [mem_Icc]
  constructor
  · have : (lo : ℝ) < (h : ℝ) + 1 := by linarith
    exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this)
  · have : (h : ℝ) < (hi : ℝ) + 1 := by linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)

/-- The window weights sum to 1. -/
theorem window_sum_one (ψ : ℝ → ℝ) (lo hi : ℤ)
    (hsupp : ∀ t, ψ t ≠ 0 → (lo : ℝ) ≤ t ∧ t < (hi : ℝ) + 1)
    (hpu : ∀ t : ℝ, ∑' h : ℤ, ψ ((h : ℝ) + t) = 1) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∑ h ∈ Icc lo hi, ψ ((h : ℝ) + s) = 1 := by
  rw [← hpu s, tsum_eq_sum (fun h hh => support_window ψ lo hi hsupp s hs h hh)]

/-- **Lemma SC (exact mixture).** -/
theorem lemmaSC (ψ : ℝ → ℝ) (lo hi : ℤ)
    (hsupp : ∀ t, ψ t ≠ 0 → (lo : ℝ) ≤ t ∧ t < (hi : ℝ) + 1)
    (hpu : ∀ t : ℝ, ∑' h : ℤ, ψ ((h : ℝ) + t) = 1)
    (Ah : ℤ → ℝ → E) (A : ℝ → E) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∑ h ∈ Icc lo hi, ψ ((h : ℝ) + s) • Ah h s - A s
      = ∑ h ∈ Icc lo hi, ψ ((h : ℝ) + s) • (Ah h s - A s) :=
  mix_sub (Icc lo hi) (fun h => ψ ((h : ℝ) + s)) (window_sum_one ψ lo hi hsupp hpu s hs)
    (fun h => Ah h s) (A s)

/-- **Lemma SC, bound.** `sup_s ‖Ā − A‖ ≤ max_{h ∈ H} sup_s ‖e_h‖` (pointwise form). -/
theorem lemmaSC_bound (ψ : ℝ → ℝ) (lo hi : ℤ) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, ψ t ≠ 0 → (lo : ℝ) ≤ t ∧ t < (hi : ℝ) + 1)
    (hpu : ∀ t : ℝ, ∑' h : ℤ, ψ ((h : ℝ) + t) = 1)
    (Ah : ℤ → ℝ → E) (A : ℝ → E) (ε : ℝ)
    (he : ∀ h ∈ Icc lo hi, ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖Ah h s - A s‖ ≤ ε) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖∑ h ∈ Icc lo hi, ψ ((h : ℝ) + s) • Ah h s - A s‖ ≤ ε := fun s hs =>
  mix_bound (Icc lo hi) (fun h => ψ ((h : ℝ) + s)) (fun _ _ => hψ0 _)
    (window_sum_one ψ lo hi hsupp hpu s hs) (fun h => Ah h s) (A s) ε (fun h hh => he h hh s hs)

/-- The hard cut `ψ = 1_[h0, h0+1)` is the special case: it satisfies both hypotheses. -/
theorem hardCut_pu (h0 : ℤ) (t : ℝ) :
    ∑' h : ℤ, (Set.Ico (h0 : ℝ) (h0 + 1)).indicator (fun _ => (1 : ℝ)) ((h : ℝ) + t) = 1 := by
  set m : ℤ := h0 - ⌊t⌋ with hm
  have hone : ∀ h : ℤ, h ≠ m →
      (Set.Ico (h0 : ℝ) (h0 + 1)).indicator (fun _ => (1 : ℝ)) ((h : ℝ) + t) = 0 := by
    intro h hne
    rw [Set.indicator_of_notMem]
    intro ⟨h1, h2⟩
    apply hne
    have e1 : ⌊(h : ℝ) + t⌋ = h0 := by
      rw [Int.floor_eq_iff]; exact ⟨h1, h2⟩
    rw [Int.floor_intCast_add] at e1
    rw [hm]; omega
  rw [tsum_eq_single m hone, Set.indicator_of_mem]
  rw [hm]; push_cast
  constructor
  · linarith [Int.floor_le t]
  · linarith [Int.lt_floor_add_one t]

end Erdos417LemmaSC

#print axioms Erdos417LemmaSC.mix_sub
#print axioms Erdos417LemmaSC.mix_bound
#print axioms Erdos417LemmaSC.lemmaSC
#print axioms Erdos417LemmaSC.lemmaSC_bound
#print axioms Erdos417LemmaSC.hardCut_pu
