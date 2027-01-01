import Erdos417.BoundRB_Main

/-!
# The rough-part bound with factor 1: `RoughBound (1 − ρ) T(S)` (for Josepho's 19/16 bound)

Josepho's large-prime term `P_y = Σ_{p>y} 1/(p−1)²` (WRITEUP (7); Josepho, with ChatGPT,
`github.com/josepho-erdos/erdos-417-totient-bound`) is the plain rough bound for `r(v) = 1 − ρ(v)`.
FX-7's `roughBound_lpRough` (BoundRB_Main.lean, thread B) proves the doubled-structure version with
`(3/2)·T(S)`; the same proof without the `y/2` term gives factor `1`. K-2SO, 30 Dec 2026.

PROVED: `roughBound_one_sub_rho (S) : RoughBound (fun v => 1 − rho' S v) (TsumRough S)`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory Erdos417.BC
open scoped Topology Classical

lemma eventually_Ar_div_le (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ y : ℝ, Y₁ ≤ y → Ar Sp y / V y ≤ TsumRough Sp + ε := by
  have hF := tendsto_Fr Sp hC hY hU
  have hlt : TsumRough Sp < TsumRough Sp + ε := by linarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((tendsto_order.1 hF).2 _ hlt)
  refine ⟨max a Y, fun y hy => ?_⟩
  exact (Ar_div_le_Fr Sp hC hY hU ((le_max_right _ _).trans hy)).trans
    (ha y ((le_max_left _ _).trans hy)).le

theorem roughBound_one_sub_rho_of_unifAt (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y)
    (hU : UnifAt C Y) : RoughBound (fun v => 1 - rho' Sp v) (TsumRough Sp) := by
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := eventually_Ar_div_le Sp hC hY hU hε
  have hM0 : 0 ≤ TsumRough Sp + ε := by have := TsumRough_nonneg Sp; positivity
  refine ⟨1, fun Nw hNw => ?_⟩
  rw [eventually_atTop]
  refine ⟨max 0 (Y₁ * Real.exp Nw), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : Y₁ * Real.exp Nw ≤ x := (le_max_right _ _).trans hx
  have hNw0 : 0 < Nw := by linarith
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Nw,
      Wr (fun v => 1 - rho' Sp v) (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤
        TsumRough Sp + ε := by
    intro t ht
    show Ar Sp (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤ _
    apply hY₁
    have hA : Y₁ ≤ x * Real.exp (-Nw) := by
      have := mul_le_mul_of_nonneg_right hx1 (Real.exp_pos (-Nw)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    exact hA.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hx0)
  by_cases hint : IntervalIntegrable
      (fun t => Wr (fun v => 1 - rho' Sp v) (x * Real.exp (-t)) / V (x * Real.exp (-t))) volume 0 Nw
  · have := intervalIntegral.integral_mono_on hNw0.le hint intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    rw [div_le_iff₀ hNw0]
    linarith
  · rw [intervalIntegral.integral_undef hint, zero_div]
    exact hM0

/-- **`RoughBound (1 − ρ) T(S)`** for every set `S` (uniform bound from R3-S6's `V_div_le_uniform`). -/
theorem roughBound_one_sub_rho (S : Set ℕ) : RoughBound (fun v => 1 - rho' S v) (TsumRough S) := by
  obtain ⟨C, Y, hC, hU⟩ := V_div_le_uniform
  exact roughBound_one_sub_rho_of_unifAt S hC (le_max_right Y 1)
    (fun y hy k hk => hU y ((le_max_left _ _).trans hy) k hk)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.roughBound_one_sub_rho
