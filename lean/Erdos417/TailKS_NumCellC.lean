import Erdos417.TailKS_NumContour

/-!
# Complex cell quadrature on a shifted line (helper R7-A7, step 2 of S1P1_ROUTE.md)

On the cell `x ∈ [m − h/2, m + h/2]` of the line `Im z = t`, with `w₀ = m + tI`, `p₀ = φ(w₀)`, `d = φ'(w₀)`:
`‖∫ G(x+tI) dx − e^{p₀}(e^{dh/2} − e^{−dh/2})/d‖ ≤ e^{Re p₀ + |Re d| h/2} · Q · e^{Q h²/4} · h³/12`,
`Q = λ/2 + (3/4)λ² e^{−λ(m−σ)}`, valid when `λh/2 ≤ 1`.  The exponent is linearised exactly; only the
remainder `R(u) = −λu²/2 − E₀(e^{−λu} − 1 + λu)` is bounded in norm, so the phase (cancellation) is kept.
-/

namespace Erdos417.I6Lip.TailKSNum

open MeasureTheory Set Real Complex Filter Topology Erdos417.I6Lip

/-- the exponent of `Gc` -/
noncomputable def pC (b lam σ : ℝ) (k : ℤ) (w : ℂ) : ℂ :=
  (b : ℂ) * w - (lam : ℂ) * w ^ 2 / 2 - Complex.exp (-(lam : ℂ) * (w - σ)) - 2 * (π : ℂ) * (k : ℂ) * I * w

/-- its derivative -/
noncomputable def dC (b lam σ : ℝ) (k : ℤ) (w : ℂ) : ℂ :=
  (b : ℂ) - (lam : ℂ) * w + (lam : ℂ) * Complex.exp (-(lam : ℂ) * (w - σ)) - 2 * (π : ℂ) * (k : ℂ) * I

lemma Gc_eq_exp_pC (b lam σ : ℝ) (k : ℤ) (w : ℂ) : Gc b lam σ k w = Complex.exp (pC b lam σ k w) := rfl

lemma pC_expand (b lam σ : ℝ) (k : ℤ) (w₀ : ℂ) (u : ℝ) :
    pC b lam σ k (w₀ + u) = pC b lam σ k w₀ + dC b lam σ k w₀ * u
      + (-(lam : ℂ) * (u : ℂ) ^ 2 / 2 - Complex.exp (-(lam : ℂ) * (w₀ - σ)) *
          (Complex.exp (-(lam : ℂ) * u) - 1 + (lam : ℂ) * u)) := by
  unfold pC dC
  have : Complex.exp (-(lam : ℂ) * (w₀ + u - σ)) =
      Complex.exp (-(lam : ℂ) * (w₀ - σ)) * Complex.exp (-(lam : ℂ) * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]; ring

lemma norm_rem_le (lam σ : ℝ) (hl : 0 ≤ lam) (m t u : ℝ) (hu : lam * |u| ≤ 1) :
    ‖-(lam : ℂ) * (u : ℂ) ^ 2 / 2 - Complex.exp (-(lam : ℂ) * ((m + t * I : ℂ) - σ)) *
        (Complex.exp (-(lam : ℂ) * u) - 1 + (lam : ℂ) * u)‖ ≤
      (lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ))) * u ^ 2 := by
  have hE : ‖Complex.exp (-(lam : ℂ) * ((m + t * I : ℂ) - σ))‖ = Real.exp (-lam * (m - σ)) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hx : |(-lam * u)| ≤ 1 := by rw [abs_mul, abs_neg, abs_of_nonneg hl]; exact hu
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  have hb' : |Real.exp (-lam * u) - 1 + lam * u| ≤ 3 / 4 * (lam ^ 2 * u ^ 2) := by
    have e : ∑ m ∈ Finset.range 2, (-lam * u) ^ m / (m.factorial : ℝ) = 1 + (-lam * u) := by
      simp [Finset.sum_range_succ]
    rw [e] at hb
    have : |(-lam * u)| ^ 2 = lam ^ 2 * u ^ 2 := by rw [sq_abs]; ring
    rw [this] at hb
    have e2 : Real.exp (-lam * u) - 1 + lam * u = Real.exp (-lam * u) - (1 + -lam * u) := by ring
    rw [e2]; refine hb.trans (le_of_eq ?_); norm_num; ring
  have hc : Complex.exp (-(lam : ℂ) * u) - 1 + (lam : ℂ) * u = ((Real.exp (-lam * u) - 1 + lam * u : ℝ) : ℂ) := by
    push_cast; rfl
  calc _ ≤ ‖-(lam : ℂ) * (u : ℂ) ^ 2 / 2‖ + ‖Complex.exp (-(lam : ℂ) * ((m + t * I : ℂ) - σ)) *
        (Complex.exp (-(lam : ℂ) * u) - 1 + (lam : ℂ) * u)‖ := norm_sub_le _ _
    _ = lam / 2 * u ^ 2 + Real.exp (-lam * (m - σ)) * |Real.exp (-lam * u) - 1 + lam * u| := by
        rw [norm_mul, hE, hc, Complex.norm_real, Real.norm_eq_abs]
        congr 1
        rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hl, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp; ring
    _ ≤ lam / 2 * u ^ 2 + Real.exp (-lam * (m - σ)) * (3 / 4 * (lam ^ 2 * u ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- closed-form main term -/
lemma integral_lin (p d : ℂ) (hd : d ≠ 0) (m h : ℝ) :
    ∫ x in (m - h / 2)..(m + h / 2), Complex.exp (p + d * ((x : ℂ) - m)) =
      Complex.exp p * ((Complex.exp (d * (h / 2 : ℝ)) - Complex.exp (-(d * (h / 2 : ℝ)))) / d) := by
  have e : ∀ x : ℝ, Complex.exp (p + d * ((x : ℂ) - m)) = Complex.exp (p - d * m) * Complex.exp (d * x) := by
    intro x; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hd, mul_div_assoc', mul_div_assoc']
  congr 1
  rw [mul_sub, mul_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring

/-- **Complex cell lemma.** -/
theorem cell_complex (b lam σ : ℝ) (k : ℤ) (hl : 0 < lam) (t m h : ℝ) (hh : 0 < h) (hlh : lam * (h / 2) ≤ 1)
    (hd : dC b lam σ k (m + t * I) ≠ 0) :
    ‖(∫ x in (m - h / 2)..(m + h / 2), Gc b lam σ k (x + t * I)) -
      Complex.exp (pC b lam σ k (m + t * I)) *
        ((Complex.exp (dC b lam σ k (m + t * I) * (h / 2 : ℝ)) -
          Complex.exp (-(dC b lam σ k (m + t * I) * (h / 2 : ℝ)))) / dC b lam σ k (m + t * I))‖ ≤
      Real.exp ((pC b lam σ k (m + t * I)).re + |(dC b lam σ k (m + t * I)).re| * (h / 2)) *
        (lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ))) *
        Real.exp ((lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ))) * (h / 2) ^ 2) * (h ^ 3 / 12) := by
  set w₀ : ℂ := m + t * I with hw
  set p := pC b lam σ k w₀
  set d := dC b lam σ k w₀
  set Q := lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ)) with hQ
  set A := Real.exp (p.re + |d.re| * (h / 2))
  have hQ0 : 0 ≤ Q := by positivity
  rw [← integral_lin p d hd m h]
  have hint1 : IntervalIntegrable (fun x : ℝ => Gc b lam σ k (x + t * I)) volume (m - h / 2) (m + h / 2) :=
    ((differentiable_Gc b lam σ k).continuous.comp (continuous_ofReal.add continuous_const)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => Complex.exp (p + d * ((x : ℂ) - m))) volume (m - h / 2) (m + h / 2) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hpt : ∀ x ∈ Set.Icc (m - h / 2) (m + h / 2),
      ‖Gc b lam σ k (x + t * I) - Complex.exp (p + d * ((x : ℂ) - m))‖ ≤ A * Q * Real.exp (Q * (h / 2) ^ 2) * (x - m) ^ 2 := by
    intro x hx
    set u := x - m with hu
    have hux : (x : ℂ) + t * I = w₀ + (u : ℂ) := by rw [hw, hu]; push_cast; ring
    have hu1 : |u| ≤ h / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlu : lam * |u| ≤ 1 := (mul_le_mul_of_nonneg_left hu1 hl.le).trans hlh
    set R := -(lam : ℂ) * (u : ℂ) ^ 2 / 2 - Complex.exp (-(lam : ℂ) * (w₀ - σ)) *
          (Complex.exp (-(lam : ℂ) * u) - 1 + (lam : ℂ) * u) with hR
    have hRle : ‖R‖ ≤ Q * u ^ 2 := norm_rem_le lam σ hl.le m t u hlu
    have hRle2 : ‖R‖ ≤ Q * (h / 2) ^ 2 := by
      refine hRle.trans (mul_le_mul_of_nonneg_left ?_ hQ0)
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have hG : Gc b lam σ k (x + t * I) = Complex.exp (p + d * (u : ℂ)) * Complex.exp R := by
      rw [hux, Gc_eq_exp_pC, pC_expand, ← Complex.exp_add]
    have hxm : ((x : ℂ) - m) = (u : ℂ) := by rw [hu]; push_cast; ring
    rw [hG, hxm, ← mul_sub_one, norm_mul]
    have h1 : ‖Complex.exp (p + d * (u : ℂ))‖ ≤ A := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (p + d * (u : ℂ)).re = p.re + d.re * u := by simp
      rw [this]
      have : d.re * u ≤ |d.re| * (h / 2) :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
      linarith
    have h2 : ‖Complex.exp R - 1‖ ≤ Q * u ^ 2 * Real.exp (Q * (h / 2) ^ 2) := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp R 1
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one] at this
      refine this.trans (mul_le_mul hRle (Real.exp_le_exp.mpr hRle2) (Real.exp_pos _).le
        (by positivity))
    calc ‖Complex.exp (p + d * (u : ℂ))‖ * ‖Complex.exp R - 1‖
        ≤ A * (Q * u ^ 2 * Real.exp (Q * (h / 2) ^ 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = A * Q * Real.exp (Q * (h / 2) ^ 2) * u ^ 2 := by ring
  have hmh : m - h / 2 ≤ m + h / 2 := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le hmh
    (Eventually.of_forall fun x hx => hpt x (Set.Ioc_subset_Icc_self hx))
    (by apply Continuous.intervalIntegrable; fun_prop)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  have : ∫ x in (m - h / 2)..(m + h / 2), (x - m) ^ 2 = h ^ 3 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
    ring
  rw [this]

end Erdos417.I6Lip.TailKSNum

#print axioms Erdos417.I6Lip.TailKSNum.cell_complex
