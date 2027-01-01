import Erdos417.I6Lip_Sharp

/-!
# Contour shift for `Ξ_k` (helper R7-A7, item 4a, step 1 of S1P1_ROUTE.md)

`G(z) = exp(b z − λ z²/2 − e^{−λ(z−σ)} − 2πikz)` is entire and equals the real integrand `ig` on ℝ.
For `0 ≤ λ|t| ≤ π/2`, `‖G(x + tI)‖ ≤ F(x)·e^{λt²/2 + 2πkt}`, so the vertical sides of the rectangle
`[−R, R] × [0, t]` vanish and `Ξ_k(σ) = ∫ G(x + tI) dx` (Cauchy–Goursat, Mathlib).
Consequence (crude bound): `‖Ξ_k(σ)‖ ≤ e^{λt²/2 + 2πkt} · Ξ₀(σ + log(cos λt)/λ)` when `cos(λt) > 0`.
-/

namespace Erdos417.I6Lip.TailKSNum

open MeasureTheory Set Real Complex Filter Topology Erdos417.I6Lip

/-- the entire continuation of the integrand -/
noncomputable def Gc (b lam σ : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp ((b : ℂ) * z - (lam : ℂ) * z ^ 2 / 2 - Complex.exp (-(lam : ℂ) * (z - σ))
    - 2 * (π : ℂ) * (k : ℂ) * I * z)

lemma differentiable_Gc (b lam σ : ℝ) (k : ℤ) : Differentiable ℂ (Gc b lam σ k) := by
  unfold Gc; fun_prop

lemma Gc_ofReal (b lam σ : ℝ) (k : ℤ) (y : ℝ) : Gc b lam σ k (y : ℂ) = ig b lam k σ y := by
  unfold Gc ig Fk gk Ek
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- the exact modulus on the line `Im z = t` -/
lemma norm_Gc (b lam σ : ℝ) (k : ℤ) (x t : ℝ) :
    ‖Gc b lam σ k (x + t * I)‖ =
      Real.exp (b * x - lam * (x ^ 2 - t ^ 2) / 2 - Real.exp (-lam * (x - σ)) * Real.cos (lam * t)
        + 2 * π * k * t) := by
  unfold Gc
  rw [Complex.norm_exp]
  congr 1
  have e1 : (-(lam : ℂ) * ((x : ℂ) + t * I - σ)) = ((-lam * (x - σ) : ℝ) : ℂ) + ((-lam * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e1]
  have e2 : (Complex.exp (((-lam * (x - σ) : ℝ) : ℂ) + ((-lam * t : ℝ) : ℂ) * I)).re =
      Real.exp (-lam * (x - σ)) * Real.cos (lam * t) := by
    rw [Complex.exp_re]; simp [Real.cos_neg]
  simp only [Complex.sub_re, e2]
  simp [pow_two, Complex.mul_re, Complex.mul_im]

lemma norm_Gc_le (b lam σ : ℝ) (k : ℤ) (hl : 0 ≤ lam) {t : ℝ} (ht : lam * |t| ≤ π / 2) (x : ℝ) :
    ‖Gc b lam σ k (x + t * I)‖ ≤ Fk b lam x * Real.exp (lam * t ^ 2 / 2 + 2 * π * k * t) := by
  rw [norm_Gc, Fk, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ Real.cos (lam * t) := by
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg hl]
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [abs_nonneg t, Real.pi_pos]
  have := mul_nonneg (Real.exp_pos (-lam * (x - σ))).le hc
  nlinarith

lemma tendsto_Fk_zero (b lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun R : ℝ => Fk b lam R + Fk b lam (-R)) atTop (𝓝 0) := by
  have key : ∀ x : ℝ, Fk b lam x ≤ Real.exp (b ^ 2 / lam - lam * x ^ 2 / 4) := by
    intro x; unfold Fk; apply Real.exp_le_exp.mpr
    have : b * x ≤ b ^ 2 / lam + lam * x ^ 2 / 4 := by
      have h := sq_nonneg (lam * x / 2 - b)
      rw [div_add_div _ _ hl.ne' (by norm_num : (4:ℝ) ≠ 0), le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hq : Tendsto (fun R : ℝ => b ^ 2 / lam - lam * R ^ 2 / 4) atTop atBot := by
    have h2 : Tendsto (fun R : ℝ => lam / 4 * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
    have := (tendsto_atBot_add_const_left _ (b ^ 2 / lam) (tendsto_neg_atTop_atBot.comp h2))
    refine this.congr (fun R => ?_)
    simp only [Function.comp]; ring
  have hE := Real.tendsto_exp_atBot.comp hq
  have h0 : Tendsto (fun R : ℝ => 2 * Real.exp (b ^ 2 / lam - lam * R ^ 2 / 4)) atTop (𝓝 0) := by
    simpa using hE.const_mul 2
  refine squeeze_zero (fun R => add_nonneg (Fk_pos b lam R).le (Fk_pos b lam (-R)).le) (fun R => ?_) h0
  have h1 := key R; have h2 := key (-R); rw [neg_sq] at h2
  linarith

lemma integrable_Gc_line (b lam σ : ℝ) (k : ℤ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| ≤ π / 2) :
    Integrable (fun x : ℝ => Gc b lam σ k (x + t * I)) := by
  refine Integrable.mono' ((integrable_Fk b lam hl).mul_const
    (Real.exp (lam * t ^ 2 / 2 + 2 * π * k * t))) ?_ (Eventually.of_forall (norm_Gc_le b lam σ k hl.le ht))
  exact ((differentiable_Gc b lam σ k).continuous.comp
    (continuous_ofReal.add continuous_const)).aestronglyMeasurable

/-- **Contour shift**: `Ξ_k(σ) = ∫ G(x + tI) dx` for `λ|t| ≤ π/2`. -/
theorem Xi_eq_shift (b lam σ : ℝ) (k : ℤ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| ≤ π / 2) :
    Xi b lam k σ = ∫ x : ℝ, Gc b lam σ k (x + t * I) := by
  set f := Gc b lam σ k with hf
  have hrect : ∀ R : ℝ, (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + t * I)) +
      I • (∫ y : ℝ in (0 : ℝ)..t, f (R + y * I)) - I • (∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I)) = 0 := by
    intro R
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) : ℂ) ((R : ℂ) + t * I)
      ((differentiable_Gc b lam σ k).differentiableOn)
    simpa using this
  -- limits of the horizontal sides
  have hI0 : Integrable (fun x : ℝ => f x) := by
    have : (fun x : ℝ => f x) = ig b lam k σ := funext (Gc_ofReal b lam σ k)
    rw [this]; exact integrable_ig b lam hl k σ
  have hIt := integrable_Gc_line b lam σ k hl ht
  have L0 := intervalIntegral_tendsto_integral hI0 tendsto_neg_atTop_atBot tendsto_id
  have Lt := intervalIntegral_tendsto_integral hIt tendsto_neg_atTop_atBot tendsto_id
  -- vertical sides vanish
  set C := Real.exp (lam * t ^ 2 / 2 + 2 * π * |(k : ℝ)| * |t|) with hC
  have hb : ∀ (x : ℝ), ∀ y ∈ Set.uIoc (0 : ℝ) t, ‖f (x + y * I)‖ ≤ Fk b lam x * C := by
    intro x y hy
    have hy' : |y| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [Set.uIoc_of_le h] at hy; rw [abs_of_pos hy.1, abs_of_nonneg h]; exact hy.2
      · rw [Set.uIoc_of_ge h] at hy; rw [abs_of_nonpos hy.2, abs_of_nonpos h]; linarith [hy.1]
    have hyt : lam * |y| ≤ π / 2 := (mul_le_mul_of_nonneg_left hy' hl.le).trans ht
    refine (norm_Gc_le b lam σ k hl.le hyt x).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Fk_pos b lam x).le
    apply Real.exp_le_exp.mpr
    have h1 : y ^ 2 ≤ t ^ 2 := by rw [← sq_abs y, ← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hy' 2
    have h2 : (k : ℝ) * y ≤ |(k : ℝ)| * |t| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _))
    nlinarith [Real.pi_pos]
  have hvert : ∀ R : ℝ, ‖I • (∫ y : ℝ in (0 : ℝ)..t, f (R + y * I)) - I • (∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I))‖
      ≤ |t| * C * (Fk b lam R + Fk b lam (-R)) := by
    intro R
    have n1 := intervalIntegral.norm_integral_le_of_norm_le_const (hb R)
    have n2 := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
      have := hb (-R) y hy; push_cast at this ⊢; exact this)
    calc _ ≤ ‖I • (∫ y : ℝ in (0 : ℝ)..t, f (R + y * I))‖ + ‖I • (∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I))‖ :=
          norm_sub_le _ _
      _ = ‖∫ y : ℝ in (0 : ℝ)..t, f (R + y * I)‖ + ‖∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I)‖ := by
          rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      _ ≤ Fk b lam R * C * |t - 0| + Fk b lam (-R) * C * |t - 0| := add_le_add n1 n2
      _ = |t| * C * (Fk b lam R + Fk b lam (-R)) := by rw [sub_zero]; ring
  have hV : Tendsto (fun R : ℝ => I • (∫ y : ℝ in (0 : ℝ)..t, f (R + y * I))
      - I • (∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm hvert ?_
    simpa using (tendsto_Fk_zero b lam hl).const_mul (|t| * C)
  have hAB : Tendsto (fun R : ℝ => (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + t * I)))
      atTop (𝓝 ((∫ x : ℝ, f x) - ∫ x : ℝ, f (x + t * I))) := L0.sub Lt
  have hAB' : Tendsto (fun R : ℝ => (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + t * I)))
      atTop (𝓝 0) := by
    have : (fun R : ℝ => (∫ x : ℝ in (-R)..R, f x) - (∫ x : ℝ in (-R)..R, f (x + t * I))) =
        fun R : ℝ => -(I • (∫ y : ℝ in (0 : ℝ)..t, f (R + y * I)) - I • (∫ y : ℝ in (0 : ℝ)..t, f (-R + y * I))) := by
      funext R; have := hrect R; linear_combination this
    rw [this]; simpa using hV.neg
  have heq := tendsto_nhds_unique hAB hAB'
  have hX : Xi b lam k σ = ∫ x : ℝ, f x := by
    unfold Xi; congr 1; funext x; rw [hf, Gc_ofReal]
  rw [hX]; exact sub_eq_zero.mp heq

/-- **Crude shifted bound**: for `λ|t| < π/2`,
`‖Ξ_k(σ)‖ ≤ e^{λt²/2 + 2πkt} · Ξ₀(σ + log(cos λt)/λ)`. -/
theorem norm_Xi_le_shift (b lam σ : ℝ) (k : ℤ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| < π / 2) :
    ‖Xi b lam k σ‖ ≤ Real.exp (lam * t ^ 2 / 2 + 2 * π * k * t) *
      Xi0R b lam (σ + Real.log (Real.cos (lam * t)) / lam) := by
  have hc : 0 < Real.cos (lam * t) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos hl]
    apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [abs_nonneg t, Real.pi_pos]
  rw [Xi_eq_shift b lam σ k hl ht.le]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  have hpt : ∀ x : ℝ, ‖Gc b lam σ k (x + t * I)‖ = Real.exp (lam * t ^ 2 / 2 + 2 * π * k * t) *
      (Fk b lam x * gk lam (x - (σ + Real.log (Real.cos (lam * t)) / lam))) := by
    intro x
    rw [norm_Gc, Fk, gk, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have : Real.exp (-lam * (x - (σ + Real.log (Real.cos (lam * t)) / lam))) =
        Real.exp (-lam * (x - σ)) * Real.cos (lam * t) := by
      rw [show -lam * (x - (σ + Real.log (Real.cos (lam * t)) / lam)) =
          -lam * (x - σ) + Real.log (Real.cos (lam * t)) by field_simp; ring,
        Real.exp_add, Real.exp_log hc]
    rw [this]; ring
  simp_rw [hpt]
  rw [integral_const_mul]; rfl

end Erdos417.I6Lip.TailKSNum

#print axioms Erdos417.I6Lip.TailKSNum.Xi_eq_shift
#print axioms Erdos417.I6Lip.TailKSNum.norm_Xi_le_shift
