import Mathlib

/-!
# Lipschitz constants of the I6 "Lemma-4 atom" kernels (item 4b)

`Ξ_k(σ) = ∫ F(y) g(y-σ) e^{-2πiky} dy`, `F(y) = exp(b y - λ y²/2)`, `g(t) = exp(-exp(-λ t))`.

Main facts:
* `norm_Xi_le`      : `‖Ξ_k(σ)‖ ≤ IF = √(2π/λ) · exp(b²/(2λ))`.
* `hasDerivAt_Xi`   : `Ξ_k'(σ) = -(λ · exp(λσ - b + λ/2)) · Ξ_k(σ+1)`.
* `norm_deriv_Xi_le`, `Xi_lipschitz` : derivative / Lipschitz bound on `[s,t]`
  with `M = λ · exp(λ t - b + λ/2) · IF`.
* `norm_deriv_atom_le`, `atom_lipschitz` : chain-rule version for `c · Ξ_k(σ(u))`.
(`lam` stands for `λ`, which is a reserved word in Lean.)
-/

namespace Erdos417.I6Lip

open MeasureTheory Set Real Complex

/-- `F(y) = exp(b y - λ y²/2)`. -/
noncomputable def Fk (b lam : ℝ) (y : ℝ) : ℝ := Real.exp (b * y - lam * y ^ 2 / 2)

/-- `g(t) = exp(-exp(-λ t))`. -/
noncomputable def gk (lam : ℝ) (t : ℝ) : ℝ := Real.exp (-Real.exp (-lam * t))

/-- The character `e^{-2πiky}`. -/
noncomputable def Ek (k : ℤ) (y : ℝ) : ℂ := Complex.exp (((-2 * π * k * y : ℝ) : ℂ) * I)

/-- The integrand `F(y) g(y-σ) e^{-2πiky}`. -/
noncomputable def ig (b lam : ℝ) (k : ℤ) (σ : ℝ) (y : ℝ) : ℂ :=
  ((Fk b lam y * gk lam (y - σ) : ℝ) : ℂ) * Ek k y

/-- `Ξ_k(σ) = ∫_ℝ F(y) g(y-σ) e^{-2πiky} dy`. -/
noncomputable def Xi (b lam : ℝ) (k : ℤ) (σ : ℝ) : ℂ := ∫ y, ig b lam k σ y

/-- The Gaussian mass `∫ F = √(2π/λ) · exp(b²/(2λ))`. -/
noncomputable def IF (b lam : ℝ) : ℝ := Real.sqrt (2 * π / lam) * Real.exp (b ^ 2 / (2 * lam))

lemma Fk_pos (b lam y : ℝ) : 0 < Fk b lam y := Real.exp_pos _

lemma gk_pos (lam t : ℝ) : 0 < gk lam t := Real.exp_pos _

lemma gk_le_one (lam t : ℝ) : gk lam t ≤ 1 := by
  unfold gk
  rw [Real.exp_le_one_iff]
  linarith [Real.exp_pos (-lam * t)]

lemma norm_Ek (k : ℤ) (y : ℝ) : ‖Ek k y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma Ek_add_one (k : ℤ) (y : ℝ) : Ek k (y + 1) = Ek k y := by
  unfold Ek
  have h : (((-2 * π * k * (y + 1) : ℝ) : ℂ) * I) =
      (((-2 * π * k * y : ℝ) : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma continuous_Ek (k : ℤ) : Continuous (Ek k) := by
  unfold Ek; fun_prop

lemma continuous_Fk (b lam : ℝ) : Continuous (Fk b lam) := by
  unfold Fk; fun_prop

lemma continuous_gk (lam : ℝ) : Continuous (gk lam) := by
  unfold gk; fun_prop

lemma continuous_ig (b lam : ℝ) (k : ℤ) (σ : ℝ) : Continuous (ig b lam k σ) := by
  unfold ig
  have h1 := continuous_Fk b lam
  have h2 : Continuous fun y => gk lam (y - σ) := (continuous_gk lam).comp (by fun_prop)
  exact (Complex.continuous_ofReal.comp (h1.mul h2)).mul (continuous_Ek k)

lemma norm_ig (b lam : ℝ) (k : ℤ) (σ y : ℝ) :
    ‖ig b lam k σ y‖ = Fk b lam y * gk lam (y - σ) := by
  unfold ig
  rw [norm_mul, norm_Ek, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  exact (mul_pos (Fk_pos _ _ _) (gk_pos _ _)).le

/-- Completing the square. -/
lemma Fk_eq (b lam : ℝ) (hl : 0 < lam) (y : ℝ) :
    Fk b lam y = Real.exp (b ^ 2 / (2 * lam)) * Real.exp (-(lam / 2) * (y - b / lam) ^ 2) := by
  unfold Fk
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma integrable_Fk (b lam : ℝ) (hl : 0 < lam) : Integrable (Fk b lam) := by
  have h : Integrable fun y : ℝ => Real.exp (-(lam / 2) * y ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  have h2 := (h.comp_sub_right (b / lam)).const_mul (Real.exp (b ^ 2 / (2 * lam)))
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Fk_eq b lam hl y]

lemma integral_Fk (b lam : ℝ) (hl : 0 < lam) : ∫ y, Fk b lam y = IF b lam := by
  simp_rw [Fk_eq b lam hl]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(lam / 2) * y ^ 2)),
    integral_gaussian, IF, mul_comm]
  congr 2
  field_simp

lemma integrable_ig (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (σ : ℝ) :
    Integrable (ig b lam k σ) := by
  refine (integrable_Fk b lam hl).mono' (continuous_ig b lam k σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_ig]
  exact mul_le_of_le_one_right (Fk_pos _ _ _).le (gk_le_one _ _)

/-- `‖Ξ_k(σ)‖ ≤ ∫ F = √(2π/λ) · exp(b²/(2λ))`. -/
theorem norm_Xi_le (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (σ : ℝ) :
    ‖Xi b lam k σ‖ ≤ IF b lam := by
  rw [← integral_Fk b lam hl]
  refine norm_integral_le_of_norm_le (integrable_Fk b lam hl)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_ig]
  exact mul_le_of_le_one_right (Fk_pos _ _ _).le (gk_le_one _ _)

lemma IF_nonneg (b lam : ℝ) : 0 ≤ IF b lam :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

/-- Shift identity: `exp(-λ(y-σ)) F(y) = exp(λσ - b + λ/2) F(y+1)`. -/
lemma shift_real (b lam σ y : ℝ) :
    Fk b lam y * (gk lam (y - σ) * -(Real.exp (-lam * (y - σ)) * lam)) =
      -(lam * Real.exp (lam * σ - b + lam / 2)) * (Fk b lam (y + 1) * gk lam (y + 1 - (σ + 1))) := by
  have h1 : y + 1 - (σ + 1) = y - σ := by ring
  rw [h1]
  unfold Fk
  have h2 : Real.exp (b * y - lam * y ^ 2 / 2) * Real.exp (-lam * (y - σ)) =
      Real.exp (lam * σ - b + lam / 2) * Real.exp (b * (y + 1) - lam * (y + 1) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (b * y - lam * y ^ 2 / 2) * (gk lam (y - σ) * -(Real.exp (-lam * (y - σ)) * lam))
      = -lam * gk lam (y - σ) *
          (Real.exp (b * y - lam * y ^ 2 / 2) * Real.exp (-lam * (y - σ))) := by ring
    _ = -lam * gk lam (y - σ) *
          (Real.exp (lam * σ - b + lam / 2) * Real.exp (b * (y + 1) - lam * (y + 1) ^ 2 / 2)) := by
        rw [h2]
    _ = _ := by ring

/-- The σ-derivative of the integrand, written in shifted form. -/
noncomputable def ig' (b lam : ℝ) (k : ℤ) (σ : ℝ) (y : ℝ) : ℂ :=
  ((-(lam * Real.exp (lam * σ - b + lam / 2)) : ℝ) : ℂ) * ig b lam k (σ + 1) (y + 1)

lemma hasDerivAt_ig (b lam : ℝ) (k : ℤ) (σ y : ℝ) :
    HasDerivAt (fun x => ig b lam k x y) (ig' b lam k σ y) σ := by
  have hlin : HasDerivAt (fun x : ℝ => -lam * (y - x)) lam σ := by
    have := ((hasDerivAt_id σ).const_sub y).const_mul (-lam)
    simpa using this
  have hg : HasDerivAt (fun x => gk lam (y - x))
      (gk lam (y - σ) * -(Real.exp (-lam * (y - σ)) * lam)) σ := by
    have := (hlin.exp.neg).exp
    simpa [gk] using this
  have hr : HasDerivAt (fun x => Fk b lam y * gk lam (y - x))
      (Fk b lam y * (gk lam (y - σ) * -(Real.exp (-lam * (y - σ)) * lam))) σ :=
    hg.const_mul _
  have hc := (hr.ofReal_comp).mul_const (Ek k y)
  refine hc.congr_deriv ?_
  unfold ig' ig
  rw [shift_real, Ek_add_one]
  push_cast
  ring

lemma norm_ig' (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (σ y : ℝ) :
    ‖ig' b lam k σ y‖ = lam * Real.exp (lam * σ - b + lam / 2) * ‖ig b lam k (σ + 1) (y + 1)‖ := by
  unfold ig'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (mul_pos hl (Real.exp_pos _))]

/-- Key derivative identity: `Ξ_k'(σ) = -(λ · exp(λσ - b + λ/2)) · Ξ_k(σ+1)`. -/
theorem hasDerivAt_Xi (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (σ : ℝ) :
    HasDerivAt (Xi b lam k)
      (-(lam * Real.exp (lam * σ - b + lam / 2)) * Xi b lam k (σ + 1)) σ := by
  set C : ℝ := lam * Real.exp (lam * (σ + 1) - b + lam / 2) with hC
  have hbound_int : Integrable (fun y => C * Fk b lam (y + 1)) :=
    ((integrable_Fk b lam hl).comp_add_right 1).const_mul C
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x y => ig b lam k x y) (F' := ig' b lam k) (x₀ := σ)
    (bound := fun y => C * Fk b lam (y + 1)) (s := Iio (σ + 1))
    (Iio_mem_nhds (by linarith))
    (Filter.Eventually.of_forall fun x => (continuous_ig b lam k x).aestronglyMeasurable)
    (integrable_ig b lam hl k σ)
    (by
      unfold ig'
      exact (continuous_const.mul ((continuous_ig b lam k (σ + 1)).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y x hx => by
      rw [norm_ig' b lam hl, norm_ig]
      have hx' : x < σ + 1 := hx
      have he : Real.exp (lam * x - b + lam / 2) ≤ Real.exp (lam * (σ + 1) - b + lam / 2) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hF := Fk_pos b lam (y + 1)
      have hg := gk_le_one lam (y + 1 - (x + 1))
      have hg0 := gk_pos lam (y + 1 - (x + 1))
      calc lam * Real.exp (lam * x - b + lam / 2) * (Fk b lam (y + 1) * gk lam (y + 1 - (x + 1)))
          ≤ lam * Real.exp (lam * (σ + 1) - b + lam / 2) * (Fk b lam (y + 1) * 1) := by
            gcongr
        _ = C * Fk b lam (y + 1) := by rw [hC]; ring)
    hbound_int
    (Filter.Eventually.of_forall fun y x _ => hasDerivAt_ig b lam k x y)
  have h2 := key.2
  have hint : ∫ y, ig' b lam k σ y =
      -(lam * Real.exp (lam * σ - b + lam / 2)) * Xi b lam k (σ + 1) := by
    unfold ig' Xi
    rw [integral_const_mul,
      integral_add_right_eq_self (fun y => ig b lam k (σ + 1) y) (1 : ℝ)]
    push_cast; ring
  rw [hint] at h2
  exact h2

lemma norm_coef (b lam : ℝ) (hl : 0 < lam) (x : ℝ) :
    ‖(-((lam : ℂ) * (Real.exp (lam * x - b + lam / 2) : ℂ)))‖ =
      lam * Real.exp (lam * x - b + lam / 2) := by
  rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma differentiable_Xi (b lam : ℝ) (hl : 0 < lam) (k : ℤ) : Differentiable ℝ (Xi b lam k) :=
  fun σ => (hasDerivAt_Xi b lam hl k σ).differentiableAt

/-- Pointwise derivative bound at `x ≤ t`. -/
theorem norm_deriv_Xi_le_of_le (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (t x : ℝ) (hx : x ≤ t) :
    ‖deriv (Xi b lam k) x‖ ≤ lam * Real.exp (lam * t - b + lam / 2) * IF b lam := by
  rw [(hasDerivAt_Xi b lam hl k x).deriv, norm_mul, norm_coef b lam hl]
  have he : Real.exp (lam * x - b + lam / 2) ≤ Real.exp (lam * t - b + lam / 2) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hX := norm_Xi_le b lam hl k (x + 1)
  have := IF_nonneg b lam
  calc lam * Real.exp (lam * x - b + lam / 2) * ‖Xi b lam k (x + 1)‖
      ≤ lam * Real.exp (lam * t - b + lam / 2) * IF b lam := by gcongr

/-- Derivative bound on `[s,t]` (input for `lip_of_deriv`). -/
theorem norm_deriv_Xi_le (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (s t : ℝ) :
    ∀ x ∈ Icc s t, ‖deriv (Xi b lam k) x‖ ≤ lam * Real.exp (lam * t - b + lam / 2) * IF b lam :=
  fun x hx => norm_deriv_Xi_le_of_le b lam hl k t x hx.2

/-- Lipschitz bound of `Ξ_k` on `[s,t]` with `M = λ · exp(λt - b + λ/2) · IF`. -/
theorem Xi_lipschitz (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (s t : ℝ) :
    ∀ σ₁ ∈ Icc s t, ∀ σ₂ ∈ Icc s t,
      ‖Xi b lam k σ₁ - Xi b lam k σ₂‖ ≤
        lam * Real.exp (lam * t - b + lam / 2) * IF b lam * |σ₁ - σ₂| := by
  intro σ₁ h1 σ₂ h2
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Xi b lam k)
    (fun x _ => differentiable_Xi b lam hl k x) (norm_deriv_Xi_le b lam hl k s t)
    (convex_Icc s t) h2 h1
  rwa [Real.norm_eq_abs] at this

/-- Chain rule for an atom `u ↦ c · Ξ_k(σ(u))`: pointwise derivative bound. -/
theorem norm_deriv_atom_le (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (c : ℂ) (σ : ℝ → ℝ)
    (u D T : ℝ) (hσ : DifferentiableAt ℝ σ u) (hD : |deriv σ u| ≤ D) (hT : σ u ≤ T) :
    ‖deriv (fun v => c * Xi b lam k (σ v)) u‖ ≤
      ‖c‖ * D * (lam * Real.exp (lam * T - b + lam / 2) * IF b lam) := by
  have hX := hasDerivAt_Xi b lam hl k (σ u)
  have hcomp : HasDerivAt (fun v => c * Xi b lam k (σ v))
      (c * (deriv σ u • (-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)))) u :=
    (hX.scomp u hσ.hasDerivAt).const_mul c
  rw [hcomp.deriv, norm_mul, norm_smul, Real.norm_eq_abs]
  have hXd : ‖-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)‖ ≤
      lam * Real.exp (lam * T - b + lam / 2) * IF b lam := by
    rw [← (hasDerivAt_Xi b lam hl k (σ u)).deriv]
    exact norm_deriv_Xi_le_of_le b lam hl k T (σ u) hT
  have h0 : 0 ≤ ‖c‖ := norm_nonneg _
  have h1 : 0 ≤ |deriv σ u| := abs_nonneg _
  calc ‖c‖ * (|deriv σ u| * ‖-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)‖)
      ≤ ‖c‖ * (D * (lam * Real.exp (lam * T - b + lam / 2) * IF b lam)) := by
        gcongr
        · exact h1.trans hD
    _ = _ := by ring

/-- Chain rule for an atom: Lipschitz bound on `[u₁,u₂]`. -/
theorem atom_lipschitz (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (c : ℂ) (σ : ℝ → ℝ)
    (u₁ u₂ D T : ℝ) (hσ : ∀ u ∈ Icc u₁ u₂, DifferentiableAt ℝ σ u)
    (hD : ∀ u ∈ Icc u₁ u₂, |deriv σ u| ≤ D) (hT : ∀ u ∈ Icc u₁ u₂, σ u ≤ T) :
    ∀ v₁ ∈ Icc u₁ u₂, ∀ v₂ ∈ Icc u₁ u₂,
      ‖c * Xi b lam k (σ v₁) - c * Xi b lam k (σ v₂)‖ ≤
        ‖c‖ * D * (lam * Real.exp (lam * T - b + lam / 2) * IF b lam) * |v₁ - v₂| := by
  intro v₁ h1 v₂ h2
  have hdiff : ∀ u ∈ Icc u₁ u₂, DifferentiableAt ℝ (fun v => c * Xi b lam k (σ v)) u :=
    fun u hu => ((differentiable_Xi b lam hl k (σ u)).comp u (hσ u hu)).const_mul c
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun v => c * Xi b lam k (σ v)) hdiff
    (fun u hu => norm_deriv_atom_le b lam hl k c σ u D T (hσ u hu) (hD u hu) (hT u hu))
    (convex_Icc u₁ u₂) h2 h1
  rwa [Real.norm_eq_abs] at this

end Erdos417.I6Lip

#print axioms Erdos417.I6Lip.norm_Xi_le
#print axioms Erdos417.I6Lip.hasDerivAt_Xi
#print axioms Erdos417.I6Lip.norm_deriv_Xi_le
#print axioms Erdos417.I6Lip.Xi_lipschitz
#print axioms Erdos417.I6Lip.norm_deriv_atom_le
#print axioms Erdos417.I6Lip.atom_lipschitz
