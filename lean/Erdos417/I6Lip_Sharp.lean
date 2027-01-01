import Erdos417.I6Lip_Kernel

/-!
# Sharper Lipschitz constants for the I6 atom kernels (item 4b, sharp version)

`Ξ₀(σ) = ∫ F(y) g(y-σ) dy` is real, positive, decreasing in σ, and dominates every `‖Ξ_k(σ)‖`.
Since `Ξ_k'(σ) = -(λ e^{λσ-b+λ/2}) Ξ_k(σ+1)`, on `[s,t]` the derivative is bounded by
`λ e^{λt-b+λ/2} Ξ₀(s+1)`, which improves the crude constant with `IF = ∫ F` in place of `Ξ₀(s+1)`.
-/

namespace Erdos417.I6Lip

open MeasureTheory Set Real Complex

/-- Real version of `Ξ₀`: `Ξ₀(σ) = ∫ F(y) g(y-σ) dy`. -/
noncomputable def Xi0R (b lam : ℝ) (σ : ℝ) : ℝ := ∫ y, Fk b lam y * gk lam (y - σ)

lemma continuous_FG (b lam σ : ℝ) : Continuous fun y => Fk b lam y * gk lam (y - σ) :=
  (continuous_Fk b lam).mul ((continuous_gk lam).comp (by fun_prop))

lemma integrable_FG (b lam : ℝ) (hl : 0 < lam) (σ : ℝ) :
    Integrable fun y => Fk b lam y * gk lam (y - σ) := by
  refine (integrable_Fk b lam hl).mono' (continuous_FG b lam σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_pos (Fk_pos _ _ _) (gk_pos _ _)).le]
  exact mul_le_of_le_one_right (Fk_pos _ _ _).le (gk_le_one _ _)

lemma Ek_zero (y : ℝ) : Ek 0 y = 1 := by
  unfold Ek; simp

/-- `Ξ₀` is real: `Ξ_0(σ) = ↑(Xi0R σ)`. -/
theorem Xi_zero_eq (b lam σ : ℝ) : Xi b lam 0 σ = (Xi0R b lam σ : ℂ) := by
  unfold Xi Xi0R ig
  simp_rw [Ek_zero, mul_one]
  exact integral_ofReal

/-- `Xi0R σ > 0`. -/
theorem Xi0R_pos (b lam : ℝ) (hl : 0 < lam) (σ : ℝ) : 0 < Xi0R b lam σ := by
  unfold Xi0R
  rw [integral_pos_iff_support_of_nonneg
    (fun y => (mul_pos (Fk_pos b lam y) (gk_pos lam (y - σ))).le) (integrable_FG b lam hl σ)]
  have hs : Function.support (fun y => Fk b lam y * gk lam (y - σ)) = univ := by
    ext y
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (Fk_pos b lam y) (gk_pos lam (y - σ))).ne'
  rw [hs, Real.volume_univ]
  exact ENNReal.zero_lt_top

lemma Xi0R_nonneg (b lam : ℝ) (hl : 0 < lam) (σ : ℝ) : 0 ≤ Xi0R b lam σ :=
  (Xi0R_pos b lam hl σ).le

/-- `‖Ξ_k(σ)‖ ≤ Ξ₀(σ)` for every `k`. -/
theorem norm_Xi_le_Xi0 (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (σ : ℝ) :
    ‖Xi b lam k σ‖ ≤ Xi0R b lam σ := by
  unfold Xi Xi0R
  refine norm_integral_le_of_norm_le (integrable_FG b lam hl σ)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_ig]

lemma gk_mono (lam : ℝ) (hl : 0 < lam) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : gk lam t₁ ≤ gk lam t₂ := by
  unfold gk
  apply Real.exp_le_exp.2
  apply neg_le_neg
  apply Real.exp_le_exp.2
  nlinarith

/-- `Ξ₀` is antitone in σ. -/
theorem Xi0R_antitone (b lam : ℝ) (hl : 0 < lam) : Antitone (Xi0R b lam) := by
  intro σ₁ σ₂ h
  unfold Xi0R
  refine integral_mono (integrable_FG b lam hl σ₂) (integrable_FG b lam hl σ₁) fun y => ?_
  exact mul_le_mul_of_nonneg_left (gk_mono lam hl (by linarith)) (Fk_pos _ _ _).le

/-- Sharp pointwise derivative bound for `x ∈ [s,t]`. -/
theorem norm_deriv_Xi_le_sharp_of_mem (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (s t x : ℝ)
    (hs : s ≤ x) (ht : x ≤ t) :
    ‖deriv (Xi b lam k) x‖ ≤ lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) := by
  rw [(hasDerivAt_Xi b lam hl k x).deriv, norm_mul, norm_coef b lam hl]
  have he : Real.exp (lam * x - b + lam / 2) ≤ Real.exp (lam * t - b + lam / 2) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hX : ‖Xi b lam k (x + 1)‖ ≤ Xi0R b lam (s + 1) :=
    (norm_Xi_le_Xi0 b lam hl k (x + 1)).trans (Xi0R_antitone b lam hl (by linarith))
  have h0 := Xi0R_nonneg b lam hl (s + 1)
  calc lam * Real.exp (lam * x - b + lam / 2) * ‖Xi b lam k (x + 1)‖
      ≤ lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) := by gcongr

/-- Sharp derivative bound on `[s,t]`. -/
theorem norm_deriv_Xi_le_sharp (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (s t : ℝ) (_hst : s ≤ t) :
    ∀ x ∈ Icc s t,
      ‖deriv (Xi b lam k) x‖ ≤ lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) :=
  fun x hx => norm_deriv_Xi_le_sharp_of_mem b lam hl k s t x hx.1 hx.2

/-- Sharp Lipschitz bound of `Ξ_k` on `[s,t]`. -/
theorem Xi_lipschitz_sharp (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (s t : ℝ) (hst : s ≤ t) :
    ∀ σ₁ ∈ Icc s t, ∀ σ₂ ∈ Icc s t,
      ‖Xi b lam k σ₁ - Xi b lam k σ₂‖ ≤
        lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) * |σ₁ - σ₂| := by
  intro σ₁ h1 σ₂ h2
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Xi b lam k)
    (fun x _ => differentiable_Xi b lam hl k x) (norm_deriv_Xi_le_sharp b lam hl k s t hst)
    (convex_Icc s t) h2 h1
  rwa [Real.norm_eq_abs] at this

/-- Sharp chain-rule bound for an atom `u ↦ c · Ξ_k(σ(u))` with `σ(u) ∈ [s,t]`. -/
theorem norm_deriv_atom_le_sharp (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (c : ℂ) (σ : ℝ → ℝ)
    (u D s t : ℝ) (hσ : DifferentiableAt ℝ σ u) (hD : |deriv σ u| ≤ D)
    (hmem : σ u ∈ Icc s t) :
    ‖deriv (fun v => c * Xi b lam k (σ v)) u‖ ≤
      ‖c‖ * D * lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) := by
  have hX := hasDerivAt_Xi b lam hl k (σ u)
  have hcomp : HasDerivAt (fun v => c * Xi b lam k (σ v))
      (c * (deriv σ u • (-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)))) u :=
    (hX.scomp u hσ.hasDerivAt).const_mul c
  rw [hcomp.deriv, norm_mul, norm_smul, Real.norm_eq_abs]
  have hXd : ‖-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)‖ ≤
      lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) := by
    rw [← (hasDerivAt_Xi b lam hl k (σ u)).deriv]
    exact norm_deriv_Xi_le_sharp_of_mem b lam hl k s t (σ u) hmem.1 hmem.2
  have h0 : 0 ≤ ‖c‖ := norm_nonneg _
  have h1 : 0 ≤ |deriv σ u| := abs_nonneg _
  calc ‖c‖ * (|deriv σ u| * ‖-(lam * Real.exp (lam * σ u - b + lam / 2)) * Xi b lam k (σ u + 1)‖)
      ≤ ‖c‖ * (D * (lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1))) := by
        gcongr
        · exact h1.trans hD
    _ = _ := by ring

/-- Sharp chain-rule Lipschitz bound for an atom on `[u₁,u₂]`, depth map valued in `[s,t]`. -/
theorem atom_lipschitz_sharp (b lam : ℝ) (hl : 0 < lam) (k : ℤ) (c : ℂ) (σ : ℝ → ℝ)
    (u₁ u₂ D s t : ℝ) (hσ : ∀ u ∈ Icc u₁ u₂, DifferentiableAt ℝ σ u)
    (hD : ∀ u ∈ Icc u₁ u₂, |deriv σ u| ≤ D) (hmem : ∀ u ∈ Icc u₁ u₂, σ u ∈ Icc s t) :
    ∀ v₁ ∈ Icc u₁ u₂, ∀ v₂ ∈ Icc u₁ u₂,
      ‖c * Xi b lam k (σ v₁) - c * Xi b lam k (σ v₂)‖ ≤
        ‖c‖ * D * lam * Real.exp (lam * t - b + lam / 2) * Xi0R b lam (s + 1) * |v₁ - v₂| := by
  intro v₁ h1 v₂ h2
  have hdiff : ∀ u ∈ Icc u₁ u₂, DifferentiableAt ℝ (fun v => c * Xi b lam k (σ v)) u :=
    fun u hu => ((differentiable_Xi b lam hl k (σ u)).comp u (hσ u hu)).const_mul c
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun v => c * Xi b lam k (σ v)) hdiff
    (fun u hu => norm_deriv_atom_le_sharp b lam hl k c σ u D s t (hσ u hu) (hD u hu) (hmem u hu))
    (convex_Icc u₁ u₂) h2 h1
  rwa [Real.norm_eq_abs] at this

/-- The sharp constant never exceeds the crude one: `Ξ₀(σ) ≤ IF`. -/
theorem Xi0R_le_IF (b lam : ℝ) (hl : 0 < lam) (σ : ℝ) : Xi0R b lam σ ≤ IF b lam := by
  rw [← integral_Fk b lam hl]
  unfold Xi0R
  exact integral_mono (integrable_FG b lam hl σ) (integrable_Fk b lam hl)
    fun y => mul_le_of_le_one_right (Fk_pos _ _ _).le (gk_le_one _ _)

end Erdos417.I6Lip

#print axioms Erdos417.I6Lip.Xi_zero_eq
#print axioms Erdos417.I6Lip.Xi0R_pos
#print axioms Erdos417.I6Lip.norm_Xi_le_Xi0
#print axioms Erdos417.I6Lip.Xi0R_antitone
#print axioms Erdos417.I6Lip.norm_deriv_Xi_le_sharp
#print axioms Erdos417.I6Lip.Xi_lipschitz_sharp
#print axioms Erdos417.I6Lip.norm_deriv_atom_le_sharp
#print axioms Erdos417.I6Lip.atom_lipschitz_sharp
#print axioms Erdos417.I6Lip.Xi0R_le_IF
