import Erdos417.I6Bounds

/-!
# Piece KREG reduced to per-configuration bounds (agent Chopper, 25 Dec 2026)

THEOREM_HL §2(d): `K_{j,k}(f; u) = Σ_{π ∈ 𝒫_j} φ_π(f) X_{π,k}(u)`, a finite sum over the configurations of
family `j`, with f-free upper kernels `X_{π,k}` (C¹) and bottom factors `φ_π(1) = 1`, `φ_π(f₀) = f_{τ_π}`.
`I6Configs.toFamilies` builds the parity families of `I6Bounds` from this data, and
`regular_toFamilies` PROVES `F.Regular` (piece KREG) from: finite measures, boxes `≥ δ`, `ε ≥ 0`,
continuity of each `X_{π,k}`, and a Lipschitz bound `M_{π,k}` for each `X_{π,k}` on its box
(`lip_of_deriv`: e.g. `M = sup ‖X′‖` for C¹ kernels). The family Lipschitz constants are
`Σ_π |φ_π − ρ̂| M_{π,0}`, `Σ_π M_{π,0}`, `Σ_π |φ_π − ρ̂| (M_{π,1} + |κ| M_{π,0})`, `Σ_π (M_{π,1} + |κ| M_{π,0})`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Set MeasureTheory

/-- Lipschitz bound for a finite combination `Σ c_π X_π`. -/
theorem lip_sum {P : Type} [Fintype P] (c : P → ℂ) (X : P → ℝ → ℂ) (M : P → ℝ) (a b : ℝ)
    (hX : ∀ π, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖X π s - X π t‖ ≤ M π * |s - t|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖(∑ π, c π * X π s) - ∑ π, c π * X π t‖ ≤ (∑ π, ‖c π‖ * M π) * |s - t| := by
  intro s hs t ht
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ π, (c π * X π s - c π * X π t)‖ ≤ ∑ π, ‖c π * X π s - c π * X π t‖ := norm_sum_le _ _
    _ ≤ ∑ π, ‖c π‖ * M π * |s - t| := Finset.sum_le_sum fun π _ => by
        rw [← mul_sub, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hX π s hs t ht) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- Lipschitz bound from a derivative bound on an interval (C¹ kernels). -/
theorem lip_of_deriv (G : ℝ → ℂ) (a b M : ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ G x)
    (hM : ∀ x ∈ Icc a b, ‖deriv G x‖ ≤ M) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖G s - G t‖ ≤ M * |s - t| := by
  intro s hs t ht
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := G) hd hM (convex_Icc a b) ht hs
  rwa [Real.norm_eq_abs] at this

/-- Configuration data of the parity families. -/
structure I6Configs (J P : Type) [Fintype J] [Fintype P] where
  fam : P → J
  φ : P → ℝ
  X0 : P → ℝ → ℂ
  X1 : P → ℝ → ℂ
  M0 : P → ℝ
  M1 : P → ℝ

namespace I6Configs

variable {J P : Type} [Fintype J] [Fintype P] [DecidableEq J] (C : I6Configs J P)

/-- indicator of family `j`, times a coefficient -/
def ind (j : J) (π : P) (x : ℂ) : ℂ := if C.fam π = j then x else 0

noncomputable def toFamilies (Nm Hm : J → Measure ℝ) (a b : J → ℝ) (ε δ : ℝ) (κ ρhat : ℝ) :
    I6Families J where
  Nm := Nm
  Hm := Hm
  a := a
  b := b
  K0f j t := ∑ π, C.ind j π (C.φ π) * C.X0 π t
  K01 j t := ∑ π, C.ind j π 1 * C.X0 π t
  K1f j t := ∑ π, C.ind j π (C.φ π) * C.X1 π t
  K11 j t := ∑ π, C.ind j π 1 * C.X1 π t
  M0hat j := ∑ π, ‖C.ind j π ((C.φ π - ρhat : ℝ) : ℂ)‖ * C.M0 π
  M01 j := ∑ π, ‖C.ind j π 1‖ * C.M0 π
  MLhat j := ∑ π, ‖C.ind j π ((C.φ π - ρhat : ℝ) : ℂ)‖ * (C.M1 π + |κ| * C.M0 π)
  MLb j := ∑ π, ‖C.ind j π 1‖ * (C.M1 π + |κ| * C.M0 π)
  ε := ε
  δ := δ

/-- **KREG PROVED** from per-configuration continuity and Lipschitz bounds. -/
theorem regular_toFamilies (Nm Hm : J → Measure ℝ) (a b : J → ℝ) (ε δ : ℝ) (ω : ℂ) (κ ρhat : ℝ)
    (hω : ‖ω‖ = 1)
    (hfin : ∀ j, IsFiniteMeasure (Nm j) ∧ IsFiniteMeasure (Hm j))
    (hδ : 0 < δ) (hL : ∀ j, δ ≤ b j - a j) (hε : 0 ≤ ε)
    (hc0 : ∀ π, Continuous (C.X0 π)) (hc1 : ∀ π, Continuous (C.X1 π))
    (hM0 : ∀ π, 0 ≤ C.M0 π) (hM1 : ∀ π, 0 ≤ C.M1 π)
    (hL0 : ∀ π, ∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
      ‖C.X0 π s - C.X0 π t‖ ≤ C.M0 π * |s - t|)
    (hL1 : ∀ π, ∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
      ‖C.X1 π s - C.X1 π t‖ ≤ C.M1 π * |s - t|) :
    (C.toFamilies Nm Hm a b ε δ κ ρhat).Regular ω κ ρhat := by
  set F := C.toFamilies Nm Hm a b ε δ κ ρhat with hF
  -- Lipschitz bounds of the configurations, extended by 0 outside the family
  have hind : ∀ (j : J) (π : P) (x : ℂ) (Y : ℝ → ℂ) (M : ℝ),
      (∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
        ‖Y s - Y t‖ ≤ M * |s - t|) →
      ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j),
        ‖C.ind j π x * Y s - C.ind j π x * Y t‖ ≤ ‖C.ind j π x‖ * M * |s - t| := by
    intro j π x Y M hY s hs t ht
    unfold ind
    split_ifs with h
    · rw [← mul_sub, norm_mul, mul_assoc]
      subst h
      exact mul_le_mul_of_nonneg_left (hY s hs t ht) (norm_nonneg _)
    · simp
  have hsum : ∀ (j : J) (c : P → ℂ) (Y : P → ℝ → ℂ) (M : P → ℝ),
      (∀ π, ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j),
        ‖c π * Y π s - c π * Y π t‖ ≤ ‖c π‖ * M π * |s - t|) →
      ∀ s ∈ Icc (a j) (b j), ∀ t ∈ Icc (a j) (b j),
        ‖(∑ π, c π * Y π s) - ∑ π, c π * Y π t‖ ≤ (∑ π, ‖c π‖ * M π) * |s - t| := by
    intro j c Y M hY s hs t ht
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ π, (c π * Y π s - c π * Y π t)‖ ≤ ∑ π, ‖c π * Y π s - c π * Y π t‖ := norm_sum_le _ _
      _ ≤ ∑ π, ‖c π‖ * M π * |s - t| := Finset.sum_le_sum fun π _ => hY π s hs t ht
      _ = _ := by rw [Finset.sum_mul]
  -- the combined upper kernel `ω⁻¹ X₁ − κ X₀`
  have hYL : ∀ π, ∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
      ‖(ω⁻¹ * C.X1 π s - κ * C.X0 π s) - (ω⁻¹ * C.X1 π t - κ * C.X0 π t)‖ ≤
        (C.M1 π + |κ| * C.M0 π) * |s - t| := by
    intro π s hs t ht
    have e : (ω⁻¹ * C.X1 π s - κ * C.X0 π s) - (ω⁻¹ * C.X1 π t - κ * C.X0 π t) =
        ω⁻¹ * (C.X1 π s - C.X1 π t) - (κ : ℂ) * (C.X0 π s - C.X0 π t) := by ring
    rw [e]
    have h1 : ‖ω⁻¹ * (C.X1 π s - C.X1 π t)‖ ≤ C.M1 π * |s - t| := by
      rw [norm_mul, norm_inv, hω, inv_one, one_mul]; exact hL1 π s hs t ht
    have h2 : ‖(κ : ℂ) * (C.X0 π s - C.X0 π t)‖ ≤ |κ| * (C.M0 π * |s - t|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hL0 π s hs t ht) (abs_nonneg _)
    have h3 := norm_sub_le (ω⁻¹ * (C.X1 π s - C.X1 π t)) ((κ : ℂ) * (C.X0 π s - C.X0 π t))
    nlinarith
  refine ⟨hfin, fun j => ⟨?_, ?_, ?_, ?_⟩, hδ, hL, hε, fun j => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuous_finset_sum _ fun π _ => continuous_const.mul (hc0 π)
  · exact continuous_finset_sum _ fun π _ => continuous_const.mul (hc0 π)
  · exact continuous_finset_sum _ fun π _ => continuous_const.mul (hc1 π)
  · exact continuous_finset_sum _ fun π _ => continuous_const.mul (hc1 π)
  · exact Finset.sum_nonneg fun π _ => mul_nonneg (norm_nonneg _) (hM0 π)
  · exact Finset.sum_nonneg fun π _ => mul_nonneg (norm_nonneg _) (hM0 π)
  · exact Finset.sum_nonneg fun π _ =>
      mul_nonneg (norm_nonneg _) (add_nonneg (hM1 π) (mul_nonneg (abs_nonneg _) (hM0 π)))
  · exact Finset.sum_nonneg fun π _ =>
      mul_nonneg (norm_nonneg _) (add_nonneg (hM1 π) (mul_nonneg (abs_nonneg _) (hM0 π)))
  · intro j s hs t ht
    -- rewrite each kernel combination as one sum over configurations
    have e0 : ∀ u, F.K0f j u - ρhat * F.K01 j u =
        ∑ π, C.ind j π ((C.φ π - ρhat : ℝ) : ℂ) * C.X0 π u := by
      intro u
      show (∑ π, C.ind j π (C.φ π) * C.X0 π u) - ρhat * ∑ π, C.ind j π 1 * C.X0 π u = _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      unfold ind; split_ifs <;> push_cast <;> ring
    have eL : ∀ u, F.La ω κ j u - ρhat * F.Lb ω κ j u =
        ∑ π, C.ind j π ((C.φ π - ρhat : ℝ) : ℂ) * (ω⁻¹ * C.X1 π u - κ * C.X0 π u) := by
      intro u
      show (ω⁻¹ * (∑ π, C.ind j π (C.φ π) * C.X1 π u) - κ * ∑ π, C.ind j π (C.φ π) * C.X0 π u) -
          ρhat * (ω⁻¹ * (∑ π, C.ind j π 1 * C.X1 π u) - κ * ∑ π, C.ind j π 1 * C.X0 π u) = _
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      unfold ind; split_ifs <;> push_cast <;> ring
    have eLb : ∀ u, F.Lb ω κ j u = ∑ π, C.ind j π 1 * (ω⁻¹ * C.X1 π u - κ * C.X0 π u) := by
      intro u
      show ω⁻¹ * (∑ π, C.ind j π 1 * C.X1 π u) - κ * ∑ π, C.ind j π 1 * C.X0 π u = _
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e0 s, e0 t]
      exact hsum j _ _ _ (fun π => hind j π _ _ _ (hL0 π)) s hs t ht
    · exact hsum j _ _ _ (fun π => hind j π _ _ _ (hL0 π)) s hs t ht
    · rw [eL s, eL t]
      exact hsum j _ (fun π u => ω⁻¹ * C.X1 π u - κ * C.X0 π u) _
        (fun π => hind j π _ _ _ (hYL π)) s hs t ht
    · rw [eLb s, eLb t]
      exact hsum j _ (fun π u => ω⁻¹ * C.X1 π u - κ * C.X0 π u) _
        (fun π => hind j π _ _ _ (hYL π)) s hs t ht

end I6Configs

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.lip_sum
#print axioms OAI.TotientAsymptotic.Erdos417F.lip_of_deriv
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Configs.regular_toFamilies
