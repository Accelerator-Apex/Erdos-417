import Erdos417.KernelReg

/-!
# Piece LINK made definitional (helper BD-72, 26 Dec 2026)

In `I6Data` the parity terms `Par0`, `Par1` and the four Lemma-S constants `Adv*` are free fields, and the
tails `t0`, `t1` are DEFINED as the remainder of the true coefficients after the main term, the δ-terms
and the parity terms (`I6Structure`). So the LINK hypotheses `hP0, hP1, hA0, hA1, hA2, hA3` of
`theorem1_of_I6pieces` are not a mathematical identity: they say which data we chose.

`I6Data.link X F` replaces those six fields of `X` by the families' integrals and Lemma-S bounds. Then:
* the six LINK equalities hold by `rfl` (`link_Par0` … `link_Advone`);
* `ρ̂, W, S₁, ω, κ, γ_k, δ`'s are those of `X` (`rfl`);
* `link_t0`, `link_t1`: the tails of the linked data are `coefficient/(1+γ) − main − E + Par_F`;
  `link_t0_eq_paper`: if the paper's (I6) holds at `k = 0` with the FAMILY parity terms, the tail is the paper's tail;
* `theorem1_of_I6pieces_linked`: Theorem 1 with NO LINK hypotheses;
* `theorem1_of_I6configs`: the same with `F = C.toFamilies …` and KREG replaced by per-configuration
  continuity and Lipschitz bounds (`regular_toFamilies`).

Consequence: O1e (completeness of the family list) is not lost: it now sits inside piece TAIL, since the tail bound
`‖(X.link F).t_k‖ ≤ T_k` is a bound for the coefficient minus the parity integrals of the listed families only.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory
open scoped Topology

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι) {J : Type} [Fintype J] (F : I6Families J)

/-- `X` with its parity terms and Lemma-S constants taken from the families `F`. -/
noncomputable def link : I6Data ι :=
  { X with
    Par0 := F.Par0
    Par1 := F.Par1
    Adv0hat := F.adv0hat X.ρhat
    Adv0one := F.adv0one
    Advhat := F.advhat X.ω X.κ X.ρhat
    Advone := F.advone X.ω X.κ }

theorem link_ρhat : (X.link F).ρhat = X.ρhat := rfl
theorem link_W : (X.link F).W = X.W := rfl
theorem link_S1 : (X.link F).S1 = X.S1 := rfl
theorem link_ω : (X.link F).ω = X.ω := rfl
theorem link_κ : (X.link F).κ = X.κ := rfl
theorem link_Sw : (X.link F).Sw = X.Sw := rfl

/-- The six LINK equalities, by definition. -/
theorem link_Par0 : (X.link F).Par0 = F.Par0 := rfl
theorem link_Par1 : (X.link F).Par1 = F.Par1 := rfl
theorem link_Adv0hat : (X.link F).Adv0hat = F.adv0hat (X.link F).ρhat := rfl
theorem link_Adv0one : (X.link F).Adv0one = F.adv0one := rfl
theorem link_Advhat : (X.link F).Advhat = F.advhat (X.link F).ω (X.link F).κ (X.link F).ρhat := rfl
theorem link_Advone : (X.link F).Advone = F.advone (X.link F).ω (X.link F).κ := rfl

/-- The tail of the linked data at `k = 0`: the coefficient minus main, δ-term and the FAMILY parity term. -/
theorem link_t0 (ρ : ℝ) : (X.link F).t0 ρ =
    (fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0) / (1 + X.γ₀) -
      (X.W * (X.ρhat - ρ) + X.E0 ρ - F.Par0 ρ) := rfl

theorem link_t1 (ρ : ℝ) : (X.link F).t1 ρ =
    (fourierCoeff P0A 1 - ρ * fourierCoeff P1A 1) / (1 + X.g1) -
      (X.D ρ + X.E1 ρ - X.ω⁻¹ * F.Par1 ρ) := rfl

/-- If the paper's (I6) at `k = 0` holds with the families' parity integrals, the linked tail is the paper's
tail divided by `1 + γ₀`. -/
theorem link_t0_eq_paper (hγ0 : 1 + X.γ₀ ≠ 0) (hW : X.W ≠ 0) (Tnum : ℝ → ℂ) (ρ : ℝ)
    (hI6 : fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0 =
      (1 + X.γ₀) * ((∑ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * (1 + X.del0 i)) - F.Par0 ρ) + Tnum ρ) :
    (X.link F).t0 ρ = Tnum ρ / (1 + X.γ₀) :=
  (X.link F).t0_eq_paper hγ0 hW Tnum ρ hI6

/-- **Theorem 1 from the I6 pieces, LINK discharged by construction.** -/
theorem theorem1_of_I6pieces_linked
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(X.link F).t0 ρ‖ ≤ X.T0)
    (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖(X.link F).t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - F.adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (h8 : (X.link F).toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) :=
  (X.link F).theorem1_of_I6pieces F hγ0 hγ1 hω hrot he0 he1 hδ0 hδ1 ht0 ht1 hden hW hreg hHL
    rfl rfl rfl rfl rfl rfl h8

/-- **Theorem 1 from configuration data** (THEOREM_HL §2(d)): LINK by construction, KREG from
per-configuration continuity and Lipschitz bounds. -/
theorem theorem1_of_I6configs {P : Type} [Fintype P] [DecidableEq J] (C : I6Configs J P)
    (Nm Hm : J → Measure ℝ) (a b : J → ℝ) (ε δ : ℝ)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖(X.link (C.toFamilies Nm Hm a b ε δ X.κ X.ρhat)).t0 ρ‖ ≤ X.T0)
    (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖(X.link (C.toFamilies Nm Hm a b ε δ X.κ X.ρhat)).t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - (C.toFamilies Nm Hm a b ε δ X.κ X.ρhat).adv0one)
    (hW : 0 < X.W)
    (hfin : ∀ j, IsFiniteMeasure (Nm j) ∧ IsFiniteMeasure (Hm j))
    (hδ : 0 < δ) (hL : ∀ j, δ ≤ b j - a j) (hε : 0 ≤ ε)
    (hc0 : ∀ π, Continuous (C.X0 π)) (hc1 : ∀ π, Continuous (C.X1 π))
    (hM0 : ∀ π, 0 ≤ C.M0 π) (hM1 : ∀ π, 0 ≤ C.M1 π)
    (hL0 : ∀ π, ∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
      ‖C.X0 π s - C.X0 π t‖ ≤ C.M0 π * |s - t|)
    (hL1 : ∀ π, ∀ s ∈ Icc (a (C.fam π)) (b (C.fam π)), ∀ t ∈ Icc (a (C.fam π)) (b (C.fam π)),
      ‖C.X1 π s - C.X1 π t‖ ≤ C.M1 π * |s - t|)
    (hHL : (C.toFamilies Nm Hm a b ε δ X.κ X.ρhat).HL)
    (h8 : (X.link (C.toFamilies Nm Hm a b ε δ X.κ X.ρhat)).toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) :=
  X.theorem1_of_I6pieces_linked _ hγ0 hγ1 hω hrot he0 he1 hδ0 hδ1 ht0 ht1 hden hW
    (C.regular_toFamilies Nm Hm a b ε δ X.ω X.κ X.ρhat hω hfin hδ hL hε hc0 hc1 hM0 hM1 hL0 hL1)
    hHL h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.link_t0_eq_paper
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6pieces_linked
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6configs
