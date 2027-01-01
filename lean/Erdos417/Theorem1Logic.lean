import Erdos417.Unconditional
import Erdos417.WPrime

/-!
# Theorem 1 (conditional NO) and Theorem 2 (dichotomy): the logic (agent R2-Q5, 24 Dec 2026)

This file formalises THEOREM_HL §5–7 (K-2SO, Lemma 7**_∪ steps 1–5, Theorem 1, Theorem 2) with every
analytic input stated as a named hypothesis:

* `P₀, P₁ : C(AddCircle 1, ℂ)` are `P_{f₀}`, `P_1`, with `R = P₀/P₁` on `[0,1)` (`hR`), `P₁ ≠ 0`;
  Lemma 2b (`Erdos417WPrime.lemma2b`, proved) turns "R constant" into `c_k(f₀) = ρ₀ c_k(1)`, `k = 0,1`.
* `I6Rep` — the I6 representation, as identities valid for every real `ρ`:
  `(c₀(f₀) − ρc₀(1))/(1+γ₀) = W(ρ̂₀ − ρ) + E₀ ρ − P₀ ρ + t₀ ρ` and
  `(c₁(f₀) − ρc₁(1))/(1+γ₁) = D ρ + E₁ ρ − Q₁ ρ + t₁ ρ`, where `E_k` are the δ-error sums, `P₀, Q₁` the parity
  integrals `Σ_j ∫ K^ρ_{j,k} d(N_j − H_j)`, `t_k` the normalised tails; `D ρ = D ρ̂₀ − (ρ − ρ̂₀) S₁`, `S₁ = κW`.
* `Bounds` — the explicit bounds (Lemma 7* for the δ-terms; Lemma S + HL_∪ for the parity terms; tails).
* `I8` — the certified inequality (★★_ε).
Conclusion: `R` is not constant, hence (via `erdos417_unconditional`) `lim V/V′` does not exist.
Theorem 2: without `HL` and `I8`, if `R` is constant then `‖Λ(ρ₀)‖ ≥ ‖D ρ̂₀‖ − Str₁ − Str₀ − T₁ − |κ|T₀`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- `R` is constant on `[0,1)`. -/
def RConst : Prop := ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c

/-- Data of the test (all quantities of Lemma 7**_∪). -/
structure TestData where
  P₀ : C(AddCircle (1 : ℝ), ℂ)
  P₁ : C(AddCircle (1 : ℝ), ℂ)
  W : ℝ
  ρhat : ℝ
  κ : ℝ
  γ₀ : ℂ
  γ₁ : ℂ
  D : ℝ → ℂ
  E₀ : ℝ → ℂ
  E₁ : ℝ → ℂ
  Par₀ : ℝ → ℂ
  Par₁ : ℝ → ℂ
  t₀ : ℝ → ℂ
  t₁ : ℝ → ℂ
  -- bound constants
  B₀ : ℝ
  SA₀ : ℝ
  Sw : ℝ
  Adv₀hat : ℝ
  Adv₀one : ℝ
  Advhat : ℝ
  Advone : ℝ
  T₀ : ℝ
  T₁ : ℝ
  Str₁ : ℝ
  Str₀ : ℝ

namespace TestData

variable (d : TestData)

/-- The deviation moment `Λ(ρ) = Σ_j ∫ L^ρ_j d(N_j − H_j) = Par₁ ρ − κ Par₀ ρ`. -/
def Lam (ρ : ℝ) : ℂ := d.Par₁ ρ - d.κ * d.Par₀ ρ

/-- `e₀**`. -/
noncomputable def e₀ : ℝ := (d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀) / (d.W - d.B₀ * d.Sw - d.Adv₀one)

/-- `R = P_{f₀}/P_1` on `[0,1)`, with `P_1` nowhere zero (Lemma 2a). -/
def RRep : Prop :=
  (∀ t, d.P₁ t ≠ 0) ∧
  ∀ s ∈ Set.Ico (0 : ℝ) 1, (R s : ℂ) = d.P₀ (s : AddCircle (1 : ℝ)) / d.P₁ (s : AddCircle (1 : ℝ))

/-- The I6 representation at `k = 0, 1` (identities in `ρ`), plus the exact algebra of `D`. -/
def I6Rep : Prop :=
  d.γ₀ ≠ -1 ∧ d.γ₁ ≠ -1 ∧
  (∀ ρ : ℝ, (fourierCoeff (⇑d.P₀) 0 - ρ * fourierCoeff (⇑d.P₁) 0) / (1 + d.γ₀) =
      d.W * (d.ρhat - ρ) + d.E₀ ρ - d.Par₀ ρ + d.t₀ ρ) ∧
  (∀ ρ : ℝ, (fourierCoeff (⇑d.P₀) 1 - ρ * fourierCoeff (⇑d.P₁) 1) / (1 + d.γ₁) =
      d.D ρ + d.E₁ ρ - d.Par₁ ρ + d.t₁ ρ) ∧
  (∀ ρ : ℝ, d.D ρ = d.D d.ρhat - ((ρ - d.ρhat : ℝ) : ℂ) * ((d.κ * d.W : ℝ) : ℂ))

/-- The structural bounds (δ-terms and tails; from I6's explicit sizes). -/
def StructBounds : Prop :=
  (∀ ρ : ℝ, ‖d.E₀ ρ‖ ≤ d.B₀ * (d.SA₀ + |ρ - d.ρhat| * d.Sw)) ∧
  (∀ ρ : ℝ, ‖d.t₀ ρ‖ ≤ d.T₀) ∧ (∀ ρ : ℝ, ‖d.t₁ ρ‖ ≤ d.T₁) ∧
  (∀ ρ : ℝ, |ρ - d.ρhat| ≤ d.e₀ → ‖d.E₁ ρ‖ ≤ d.Str₁) ∧
  (∀ ρ : ℝ, |ρ - d.ρhat| ≤ d.e₀ → ‖(d.κ : ℂ) * d.E₀ ρ‖ ≤ d.Str₀) ∧
  0 < d.W - d.B₀ * d.Sw - d.Adv₀one ∧ 0 < d.W

/-- The parity bounds, which Lemma S derives from HL_∪(ε, 𝓕, δ₀). -/
def HLBounds : Prop :=
  (∀ ρ : ℝ, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) ∧
  (∀ ρ : ℝ, ‖d.Lam ρ‖ ≤ d.Advhat + |ρ - d.ρhat| * d.Advone) ∧ 0 ≤ d.Advone

/-- The certified inequality (★★_ε) (input I8). -/
def I8 : Prop :=
  d.Str₁ + d.Str₀ + d.Advhat + d.e₀ * d.Advone + d.T₁ + |d.κ| * d.T₀ < ‖d.D d.ρhat‖

/-- Step 1–2: if `R` is constant, the two identities hold at a real `ρ₀` with left sides `0`. -/
theorem step12 (hR : d.RRep) (h6 : d.I6Rep) (hc : RConst) :
    ∃ ρ₀ : ℝ, 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀ ∧
      0 = d.D ρ₀ + d.E₁ ρ₀ - d.Par₁ ρ₀ + d.t₁ ρ₀ := by
  obtain ⟨ρ₀, h0, h1⟩ := Erdos417WPrime.lemma2b_k01 R d.P₀ d.P₁ hR.1 hR.2 hc
  obtain ⟨-, -, hk0, hk1, -⟩ := h6
  refine ⟨ρ₀, ?_, ?_⟩
  · rw [← hk0 ρ₀, h0, sub_self, zero_div]
  · rw [← hk1 ρ₀, h1, sub_self, zero_div]

/-- Step 3: `|ρ₀ − ρ̂₀| ≤ e₀**`. -/
theorem step3 (hs : d.StructBounds) (hp : ∀ ρ : ℝ, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one)
    (ρ₀ : ℝ) (hk0 : 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀) :
    |ρ₀ - d.ρhat| ≤ d.e₀ := by
  obtain ⟨hE₀, ht₀, -, -, -, hden, hW⟩ := hs
  have hid : ((d.W * (ρ₀ - d.ρhat) : ℝ) : ℂ) = d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀ := by
    push_cast; linear_combination hk0
  have hn : d.W * |ρ₀ - d.ρhat| ≤ ‖d.E₀ ρ₀‖ + ‖d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := by
    have := congrArg norm hid
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hW] at this
    rw [this]
    calc ‖d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀‖ ≤ ‖d.E₀ ρ₀ - d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := norm_add_le _ _
      _ ≤ ‖d.E₀ ρ₀‖ + ‖d.Par₀ ρ₀‖ + ‖d.t₀ ρ₀‖ := by linarith [norm_sub_le (d.E₀ ρ₀) (d.Par₀ ρ₀)]
  have h1 := hE₀ ρ₀; have h2 := hp ρ₀; have h3 := ht₀ ρ₀
  unfold TestData.e₀
  rw [le_div_iff₀ hden]
  nlinarith [abs_nonneg (ρ₀ - d.ρhat)]

/-- Step 4: the exact elimination identity (E). -/
theorem step4 (h6 : d.I6Rep) (ρ₀ : ℝ)
    (hk0 : 0 = d.W * (d.ρhat - ρ₀) + d.E₀ ρ₀ - d.Par₀ ρ₀ + d.t₀ ρ₀)
    (hk1 : 0 = d.D ρ₀ + d.E₁ ρ₀ - d.Par₁ ρ₀ + d.t₁ ρ₀) :
    d.D d.ρhat = -d.E₁ ρ₀ + d.κ * d.E₀ ρ₀ + d.Lam ρ₀ - d.t₁ ρ₀ + d.κ * d.t₀ ρ₀ := by
  obtain ⟨-, -, -, -, hD⟩ := h6
  have := hD ρ₀
  unfold TestData.Lam
  push_cast at this
  rw [this] at hk1
  linear_combination (-1 : ℂ) * hk1 + (d.κ : ℂ) * hk0

/-- **Theorem 2 (dichotomy), from I6 alone.** If `R` is constant then the deviation moment satisfies
`‖Λ(ρ₀)‖ ≥ ‖D ρ̂₀‖ − Str₁ − Str₀ − T₁ − |κ|T₀` at the real `ρ₀` of Lemma 2b, provided `|ρ₀ − ρ̂₀| ≤ e₀**`
(step 3, which needs the k = 0 parity bound). -/
theorem theorem2 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBounds)
    (hp : ∀ ρ : ℝ, ‖d.Par₀ ρ‖ ≤ d.Adv₀hat + |ρ - d.ρhat| * d.Adv₀one) (hc : RConst) :
    ∃ ρ₀ : ℝ, |ρ₀ - d.ρhat| ≤ d.e₀ ∧
      ‖d.D d.ρhat‖ - d.Str₁ - d.Str₀ - d.T₁ - |d.κ| * d.T₀ ≤ ‖d.Lam ρ₀‖ := by
  obtain ⟨ρ₀, hk0, hk1⟩ := d.step12 hR h6 hc
  have he := d.step3 hs hp ρ₀ hk0
  have hE := d.step4 h6 ρ₀ hk0 hk1
  obtain ⟨-, ht₀, ht₁, hE₁, hE₀, -, -⟩ := hs
  refine ⟨ρ₀, he, ?_⟩
  have hκt : ‖(d.κ : ℂ) * d.t₀ ρ₀‖ ≤ |d.κ| * d.T₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht₀ ρ₀) (abs_nonneg _)
  have hb : ‖d.D d.ρhat‖ ≤
      ‖d.E₁ ρ₀‖ + ‖(d.κ : ℂ) * d.E₀ ρ₀‖ + ‖d.Lam ρ₀‖ + ‖d.t₁ ρ₀‖ + ‖(d.κ : ℂ) * d.t₀ ρ₀‖ := by
    have a1 := norm_add_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀ + d.Lam ρ₀ - d.t₁ ρ₀) ((d.κ : ℂ) * d.t₀ ρ₀)
    have a2 := norm_sub_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀ + d.Lam ρ₀) (d.t₁ ρ₀)
    have a3 := norm_add_le (-d.E₁ ρ₀ + (d.κ : ℂ) * d.E₀ ρ₀) (d.Lam ρ₀)
    have a4 := norm_add_le (-d.E₁ ρ₀) ((d.κ : ℂ) * d.E₀ ρ₀)
    rw [norm_neg] at a4
    rw [hE]; linarith
  linarith [hE₁ ρ₀ he, hE₀ ρ₀ he, ht₁ ρ₀]

/-- Step 5 (Lemma 7**_∪): if `R` is constant, `‖D ρ̂₀‖` is at most the right side of (★★_ε). -/
theorem lemma7 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBounds) (hHL : d.HLBounds) (hc : RConst) :
    ‖d.D d.ρhat‖ ≤ d.Str₁ + d.Str₀ + d.Advhat + d.e₀ * d.Advone + d.T₁ + |d.κ| * d.T₀ := by
  obtain ⟨hp, hΛ, hA⟩ := hHL
  obtain ⟨ρ₀, he, hb⟩ := d.theorem2 hR h6 hs hp hc
  have h1 := hΛ ρ₀
  have h2 : |ρ₀ - d.ρhat| * d.Advone ≤ d.e₀ * d.Advone := mul_le_mul_of_nonneg_right he hA
  linarith

/-- **Theorem 1 (conditional NO).** Under `RRep`, I6, the structural bounds, the HL_∪-derived bounds
and the certified (★★_ε), `R` is not constant and `lim V/V′` does not exist. -/
theorem theorem1 (hR : d.RRep) (h6 : d.I6Rep) (hs : d.StructBounds) (hHL : d.HLBounds) (h8 : d.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hnc : ¬ RConst := fun hc => absurd (d.lemma7 hR h6 hs hHL hc) (not_le.mpr h8)
  refine ⟨hnc, fun hL => hnc ?_⟩
  exact erdos417_unconditional.2.1.mp hL

end TestData

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.step3
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.step4
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.lemma7
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem2
