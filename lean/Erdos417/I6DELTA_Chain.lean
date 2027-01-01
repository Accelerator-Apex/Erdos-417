import Mathlib
import Erdos417.I6Bounds
import Erdos417.I6SL_ShiftLaw
import Erdos417.I6C1_General

/-!
# Piece DELTA: the chain to `hδ0`, `hδ1` of `theorem1_of_I6pieces` (helper IT-O, round 2, 26 Dec 2026)

Paper form (DO_I6/I6_STATUS.md §1 (C1)–(C3), AZI3_O2/I6_REDUCED.md T1): the atom term of (I6) is
`A_a f_a Ξ_k(σ_a)(1 + δ_{a,k})`, where `Ξ_k(σ_a)` is the continuum (Lebesgue) value of the atom's
`k`-th kernel and `1 + δ_{a,k}` is the ratio (true value)/(continuum value). Two effects make it:
(C1) primes → Lebesgue (21B Lemma 2.2/3.1, here `box2_general` and the files `I6C1_*`), an ABSOLUTE
error `‖S − J‖ ≤ E`; (C2) the union over witnesses at perturbed thresholds (21B Lemma 5.2, here
`lemma52_concrete`), a RATIO `r = P_W(t)/P_W(t')` with `|log r| ≤ Σ D_h`. So
`δ_{a,k} = r · (S/J) − 1`. (C3, Kubilius) enters the same way as a further ratio; it is not in Lean.

PROVED here (standard axioms only):
* `rel_of_abs`, `rel_compose`, `exp_sub_one_abs_le`, `union_ratio`: the algebra
  `‖r (S/J) − 1‖ ≤ E/‖J‖ + u + (E/‖J‖) u` with `u = exp(Σ D_h) − 1` (union ratio from Lemma 5.2).
* `delta_of_atom`, `hδ_of_atoms`: `‖δ_{a,k}‖ ≤ e_k` for every atom, from those inputs and ONE numeric
  inequality per atom (`hnum`, an explicit named hypothesis: the C1/C2 sizes against `e_k`).
* `atom_box2`: the C1 input for a two-level atom with a COMPLEX C¹ kernel (k = 1 coefficient) from
  `DusartHyp` through `box2_general` (real and imaginary parts).
* `theorem1_of_I6atoms`: `theorem1_of_I6pieces` with `hδ0`, `hδ1` replaced by the atom inputs.
* `absorb`, `theorem1_absorbed`: the certificates CertI8C/CertI8Z have `e_bin = 0` (`B₀ = 0`). A data
  set with δ's and `e_k > 0` is turned into one with `δ = 0`, `e_k = 0` by moving `E_k(ρ)` into the
  tail: `T_k' = T_k + e_k(…)`. So the δ-bounds are compatible with those certificates once their
  `cT0`, `cT1` margins cover `e_k(…)` (`theorem1_absorbed` needs I8 only for the absorbed data).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory Real
open scoped Topology

namespace DeltaChain

/-! ## 1. Relative-error algebra -/

theorem rel_of_abs {S J : ℂ} (hJ : J ≠ 0) {E : ℝ} (h : ‖S - J‖ ≤ E) :
    ‖S / J - 1‖ ≤ E / ‖J‖ := by
  have e : S / J - 1 = (S - J) / J := by field_simp
  rw [e, norm_div]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

theorem rel_compose {δ1 δ2 : ℂ} {e1 e2 : ℝ} (h1 : ‖δ1‖ ≤ e1) (h2 : ‖δ2‖ ≤ e2) :
    ‖(1 + δ1) * (1 + δ2) - 1‖ ≤ e1 + e2 + e1 * e2 := by
  have e : (1 + δ1) * (1 + δ2) - 1 = δ1 + δ2 + δ1 * δ2 := by ring
  rw [e]
  have n1 := norm_nonneg δ1
  have n2 := norm_nonneg δ2
  calc ‖δ1 + δ2 + δ1 * δ2‖ ≤ ‖δ1 + δ2‖ + ‖δ1 * δ2‖ := norm_add_le _ _
    _ ≤ ‖δ1‖ + ‖δ2‖ + ‖δ1‖ * ‖δ2‖ := by
        rw [norm_mul]; linarith [norm_add_le δ1 δ2]
    _ ≤ e1 + e2 + e1 * e2 := by nlinarith [mul_le_mul h1 h2 n2 (n1.trans h1)]

theorem exp_sub_one_abs_le (x : ℝ) : |exp x - 1| ≤ exp |x| - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [add_one_le_exp x])]
  · rw [abs_of_neg hx, abs_of_neg (by linarith [Real.exp_lt_one_iff.mpr hx] : exp x - 1 < 0)]
    have hy := exp_pos x
    have hm : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    nlinarith [sq_nonneg (1 - exp x), exp_pos (-x)]

/-- the union ratio from a log-Lipschitz bound (21B Lemma 5.2 form) -/
theorem union_ratio {P P' D : ℝ} (hP : 0 < P) (hP' : 0 < P') (h : |log P - log P'| ≤ D) :
    ‖((P / P' : ℝ) : ℂ) - 1‖ ≤ exp D - 1 := by
  have e : P / P' = exp (log P - log P') := by
    rw [exp_sub, exp_log hP, exp_log hP']
  have h' : ((P / P' : ℝ) : ℂ) - 1 = ((P / P' - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h', Complex.norm_real, Real.norm_eq_abs, e]
  exact (exp_sub_one_abs_le _).trans (by linarith [exp_le_exp.mpr h])

/-- **21B Lemma 5.2 as a ratio, for the concrete union weight `P_W` (PROVED).** -/
theorem union_ratio_PW {H W : Type} [Fintype H] [Fintype W] [Nonempty W] (t t' : H → W → ℝ)
    (D : H → ℝ) (hD0 : ∀ h, 0 ≤ D h) (hD : ∀ h η, |t h η - t' h η| ≤ D h) :
    ‖((Erdos417SL.PW t / Erdos417SL.PW t' : ℝ) : ℂ) - 1‖ ≤ exp (∑ h, D h) - 1 :=
  union_ratio (Erdos417SL.PW_pos t) (Erdos417SL.PW_pos t')
    (Erdos417SL.lemma52_concrete t t' D hD0 hD)

/-! ## 2. One atom: `δ = r (S/J) − 1` -/

/-- **Per-atom δ bound (PROVED).** `S` the prime-side value, `J ≠ 0` the continuum value with
`‖S − J‖ ≤ E` (C1), `r` the union ratio with `‖r − 1‖ ≤ u` (C2); `hnum` is the numeric comparison. -/
theorem delta_of_atom {S J r : ℂ} {E u e : ℝ} (hJ : J ≠ 0) (hE : ‖S - J‖ ≤ E) (hr : ‖r - 1‖ ≤ u)
    (hnum : E / ‖J‖ + u + E / ‖J‖ * u ≤ e) : ‖r * (S / J) - 1‖ ≤ e := by
  have h1 := rel_of_abs hJ hE
  have e1 : r * (S / J) = (1 + (S / J - 1)) * (1 + (r - 1)) := by ring
  rw [e1]
  have := rel_compose h1 hr
  linarith

/-- The atom inputs of piece DELTA for one `k`: for each atom `i`, the prime-side value `S i`, the
continuum value `J i`, the union ratio `r i`, the C1 error `E i` and the union error `u i`. -/
structure AtomInputs (ι : Type) where
  S : ι → ℂ
  J : ι → ℂ
  r : ι → ℂ
  E : ι → ℝ
  u : ι → ℝ

namespace AtomInputs

variable {ι : Type} (A : AtomInputs ι)

/-- `δ_i = r_i (S_i / J_i) − 1` -/
noncomputable def del (i : ι) : ℂ := A.r i * (A.S i / A.J i) - 1

/-- what the C1 and C2 lemmas deliver (`hC1`, `hC2`), the continuum values nonzero, and the numeric
comparison with `e` (named hypothesis `hnum`) -/
def Valid (e : ℝ) : Prop :=
  ∀ i, A.J i ≠ 0 ∧ ‖A.S i - A.J i‖ ≤ A.E i ∧ ‖A.r i - 1‖ ≤ A.u i ∧
    A.E i / ‖A.J i‖ + A.u i + A.E i / ‖A.J i‖ * A.u i ≤ e

theorem del_bound {e : ℝ} (hv : A.Valid e) (i : ι) : ‖A.del i‖ ≤ e := by
  obtain ⟨h1, h2, h3, h4⟩ := hv i
  exact delta_of_atom h1 h2 h3 h4

end AtomInputs

/-! ## 3. The C1 input for a two-level atom with a complex C¹ kernel (from `DusartHyp`) -/

open Erdos417C1G in
/-- prime-side value of a two-level box with a real kernel -/
noncomputable def realS (a1 b1 a2 b2 : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc ⌊exp (exp a1)⌋₊ ⌊exp (exp b1)⌋₊, ∑ m ∈ Finset.Ioc ⌊exp (exp a2)⌋₊ ⌊exp (exp b2)⌋₊,
      G (log (log k)) (log (log m)) * cP k * cP m

/-- continuum value of a two-level box with a real kernel -/
noncomputable def realJ (a1 b1 a2 b2 : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in a1..b1, ∫ v in a2..b2, G u v

/-- prime-side value of a two-level box with complex kernel `Gr + i Gi` -/
noncomputable def boxS (a1 b1 a2 b2 : ℝ) (Gr Gi : ℝ → ℝ → ℝ) : ℂ :=
  (realS a1 b1 a2 b2 Gr : ℂ) + (realS a1 b1 a2 b2 Gi : ℂ) * Complex.I

/-- continuum value of the same box -/
noncomputable def boxJ (a1 b1 a2 b2 : ℝ) (Gr Gi : ℝ → ℝ → ℝ) : ℂ :=
  (realJ a1 b1 a2 b2 Gr : ℂ) + (realJ a1 b1 a2 b2 Gi : ℂ) * Complex.I

open Erdos417C1 in
/-- the C1 error of `box2_general` -/
noncomputable def err2 (a1 b1 a2 b2 M V : ℝ) : ℝ :=
  eD a2 * (2 * M + V) * ((b1 - a1) + 2 * eD a1) + eD a1 * (2 * M + V) * (b2 - a2)

/-- the regularity hypotheses of `box2_general` for one real kernel -/
def Reg2 (a1 b1 a2 b2 M V : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ G1 G2 : ℝ → ℝ → ℝ, Continuous (Function.uncurry G) ∧
    (∀ u v, HasDerivAt (fun u => G u v) (G1 u v) u) ∧ (∀ v, Continuous fun u => G1 u v) ∧
    (∀ u v, HasDerivAt (G u) (G2 u v) v) ∧ (∀ u, Continuous (G2 u)) ∧
    (∀ u v, u ∈ Icc a1 b1 → v ∈ Icc a2 b2 → |G u v| ≤ M) ∧
    (∀ v ∈ Icc a2 b2, ∫ u in a1..b1, |G1 u v| ≤ V) ∧
    (∀ u ∈ Icc a1 b1, ∫ v in a2..b2, |G2 u v| ≤ V)

open Erdos417C1 Erdos417C1G in
theorem real_box2 (B : ℝ) (hD : DusartHyp B) {a1 b1 a2 b2 M V : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (ha1 : 10372 ≤ exp (exp a1)) (ha2 : 10372 ≤ exp (exp a2)) (G : ℝ → ℝ → ℝ)
    (hG : Reg2 a1 b1 a2 b2 M V G) :
    |∑ k ∈ Finset.Ioc ⌊exp (exp a1)⌋₊ ⌊exp (exp b1)⌋₊, ∑ m ∈ Finset.Ioc ⌊exp (exp a2)⌋₊ ⌊exp (exp b2)⌋₊,
        G (log (log k)) (log (log m)) * cP k * cP m - ∫ u in a1..b1, ∫ v in a2..b2, G u v| ≤
      err2 a1 b1 a2 b2 M V := by
  obtain ⟨G1, G2, c, d1, c1, d2, c2, hM, hV1, hV2⟩ := hG
  exact box2_general B hD h1 h2 ha1 ha2 G G1 G2 c d1 c1 d2 c2 hM hV1 hV2

/-- **C1 for a two-level atom with a complex C¹ kernel (PROVED from `DusartHyp`)**:
`‖S − J‖ ≤ err(Re) + err(Im)`. -/
theorem atom_box2 (B : ℝ) (hD : Erdos417C1.DusartHyp B) {a1 b1 a2 b2 Mr Vr Mi Vi : ℝ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ha1 : 10372 ≤ exp (exp a1)) (ha2 : 10372 ≤ exp (exp a2))
    (Gr Gi : ℝ → ℝ → ℝ) (hr : Reg2 a1 b1 a2 b2 Mr Vr Gr) (hi : Reg2 a1 b1 a2 b2 Mi Vi Gi) :
    ‖boxS a1 b1 a2 b2 Gr Gi - boxJ a1 b1 a2 b2 Gr Gi‖ ≤
      err2 a1 b1 a2 b2 Mr Vr + err2 a1 b1 a2 b2 Mi Vi := by
  have er : |realS a1 b1 a2 b2 Gr - realJ a1 b1 a2 b2 Gr| ≤ err2 a1 b1 a2 b2 Mr Vr :=
    real_box2 B hD h1 h2 ha1 ha2 Gr hr
  have ei : |realS a1 b1 a2 b2 Gi - realJ a1 b1 a2 b2 Gi| ≤ err2 a1 b1 a2 b2 Mi Vi :=
    real_box2 B hD h1 h2 ha1 ha2 Gi hi
  set xr := realS a1 b1 a2 b2 Gr
  set xi := realS a1 b1 a2 b2 Gi
  set yr := realJ a1 b1 a2 b2 Gr
  set yi := realJ a1 b1 a2 b2 Gi
  have e : boxS a1 b1 a2 b2 Gr Gi - boxJ a1 b1 a2 b2 Gr Gi =
      ((xr - yr : ℝ) : ℂ) + ((xi - yi : ℝ) : ℂ) * Complex.I := by
    unfold boxS boxJ; push_cast; ring
  rw [e]
  calc ‖((xr - yr : ℝ) : ℂ) + ((xi - yi : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((xr - yr : ℝ) : ℂ)‖ + ‖((xi - yi : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |xr - yr| + |xi - yi| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := add_le_add er ei

end DeltaChain

/-! ## 4. Wiring into `theorem1_of_I6pieces` -/

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-- **Theorem 1 from the named I6 pieces, with DELTA given by atom inputs.** `hδ0`, `hδ1` of
`theorem1_of_I6pieces` are PROVED from `A0.Valid X.e0`, `A1.Valid X.e1` (C1 + C2 + numeric). -/
theorem theorem1_of_I6atoms {J : Type} [Fintype J] (F : I6Families J)
    (A0 A1 : DeltaChain.AtomInputs ι) (hd0 : X.del0 = A0.del) (hd1 : X.del1 = A1.del)
    (hv0 : A0.Valid X.e0) (hv1 : A1.Valid X.e1)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ)
    (h8 : X.toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  have hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0 := fun i => by rw [hd0]; exact A0.del_bound hv0 i
  have hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1 := fun i => by rw [hd1]; exact A1.del_bound hv1 i
  exact X.theorem1_of_I6pieces F hγ0 hγ1 hω hrot he0 he1 hδ0 hδ1 ht0 ht1 hden hW hreg hHL
    hP0 hP1 hA0 hA1 hA2 hA3 h8

/-! ## 5. Absorbing δ into the tails (compatibility with the `e_bin = 0` certificates) -/

/-- the data with `δ = 0`, `e = 0` and the tails enlarged by the δ-sums; `R` bounds `|ρ − ρ̂|` on `[0,1]` -/
noncomputable def absorb (R : ℝ) : I6Data ι :=
  { X with
    del0 := fun _ => 0
    del1 := fun _ => 0
    e0 := 0
    e1 := 0
    T0 := X.T0 + X.e0 * (X.SA0 + R * X.Sw)
    T1 := X.T1 + X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + R * ∑ i, ‖X.z i‖) }

theorem absorb_t0 (R ρ : ℝ) : (X.absorb R).t0 ρ = X.t0 ρ + X.E0 ρ := by
  have hE : (X.absorb R).E0 ρ = 0 := by simp [absorb, E0]
  have hw : (X.absorb R).W = X.W := rfl
  have hr : (X.absorb R).ρhat = X.ρhat := rfl
  have hg : (X.absorb R).γ₀ = X.γ₀ := rfl
  have hp : (X.absorb R).Par0 = X.Par0 := rfl
  simp only [t0, hE, hw, hr, hg, hp]
  show _ = _ / (1 + X.γ₀) - (X.W * (X.ρhat - ρ) + X.E0 ρ - X.Par0 ρ) + X.E0 ρ
  ring

theorem absorb_t1 (R ρ : ℝ) : (X.absorb R).t1 ρ = X.t1 ρ + X.E1 ρ := by
  have hE : (X.absorb R).E1 ρ = 0 := by simp [absorb, E1]
  have hD : (X.absorb R).D ρ = X.D ρ := rfl
  have hg : (X.absorb R).g1 = X.g1 := rfl
  have hp : (X.absorb R).Par1r ρ = X.Par1r ρ := rfl
  simp only [t1, hE, hD, hg, hp]
  ring

/-- **Absorption (PROVED)**: the DELTA bounds and the tail bounds of `X` give the tail bounds of the
δ-free data `X.absorb R`, whenever `|ρ − ρ̂| ≤ R` on `[0,1]`. -/
theorem absorb_tails {R : ℝ} (hR : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ R) (hω : ‖X.ω‖ = 1)
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1) :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ‖(X.absorb R).t0 ρ‖ ≤ (X.absorb R).T0) ∧
    (∀ ρ ∈ Icc (0 : ℝ) 1, ‖(X.absorb R).t1 ρ‖ ≤ (X.absorb R).T1) := by
  have hSw : 0 ≤ X.Sw := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hSz : 0 ≤ ∑ i, ‖X.z i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  constructor
  · intro ρ hρ
    rw [absorb_t0]
    have h := X.E0_bound hδ0 ρ
    have k : X.e0 * (X.SA0 + |ρ - X.ρhat| * X.Sw) ≤ X.e0 * (X.SA0 + R * X.Sw) := by
      apply mul_le_mul_of_nonneg_left _ he0
      linarith [mul_le_mul_of_nonneg_right (hR ρ hρ) hSw]
    show _ ≤ X.T0 + X.e0 * (X.SA0 + R * X.Sw)
    linarith [norm_add_le (X.t0 ρ) (X.E0 ρ), ht0 ρ hρ]
  · intro ρ hρ
    rw [absorb_t1]
    have h := X.E1_bound hω hδ1 ρ
    have k : X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + |ρ - X.ρhat| * ∑ i, ‖X.z i‖) ≤
        X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + R * ∑ i, ‖X.z i‖) := by
      apply mul_le_mul_of_nonneg_left _ he1
      linarith [mul_le_mul_of_nonneg_right (hR ρ hρ) hSz]
    show _ ≤ X.T1 + X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + R * ∑ i, ‖X.z i‖)
    linarith [norm_add_le (X.t1 ρ) (X.E1 ρ), ht1 ρ hρ]

/-- **Theorem 1 with δ absorbed (PROVED from the pieces)**: DELTA (any `e_k ≥ 0`) + TAIL + HL + KREG +
positivity, with I8 required only for the δ-free data `X.absorb R` (the form of the `e_bin = 0`
certificates CertI8C/CertI8Z, whose `cT0`, `cT1` must then cover the enlarged `T_k`). -/
theorem theorem1_absorbed {J : Type} [Fintype J] (F : I6Families J) {R : ℝ}
    (hR : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ - X.ρhat| ≤ R)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (he0 : 0 ≤ X.e0) (he1 : 0 ≤ X.e1)
    (hδ0 : ∀ i, ‖X.del0 i‖ ≤ X.e0) (hδ1 : ∀ i, ‖X.del1 i‖ ≤ X.e1)
    (ht0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.Adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ)
    (h8 : (X.absorb R).toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) := by
  obtain ⟨ht0', ht1'⟩ := X.absorb_tails hR hω he0 he1 hδ0 hδ1 ht0 ht1
  set Y := X.absorb R
  have hrot' : Y.S1 = Y.ω * ((Y.κ * Y.W : ℝ) : ℂ) := hrot
  have hden' : 0 < Y.W - Y.e0 * Y.Sw - Y.Adv0one := by
    show 0 < X.W - 0 * X.Sw - X.Adv0one
    linarith
  exact Y.theorem1_of_I6pieces F hγ0 hγ1 hω hrot' le_rfl le_rfl (fun _ => by simp [Y, absorb])
    (fun _ => by simp [Y, absorb]) ht0' ht1' hden' hW hreg hHL hP0 hP1 hA0 hA1 hA2 hA3 h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.union_ratio_PW
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.delta_of_atom
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.atom_box2
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6atoms
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.absorb_tails
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_absorbed
