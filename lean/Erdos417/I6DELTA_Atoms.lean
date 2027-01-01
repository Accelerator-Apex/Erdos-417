import Mathlib
import Erdos417.I6C1_Boxn
import Erdos417.I6DELTA_Chain

/-!
# Piece DELTA: concrete box atoms with convex walls, every number of levels (helper IT-O, round 2)

An atom's `k`-th kernel on `j = n+1` levels is `1_K (G_r + i G_i)` (complex for `k = 1`), with
`K` the wall region (convex, inside the closed box). `S` = its value against the product of the prime
measures `μP` (the prime box sum), `J` = against Lebesgue (`Ξ_k(σ_a)` before the union factor).

PROVED here (standard axioms only):
* `BoxAtom.c1`: `‖S − J‖ ≤ E` from `DusartHyp` (`boxn_wall` on real and imaginary parts), with
  `E = Σ_i [e(a_i)(2M+V) + 2M exp(−e^{a_i})] Π_{l≠i}(|I_l| + 2e(a_l))` for each part.
* `valid_of_boxAtoms`: the atom inputs of piece DELTA are `Valid e` (so `‖δ_{a,k}‖ ≤ e`) for any list of
  box atoms, union ratios `r` with `‖r − 1‖ ≤ u` (`union_ratio_PW` gives `u = exp(Σ D_h) − 1`), the
  continuum values nonzero, and the NAMED numeric hypothesis `hnum` per atom.
* `theorem1_of_I6boxAtoms`: `theorem1_of_I6pieces` with `hδ0`, `hδ1` discharged in this way.
* `eD_level2`, `eD_cut8`: the sizes of `e(u)` checked by `norm_num`: `e(3.74) ≤ 6.1·10⁻⁵` (lowest level-2
  band edge, I6_STATUS (C1)/O1a) and `e(u) ≤ 10⁻⁵⁰⁰` for `u ≥ 587` (cut `h0 ≥ 8`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set MeasureTheory Real Erdos417C1 Erdos417C1N
open scoped Topology

namespace DeltaChain

/-- the C1 error of `boxn_wall` -/
noncomputable def errn {n : ℕ} (a b : Fin (n + 1) → ℝ) (M V : ℝ) : ℝ :=
  ∑ i, (eD (a i) * (2 * M + V) + 2 * M * exp (-exp (a i))) *
    ∏ j, ((b (i.succAbove j) - a (i.succAbove j)) + 2 * eD (a (i.succAbove j)))

/-- the hypotheses of `boxn_wall` on one real kernel -/
def RegN {n : ℕ} (a b : Fin (n + 1) → ℝ) (M V : ℝ) (G : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  Continuous G ∧ ∃ Gd : Fin (n + 1) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ i w t, HasDerivAt (fun t => G (Fin.insertNth i t w)) (Gd i w t) t) ∧
    (∀ i w, Continuous (Gd i w)) ∧ (∀ x ∈ Icc a b, |G x| ≤ M) ∧
    (∀ i w, w ∈ Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)) →
      ∫ t in a i..b i, |Gd i w t| ≤ V)

/-- one atom: `j = n+1` levels `(a_i, b_i]`, wall region `K`, kernel `G_r + i G_i` -/
structure BoxAtom where
  n : ℕ
  a : Fin (n + 1) → ℝ
  b : Fin (n + 1) → ℝ
  K : Set (Fin (n + 1) → ℝ)
  Gr : (Fin (n + 1) → ℝ) → ℝ
  Gi : (Fin (n + 1) → ℝ) → ℝ
  Mr : ℝ
  Vr : ℝ
  Mi : ℝ
  Vi : ℝ

namespace BoxAtom

variable (x : BoxAtom)

/-- prime-side value (product of the prime measures) -/
noncomputable def S : ℂ :=
  ((∫ y, x.K.indicator x.Gr y ∂(Measure.pi fun i => μP (x.a i) (x.b i)) : ℝ) : ℂ) +
    ((∫ y, x.K.indicator x.Gi y ∂(Measure.pi fun i => μP (x.a i) (x.b i)) : ℝ) : ℂ) * Complex.I

/-- continuum value (Lebesgue) -/
noncomputable def J : ℂ :=
  ((∫ y, x.K.indicator x.Gr y ∂(Measure.pi fun i => μL (x.a i) (x.b i)) : ℝ) : ℂ) +
    ((∫ y, x.K.indicator x.Gi y ∂(Measure.pi fun i => μL (x.a i) (x.b i)) : ℝ) : ℂ) * Complex.I

noncomputable def E : ℝ := errn x.a x.b x.Mr x.Vr + errn x.a x.b x.Mi x.Vi

/-- the standing hypotheses of an atom -/
def Good : Prop :=
  (∀ i, x.a i ≤ x.b i) ∧ (∀ i, 10372 ≤ exp (exp (x.a i))) ∧ Convex ℝ x.K ∧ MeasurableSet x.K ∧
    x.K ⊆ Icc x.a x.b ∧ RegN x.a x.b x.Mr x.Vr x.Gr ∧ RegN x.a x.b x.Mi x.Vi x.Gi

theorem real_part (B : ℝ) (hD : DusartHyp B) (hg : x.Good) (G : (Fin (x.n + 1) → ℝ) → ℝ) (M V : ℝ)
    (hG : RegN x.a x.b M V G) :
    |(∫ y, x.K.indicator G y ∂(Measure.pi fun i => μP (x.a i) (x.b i))) -
        ∫ y, x.K.indicator G y ∂(Measure.pi fun i => μL (x.a i) (x.b i))| ≤ errn x.a x.b M V := by
  obtain ⟨hab, ha, hK, hKm, hKb, -, -⟩ := hg
  obtain ⟨hc, Gd, h1, h2, h3, h4⟩ := hG
  exact boxn_wall B hD x.a x.b hab ha x.K hK hKm hKb G hc Gd h1 h2 M V h3 h4

/-- **C1 for a box atom with convex walls and a complex kernel (PROVED from `DusartHyp`).** -/
theorem c1 (B : ℝ) (hD : DusartHyp B) (hg : x.Good) : ‖x.S - x.J‖ ≤ x.E := by
  have er := x.real_part B hD hg x.Gr x.Mr x.Vr hg.2.2.2.2.2.1
  have ei := x.real_part B hD hg x.Gi x.Mi x.Vi hg.2.2.2.2.2.2
  set pr := ∫ y, x.K.indicator x.Gr y ∂(Measure.pi fun i => μP (x.a i) (x.b i))
  set pi' := ∫ y, x.K.indicator x.Gi y ∂(Measure.pi fun i => μP (x.a i) (x.b i))
  set lr := ∫ y, x.K.indicator x.Gr y ∂(Measure.pi fun i => μL (x.a i) (x.b i))
  set li := ∫ y, x.K.indicator x.Gi y ∂(Measure.pi fun i => μL (x.a i) (x.b i))
  have e : x.S - x.J = ((pr - lr : ℝ) : ℂ) + ((pi' - li : ℝ) : ℂ) * Complex.I := by
    unfold S J; push_cast; ring
  rw [e]
  calc ‖((pr - lr : ℝ) : ℂ) + ((pi' - li : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((pr - lr : ℝ) : ℂ)‖ + ‖((pi' - li : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |pr - lr| + |pi' - li| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ x.E := add_le_add er ei

end BoxAtom

/-- **DELTA atom inputs are valid for box atoms (PROVED from `DusartHyp`, given `hnum`).** -/
theorem valid_of_boxAtoms {ι : Type} (B : ℝ) (hD : DusartHyp B) (atoms : ι → BoxAtom)
    (r : ι → ℂ) (u : ι → ℝ) (e : ℝ) (hgood : ∀ i, (atoms i).Good) (hJ : ∀ i, (atoms i).J ≠ 0)
    (hr : ∀ i, ‖r i - 1‖ ≤ u i)
    (hnum : ∀ i, (atoms i).E / ‖(atoms i).J‖ + u i + (atoms i).E / ‖(atoms i).J‖ * u i ≤ e) :
    (AtomInputs.mk (fun i => (atoms i).S) (fun i => (atoms i).J) r (fun i => (atoms i).E) u).Valid e :=
  fun i => ⟨hJ i, (atoms i).c1 B hD (hgood i), hr i, hnum i⟩

/-! ## Numeric sizes of `e(u)` (checked by `norm_num`) -/

theorem exp_one_ge : (27182818283 / 10000000000 : ℝ) ≤ exp 1 := by
  have := Real.exp_one_gt_d9
  norm_num at this ⊢
  linarith

theorem exp_nat_ge (k : ℕ) : (27182818283 / 10000000000 : ℝ) ^ k ≤ exp k := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) exp_one_ge k

/-- `e(3.74) ≤ 6.1·10⁻⁵` (21B §2: `e(3.74) = 6.0·10⁻⁵`, the lowest level-2 band edge) -/
theorem eD_level2 : eD (374 / 100) ≤ 61 / 1000000 := by
  have h3 : (27182818283 / 10000000000 : ℝ) ^ 3 ≤ exp 3 := by exact_mod_cast exp_nat_ge 3
  have h74 : (20957 / 10000 : ℝ) ≤ exp (74 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 74 / 100 by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hE : (27182818283 / 10000000000 : ℝ) ^ 3 * (20957 / 10000) ≤ exp (374 / 100) := by
    rw [show (374 / 100 : ℝ) = 3 + 74 / 100 by norm_num, exp_add]
    exact mul_le_mul h3 h74 (by norm_num) (exp_pos _).le
  set y := exp (374 / 100)
  have e2 : exp (-2 * (374 / 100)) = (y ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * (374 / 100) = -(374 / 100 + 374 / 100) by ring, exp_neg, exp_add, sq]
  have e3 : exp (-3 * (374 / 100)) = (y ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) * (374 / 100) = -(374 / 100 + 374 / 100 + 374 / 100) by ring, exp_neg, exp_add,
      exp_add]
    ring
  unfold eD
  rw [e2, e3]
  have hy0 : (42 : ℝ) ≤ y := le_trans (by norm_num) hE
  have i2 : (y ^ 2)⁻¹ ≤ ((42 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hy0 2)
  have i3 : (y ^ 3)⁻¹ ≤ ((42 : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hy0 3)
  calc 1 / 10 * (y ^ 2)⁻¹ + 4 / 15 * (y ^ 3)⁻¹
      ≤ 1 / 10 * ((42 : ℝ) ^ 2)⁻¹ + 4 / 15 * ((42 : ℝ) ^ 3)⁻¹ := by gcongr
    _ ≤ 61 / 1000000 := by norm_num

/-- `e(u) ≤ 10⁻⁵⁰⁰` for `u ≥ 587` (cut `h0 ≥ 8`; 21B §2 "< 1e-500 at h0 ≥ 8") -/
theorem eD_cut8 {u : ℝ} (hu : 587 ≤ u) : eD u ≤ (1 / 10) ^ 500 := by
  refine (Erdos417C1.eD_anti hu).trans ?_
  have hE : (27 / 10 : ℝ) ^ 587 ≤ exp 587 := by
    have := exp_nat_ge 587
    push_cast at this
    exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 587) this
  have h7 : (10 : ℝ) ^ 3 ≤ (27 / 10) ^ 7 := by norm_num
  have h6 : (10 : ℝ) ^ 2 ≤ (27 / 10) ^ 6 := by norm_num
  have hpow : (10 : ℝ) ^ 251 ≤ (27 / 10) ^ 587 := by
    have e1 : (10 : ℝ) ^ 251 = ((10 : ℝ) ^ 3) ^ 83 * (10 : ℝ) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have e2 : (27 / 10 : ℝ) ^ 587 = ((27 / 10 : ℝ) ^ 7) ^ 83 * (27 / 10 : ℝ) ^ 6 := by
      rw [← pow_mul, ← pow_add]
    rw [e1, e2]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h7 83) h6 (by norm_num) (by positivity)
  set y := exp (587 : ℝ)
  have hy0 : (10 : ℝ) ^ 251 ≤ y := hpow.trans hE
  have hy1 : (1 : ℝ) ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy0
  have e2 : exp (-2 * 587) = (y ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * 587 = -(587 + 587) by ring, exp_neg, exp_add, sq]
  have e3 : exp (-3 * 587) = (y ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) * 587 = -(587 + 587 + 587) by ring, exp_neg, exp_add, exp_add]
    ring
  unfold eD
  rw [e2, e3]
  have hq2 : (10 : ℝ) ^ 502 ≤ y ^ 2 := by
    rw [show (502 : ℕ) = 251 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hy0 2
  have hq3 : (10 : ℝ) ^ 502 ≤ y ^ 3 := hq2.trans (pow_le_pow_right₀ hy1 (by norm_num))
  have i2 : (y ^ 2)⁻¹ ≤ ((10 : ℝ) ^ 502)⁻¹ := inv_anti₀ (by positivity) hq2
  have i3 : (y ^ 3)⁻¹ ≤ ((10 : ℝ) ^ 502)⁻¹ := inv_anti₀ (by positivity) hq3
  have hq : ((10 : ℝ) ^ 502)⁻¹ = (1 / 10) ^ 500 * (1 / 100) := by
    rw [show (502 : ℕ) = 500 + 2 by norm_num, pow_add, mul_inv, ← inv_pow, one_div, one_div]
    norm_num
  rw [hq] at i2 i3
  have hq0 : (0 : ℝ) ≤ (1 / 10) ^ 500 := by positivity
  generalize (1 / 10 : ℝ) ^ 500 = q at i2 i3 hq0 ⊢
  generalize (y ^ 2)⁻¹ = A at i2 ⊢
  generalize (y ^ 3)⁻¹ = C at i3 ⊢
  linarith

end DeltaChain

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-- **Theorem 1 from the named I6 pieces with DELTA discharged by box atoms.** For each atom `i` and
`k ∈ {0,1}`: a box atom (levels, convex wall, C¹ kernel), a union ratio, `del_k i = r (S/J) − 1`, and the
named numeric inequality `hnum_k`. Everything else is as in `theorem1_of_I6pieces`. -/
theorem theorem1_of_I6boxAtoms {J : Type} [Fintype J] (F : I6Families J) (B : ℝ)
    (hD : Erdos417C1.DusartHyp B)
    (at0 at1 : ι → DeltaChain.BoxAtom) (r0 r1 : ι → ℂ) (u0 u1 : ι → ℝ)
    (hd0 : ∀ i, X.del0 i = r0 i * ((at0 i).S / (at0 i).J) - 1)
    (hd1 : ∀ i, X.del1 i = r1 i * ((at1 i).S / (at1 i).J) - 1)
    (hg0 : ∀ i, (at0 i).Good) (hg1 : ∀ i, (at1 i).Good)
    (hJ0 : ∀ i, (at0 i).J ≠ 0) (hJ1 : ∀ i, (at1 i).J ≠ 0)
    (hr0 : ∀ i, ‖r0 i - 1‖ ≤ u0 i) (hr1 : ∀ i, ‖r1 i - 1‖ ≤ u1 i)
    (hnum0 : ∀ i, (at0 i).E / ‖(at0 i).J‖ + u0 i + (at0 i).E / ‖(at0 i).J‖ * u0 i ≤ X.e0)
    (hnum1 : ∀ i, (at1 i).E / ‖(at1 i).J‖ + u1 i + (at1 i).E / ‖(at1 i).J‖ * u1 i ≤ X.e1)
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
  refine X.theorem1_of_I6atoms F
    (DeltaChain.AtomInputs.mk (fun i => (at0 i).S) (fun i => (at0 i).J) r0 (fun i => (at0 i).E) u0)
    (DeltaChain.AtomInputs.mk (fun i => (at1 i).S) (fun i => (at1 i).J) r1 (fun i => (at1 i).E) u1)
    (funext hd0) (funext hd1)
    (DeltaChain.valid_of_boxAtoms B hD at0 r0 u0 X.e0 hg0 hJ0 hr0 hnum0)
    (DeltaChain.valid_of_boxAtoms B hD at1 r1 u1 X.e1 hg1 hJ1 hr1 hnum1)
    hγ0 hγ1 hω hrot he0 he1 ht0 ht1 hden hW hreg hHL hP0 hP1 hA0 hA1 hA2 hA3 h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.BoxAtom.c1
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.valid_of_boxAtoms
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.eD_level2
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaChain.eD_cut8
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6boxAtoms
