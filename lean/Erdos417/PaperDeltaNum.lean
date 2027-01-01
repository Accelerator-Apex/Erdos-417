import Mathlib
import Erdos417.I6DELTA_Atoms

/-!
# DELTA: the per-atom numeric inequality `hnum` from coarse bounds (helper IT-O, round 3, 26 Dec 2026)

`theorem1_of_I6boxAtoms` (I6DELTA_Atoms) keeps, per atom, the named numeric hypothesis
`hnum : E/‖J‖ + u + (E/‖J‖) u ≤ e`. Here it is reduced to coarse, checkable bounds.

PROVED (standard axioms only):
* `expexp_le`: `exp(−e^a) ≤ 10·(1/10)^500` for `a ≥ 587` (from `eD_cut8`).
* `errn_le`: for every level `a_i ≥ 587` (cut `h₀ ≥ 8`), widths `b_i − a_i ≤ w`, `M, V ≥ 0`:
  `errn a b M V ≤ (n+1)·ε(22M + V)·(w + 2ε)^n`, `ε = (1/10)^500`.
* `atomE_le`: the same for a box atom's `E` (real plus imaginary part).
* `hnum_of_coarse`: `E ≤ εE`, `‖J‖ ≥ j > 0`, `0 ≤ u ≤ ū`, `εE/j + ū + (εE/j) ū ≤ e` ⇒ `hnum`.
* `hnum_box`: **`hnum` discharged** for any box atom with at most `100` levels above the cut (`a_i ≥ 587`), widths
  `≤ 10`, kernel sup/variation `M, V ≤ 10^{10}`, `‖J‖ ≥ 10^{-100}`, union error `0 ≤ u ≤ e/2`, `10^{-200} ≤ e`.
  (`E ≤ 2·101·ε·(23·10^{10})·11^{100} ≤ 10^{-380}`.)
What stays an input: the lower bound `‖J_a‖ ≥ 10^{-100}` (the continuum value `Ξ_k(σ_a)`·union factor, computed),
the union error `u ≤ e/2` (from `union_ratio_PW`), and the kernel's `M, V` (from `‖Ξ_k‖ ≤ Ξ₀ ≤ 0.8481` and the
derivative bound of I6Lip_Sharp; any value `≤ 10^{10}` suffices here).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Real Erdos417C1

namespace DeltaNum

set_option exponentiation.threshold 600

open DeltaChain

/-- `ε = (1/10)^500` -/
noncomputable def eps : ℝ := (1 / 10) ^ 500

theorem eps_nonneg : 0 ≤ eps := by unfold eps; positivity

theorem expexp_le {a : ℝ} (ha : 587 ≤ a) : exp (-exp a) ≤ 10 * eps := by
  have h1 : exp (-exp a) ≤ exp (-2 * a) := by
    apply Real.exp_le_exp.mpr
    have := Real.add_one_le_exp a
    have h2 : 2 * a ≤ exp a := by
      have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a)
      nlinarith
    linarith
  have h2 : exp (-2 * a) ≤ 10 * eD a := by
    unfold eD; have := Real.exp_pos (-3 * a); linarith
  have h3 := eD_cut8 ha
  unfold eps; linarith

theorem errn_le {n : ℕ} (a b : Fin (n + 1) → ℝ) (M V w : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (ha : ∀ i, 587 ≤ a i) (hab : ∀ i, a i ≤ b i) (hw : ∀ i, b i - a i ≤ w) :
    errn a b M V ≤ (n + 1) * (eps * (22 * M + V) * (w + 2 * eps) ^ n) := by
  unfold errn
  have hterm : ∀ i : Fin (n + 1), (eD (a i) * (2 * M + V) + 2 * M * exp (-exp (a i))) *
      ∏ j, ((b (i.succAbove j) - a (i.succAbove j)) + 2 * eD (a (i.succAbove j))) ≤
      eps * (22 * M + V) * (w + 2 * eps) ^ n := by
    intro i
    have he := eD_cut8 (ha i)
    have hx := expexp_le (ha i)
    have heD0 : ∀ u, 0 ≤ eD u := fun u => by unfold eD; positivity
    have h1 : eD (a i) * (2 * M + V) + 2 * M * exp (-exp (a i)) ≤ eps * (22 * M + V) := by
      have : eD (a i) * (2 * M + V) ≤ eps * (2 * M + V) := by
        unfold eps; exact mul_le_mul_of_nonneg_right he (by linarith)
      have : 2 * M * exp (-exp (a i)) ≤ 2 * M * (10 * eps) := mul_le_mul_of_nonneg_left hx (by linarith)
      nlinarith
    have h2 : ∏ j, ((b (i.succAbove j) - a (i.succAbove j)) + 2 * eD (a (i.succAbove j))) ≤
        ∏ _j : Fin n, (w + 2 * eps) := by
      refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
      · have := hab (i.succAbove j); have := heD0 (a (i.succAbove j)); linarith
      · have := hw (i.succAbove j); have := eD_cut8 (ha (i.succAbove j)); unfold eps; linarith
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h0 : 0 ≤ eD (a i) * (2 * M + V) + 2 * M * exp (-exp (a i)) := by
      have := heD0 (a i); positivity
    have hp0 : 0 ≤ ∏ j, ((b (i.succAbove j) - a (i.succAbove j)) + 2 * eD (a (i.succAbove j))) :=
      Finset.prod_nonneg fun j _ => by
        have := hab (i.succAbove j); have := heD0 (a (i.succAbove j)); linarith
    have hE0 : 0 ≤ eps * (22 * M + V) := mul_nonneg eps_nonneg (by linarith)
    exact mul_le_mul h1 h2 hp0 hE0
  calc _ ≤ ∑ _i : Fin (n + 1), eps * (22 * M + V) * (w + 2 * eps) ^ n := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- a box atom's `E` -/
theorem atomE_le (x : BoxAtom) (w : ℝ) (hMr : 0 ≤ x.Mr) (hVr : 0 ≤ x.Vr) (hMi : 0 ≤ x.Mi) (hVi : 0 ≤ x.Vi)
    (ha : ∀ i, 587 ≤ x.a i) (hab : ∀ i, x.a i ≤ x.b i) (hw : ∀ i, x.b i - x.a i ≤ w) :
    x.E ≤ (x.n + 1) * (eps * (22 * x.Mr + x.Vr) * (w + 2 * eps) ^ x.n) +
      (x.n + 1) * (eps * (22 * x.Mi + x.Vi) * (w + 2 * eps) ^ x.n) := by
  unfold BoxAtom.E
  exact add_le_add (errn_le x.a x.b x.Mr x.Vr w hMr hVr ha hab hw) (errn_le x.a x.b x.Mi x.Vi w hMi hVi ha hab hw)

/-- `hnum` from coarse bounds -/
theorem hnum_of_coarse (E J u εE j ub e : ℝ) (hE0 : 0 ≤ E) (hE : E ≤ εE) (hj : 0 < j) (hJ : j ≤ J)
    (hu0 : 0 ≤ u) (hu : u ≤ ub) (hfin : εE / j + ub + εE / j * ub ≤ e) :
    E / J + u + E / J * u ≤ e := by
  have hJ0 : 0 < J := lt_of_lt_of_le hj hJ
  have h1 : E / J ≤ εE / j := by
    calc E / J ≤ εE / J := div_le_div_of_nonneg_right hE hJ0.le
      _ ≤ εE / j := div_le_div_of_nonneg_left (hE0.trans hE) hj hJ
  have h0 : 0 ≤ E / J := div_nonneg hE0 hJ0.le
  have h2 : E / J * u ≤ εE / j * ub := mul_le_mul h1 hu hu0 (h0.trans h1)
  linarith

/-- the size `2·101·ε·(23·10^{10})·11^{100} ≤ 10^{-380}` -/
theorem size_bound : 2 * (101 * (eps * (23 * 10 ^ 10) * (11 : ℝ) ^ 100)) ≤ (1 / 10) ^ 380 := by
  unfold eps; norm_num

/-- **`hnum` discharged for coarse box atoms.** -/
theorem hnum_box (x : BoxAtom) (u e : ℝ) (hn : x.n ≤ 100)
    (hMr : 0 ≤ x.Mr) (hVr : 0 ≤ x.Vr) (hMi : 0 ≤ x.Mi) (hVi : 0 ≤ x.Vi)
    (hMr' : x.Mr ≤ 10 ^ 10) (hVr' : x.Vr ≤ 10 ^ 10) (hMi' : x.Mi ≤ 10 ^ 10) (hVi' : x.Vi ≤ 10 ^ 10)
    (ha : ∀ i, 587 ≤ x.a i) (hab : ∀ i, x.a i ≤ x.b i) (hw : ∀ i, x.b i - x.a i ≤ 10)
    (hJ : (1 / 10) ^ 100 ≤ ‖x.J‖) (hu0 : 0 ≤ u) (hu : u ≤ e / 2) (he1 : (1 / 10) ^ 200 ≤ e) :
    x.E / ‖x.J‖ + u + x.E / ‖x.J‖ * u ≤ e := by
  have hE := atomE_le x 10 hMr hVr hMi hVi ha hab hw
  have hε := eps_nonneg
  have hq : (10 + 2 * eps) ^ x.n ≤ (11 : ℝ) ^ 100 := by
    have h1 : 10 + 2 * eps ≤ 11 := by unfold eps; norm_num
    calc (10 + 2 * eps) ^ x.n ≤ 11 ^ x.n := pow_le_pow_left₀ (by linarith) h1 _
      _ ≤ 11 ^ 100 := pow_le_pow_right₀ (by norm_num) hn
  have hn' : (x.n : ℝ) + 1 ≤ 101 := by
    have : (x.n : ℝ) ≤ 100 := by exact_mod_cast hn
    linarith
  have hpart : ∀ M V : ℝ, 0 ≤ M → 0 ≤ V → M ≤ 10 ^ 10 → V ≤ 10 ^ 10 →
      (x.n + 1) * (eps * (22 * M + V) * (10 + 2 * eps) ^ x.n) ≤
        101 * (eps * (23 * 10 ^ 10) * (11 : ℝ) ^ 100) := by
    intro M V hM hV hM' hV'
    have hq0 : 0 ≤ (10 + 2 * eps) ^ x.n := pow_nonneg (by linarith) _
    have h1 : eps * (22 * M + V) ≤ eps * (23 * 10 ^ 10) := mul_le_mul_of_nonneg_left (by linarith) hε
    have h2 : eps * (22 * M + V) * (10 + 2 * eps) ^ x.n ≤ eps * (23 * 10 ^ 10) * (11 : ℝ) ^ 100 :=
      mul_le_mul h1 hq hq0 (mul_nonneg hε (by norm_num))
    exact mul_le_mul hn' h2 (mul_nonneg (mul_nonneg hε (by linarith)) hq0) (by norm_num)
  have hEb : x.E ≤ (1 / 10) ^ 380 := by
    have := hpart _ _ hMr hVr hMr' hVr'
    have := hpart _ _ hMi hVi hMi' hVi'
    linarith [size_bound]
  have hE0 : 0 ≤ x.E := by
    unfold BoxAtom.E errn
    have heD0 : ∀ u, 0 ≤ eD u := fun u => by unfold eD; positivity
    refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_) (Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_)
    · have := heD0 (x.a i); positivity
    · exact Finset.prod_nonneg fun j _ => by
        have := hab (i.succAbove j); have := heD0 (x.a (i.succAbove j)); linarith
    · have := heD0 (x.a i); positivity
    · exact Finset.prod_nonneg fun j _ => by
        have := hab (i.succAbove j); have := heD0 (x.a (i.succAbove j)); linarith
  refine hnum_of_coarse x.E ‖x.J‖ u ((1 / 10) ^ 380) ((1 / 10) ^ 100) (e / 2) e hE0 hEb (by positivity) hJ hu0 hu ?_
  have hk : (1 / 10 : ℝ) ^ 380 / (1 / 10) ^ 100 = (1 / 10) ^ 280 := by
    rw [div_eq_iff (by positivity), ← pow_add]
  rw [hk]
  have h280 : (1 / 10 : ℝ) ^ 280 ≤ (1 / 10) ^ 200 / 4 := by norm_num
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 280]

/-- coarse hypotheses of `hnum_box` for one atom -/
def Coarse (x : BoxAtom) (u e : ℝ) : Prop :=
  x.n ≤ 100 ∧ 0 ≤ x.Mr ∧ 0 ≤ x.Vr ∧ 0 ≤ x.Mi ∧ 0 ≤ x.Vi ∧ x.Mr ≤ 10 ^ 10 ∧ x.Vr ≤ 10 ^ 10 ∧ x.Mi ≤ 10 ^ 10 ∧
    x.Vi ≤ 10 ^ 10 ∧ (∀ i, 587 ≤ x.a i) ∧ (∀ i, x.b i - x.a i ≤ 10) ∧ (1 / 10) ^ 100 ≤ ‖x.J‖ ∧ 0 ≤ u ∧ u ≤ e / 2

theorem hnum_of_Coarse (x : BoxAtom) (u e : ℝ) (hg : x.Good) (hc : Coarse x u e) (he : (1 / 10) ^ 200 ≤ e) :
    x.E / ‖x.J‖ + u + x.E / ‖x.J‖ * u ≤ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hc
  exact hnum_box x u e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hg.1 h11 h12 h13 h14 he

end DeltaNum

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-- **Theorem 1 from the I6 pieces, DELTA by coarse box atoms** (`hnum0`, `hnum1` of `theorem1_of_I6boxAtoms`
replaced by `DeltaNum.Coarse` per atom and `10^{-200} ≤ e_k`). -/
theorem theorem1_of_I6boxAtoms_coarse {J : Type} [Fintype J] (F : I6Families J) (B : ℝ)
    (hD : Erdos417C1.DusartHyp B)
    (at0 at1 : ι → DeltaChain.BoxAtom) (r0 r1 : ι → ℂ) (u0 u1 : ι → ℝ)
    (hd0 : ∀ i, X.del0 i = r0 i * ((at0 i).S / (at0 i).J) - 1)
    (hd1 : ∀ i, X.del1 i = r1 i * ((at1 i).S / (at1 i).J) - 1)
    (hg0 : ∀ i, (at0 i).Good) (hg1 : ∀ i, (at1 i).Good)
    (hJ0 : ∀ i, (at0 i).J ≠ 0) (hJ1 : ∀ i, (at1 i).J ≠ 0)
    (hr0 : ∀ i, ‖r0 i - 1‖ ≤ u0 i) (hr1 : ∀ i, ‖r1 i - 1‖ ≤ u1 i)
    (hc0 : ∀ i, DeltaNum.Coarse (at0 i) (u0 i) X.e0) (hc1 : ∀ i, DeltaNum.Coarse (at1 i) (u1 i) X.e1)
    (hsz0 : (1 / 10) ^ 200 ≤ X.e0) (hsz1 : (1 / 10) ^ 200 ≤ X.e1)
    (hγ0 : X.γ₀ ≠ -1) (hγ1 : 1 + X.γ₁ ≠ 0) (hω : ‖X.ω‖ = 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ))
    (ht0 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ‖X.t0 ρ‖ ≤ X.T0) (ht1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ‖X.t1 ρ‖ ≤ X.T1)
    (hden : 0 < X.W - X.e0 * X.Sw - X.Adv0one) (hW : 0 < X.W)
    (hreg : F.Regular X.ω X.κ X.ρhat) (hHL : F.HL)
    (hP0 : X.Par0 = F.Par0) (hP1 : X.Par1 = F.Par1)
    (hA0 : X.Adv0hat = F.adv0hat X.ρhat) (hA1 : X.Adv0one = F.adv0one)
    (hA2 : X.Advhat = F.advhat X.ω X.κ X.ρhat) (hA3 : X.Advone = F.advone X.ω X.κ)
    (h8 : X.toTestData.I8) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  X.theorem1_of_I6boxAtoms F B hD at0 at1 r0 r1 u0 u1 hd0 hd1 hg0 hg1 hJ0 hJ1 hr0 hr1
    (fun i => DeltaNum.hnum_of_Coarse _ _ _ (hg0 i) (hc0 i) hsz0)
    (fun i => DeltaNum.hnum_of_Coarse _ _ _ (hg1 i) (hc1 i) hsz1)
    hγ0 hγ1 hω hrot (le_trans (by positivity) hsz0) (le_trans (by positivity) hsz1) ht0 ht1 hden hW hreg hHL
    hP0 hP1 hA0 hA1 hA2 hA3 h8

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaNum.errn_le
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaNum.hnum_of_coarse
#print axioms OAI.TotientAsymptotic.Erdos417F.DeltaNum.hnum_box
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6boxAtoms_coarse
