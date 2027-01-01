import Erdos417.LemmaZReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Piece DELTA, item C1: prime boxes versus Lebesgue boxes from Dusart's bound (agent Chopper, 25 Dec 2026)

21-B Lemma 3.1 (DUET_23Dec/21B_L6/NOTES.md) compares the prime measure `μ = Σ_p δ_{u(p)}/p`,
`u = ln ln`, with Lebesgue measure on products of level bands. Here:
* `DusartHyp B` — **CITED HYPOTHESIS, Dusart (2018, Thm 5.6), exactly as quoted in DO_I6/I6_STATUS.md §1**:
  for `x ≥ 10372`, `|Σ_{p ≤ x} 1/p − ln ln x − B| ≤ 1/(10 ln² x) + 4/(15 ln³ x)`. In `u = ln ln x` this is
  `e(u) = 0.1 e^{−2u} + (4/15) e^{−3u}`. (21B's note, line 348, quotes "0.1/log x" from AH. That is a
  transcription slip: the I6 constants use `e(u)`.)
* `interval_mass` (PROVED from `DusartHyp`): `|μ((a,b]) − (b − a)| ≤ e(a) + e(b) ≤ 2 e(a)`.
* `telescope` (PROVED): `|Π x_i − Π y_i| ≤ Σ_i |x_i − y_i| Π_{l<i} |x_l| Π_{l>i} |y_l|`, the telescoping
  step of Lemma 3.1.
* `box_mass` (PROVED from `DusartHyp`): Lemma 3.1 for `G ≡ 1` on a full box:
  `|Π μ(I_i) − Π |I_i|| ≤ Σ_i 2e(a_i) Π_{l<i}(|I_l| + 2e(a_l)) Π_{l>i} |I_l|`.
NOT here: general `G` (bounded variation and convex walls, 21B Corollary 2.3) and the `2M e^{−e^{a}}`
boundary term.
-/

namespace Erdos417C1

open Real Erdos417LemmaZ

/-- Dusart's error function in `u = ln ln x`. -/
noncomputable def eD (u : ℝ) : ℝ := 1 / 10 * exp (-2 * u) + 4 / 15 * exp (-3 * u)

/-- **CITED HYPOTHESIS (Dusart 2018, Thm 5.6).** -/
def DusartHyp (B : ℝ) : Prop :=
  ∀ x : ℝ, 10372 ≤ x →
    |primeRecipSum x - log (log x) - B| ≤ 1 / (10 * (log x) ^ 2) + 4 / (15 * (log x) ^ 3)

/-- prime measure of the band `(a, b]` in `u = ln ln` coordinates: `Σ_{a < u(p) ≤ b} 1/p` -/
noncomputable def primeMass (a b : ℝ) : ℝ := primeRecipSum (exp (exp b)) - primeRecipSum (exp (exp a))

theorem dusart_u (B : ℝ) (hD : DusartHyp B) (u : ℝ) (hu : 10372 ≤ exp (exp u)) :
    |primeRecipSum (exp (exp u)) - u - B| ≤ eD u := by
  have h := hD _ hu
  rw [log_exp, log_exp] at h
  have e2 : 1 / (10 * (exp u) ^ 2) = 1 / 10 * exp (-2 * u) := by
    rw [show (-2 : ℝ) * u = -(2 * u) by ring, exp_neg, ← exp_nat_mul]; push_cast; field_simp
  have e3 : 4 / (15 * (exp u) ^ 3) = 4 / 15 * exp (-3 * u) := by
    rw [show (-3 : ℝ) * u = -(3 * u) by ring, exp_neg, ← exp_nat_mul]; push_cast; field_simp
  unfold eD; rw [← e2, ← e3]; exact h

theorem eD_anti {a b : ℝ} (hab : a ≤ b) : eD b ≤ eD a := by
  unfold eD
  have h2 : exp (-2 * b) ≤ exp (-2 * a) := exp_le_exp.mpr (by linarith)
  have h3 : exp (-3 * b) ≤ exp (-3 * a) := exp_le_exp.mpr (by linarith)
  linarith

/-- **Band mass**: `|μ((a,b]) − (b − a)| ≤ e(a) + e(b) ≤ 2e(a)`. -/
theorem interval_mass (B : ℝ) (hD : DusartHyp B) {a b : ℝ} (hab : a ≤ b)
    (ha : 10372 ≤ exp (exp a)) : |primeMass a b - (b - a)| ≤ 2 * eD a := by
  have hb : 10372 ≤ exp (exp b) := ha.trans (exp_le_exp.mpr (exp_le_exp.mpr hab))
  have h1 := dusart_u B hD a ha
  have h2 := dusart_u B hD b hb
  have h3 := eD_anti hab
  have e : primeMass a b - (b - a) =
      (primeRecipSum (exp (exp b)) - b - B) - (primeRecipSum (exp (exp a)) - a - B) := by
    unfold primeMass; ring
  rw [e]
  calc _ ≤ |primeRecipSum (exp (exp b)) - b - B| + |primeRecipSum (exp (exp a)) - a - B| :=
        abs_sub _ _
    _ ≤ 2 * eD a := by linarith

/-- **Telescoping** (the algebraic step of 21B Lemma 3.1). -/
theorem telescope (x y : ℕ → ℝ) (n : ℕ) :
    |∏ i ∈ Finset.range n, x i - ∏ i ∈ Finset.range n, y i| ≤
      ∑ i ∈ Finset.range n, |x i - y i| * (∏ l ∈ Finset.range i, |x l|) *
        ∏ l ∈ Finset.Ico (i + 1) n, |y l| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have e : (∏ i ∈ Finset.range n, x i) * x n - (∏ i ∈ Finset.range n, y i) * y n =
        (∏ i ∈ Finset.range n, x i - ∏ i ∈ Finset.range n, y i) * y n +
          (∏ i ∈ Finset.range n, x i) * (x n - y n) := by ring
    rw [e]
    have hsplit : ∀ i ∈ Finset.range n, |x i - y i| * (∏ l ∈ Finset.range i, |x l|) *
        ∏ l ∈ Finset.Ico (i + 1) (n + 1), |y l| =
        (|x i - y i| * (∏ l ∈ Finset.range i, |x l|) * ∏ l ∈ Finset.Ico (i + 1) n, |y l|) * |y n| := by
      intro i hi
      rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hi; omega)]
      ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul, Finset.Ico_self, Finset.prod_empty, mul_one]
    calc |(∏ i ∈ Finset.range n, x i - ∏ i ∈ Finset.range n, y i) * y n +
          (∏ i ∈ Finset.range n, x i) * (x n - y n)|
        ≤ |∏ i ∈ Finset.range n, x i - ∏ i ∈ Finset.range n, y i| * |y n| +
            |x n - y n| * ∏ l ∈ Finset.range n, |x l| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, Finset.abs_prod, mul_comm (∏ l ∈ Finset.range n, |x l|)]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right ih (abs_nonneg (y n))
          linarith

/-- **21B Lemma 3.1 for `G ≡ 1` on a full box**, from Dusart's bound. -/
theorem box_mass (B : ℝ) (hD : DusartHyp B) (a b : ℕ → ℝ) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, 10372 ≤ exp (exp (a i))) :
    |∏ i ∈ Finset.range n, primeMass (a i) (b i) - ∏ i ∈ Finset.range n, (b i - a i)| ≤
      ∑ i ∈ Finset.range n, 2 * eD (a i) * (∏ l ∈ Finset.range i, ((b l - a l) + 2 * eD (a l))) *
        ∏ l ∈ Finset.Ico (i + 1) n, (b l - a l) := by
  have hI : ∀ i, |primeMass (a i) (b i) - (b i - a i)| ≤ 2 * eD (a i) := fun i =>
    interval_mass B hD (hab i) (ha i)
  have hpos : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.mpr (hab i)
  have hx : ∀ i, |primeMass (a i) (b i)| ≤ (b i - a i) + 2 * eD (a i) := by
    intro i
    have := abs_sub_abs_le_abs_sub (primeMass (a i) (b i)) (b i - a i)
    rw [abs_of_nonneg (hpos i)] at this
    linarith [hI i]
  refine (telescope (fun i => primeMass (a i) (b i)) (fun i => b i - a i) n).trans
    (Finset.sum_le_sum fun i _ => ?_)
  beta_reduce
  have p1 : ∏ l ∈ Finset.range i, |primeMass (a l) (b l)| ≤
      ∏ l ∈ Finset.range i, ((b l - a l) + 2 * eD (a l)) :=
    Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l _ => hx l)
  have p2 : ∏ l ∈ Finset.Ico (i + 1) n, |b l - a l| = ∏ l ∈ Finset.Ico (i + 1) n, (b l - a l) :=
    Finset.prod_congr rfl fun l _ => abs_of_nonneg (hpos l)
  rw [p2]
  have q0 : 0 ≤ ∏ l ∈ Finset.Ico (i + 1) n, (b l - a l) := Finset.prod_nonneg fun l _ => hpos l
  have q1 : 0 ≤ ∏ l ∈ Finset.range i, |primeMass (a l) (b l)| := Finset.prod_nonneg fun l _ => abs_nonneg _
  have := mul_le_mul (hI i) p1 q1 (by linarith [abs_nonneg (primeMass (a i) (b i) - (b i - a i)), hI i])
  exact mul_le_mul_of_nonneg_right this q0

end Erdos417C1

#print axioms Erdos417C1.dusart_u
#print axioms Erdos417C1.interval_mass
#print axioms Erdos417C1.telescope
#print axioms Erdos417C1.box_mass
