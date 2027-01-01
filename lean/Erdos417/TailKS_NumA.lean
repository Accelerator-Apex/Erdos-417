import Erdos417.I6Lip_Sharp

/-!
# Numeric bound for X₀ = Ξ₀(σ*) (item 4a part 2, target (A)) — helper R7-A7

The exponent `φ(y) = b y − λ y²/2 − e^{−λ(y−σ)}` of `F(y) g(y−σ)` is concave, so the integrand lies below
every tangent exponential `exp(φ m + φ'(m)(y−m))`.  This gives a closed-form upper bound for `Xi0R`
by a finite cell sum plus two exponential tails.  The final numeric comparison is kept as an explicit
hypothesis `hNum` (a finite inequality between explicit exp/log expressions).
-/

namespace Erdos417.I6Lip.TailKSNum

open MeasureTheory Set Real Erdos417.I6Lip

/-- the exponent at the tangent point -/
noncomputable def phi (b lam σ m : ℝ) : ℝ := b * m - lam * m ^ 2 / 2 - Real.exp (-lam * (m - σ))

/-- its derivative -/
noncomputable def dphi (b lam σ m : ℝ) : ℝ := b - lam * m + lam * Real.exp (-lam * (m - σ))

/-- tangent exponential -/
noncomputable def T (b lam σ m y : ℝ) : ℝ := Real.exp (phi b lam σ m + dphi b lam σ m * (y - m))

lemma T_eq (b lam σ m y : ℝ) :
    T b lam σ m y = Real.exp (phi b lam σ m - dphi b lam σ m * m) * Real.exp (dphi b lam σ m * y) := by
  unfold T; rw [← Real.exp_add]; ring_nf

lemma FG_le_T (b lam σ : ℝ) (hl : 0 ≤ lam) (m y : ℝ) :
    Fk b lam y * gk lam (y - σ) ≤ T b lam σ m y := by
  unfold Fk gk T phi dphi
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set E := Real.exp (-lam * (m - σ)) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hE : Real.exp (-lam * (y - σ)) = E * Real.exp (-lam * (y - m)) := by
    rw [hEdef, ← Real.exp_add]; ring_nf
  have h1 := Real.add_one_le_exp (-lam * (y - m))
  have h2 : E * (-lam * (y - m) + 1) ≤ E * Real.exp (-lam * (y - m)) :=
    mul_le_mul_of_nonneg_left h1 hEpos.le
  rw [hE]
  nlinarith [mul_nonneg hl (sq_nonneg (y - m))]

lemma continuous_T (b lam σ m : ℝ) : Continuous (T b lam σ m) := by
  unfold T; fun_prop

lemma integral_exp_mul_real (d a c : ℝ) (hd : d ≠ 0) :
    ∫ y in a..c, Real.exp (d * y) = (Real.exp (d * c) - Real.exp (d * a)) / d := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.exp y) hd, integral_exp, smul_eq_mul]
  field_simp

/-- closed-form cell bound with tangent point `m` -/
noncomputable def cellB (b lam σ m a c : ℝ) : ℝ :=
  Real.exp (phi b lam σ m - dphi b lam σ m * m) *
    ((Real.exp (dphi b lam σ m * c) - Real.exp (dphi b lam σ m * a)) / dphi b lam σ m)

lemma cell_le (b lam σ : ℝ) (hl : 0 ≤ lam) (m a c : ℝ) (hac : a ≤ c) (hd : dphi b lam σ m ≠ 0) :
    ∫ y in a..c, Fk b lam y * gk lam (y - σ) ≤ cellB b lam σ m a c := by
  have hmono : ∫ y in a..c, Fk b lam y * gk lam (y - σ) ≤ ∫ y in a..c, T b lam σ m y :=
    intervalIntegral.integral_mono_on hac ((continuous_FG b lam σ).intervalIntegrable _ _)
      ((continuous_T b lam σ m).intervalIntegrable _ _) (fun y _ => FG_le_T b lam σ hl m y)
  refine hmono.trans (le_of_eq ?_)
  simp_rw [T_eq]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_real _ _ _ hd]
  rfl

/-- left tail: `∫_{y ≤ L} ≤ e^{φ(L)}/φ'(L)` when `φ'(L) > 0` -/
lemma left_tail_le (b lam σ : ℝ) (hl : 0 < lam) (L : ℝ) (hd : 0 < dphi b lam σ L) :
    ∫ y in Iic L, Fk b lam y * gk lam (y - σ) ≤ Real.exp (phi b lam σ L) / dphi b lam σ L := by
  have hint : IntegrableOn (T b lam σ L) (Iic L) := by
    rw [show T b lam σ L = fun y => Real.exp (phi b lam σ L - dphi b lam σ L * L) *
      Real.exp (dphi b lam σ L * y) from funext (T_eq b lam σ L)]
    exact (integrableOn_exp_mul_Iic hd L).const_mul _
  have hmono := setIntegral_mono_on (integrable_FG b lam hl σ).integrableOn hint measurableSet_Iic
    (fun y _ => FG_le_T b lam σ hl.le L y)
  refine hmono.trans (le_of_eq ?_)
  simp_rw [T_eq]
  rw [integral_const_mul, integral_exp_mul_Iic hd, mul_div_assoc', ← Real.exp_add]
  ring_nf

/-- right tail: `∫_{y > R} ≤ e^{φ(R)}/(−φ'(R))` when `φ'(R) < 0` -/
lemma right_tail_le (b lam σ : ℝ) (hl : 0 < lam) (R : ℝ) (hd : dphi b lam σ R < 0) :
    ∫ y in Ioi R, Fk b lam y * gk lam (y - σ) ≤ Real.exp (phi b lam σ R) / (-dphi b lam σ R) := by
  have hint : IntegrableOn (T b lam σ R) (Ioi R) := by
    rw [show T b lam σ R = fun y => Real.exp (phi b lam σ R - dphi b lam σ R * R) *
      Real.exp (dphi b lam σ R * y) from funext (T_eq b lam σ R)]
    exact (integrableOn_exp_mul_Ioi hd R).const_mul _
  have hmono := setIntegral_mono_on (integrable_FG b lam hl σ).integrableOn hint measurableSet_Ioi
    (fun y _ => FG_le_T b lam σ hl.le R y)
  refine hmono.trans (le_of_eq ?_)
  simp_rw [T_eq]
  rw [integral_const_mul, integral_exp_mul_Ioi hd, neg_div, div_neg, mul_neg, mul_div_assoc',
    ← Real.exp_add]
  ring_nf

/-- the full cell bound: grid `L + k h`, `k ≤ n`, tangent points `m k`. -/
noncomputable def bound (b lam σ L h : ℝ) (n : ℕ) (m : ℕ → ℝ) : ℝ :=
  Real.exp (phi b lam σ L) / dphi b lam σ L
  + ∑ k ∈ Finset.range n, cellB b lam σ (m k) (L + k * h) (L + (k + 1) * h)
  + Real.exp (phi b lam σ (L + n * h)) / (-dphi b lam σ (L + n * h))

theorem Xi0R_le_bound (b lam σ : ℝ) (hl : 0 < lam) (L h : ℝ) (hh : 0 ≤ h) (n : ℕ) (m : ℕ → ℝ)
    (hdL : 0 < dphi b lam σ L) (hdR : dphi b lam σ (L + n * h) < 0)
    (hd : ∀ k < n, dphi b lam σ (m k) ≠ 0) :
    Xi0R b lam σ ≤ bound b lam σ L h n m := by
  set f := fun y => Fk b lam y * gk lam (y - σ) with hf
  have hI := integrable_FG b lam hl σ
  have e1 := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := L) hI.integrableOn hI.integrableOn
  have e2 := intervalIntegral.integral_interval_add_Ioi (f := f) (a := L) (b := L + n * h)
    hI.integrableOn hI.integrableOn
  have e3 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => L + k * h) (n := n)
    (fun k _ => (continuous_FG b lam σ).intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_mul, add_zero] at e3
  have hcells : ∀ k ∈ Finset.range n, ∫ y in (L + (k : ℕ) * h)..(L + ((k + 1 : ℕ) : ℝ) * h), f y
      ≤ cellB b lam σ (m k) (L + k * h) (L + (k + 1) * h) := by
    intro k hk
    have := cell_le b lam σ hl.le (m k) (L + k * h) (L + (k + 1) * h) (by nlinarith)
      (hd k (Finset.mem_range.mp hk))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hsum := Finset.sum_le_sum hcells
  have hL := left_tail_le b lam σ hl L hdL
  have hR := right_tail_le b lam σ hl (L + n * h) hdR
  unfold Xi0R bound
  rw [← e1, ← e2, ← e3]
  have : (∑ k ∈ Finset.range n, ∫ y in (L + (k : ℕ) * h)..(L + ((k + 1 : ℕ) : ℝ) * h), f y) =
      ∑ k ∈ Finset.range n, ∫ x in (fun k : ℕ => L + k * h) k..(fun k : ℕ => L + k * h) (k + 1), f x := rfl
  rw [← this]
  linarith

/-- `(A)` with the remaining finite numeric comparison as an explicit hypothesis, for every
`σ ≥ σlo` (use a rational `σlo ≤ σ*`; `Xi0R` is antitone). -/
theorem X0_le_of_num (b lam σlo : ℝ) (hl : 0 < lam) (L h : ℝ) (hh : 0 ≤ h) (n : ℕ) (m : ℕ → ℝ)
    (B : ℝ)
    (hdL : 0 < dphi b lam σlo L) (hdR : dphi b lam σlo (L + n * h) < 0)
    (hd : ∀ k < n, dphi b lam σlo (m k) ≠ 0)
    (hNum : bound b lam σlo L h n m ≤ B) :
    ∀ σ ≥ σlo, Xi0R b lam σ ≤ B := fun σ hσ =>
  (Xi0R_antitone b lam hl hσ).trans
    ((Xi0R_le_bound b lam σlo hl L h hh n m hdL hdR hd).trans hNum)


/-! ## Concrete constants of the PC (tailZ/xi.py) -/

/-- `λ = −ln ρ`, `ρ = 0.5425985860984710` -/
noncomputable def lamC : ℝ := -Real.log (5425985860984710 / 10 ^ 16)
/-- `γ = 0.3234575341913807` -/
noncomputable def gamC : ℝ := 3234575341913807 / 10 ^ 16
/-- `b = ln(γ/λ) + λ/2` -/
noncomputable def bC : ℝ := Real.log (gamC / lamC) + lamC / 2

lemma lamC_pos : 0 < lamC := by
  unfold lamC
  have : Real.log (5425985860984710 / 10 ^ 16 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- The finite numeric facts for (A): grid `L = −4`, `h = 1/4`, 40 cells, tangent points at the
cell midpoints, `σlo = 11/40`.  Certified outside Lean by python-flint arb (128-bit balls):
`dphi(L) ≈ 10.459 > 0`, `dphi(6) ≈ −3.981 < 0`, every midpoint `dphi ≠ 0`, `bound ≈ 0.8418854 ≤ 0.8481`
(scripts/num_A_arb.py, runs/num_A_arb.out).  Not yet replayed in Lean. -/
def NumA : Prop :=
  0 < dphi bC lamC (11 / 40) (-4) ∧ dphi bC lamC (11 / 40) (-4 + (40 : ℕ) * (1 / 4)) < 0 ∧
  (∀ k : ℕ, k < 40 → dphi bC lamC (11 / 40) (-4 + ((k : ℝ) + 1 / 2) * (1 / 4)) ≠ 0) ∧
  bound bC lamC (11 / 40) (-4) (1 / 4) 40 (fun k : ℕ => -4 + ((k : ℝ) + 1 / 2) * (1 / 4)) ≤ 8481 / 10000

/-- **(A)**: `Ξ₀(σ) ≤ 0.8481` for every `σ ≥ 11/40` (in particular at `σ* = 0.27505658…`),
given the explicit finite numeric hypothesis `NumA`. -/
theorem X0_le_8481 (hNumA : NumA) : ∀ σ ≥ (11 / 40 : ℝ), Xi0R bC lamC σ ≤ 8481 / 10000 :=
  X0_le_of_num bC lamC (11 / 40) lamC_pos (-4) (1 / 4) (by norm_num) 40
    (fun k : ℕ => -4 + ((k : ℝ) + 1 / 2) * (1 / 4)) (8481 / 10000)
    hNumA.1 hNumA.2.1 hNumA.2.2.1 hNumA.2.2.2

end Erdos417.I6Lip.TailKSNum

#print axioms Erdos417.I6Lip.TailKSNum.Xi0R_le_bound
#print axioms Erdos417.I6Lip.TailKSNum.X0_le_of_num
#print axioms Erdos417.I6Lip.TailKSNum.X0_le_8481
