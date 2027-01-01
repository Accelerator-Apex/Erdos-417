import Erdos417.TailKS_NumA
import Erdos417.TailKS_NumExp

/-!
# Cell lemma for the numeric replay of `NumA` (helper R7-A7)

`sinh x ≤ x · exp(x²/6)` for `x ≥ 0` (termwise series comparison, `6ⁿ n! ≤ (2n+1)!`), hence the tangent-cell
integral `cellB` over `[m − h/2, m + h/2]` is at most `h · exp(φ(m) + (|φ'(m)| h/2)²/6)`.
-/

namespace Erdos417.I6Lip.TailKSNum

open Real Finset

lemma six_pow_mul_factorial_le (n : ℕ) : 6 ^ n * n.factorial ≤ (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h1 : 6 * (n + 1) ≤ (2 * n + 1 + 1 + 1) * (2 * n + 1 + 1) := by nlinarith
    calc 6 ^ n * 6 * ((n + 1) * n.factorial) = (6 * (n + 1)) * (6 ^ n * n.factorial) := by ring
      _ ≤ ((2 * n + 1 + 1 + 1) * (2 * n + 1 + 1)) * (2 * n + 1).factorial :=
          Nat.mul_le_mul h1 ih
      _ = (2 * n + 1 + 1 + 1) * ((2 * n + 1 + 1) * (2 * n + 1).factorial) := by ring

lemma sinh_le_mul_exp (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.exp (x ^ 2 / 6) := by
  rw [Real.sinh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun i ↦ ?_)
    ((NormedSpace.expSeries_summable' (x ^ 2 / 6)).mul_left x)
  simp only [div_pow, smul_eq_mul, inv_mul_eq_div, div_div]
  rw [pow_succ, ← pow_mul, mul_comm (x ^ (2 * i)) x, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hx
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have := six_pow_mul_factorial_le i
  exact_mod_cast (by simpa [mul_comm] using this)

lemma sinh_div_le (x : ℝ) (hx : x ≠ 0) : Real.sinh x / x ≤ Real.exp (x ^ 2 / 6) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have := sinh_le_mul_exp (-x) (by linarith)
    rw [Real.sinh_neg, neg_sq] at this
    rw [div_le_iff_of_neg h]; linarith
  · rw [div_le_iff₀ h]; linarith [sinh_le_mul_exp x h.le]

lemma cellB_le_exp (b lam σ m h Du : ℝ) (hh : 0 < h) (hd : dphi b lam σ m ≠ 0)
    (hD : |dphi b lam σ m| ≤ Du) :
    cellB b lam σ m (m - h / 2) (m + h / 2) ≤ h * Real.exp (phi b lam σ m + (Du * h / 2) ^ 2 / 6) := by
  set d := dphi b lam σ m with hdd
  set p := phi b lam σ m
  set x := d * h / 2 with hx
  have hx0 : x ≠ 0 := by rw [hx]; positivity
  have hc : cellB b lam σ m (m - h / 2) (m + h / 2) = Real.exp p * h * (Real.sinh x / x) := by
    unfold cellB
    rw [← hdd, Real.sinh_eq]
    have e1 : Real.exp (p - d * m) * Real.exp (d * (m + h / 2)) = Real.exp p * Real.exp x := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hx]; ring
    have e2 : Real.exp (p - d * m) * Real.exp (d * (m - h / 2)) = Real.exp p * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hx]; ring
    rw [mul_div_assoc', mul_sub, e1, e2, hx]
    field_simp
  rw [hc]
  have hs := sinh_div_le x hx0
  have hsq : x ^ 2 ≤ (Du * h / 2) ^ 2 := by
    rw [hx]
    have hDu : 0 ≤ Du := (abs_nonneg _).trans hD
    have : d ^ 2 ≤ Du ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    nlinarith [sq_nonneg h]
  have h2 : Real.exp (x ^ 2 / 6) ≤ Real.exp ((Du * h / 2) ^ 2 / 6) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add]
  have hp := Real.exp_pos p
  calc Real.exp p * h * (Real.sinh x / x) ≤ Real.exp p * h * Real.exp ((Du * h / 2) ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (hs.trans h2) (by positivity)
    _ = h * (Real.exp p * Real.exp ((Du * h / 2) ^ 2 / 6)) := by ring

/-- the per-cell numeric step -/
lemma cell_num {b lam σ m h Pu Du T U : ℝ} (hh : 0 < h) (hd : dphi b lam σ m ≠ 0)
    (hD : |dphi b lam σ m| ≤ Du) (hP : phi b lam σ m ≤ Pu) (hT : Pu + (Du * h / 2) ^ 2 / 6 ≤ T)
    (hU : Real.exp T ≤ U) : cellB b lam σ m (m - h / 2) (m + h / 2) ≤ h * U := by
  refine (cellB_le_exp b lam σ m h Du hh hd hD).trans ?_
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith)).trans hU) hh.le

lemma ltail_num {b lam σ m Dlo Pu U : ℝ} (hD0 : 0 < Dlo) (hD : Dlo ≤ dphi b lam σ m)
    (hP : phi b lam σ m ≤ Pu) (hU : Real.exp Pu ≤ U) :
    Real.exp (phi b lam σ m) / dphi b lam σ m ≤ U / Dlo := by
  have h1 := (Real.exp_le_exp.mpr hP).trans hU
  exact div_le_div₀ ((Real.exp_pos _).le.trans h1) h1 hD0 hD

lemma rtail_num {b lam σ m Dhi Pu U : ℝ} (hD0 : Dhi < 0) (hD : dphi b lam σ m ≤ Dhi)
    (hP : phi b lam σ m ≤ Pu) (hU : Real.exp Pu ≤ U) :
    Real.exp (phi b lam σ m) / (-dphi b lam σ m) ≤ U / (-Dhi) := by
  have h1 := (Real.exp_le_exp.mpr hP).trans hU
  exact div_le_div₀ ((Real.exp_pos _).le.trans h1) h1 (by linarith) (by linarith)

end Erdos417.I6Lip.TailKSNum
