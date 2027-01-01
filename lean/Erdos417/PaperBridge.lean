import Mathlib
import Erdos417.PaperL62
import Erdos417.PaperL64

/-!
# Concrete measure and log bound for plugging 21B Lemmas 6.2 / 6.4 into the ts wiring (helper IT-O, round 3)

* `muTail u₀ N`: the finite `1/Q`-measure on `ℕ` carried by the integers `Q ≤ N` with `Q > e^{e^{u₀}}`.
  `muTail_real_Ev`: `(muTail u₀ N).real {Q | Ev A C Q} = tailSum A C u₀ N`.
* `hL64_concrete`: with `μ = muTail u₀ N`, `E = {Q | Ev A C Q}`, `M = M_{A,C}`: the `hL64X`/`hL643` per-pair inequality
  `μ.real E ≤ 26501 (M/A) e^{−u₀}(u₀² + 2u₀ + 2)` from `L64Block A C (MAC A C)`.
* `A2_le`: `A ≤ e^{u₀/2}` ⇒ `A² ≤ e^{e^{u₀}} − 1` (the range condition of `hL64_concrete`).
* `log_AC_le`: `A, C ≤ m₀`, `ln m₀ ≤ e^{u₀}` ⇒ `ln(A C |C − A|) ≤ 3 e^{u₀}` (the side condition of `lemma62_AC`).
* `hL62_concrete`: `M_{A,C} ≤ Mbar u₀ = 1.0124 (u₀ + 1.8)` under those conditions, from `DusartProdHyp`.
-/

namespace Erdos417Paper

open Real Finset MeasureTheory

open Classical in
/-- the finite `1/Q`-measure on `Q ≤ N`, `Q > e^{e^{u₀}}` -/
noncomputable def muTail (u0 : ℝ) (N : ℕ) : Measure ℕ :=
  ∑ Q ∈ (range (N + 1)).filter (fun Q : ℕ => exp (exp u0) < (Q : ℝ)), ENNReal.ofReal (1 / (Q : ℝ)) • Measure.dirac Q

instance muTail_finite (u0 : ℝ) (N : ℕ) : IsFiniteMeasure (muTail u0 N) := by
  unfold muTail
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun Q _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem muTail_real_Ev (A C : ℕ) (u0 : ℝ) (N : ℕ) :
    (muTail u0 N).real {Q | Ev A C Q} = tailSum A C u0 N := by
  classical
  unfold muTail tailSum
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [Finset.sum_filter, Finset.sum_filter, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h1 : exp (exp u0) < (Q : ℝ) <;> by_cases h2 : Ev A C Q <;>
      simp [h1, h2]
  · intro Q _
    split_ifs <;> simp

/-- **Per-pair input `hL64X`/`hL643` for the concrete measure** (from the block form `L64Block`). -/
theorem hL64_concrete (A C : ℕ) (hA : 1 ≤ A) (hB : L64Block A C (MAC A C)) (u0 : ℝ) (hu : 12.01 ≤ u0)
    (hA2 : (A : ℝ) ^ 2 ≤ exp (exp u0) - 1) (N : ℕ) :
    (muTail u0 N).real {Q | Ev A C Q} ≤ 26501 * (MAC A C / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2) := by
  rw [muTail_real_Ev]
  have hM : 0 ≤ MAC A C := by
    unfold MAC Modd
    refine Finset.prod_nonneg fun p hp => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := one_le_ratio hp.1.1.two_le; linarith
  exact lemma64_tail A C _ hM hA hB u0 hu hA2 N

/-- `ln(A C |C − A|) ≤ 3 e^{u₀}` when `A, C ≤ m₀` and `ln m₀ ≤ e^{u₀}`. -/
theorem log_AC_le (A C m0 : ℕ) (hA : 1 ≤ A) (hC : 1 ≤ C) (hAC : A ≠ C) (hAm : A ≤ m0) (hCm : C ≤ m0) (u0 : ℝ)
    (hm : log m0 ≤ exp u0) : log ((A * C * Int.natAbs ((C : ℤ) - A) : ℕ) : ℝ) ≤ 3 * exp u0 := by
  have hd : Int.natAbs ((C : ℤ) - A) ≤ m0 := by omega
  have hd1 : 1 ≤ Int.natAbs ((C : ℤ) - A) := by omega
  have hle : A * C * Int.natAbs ((C : ℤ) - A) ≤ m0 ^ 3 := by
    calc A * C * Int.natAbs ((C : ℤ) - A) ≤ m0 * m0 * m0 := Nat.mul_le_mul (Nat.mul_le_mul hAm hCm) hd
      _ = m0 ^ 3 := by ring
  have hpos : 0 < A * C * Int.natAbs ((C : ℤ) - A) := by positivity
  have hm0 : 1 ≤ m0 := hA.trans hAm
  calc log ((A * C * Int.natAbs ((C : ℤ) - A) : ℕ) : ℝ) ≤ log ((m0 ^ 3 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    _ = 3 * log m0 := by push_cast; rw [Real.log_pow]; norm_num
    _ ≤ 3 * exp u0 := by linarith

/-- **Per-pair input `hL62X`/`hL623` for `M = M_{A,C}`** (from `DusartProdHyp`). -/
theorem hL62_concrete (hD : DusartProdHyp) (A C m0 : ℕ) (hA : 1 ≤ A) (hC : 1 ≤ C) (hAC : A ≠ C) (hAm : A ≤ m0)
    (hCm : C ≤ m0) (u0 : ℝ) (hu : 12 ≤ u0) (hm : log m0 ≤ exp u0) :
    MAC A C ≤ 1.0124 * (u0 + 1.8) :=
  lemma62_AC hD A C (by omega) (by omega) hAC u0 hu (log_AC_le A C m0 hA hC hAC hAm hCm u0 hm)

/-- the range condition of Lemma 6.4 from `A ≤ e^{u₀/2}` (e.g. `A ≤ T_X ≤ e^{u₀/2}`) -/
theorem A2_le (A : ℕ) (u0 : ℝ) (hA : (A : ℝ) ≤ exp (u0 / 2)) : (A : ℝ) ^ 2 ≤ exp (exp u0) - 1 := by
  have h1 : (A : ℝ) ^ 2 ≤ exp (u0 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
  have h2 : exp (u0 / 2) ^ 2 = exp u0 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 := Real.add_one_le_exp (exp u0)
  linarith

end Erdos417Paper

#print axioms Erdos417Paper.muTail_real_Ev
#print axioms Erdos417Paper.hL64_concrete
#print axioms Erdos417Paper.hL62_concrete
#print axioms Erdos417Paper.A2_le
