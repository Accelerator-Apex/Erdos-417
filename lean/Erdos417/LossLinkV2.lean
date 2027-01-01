import Erdos417.LossLinkProof

/-!
# `LossLink` without any regularity of `R` (agent BD-1, 25 Dec 2026)

`LossLinkProof.lean` needed `RUscLeft` (left upper semicontinuity of `R`). Here it is replaced by
the regular variation of `V′` (RESULTS item 2, a paper proof by agent E repeating OAI Cor. 6.2
with weight `1/A`):

  `V'Regular`: `V′(cx)/V′(x) → c` for every `c > 0`.

With `V(cx)/V(x) → c` (OAI) and the monotonicity of `V`, `V′`, the ratio `q = V′/V` is almost
constant over a window of fixed log-length (`q_window`), so the window average of `q` is at most
`q(x) + o(1)`; at points `x` with `θ(x) = s`, `q(x) → R(s)` (`erdos417_unconditional`). No
continuity of `R` is used.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory intervalIntegral
open scoped Topology

/-- **Regular variation of `V′`** (NOT proved in Lean; RESULTS item 2). -/
def V'Regular : Prop := ∀ c : ℝ, 0 < c → Tendsto (fun x => V' (c * x) / V' x) atTop (𝓝 c)

lemma V'_pos_of_one_le {y : ℝ} (hy : 1 ≤ y) : 0 < V' y := by
  unfold V'
  have h1 : (1 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  exact_mod_cast Finset.card_pos.mpr
    ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1⟩, Nat.totient_one⟩⟩

lemma V_scaling (c : ℝ) (hc : 0 < c) : Tendsto (fun x => V (c * x) / V x) atTop (𝓝 c) :=
  totient_asymptotic_formula.2.2.2 c hc

/-- **`V′/V` is almost constant on a window**: with cells of length `h`, for all large `x` and all
`t ∈ [0,N]`, `q(x e^{-t}) ≤ e^h (1+κ)/(1−κ) · q(x)`. -/
theorem q_window (hV' : V'Regular) {N h κ : ℝ} (hN : 0 ≤ N) (hh : 0 < h) (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) N,
      V' (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤
        Real.exp h * ((1 + κ) / (1 - κ)) * (V' x / V x) := by
  set M := ⌊N / h⌋₊ with hM
  have key : ∀ i : Fin (M + 1), ∀ᶠ x : ℝ in atTop,
      V' (Real.exp (-((i : ℝ) * h)) * x) / V' x < Real.exp (-((i : ℝ) * h)) * (1 + κ) ∧
      Real.exp (-(((i : ℝ) + 1) * h)) * (1 - κ) < V (Real.exp (-(((i : ℝ) + 1) * h)) * x) / V x := by
    intro i
    have ha := Real.exp_pos (-((i : ℝ) * h))
    have hb := Real.exp_pos (-(((i : ℝ) + 1) * h))
    refine ((tendsto_order.1 (hV' _ ha)).2 _ ?_).and ((tendsto_order.1 (V_scaling _ hb)).1 _ ?_)
    · nlinarith
    · nlinarith
  filter_upwards [Filter.eventually_all.mpr key,
    eventually_ge_atTop (Real.exp (((M : ℝ) + 1) * h))] with x hx hxbig t ht
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxbig
  set i := ⌊t / h⌋₊ with hi
  have hiM : i ≤ M := Nat.floor_le_floor (div_le_div_of_nonneg_right ht.2 hh.le)
  obtain ⟨r1, r2⟩ := hx ⟨i, Nat.lt_succ_of_le hiM⟩
  simp only at r1 r2
  set a := (i : ℝ) * h with ha
  set b := ((i : ℝ) + 1) * h with hb
  have hat : a ≤ t := by
    have := Nat.floor_le (div_nonneg ht.1 hh.le)
    rw [← hi] at this
    rw [ha]; rwa [le_div_iff₀ hh] at this
  have htb : t ≤ b := by
    have := Nat.lt_floor_add_one (t / h)
    rw [← hi] at this
    rw [hb]; exact ((div_lt_iff₀ hh).mp this).le
  have hbM : b ≤ ((M : ℝ) + 1) * h := by
    rw [hb]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hiM 1) hh.le
  set y := x * Real.exp (-t) with hy
  -- monotone comparisons
  have hya : y ≤ Real.exp (-a) * x := by
    rw [hy, mul_comm (Real.exp (-a)) x]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hxpos.le
  have hyb : Real.exp (-b) * x ≤ y := by
    rw [hy, mul_comm (Real.exp (-b)) x]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hxpos.le
  have hB1one : 1 ≤ Real.exp (-b) * x := by
    have h1 : Real.exp (-b) * Real.exp (((M : ℝ) + 1) * h) ≤ Real.exp (-b) * x :=
      mul_le_mul_of_nonneg_left hxbig (Real.exp_pos _).le
    have h2 : 1 ≤ Real.exp (-b) * Real.exp (((M : ℝ) + 1) * h) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    linarith
  have hx1 : 1 ≤ x := by
    have : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hb]; nlinarith [hh])
    nlinarith [Real.exp_pos (-b)]
  set A1 := V' (Real.exp (-a) * x)
  set A0 := V' x
  set B1 := V (Real.exp (-b) * x)
  set B0 := V x
  have hA0 : 0 < A0 := V'_pos_of_one_le hx1
  have hB0 : 0 < B0 := V_pos_of_one_le hx1
  have hB1 : 0 < B1 := V_pos_of_one_le hB1one
  have hA1 : 0 ≤ A1 := (V'_pos_of_one_le (le_trans hB1one (hyb.trans hya))).le
  have hq1 : V' y / V y ≤ A1 / B1 := by
    have hVy : B1 ≤ V y := V_mono hyb
    have hV'y : V' y ≤ A1 := V'_mono hya
    calc V' y / V y ≤ A1 / V y := div_le_div_of_nonneg_right hV'y (V_nonneg _)
      _ ≤ A1 / B1 := div_le_div_of_nonneg_left hA1 hB1 hVy
  have e1 : A1 ≤ Real.exp (-a) * (1 + κ) * A0 := by
    have := r1.le; rwa [div_le_iff₀ hA0] at this
  have e2 : Real.exp (-b) * (1 - κ) * B0 ≤ B1 := by
    have := r2.le; rwa [le_div_iff₀ hB0] at this
  have hexp : Real.exp h * Real.exp (-b) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; rw [ha, hb]; ring
  set F := Real.exp h * ((1 + κ) / (1 - κ)) with hF
  have h1k : 0 < 1 - κ := by linarith
  have hgoal : A1 ≤ F * (A0 / B0) * B1 := by
    have s1 : F * (A0 / B0) * (Real.exp (-b) * (1 - κ) * B0) = Real.exp (-a) * (1 + κ) * A0 := by
      rw [hF, ← hexp]; field_simp
    have s2 : F * (A0 / B0) * (Real.exp (-b) * (1 - κ) * B0) ≤ F * (A0 / B0) * B1 :=
      mul_le_mul_of_nonneg_left e2 (by rw [hF]; positivity)
    linarith
  calc V' y / V y ≤ A1 / B1 := hq1
    _ ≤ F * (A0 / B0) := by rw [div_le_iff₀ hB1]; exact hgoal

/-- the factor `e^h (1+κ)/(1−κ)` can be made `≤ 1 + η` -/
lemma factor_small {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.exp (Real.log (1 + η / 9)) * ((1 + η / 30) / (1 - η / 30)) ≤ 1 + η / 3 := by
  rw [Real.exp_log (by positivity)]
  have hk : 0 < 1 - η / 30 := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hk]
  nlinarith

/-- **`LossLink` from the averaged loss bound and the regular variation of `V′`** (no regularity
of `R`). -/
theorem lossLink_of_V'Regular {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (cv : κ → ℝ) (T15 : ℝ)
    (hAvg : AvgLossBound X cv T15) (hV' : V'Regular) : LossLink X cv T15 := by
  intro s hs ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := hAvg (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hNw)
  have hh : 0 < Real.log (1 + ε' / 9) := Real.log_pos (by linarith)
  have hq := q_window hV' hNpos.le hh (by positivity : (0 : ℝ) < ε' / 30) (by linarith)
  have hF := factor_small hε'0 hε'1
  set F := Real.exp (Real.log (1 + ε' / 9)) * ((1 + ε' / 30) / (1 - ε' / 30)) with hFdef
  have hF1 : 1 ≤ F := by
    rw [hFdef, Real.exp_log (by positivity)]
    have h1 : 1 ≤ (1 + ε' / 30) / (1 - ε' / 30) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  have hstep := Metric.tendsto_nhds.mp erdos417_unconditional.1 (ε / 3) (by positivity)
  have hev := (hN₀ Nw ((le_max_left _ _).trans hNw)).and
    (hq.and (hstep.and (eventually_ge_atTop (1 : ℝ))))
  refine ((phase_of_lam lam_pos s hs).and_eventually hev).mono ?_
  rintro x ⟨hxs, hA, hW, hd, hx1⟩
  have hx0 : 0 ≤ x := by linarith
  rw [Real.dist_eq, sub_zero, hxs] at hd
  have hqx : V' x / V x ≤ R s + ε / 3 := by linarith [(abs_lt.mp hd).2]
  have hq1 : V' x / V x ≤ 1 := div_le_one_of_le₀ (V'_le_V x) (V_nonneg x)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Nw,
      V' (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤ F * (V' x / V x) := hW
  have hint : (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) ≤
      ∫ t in (0 : ℝ)..Nw, F * (V' x / V x) :=
    intervalIntegral.integral_mono_on hNpos.le (ratio_ii hx0 0 Nw) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have havg : (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) / Nw ≤
      F * (V' x / V x) := by
    rw [div_le_iff₀ hNpos]; linarith
  have hFq : F * (V' x / V x) ≤ V' x / V x + ε / 3 := by
    have hq0 : 0 ≤ V' x / V x := div_nonneg (by unfold V'; positivity) (V_nonneg x)
    nlinarith
  linarith

/-- **The 1.1992347 bound with no regularity of `R`**: inputs are the valid rows,
`AvgLossBound`, `V'Regular` and the certificate numbers. -/
theorem limsup_lt_1_1992347_V'reg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ) (X : κ → ℕ → Prop)
    (hrows : ∀ i, RowValid X (Mat i) (bv i))
    (hAvg : AvgLossBound X cv T15) (hV' : V'Regular)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_of_rows Mat bv cv y T15 X hrows (lossLink_of_V'Regular X cv T15 hAvg hV')
    hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.q_window
#print axioms OAI.TotientAsymptotic.Erdos417F.lossLink_of_V'Regular
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_V'reg
