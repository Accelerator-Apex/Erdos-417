import Erdos417.Dilation
import Erdos417.BoundLemmas
import Erdos417.BoundMiddle

/-!
# Towards `LPWorld`: the scale-averaged measure and the LP row families (agent BD-1, 25 Dec 2026)

`BoundMiddle.lean` takes `LPWorld` as a hypothesis. Here we prove `LPWorld` from

* `RowValid` for every LP row, and
* one named analytic input `LossLink` (Henriksson's (5), his `T` bound, the transport loss
  inequality and the continuity of `R`: the link between the LP objective and `R(s)`).

The LP variables are `x_j = ν_{N,x}(X_j)`, the **scale-averaged shares**
`ν_{N,x}(A) = (1/N) ∫₀ᴺ #(A ∩ [1, x e^{-t}]) / V(x e^{-t}) dt` of fixed sets `X_j` of totients.

PROVED here, from OAI's `V(cx)/V(x) → c` (`totient_asymptotic_formula`) and Mathlib:
* `nu_dil`: `|ν(kA) − ν(A)/k| ≤ ε + 2 log k / (k N)` for all large `x` (the scale-averaging identity
  `ν(kA) = ν(A)/k + o(1)` of C-3PO's BP2, step (i));
* additivity, union bound, monotonicity, `ν(T) = 1`, `ν ≥ 0`;
* the row families: unitary caps (`rowValid_cap`), dilation rows in both directions
  (`rowValid_dil_upper`, `rowValid_dil_lower`: pull-back rows and doubling marginals),
  layer masses (`rowValid_layer_upper`, `rowValid_layer_lower`);
* the set inclusions behind them, from `BoundLemmas.lean` (`unitary_mem_dil`, `layer_double`);
* `lpWorld_of_rows`: all rows valid + `LossLink` ⇒ `LPWorld`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory intervalIntegral
open scoped Topology

attribute [local instance 2000] Classical.propDecidable

/-! ## Counting at one scale -/

/-- the dilated set `kA = {v : k ∣ v, v/k ∈ A}` -/
def dil (k : ℕ) (A : ℕ → Prop) : ℕ → Prop := fun v => k ∣ v ∧ A (v / k)

/-- share of `A` among the totients up to `y` -/
noncomputable def mu (A : ℕ → Prop) (y : ℝ) : ℝ := cnt A y / V y

lemma cnt_mono (A : ℕ → Prop) : Monotone (cnt A) := by
  intro y z h
  unfold cnt
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)))

lemma V_mono : Monotone V := by
  intro y z h
  rw [V_eq_card, V_eq_card]
  unfold S
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)))

lemma cnt_le_of_imp {A B : ℕ → Prop} (h : ∀ v, A v → B v) (y : ℝ) : cnt A y ≤ cnt B y := by
  unfold cnt
  exact_mod_cast Finset.card_le_card (fun v hv => by
    rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, h v hv.2⟩)

lemma cnt_congr {A B : ℕ → Prop} (h : ∀ v, A v ↔ B v) (y : ℝ) : cnt A y = cnt B y :=
  le_antisymm (cnt_le_of_imp (fun v => (h v).1) y) (cnt_le_of_imp (fun v => (h v).2) y)

lemma cnt_T (y : ℝ) : cnt IsTotient y = V y := by
  rw [V_eq_card]; unfold cnt S
  exact_mod_cast congrArg Finset.card (Finset.ext fun v => by simp only [Finset.mem_filter])

lemma cnt_or_le (A B : ℕ → Prop) (y : ℝ) :
    cnt (fun v => A v ∨ B v) y ≤ cnt A y + cnt B y := by
  unfold cnt
  have hsub : (Finset.Icc 1 ⌊y⌋₊).filter (fun v => A v ∨ B v) ⊆
      (Finset.Icc 1 ⌊y⌋₊).filter A ∪ (Finset.Icc 1 ⌊y⌋₊).filter B := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hv.2 with h | h
    · exact Or.inl ⟨hv.1, h⟩
    · exact Or.inr ⟨hv.1, h⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma cnt_or_eq {A B : ℕ → Prop} (hd : ∀ v, ¬ (A v ∧ B v)) (y : ℝ) :
    cnt (fun v => A v ∨ B v) y = cnt A y + cnt B y := by
  unfold cnt
  have he : (Finset.Icc 1 ⌊y⌋₊).filter (fun v => A v ∨ B v) =
      (Finset.Icc 1 ⌊y⌋₊).filter A ∪ (Finset.Icc 1 ⌊y⌋₊).filter B := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdis : Disjoint ((Finset.Icc 1 ⌊y⌋₊).filter A) ((Finset.Icc 1 ⌊y⌋₊).filter B) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hd v ⟨h1.2, h2.2⟩
  rw [he, Finset.card_union_of_disjoint hdis]
  push_cast; ring

lemma cnt_of_neg (A : ℕ → Prop) {y : ℝ} (hy : y < 0) : cnt A y = 0 := by
  unfold cnt
  rw [Nat.floor_of_nonpos hy.le]
  simp

/-- exact dilation count (re-proved from `Dilation.lean`'s argument, for `dil`) -/
lemma cnt_dil {k : ℕ} (hk : 0 < k) (A : ℕ → Prop) (y : ℝ) :
    cnt (dil k A) y = cnt A (y / k) := by
  unfold cnt dil
  congr 1
  rw [Nat.floor_div_natCast]
  symm
  apply Finset.card_bij (fun u _ => k * u)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    obtain ⟨⟨h1, h2⟩, hP⟩ := hu
    refine ⟨⟨?_, ?_⟩, dvd_mul_right k u, ?_⟩
    · exact Nat.succ_le_of_lt (Nat.mul_pos hk h1)
    · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp h2
    · rw [Nat.mul_div_cancel_left u hk]; exact hP
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    obtain ⟨⟨h1, h2⟩, ⟨u, rfl⟩, hP⟩ := hv
    rw [Nat.mul_div_cancel_left u hk] at hP
    refine ⟨u, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hP⟩
    · rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
      · exact h
    · apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm]; exact h2

/-- `cnt (kA) ≤ V` whenever `A` consists of totients -/
lemma cnt_dil_le_V {k : ℕ} (hk : 0 < k) {A : ℕ → Prop} (hA : ∀ u, A u → IsTotient u) (y : ℝ) :
    cnt (dil k A) y ≤ V y := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [cnt_of_neg _ hy]; exact V_nonneg y
  rw [cnt_dil hk]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hyk : y / k ≤ y := div_le_self hy hk1
  exact (cnt_le_V A hA _).trans (V_mono hyk)

lemma mu_nonneg (A : ℕ → Prop) (y : ℝ) : 0 ≤ mu A y := div_nonneg (cnt_nonneg _ _) (V_nonneg _)

lemma mu_le_one {A : ℕ → Prop} {y : ℝ} (h : cnt A y ≤ V y) : mu A y ≤ 1 :=
  div_le_one_of_le₀ h (V_nonneg y)

/-! ## The scale-averaged share -/

/-- `ν_{N,x}(A) = (1/N) ∫₀ᴺ μ_{x e^{-t}}(A) dt` -/
noncomputable def nu (Nw x : ℝ) (A : ℕ → Prop) : ℝ :=
  (∫ t in (0 : ℝ)..Nw, mu A (x * Real.exp (-t))) / Nw

lemma anti_scale {x : ℝ} (hx : 0 ≤ x) (c : ℝ) : Antitone fun t : ℝ => x * Real.exp (-(t + c)) :=
  fun a b hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx

/-- integrability of `t ↦ μ_{x e^{-(t+c)}}(A)` when `#A ≤ V` -/
lemma mu_ii (A : ℕ → Prop) {x : ℝ} (hx : 0 ≤ x) (hb : ∀ y, cnt A y ≤ V y) (c a b : ℝ) :
    IntervalIntegrable (fun t => mu A (x * Real.exp (-(t + c)))) volume a b := by
  have hm : Measurable fun t => mu A (x * Real.exp (-(t + c))) := by
    unfold mu
    exact (((cnt_mono A).comp_antitone (anti_scale hx c)).measurable).div
      ((V_mono.comp_antitone (anti_scale hx c)).measurable)
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  show ‖mu A (x * Real.exp (-(t + c)))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mu_nonneg _ _)]
  exact mu_le_one (hb _)

lemma mu_ii0 (A : ℕ → Prop) {x : ℝ} (hx : 0 ≤ x) (hb : ∀ y, cnt A y ≤ V y) (a b : ℝ) :
    IntervalIntegrable (fun t => mu A (x * Real.exp (-t))) volume a b := by
  have := mu_ii A hx hb 0 a b
  simpa using this

lemma nu_nonneg {Nw : ℝ} (hN : 0 < Nw) (x : ℝ) (A : ℕ → Prop) : 0 ≤ nu Nw x A :=
  div_nonneg (intervalIntegral.integral_nonneg hN.le fun _ _ => mu_nonneg _ _) hN.le

lemma nu_mono {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) {A B : ℕ → Prop}
    (hbB : ∀ y, cnt B y ≤ V y) (h : ∀ v, A v → B v) : nu Nw x A ≤ nu Nw x B := by
  unfold nu
  apply div_le_div_of_nonneg_right _ hN.le
  apply intervalIntegral.integral_mono_on hN.le
    (mu_ii0 A hx (fun y => (cnt_le_of_imp h y).trans (hbB y)) _ _)
    (mu_ii0 B hx hbB _ _)
  intro t _
  exact div_le_div_of_nonneg_right (cnt_le_of_imp h _) (V_nonneg _)

lemma nu_le_one {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) {A : ℕ → Prop}
    (hA : ∀ u, A u → IsTotient u) : nu Nw x A ≤ 1 := by
  unfold nu
  rw [div_le_one hN]
  have h := intervalIntegral.integral_mono_on hN.le (mu_ii0 A hx (cnt_le_V A hA) 0 Nw)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => mu_le_one (cnt_le_V A hA _))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  exact h

lemma nu_or_le {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) {A B : ℕ → Prop}
    (hA : ∀ u, A u → IsTotient u) (hB : ∀ u, B u → IsTotient u) :
    nu Nw x (fun v => A v ∨ B v) ≤ nu Nw x A + nu Nw x B := by
  have hAB : ∀ u, (A u ∨ B u) → IsTotient u := fun u h => h.elim (hA u) (hB u)
  unfold nu
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [← intervalIntegral.integral_add (mu_ii0 A hx (cnt_le_V A hA) _ _)
    (mu_ii0 B hx (cnt_le_V B hB) _ _)]
  apply intervalIntegral.integral_mono_on hN.le (mu_ii0 _ hx (cnt_le_V _ hAB) _ _)
    ((mu_ii0 A hx (cnt_le_V A hA) _ _).add (mu_ii0 B hx (cnt_le_V B hB) _ _))
  intro t _
  unfold mu
  rw [← add_div]
  exact div_le_div_of_nonneg_right (cnt_or_le A B _) (V_nonneg _)

lemma nu_or_eq {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) {A B : ℕ → Prop}
    (hA : ∀ u, A u → IsTotient u) (hB : ∀ u, B u → IsTotient u) (hd : ∀ v, ¬ (A v ∧ B v)) :
    nu Nw x (fun v => A v ∨ B v) = nu Nw x A + nu Nw x B := by
  unfold nu
  rw [← add_div, ← intervalIntegral.integral_add (mu_ii0 A hx (cnt_le_V A hA) _ _)
    (mu_ii0 B hx (cnt_le_V B hB) _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mu]
  rw [cnt_or_eq hd, add_div]

lemma nu_congr (Nw x : ℝ) {A B : ℕ → Prop} (h : ∀ v, A v ↔ B v) : nu Nw x A = nu Nw x B := by
  unfold nu mu
  simp only [cnt_congr h]

lemma V_pos_of_one_le {y : ℝ} (hy : 1 ≤ y) : 0 < V y := by
  rw [V_eq_card]
  have h1 : (1 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  exact_mod_cast Finset.card_pos.mpr ⟨1, mem_S.mpr ⟨⟨le_rfl, h1⟩, ⟨1, one_pos, Nat.totient_one⟩⟩⟩

/-- `ν(T) = 1` once `x e^{-N} ≥ 1` -/
lemma nu_T {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : Real.exp Nw ≤ x) : nu Nw x IsTotient = 1 := by
  unfold nu
  have hc : ∫ t in (0 : ℝ)..Nw, mu IsTotient (x * Real.exp (-t)) = ∫ t in (0 : ℝ)..Nw, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hN.le] at ht
    have h1 : 1 ≤ x * Real.exp (-t) := by
      have : Real.exp Nw * Real.exp (-t) ≥ 1 := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
      have hpos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      nlinarith
    simp only [mu]
    rw [cnt_T, div_self (V_pos_of_one_le h1).ne']
  rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, div_self hN.ne']

/-! ## The scale-averaging identity `ν(kA) = ν(A)/k + o(1)` -/

lemma exp_shift (x t : ℝ) {k : ℕ} (hk : 0 < k) :
    x * Real.exp (-(t + Real.log k)) = x * Real.exp (-t) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log k), Real.exp_log hkpos]
  ring

/-- **Scale-averaged dilation.** For `A` inside the totients, `k ≥ 1`, window `N > 0` and
`ε > 0`: for all large `x`, `|ν(kA) − ν(A)/k| ≤ ε + 2 log k / (k N)`. -/
theorem nu_dil {A : ℕ → Prop} (hA : ∀ u, A u → IsTotient u) {k : ℕ} (hk : 0 < k)
    {Nw : ℝ} (hN : 0 < Nw) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      |nu Nw x (dil k A) - nu Nw x A / k| ≤ ε + 2 * Real.log k / (k * Nw) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hscale := totient_asymptotic_formula.2.2.2 (1 / (k : ℝ)) hk'
  obtain ⟨Y0, hY0⟩ := Metric.tendsto_atTop.mp hscale ε hε
  have hc0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  filter_upwards [eventually_ge_atTop (max Y0 1 * Real.exp Nw)] with x hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  set c := Real.log (k : ℝ) with hcdef
  set g : ℝ → ℝ := fun u => mu A (x * Real.exp (-u)) with hg
  set F : ℝ → ℝ := fun t => mu (dil k A) (x * Real.exp (-t)) with hF
  have hbA : ∀ y, cnt A y ≤ V y := cnt_le_V A hA
  have hbD : ∀ y, cnt (dil k A) y ≤ V y := cnt_dil_le_V hk hA
  have igA : ∀ a b, IntervalIntegrable g volume a b := fun a b => mu_ii0 A hx0 hbA a b
  have igS : ∀ a b, IntervalIntegrable (fun t => g (t + c)) volume a b :=
    fun a b => mu_ii A hx0 hbA c a b
  have igF : IntervalIntegrable F volume 0 Nw := mu_ii0 _ hx0 hbD 0 Nw
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.uIoc 0 Nw, ‖F t - g (t + c) / k‖ ≤ ε := by
    intro t ht
    rw [Set.uIoc_of_le hN.le] at ht
    set y := x * Real.exp (-t) with hy
    have hy0 : 0 ≤ y := mul_nonneg hx0 (Real.exp_pos _).le
    have hyY : Y0 ≤ y := by
      have h1 : max Y0 1 * Real.exp Nw * Real.exp (-t) ≤ x * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      have h2 : max Y0 1 ≤ max Y0 1 * Real.exp Nw * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [ht.2]))
      linarith [le_max_left Y0 1]
    have hd := hY0 y hyY
    rw [Real.dist_eq] at hd
    have hgy : g (t + c) = mu A (y / k) := by
      simp only [hg, hy]; rw [exp_shift x t hk]
    rw [hgy, Real.norm_eq_abs]
    simp only [hF, mu]
    rw [← hy, cnt_dil hk]
    set cA := cnt A (y / k)
    set W := V (y / k)
    set U := V y
    have hc0' : 0 ≤ cA := cnt_nonneg A _
    have hcW : cA ≤ W := hbA _
    by_cases hW : W = 0
    · have : cA = 0 := le_antisymm (hW ▸ hcW) hc0'
      rw [this, hW]; simp; exact hε.le
    · have hWpos : 0 < W := lt_of_le_of_ne (le_trans hc0' hcW) (Ne.symm hW)
      have hsplit : cA / U = (cA / W) * (W / U) := by
        rw [div_mul_div_comm, mul_comm cA W, mul_div_mul_left _ _ hW]
      have hq0 : 0 ≤ cA / W := div_nonneg hc0' hWpos.le
      have hq1 : cA / W ≤ 1 := (div_le_one hWpos).mpr hcW
      have hWU : W / U = V (1 / (k : ℝ) * y) / V y := by
        simp only [W, U]; congr 2; ring
      rw [hsplit, show cA / W * (W / U) - cA / W / k = (cA / W) * (W / U - 1 / k) by ring,
        abs_mul, abs_of_nonneg hq0, hWU]
      calc cA / W * |V (1 / (k : ℝ) * y) / V y - 1 / k| ≤ 1 * ε :=
            mul_le_mul hq1 hd.le (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
  have hI1 : |(∫ t in (0 : ℝ)..Nw, F t) - (∫ t in (0 : ℝ)..Nw, g (t + c)) / k| ≤ ε * Nw := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub igF ((igS 0 Nw).div_const _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hN] at this
    exact this
  -- shift
  have hshift : (∫ t in (0 : ℝ)..Nw, g (t + c)) = ∫ t in c..Nw + c, g t := by
    have := intervalIntegral.integral_comp_add_right g (a := 0) (b := Nw) c
    simpa using this
  have hb1 : ∀ a b, |∫ t in a..b, g t| ≤ |b - a| := by
    intro a b
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := 1) (a := a) (b := b)
      (fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mu_nonneg _ _)]
        exact mu_le_one (hbA _))
    rw [Real.norm_eq_abs, one_mul] at this
    exact this
  have hI2 : |(∫ t in c..Nw + c, g t) - ∫ t in (0 : ℝ)..Nw, g t| ≤ 2 * c := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (igA 0 c) (igA c (Nw + c))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (igA 0 Nw) (igA Nw (Nw + c))
    have h3 : (∫ t in c..Nw + c, g t) - ∫ t in (0 : ℝ)..Nw, g t =
        (∫ t in Nw..Nw + c, g t) - ∫ t in (0 : ℝ)..c, g t := by linarith
    rw [h3]
    have a1 := hb1 Nw (Nw + c)
    have a2 := hb1 0 c
    rw [show Nw + c - Nw = c by ring, abs_of_nonneg hc0] at a1
    rw [sub_zero, abs_of_nonneg hc0] at a2
    calc |(∫ t in Nw..Nw + c, g t) - ∫ t in (0 : ℝ)..c, g t|
        ≤ |∫ t in Nw..Nw + c, g t| + |∫ t in (0 : ℝ)..c, g t| := abs_sub _ _
      _ ≤ 2 * c := by linarith
  -- combine
  have hnu1 : nu Nw x (dil k A) = (∫ t in (0 : ℝ)..Nw, F t) / Nw := rfl
  have hnu2 : nu Nw x A = (∫ t in (0 : ℝ)..Nw, g t) / Nw := rfl
  rw [hnu1, hnu2]
  set I1 := ∫ t in (0 : ℝ)..Nw, F t
  set I2 := ∫ t in (0 : ℝ)..Nw, g (t + c)
  set J := ∫ t in (0 : ℝ)..Nw, g t
  rw [hshift] at hI1
  set K := ∫ t in c..Nw + c, g t
  have e : I1 / Nw - J / Nw / k = (I1 - K / k) / Nw + (K - J) / (k * Nw) := by
    field_simp; ring
  rw [e]
  have b1 : |(I1 - K / k) / Nw| ≤ ε := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]; exact hI1
  have b2 : |(K - J) / (k * Nw)| ≤ 2 * c / (k * Nw) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k * Nw)]
    exact div_le_div_of_nonneg_right hI2 (by positivity)
  calc |(I1 - K / k) / Nw + (K - J) / (k * Nw)|
      ≤ |(I1 - K / k) / Nw| + |(K - J) / (k * Nw)| := abs_add_le _ _
    _ ≤ ε + 2 * c / (k * Nw) := add_le_add b1 b2

/-! ## Unions over finite families -/

lemma nu_union_le {ι : Type*} (X : ι → ℕ → Prop) (hX : ∀ j v, X j v → IsTotient v)
    {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) (B : Finset ι) :
    nu Nw x (fun v => ∃ j ∈ B, X j v) ≤ ∑ j ∈ B, nu Nw x (X j) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold nu mu cnt
    simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha]
    have hU : ∀ u, (∃ j ∈ B, X j u) → IsTotient u := fun u ⟨j, _, h⟩ => hX j u h
    rw [nu_congr Nw x (B := fun v => X a v ∨ ∃ j ∈ B, X j v) (fun v => by
      simp only [Finset.mem_insert, exists_eq_or_imp])]
    exact (nu_or_le hN hx (hX a) hU).trans (by linarith)

lemma nu_union_eq {ι : Type*} (X : ι → ℕ → Prop) (hX : ∀ j v, X j v → IsTotient v)
    {Nw : ℝ} (hN : 0 < Nw) {x : ℝ} (hx : 0 ≤ x) (B : Finset ι)
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ v, ¬ (X i v ∧ X j v)) :
    nu Nw x (fun v => ∃ j ∈ B, X j v) = ∑ j ∈ B, nu Nw x (X j) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold nu mu cnt
    simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha]
    have hU : ∀ u, (∃ j ∈ B, X j u) → IsTotient u := fun u ⟨j, _, h⟩ => hX j u h
    rw [nu_congr Nw x (B := fun v => X a v ∨ ∃ j ∈ B, X j v) (fun v => by
      simp only [Finset.mem_insert, exists_eq_or_imp])]
    have hd' : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ v, ¬ (X i v ∧ X j v) := fun i hi j hj =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [nu_or_eq hN hx (hX a) hU, ih hd']
    rintro v ⟨h1, j, hj, h2⟩
    exact hd a (Finset.mem_insert_self a B) j (Finset.mem_insert_of_mem hj)
      (fun h => ha (h ▸ hj)) v ⟨h1, h2⟩

/-! ## Rows of the LP and their asymptotic validity -/

/-- A row `Σ_j a_j x_j ≤ b` is **asymptotically valid** for the variable sets `X` if, for every
`η > 0`, there is `N₀` such that for every window `N ≥ N₀`, eventually in `x`, the scale-averaged
shares `x_j = ν_{N,x}(X_j)` satisfy it up to `η`. -/
def RowValid {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (a : κ → ℝ) (b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
    ∑ j, a j * nu Nw x (X j) ≤ b + η

/-- **The loss link** (NOT proved here): at every phase `s` and `ε > 0`, for all long windows,
there are arbitrarily large `x` at which `R(s) ≥ 1 − Σ_j c_j ν_{N,x}(X_j) − T15 − ε`. This is
Henriksson's (5) (`E_ν g = R(θ) + o(1)`), the continuity of `R`, the doubling-transport loss
inequality and Henriksson's bound `E(1−ρ) ≤ T`, all outside Lean. -/
def LossLink {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (cv : κ → ℝ) (T15 : ℝ) : Prop :=
  ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ Nw : ℝ, N₀ ≤ Nw →
    ∃ᶠ x : ℝ in atTop, 1 - ∑ j, cv j * nu Nw x (X j) - T15 - ε ≤ R s

/-- **`LPWorld` from valid rows and the loss link.** -/
theorem lpWorld_of_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (T15 : ℝ) (X : κ → ℕ → Prop)
    (hrows : ∀ i, RowValid X (Mat i) (bv i)) (hloss : LossLink X cv T15) :
    LPWorld Mat bv cv T15 := by
  intro s hs ε hε
  choose N hNpos hN using fun i => hrows i ε hε
  obtain ⟨N1, hN1⟩ := hloss s hs ε hε
  set Nw : ℝ := ∑ i, |N i| + |N1| + 1 with hNw
  have hsum0 : 0 ≤ ∑ i, |N i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hNwpos : 0 < Nw := by have := abs_nonneg N1; linarith
  have hNi : ∀ i, N i ≤ Nw := fun i => by
    have h1 : |N i| ≤ ∑ j, |N j| :=
      Finset.single_le_sum (f := fun j => |N j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have := le_abs_self (N i); have := abs_nonneg N1; linarith
  have hN1' : N1 ≤ Nw := by have := le_abs_self N1; linarith
  have hev : ∀ᶠ x : ℝ in atTop, ∀ i, ∑ j, Mat i j * nu Nw x (X j) ≤ bv i + ε :=
    Filter.eventually_all.mpr fun i => hN i Nw (hNi i)
  obtain ⟨x, hloss', hrow⟩ := ((hN1 Nw hN1').and_eventually hev).exists
  exact ⟨fun j => nu Nw x (X j), fun j => nu_nonneg hNwpos x _, hrow, hloss'⟩

/-! ### Row families -/

/-- error term of `nu_dil` is small for long windows -/
lemma dil_err_small {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → 2 * Real.log k / (k * Nw) ≤ η / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  refine ⟨4 * Real.log k / (k * η) + 1, by positivity, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le (by positivity) hNw
  rw [div_le_iff₀ (by positivity)]
  have h1 : 4 * Real.log k / (k * η) ≤ Nw := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-! ### Set inclusions from the pointwise lemmas of `BoundLemmas.lean` -/

lemma dil_iff {k : ℕ} (hk : 0 < k) (A : ℕ → Prop) (v : ℕ) :
    dil k A v ↔ ∃ w, A w ∧ v = k * w := by
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    refine ⟨w, ?_, hw⟩
    rwa [hw, Nat.mul_div_cancel_left _ hk] at h
  · rintro ⟨w, h, hv⟩
    refine ⟨⟨w, hv⟩, ?_⟩
    rwa [hv, Nat.mul_div_cancel_left _ hk]

/-- `2^i T ⊆ T` (iterating `two_mul_isTotient`) -/
lemma pow_two_mul_isTotient (i : ℕ) {w : ℕ} (hw : IsTotient w) : IsTotient (2 ^ i * w) := by
  induction i with
  | zero => simpa using hw
  | succ i ih =>
    have := two_mul_isTotient ih
    rwa [show 2 * (2 ^ i * w) = 2 ^ (i + 1) * w by ring] at this

lemma dil_pow_two_T (i : ℕ) (v : ℕ) (h : dil (2 ^ i) IsTotient v) : IsTotient v := by
  obtain ⟨w, hw, rfl⟩ := (dil_iff (by positivity) _ v).mp h
  exact pow_two_mul_isTotient i hw

/-- **Unitary membership, set form**: `ℓ(v) = a₁ r` coprime puts `v` in `φ(a₁)·T`. -/
lemma unitary_mem_dil {v a₁ r : ℕ} (hv : IsTotient v) (hell : ell v = a₁ * r)
    (hcop : Nat.Coprime a₁ r) : dil a₁.totient IsTotient v := by
  obtain ⟨hvd, hu⟩ := unitary_membership hv hell hcop
  obtain ⟨⟨hpos, -⟩, -⟩ := ell_spec hv
  have ha0 : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [hell, h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h
  exact (dil_iff (Nat.totient_pos.mpr ha0) _ v).mpr ⟨r.totient, hu, hvd⟩

/-- layer `j`: `2^j T` minus `2^{j+1} T` -/
def layer (j : ℕ) : ℕ → Prop := fun v => dil (2 ^ j) IsTotient v ∧ ¬ dil (2 ^ (j + 1)) IsTotient v

/-- **Layer step, set form**: `v` in layer `j` ⇒ `2v` in layer `j+1` (`layer_step`). -/
lemma layer_double {j v : ℕ} (h : layer j v) : layer (j + 1) (2 * v) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w, hw, rfl⟩ := (dil_iff (by positivity) _ _).mp h1
  have h2' : ¬ ∃ w', IsTotient w' ∧ 2 ^ j * w = 2 ^ (j + 1) * w' := fun he =>
    h2 ((dil_iff (by positivity) _ _).mpr he)
  refine ⟨(dil_iff (by positivity) _ _).mpr ⟨w, hw, by ring⟩, fun h3 => ?_⟩
  exact layer_step h2' ((dil_iff (by positivity) _ _).mp h3)

/-! ### Row families -/

lemma sum_indicator_row {κ : Type*} [Fintype κ] (J : Finset κ) (c : ℝ) (f : κ → ℝ) :
    ∑ j, (if j ∈ J then c else 0) * f j = ∑ j ∈ J, c * f j := by
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by rw [if_neg hj, zero_mul])]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

/-- **Cap rows** (unitary caps and Henriksson's `d₀T` caps): if the `X_j`, `j ∈ J`, are pairwise
disjoint and all inside `kT`, then `Σ_{j∈J} x_j ≤ 1/k` is asymptotically valid. -/
theorem rowValid_cap {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (J : Finset κ) {k : ℕ} (hk : 0 < k)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    (hin : ∀ j ∈ J, ∀ v, X j v → dil k IsTotient v) :
    RowValid X (fun j => if j ∈ J then (1 : ℝ) else 0) (1 / (k : ℝ)) := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  filter_upwards [nu_dil (A := IsTotient) (fun u h => h) hk hNpos (half_pos hη),
    eventually_ge_atTop (0 : ℝ)] with x hdil hx
  rw [sum_indicator_row, ← Finset.mul_sum, one_mul, ← nu_union_eq X hX hNpos hx J hd]
  have h1 : nu Nw x (fun v => ∃ j ∈ J, X j v) ≤ nu Nw x (dil k IsTotient) :=
    nu_mono hNpos hx (cnt_dil_le_V hk (fun u h => h)) (fun v ⟨j, hj, h⟩ => hin j hj v h)
  have h2 : nu Nw x IsTotient ≤ 1 := nu_le_one hNpos hx (fun u h => h)
  have h3 : nu Nw x IsTotient / k ≤ 1 / k := div_le_div_of_nonneg_right h2 hkR.le
  have h4 := (abs_le.mp hdil).2
  linarith

/-- **Dilation rows, upper form** (pull-back rows; doubling marginals `≤`): if
`X_{a₀} ⊆ k·(⋃_{b∈B} X_b)` and weights `w_b ≥ 1`, then `x_{a₀} − Σ_{b∈B} (w_b/k) x_b ≤ 0` is
asymptotically valid. -/
theorem rowValid_dil_upper {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (a₀ : κ) (B : Finset κ) (w : κ → ℝ)
    (hw : ∀ b ∈ B, 1 ≤ w b) {k : ℕ} (hk : 0 < k)
    (hin : ∀ v, X a₀ v → dil k (fun u => ∃ b ∈ B, X b u) v) :
    RowValid X (fun j => (if j = a₀ then (1 : ℝ) else 0) - (if j ∈ B then w j / (k : ℝ) else 0)) 0 := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  have hU : ∀ u, (∃ b ∈ B, X b u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  filter_upwards [nu_dil hU hk hNpos (half_pos hη), eventually_ge_atTop (0 : ℝ)] with x hdil hx
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [show (∑ j, if j ∈ B then w j / k * nu Nw x (X j) else 0) =
      ∑ j, (if j ∈ B then (1 : ℝ) else 0) * (w j / k * nu Nw x (X j)) by
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp, sum_indicator_row]
  have h1 : nu Nw x (X a₀) ≤ nu Nw x (dil k (fun u => ∃ b ∈ B, X b u)) :=
    nu_mono hNpos hx (cnt_dil_le_V hk hU) hin
  have h2 := (abs_le.mp hdil).2
  have h3 : nu Nw x (fun u => ∃ b ∈ B, X b u) / k ≤ ∑ j ∈ B, 1 * (w j / k * nu Nw x (X j)) := by
    rw [div_eq_mul_one_div, mul_comm]
    refine (mul_le_mul_of_nonneg_left (nu_union_le X hX hNpos hx B) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    try rw [one_mul]
    apply mul_le_mul_of_nonneg_right _ (nu_nonneg hNpos x _)
    exact div_le_div_of_nonneg_right (hw j hj) hkR.le
  linarith

/-- **Dilation rows, lower form** (doubling marginals `≥`): if `k·(⋃_{b∈B} X_b) ⊆ X_{a₀}` with
the `X_b` pairwise disjoint, then `Σ_{b∈B} x_b / k − x_{a₀} ≤ 0` is asymptotically valid. -/
theorem rowValid_dil_lower {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (a₀ : κ) (B : Finset κ) {k : ℕ} (hk : 0 < k)
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    (hin : ∀ v, dil k (fun u => ∃ b ∈ B, X b u) v → X a₀ v) :
    RowValid X (fun j => (if j ∈ B then 1 / (k : ℝ) else 0) - (if j = a₀ then (1 : ℝ) else 0)) 0 := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  have hU : ∀ u, (∃ b ∈ B, X b u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  filter_upwards [nu_dil hU hk hNpos (half_pos hη), eventually_ge_atTop (0 : ℝ)] with x hdil hx
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [show (∑ j, if j ∈ B then 1 / (k : ℝ) * nu Nw x (X j) else 0) =
      ∑ j, (if j ∈ B then (1 / (k : ℝ)) else 0) * nu Nw x (X j) by
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp, sum_indicator_row,
    ← Finset.mul_sum, ← nu_union_eq X hX hNpos hx B hd]
  have h1 : nu Nw x (dil k (fun u => ∃ b ∈ B, X b u)) ≤ nu Nw x (X a₀) :=
    nu_mono hNpos hx (cnt_le_V _ (hX a₀)) hin
  have h2 := (abs_le.mp hdil).1
  have h3 : 1 / (k : ℝ) * nu Nw x (fun u => ∃ b ∈ B, X b u) =
      nu Nw x (fun u => ∃ b ∈ B, X b u) / k := by ring
  linarith

/-- A set `Y` has **limiting share** `m` if `ν_{N,x}(Y) → m` in the iterated sense used by
`RowValid`. -/
def HasShare (Y : ℕ → Prop) (m : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
    |nu Nw x Y - m| ≤ η

/-- `ν(2^i T) → 2^{-i}` -/
theorem hasShare_pow_two (i : ℕ) : HasShare (dil (2 ^ i) IsTotient) (1 / 2 ^ i) := by
  intro η hη
  have hk : 0 < 2 ^ i := by positivity
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have herr := hN Nw hNw
  filter_upwards [nu_dil (A := IsTotient) (fun u h => h) hk hNpos (half_pos hη),
    eventually_ge_atTop (Real.exp Nw)] with x hdil hx
  rw [nu_T hNpos hx] at hdil
  push_cast at hdil herr ⊢
  obtain ⟨h1, h2⟩ := abs_le.mp hdil
  rw [abs_le]; constructor <;> linarith

/-- `ν(layer i) → 2^{-(i+1)}` -/
theorem hasShare_layer (i : ℕ) : HasShare (layer i) (1 / 2 ^ (i + 1)) := by
  intro η hη
  obtain ⟨N₁, hN₁, h1⟩ := hasShare_pow_two i (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂, h2⟩ := hasShare_pow_two (i + 1) (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, lt_max_of_lt_left hN₁, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₁ ((le_max_left _ _).trans hNw)
  filter_upwards [h1 Nw ((le_max_left _ _).trans hNw), h2 Nw ((le_max_right _ _).trans hNw),
    eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx
  have hsplit : nu Nw x (dil (2 ^ i) IsTotient) =
      nu Nw x (layer i) + nu Nw x (dil (2 ^ (i + 1)) IsTotient) := by
    rw [← nu_or_eq hNpos hx (fun u h => dil_pow_two_T i u h.1) (dil_pow_two_T (i + 1))
      (fun v h => h.1.2 h.2)]
    apply nu_congr
    intro v
    constructor
    · intro h; by_cases h' : dil (2 ^ (i + 1)) IsTotient v
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
    · rintro (h | h)
      · exact h.1
      · obtain ⟨w, hw, rfl⟩ := (dil_iff (by positivity) _ _).mp h
        exact (dil_iff (by positivity) _ _).mpr ⟨2 * w, two_mul_isTotient hw, by ring⟩
  have e : (1 : ℝ) / 2 ^ (i + 1) = 1 / 2 ^ i - 1 / 2 ^ (i + 1) := by
    rw [pow_succ]; field_simp; ring
  rw [e]
  have a1 := abs_le.mp hx1
  have a2 := abs_le.mp hx2
  rw [abs_le]; constructor <;> linarith

/-- **Partition rows**: if the `X_j`, `j ∈ J`, are pairwise disjoint with union `Y` and `Y` has
limiting share `m`, then `Σ_{j∈J} x_j ≤ m` and `−Σ_{j∈J} x_j ≤ −m` are asymptotically valid
(layer masses `2^{-(i+1)}`, the top layer `2^{-J}`, `Σ z = 1/2`). -/
theorem rowValid_partition {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (J : Finset κ)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    {Y : ℕ → Prop} (hY : ∀ v, (∃ j ∈ J, X j v) ↔ Y v) {m : ℝ} (hm : HasShare Y m) :
    RowValid X (fun j => if j ∈ J then 1 else 0) m ∧
      RowValid X (fun j => if j ∈ J then -1 else 0) (-m) := by
  have key : ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
      |∑ j ∈ J, nu Nw x (X j) - m| ≤ η := by
    intro η hη
    obtain ⟨N₀, hN₀, hN⟩ := hm η hη
    refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
    have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
    filter_upwards [hN Nw hNw, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [← nu_union_eq X hX hNpos hx0 J hd, nu_congr Nw x hY]
    exact hx
  refine ⟨fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨N₀, hN₀, hN⟩ := key η hη
    refine ⟨N₀, hN₀, fun Nw hNw => (hN Nw hNw).mono fun x hx => ?_⟩
    rw [sum_indicator_row, ← Finset.mul_sum, one_mul]
    linarith [(abs_le.mp hx).2]
  · obtain ⟨N₀, hN₀, hN⟩ := key η hη
    refine ⟨N₀, hN₀, fun Nw hNw => (hN Nw hNw).mono fun x hx => ?_⟩
    rw [sum_indicator_row, ← Finset.mul_sum]
    linarith [(abs_le.mp hx).1]

/-! ## The chained bound with `LPWorld` replaced by valid rows and the loss link -/

/-- **`limsup V/V′ < 1.1992347` from valid rows, the loss link and the certificate numbers.** -/
theorem limsup_lt_1_1992347_of_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ) (X : κ → ℕ → Prop)
    (hrows : ∀ i, RowValid X (Mat i) (bv i)) (hloss : LossLink X cv T15)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347 Mat bv cv y T15 (lpWorld_of_rows Mat bv cv T15 X hrows hloss)
    hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.nu_dil
#print axioms OAI.TotientAsymptotic.Erdos417F.nu_T
#print axioms OAI.TotientAsymptotic.Erdos417F.lpWorld_of_rows
#print axioms OAI.TotientAsymptotic.Erdos417F.unitary_mem_dil
#print axioms OAI.TotientAsymptotic.Erdos417F.layer_double
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_cap
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_dil_upper
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_dil_lower
#print axioms OAI.TotientAsymptotic.Erdos417F.hasShare_layer
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_partition
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_of_rows
