import Erdos417.LossLinkV2

/-!
# `AvgLossBound` from Henriksson's (5), a pointwise loss inequality and a rough-part bound
(agent BD-1, 25 Dec 2026)

* `Henriksson5` (NOT proved; Sketch 1 of E_sketches, from OAI Prop. 5.3):
  `W(x)/V(x) − V′(x)/V(x) → 0`, `W(x) = Σ_{v ≤ x totient} v/ℓ(v)`.
* `PointwiseLoss` (a per-value inequality, the doubling-transport loss):
  `1 − v/ℓ(v) ≤ Σ_j d_j 1[v ∈ k_j X_j] + r(v)` for every totient `v`, with `d ≥ 0`, `k ≥ 1`,
  `0 ≤ r ≤ 2` (on doubled values `v = 2u` the rough loss is `(1−ρ(v)) + (1−ρ(u))`).
* `RoughBound` (NOT proved; Henriksson's `T` bound): the window average of
  `Σ_{v ≤ y} r(v) / V(y)` is at most `T15 + ε`.
PROVED here: these three give `AvgLossBound X (d/k) T15`, using `nu_dil` to turn `ν(k_j X_j)` into
`ν(X_j)/k_j`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory intervalIntegral
open scoped Topology Classical

/-- `W(y) = Σ_{v ≤ y totient} v/ℓ(v)` -/
noncomputable def W (y : ℝ) : ℝ := ∑ v ∈ S y, (v : ℝ) / ell v

/-- `Σ_{v ≤ y totient} r(v)` -/
noncomputable def Wr (r : ℕ → ℝ) (y : ℝ) : ℝ := ∑ v ∈ S y, r v

/-- **Henriksson's (5)** (NOT proved here). -/
def Henriksson5 : Prop := Tendsto (fun x => W x / V x - V' x / V x) atTop (𝓝 0)

/-- **Pointwise loss inequality.** -/
def PointwiseLoss {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (d : κ → ℝ) (k : κ → ℕ)
    (r : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ d j) ∧ (∀ j, 0 < k j) ∧ (∀ v, 0 ≤ r v ∧ r v ≤ 2) ∧
  ∀ v, IsTotient v → 1 - (v : ℝ) / ell v ≤
    ∑ j, d j * (if dil (k j) (X j) v then (1 : ℝ) else 0) + r v

/-- **Rough-part bound** (NOT proved here; Henriksson's `T` bound). -/
def RoughBound (r : ℕ → ℝ) (T15 : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
    (∫ t in (0 : ℝ)..Nw, Wr r (x * Real.exp (-t)) / V (x * Real.exp (-t))) / Nw ≤ T15 + ε

lemma S_mono {y z : ℝ} (h : y ≤ z) : S y ⊆ S z := by
  unfold S
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h))

lemma g_bounds {v : ℕ} (hv : IsTotient v) : 0 ≤ (v : ℝ) / ell v ∧ (v : ℝ) / ell v ≤ 1 := by
  have h1 : (v : ℝ) ≤ ell v := by exact_mod_cast le_ell hv
  have h0 : (0 : ℝ) < ell v := by exact_mod_cast (ell_spec hv).1.1
  exact ⟨div_nonneg (Nat.cast_nonneg _) h0.le, (div_le_one h0).mpr h1⟩

/-- generic integrability of `F(x e^{-t})/V(x e^{-t})` for monotone `0 ≤ F ≤ V` -/
lemma ratio_ii_gen {F : ℝ → ℝ} (hF : Monotone F) (hF0 : ∀ y, 0 ≤ F y) {C : ℝ} (hC : 0 ≤ C)
    (hFV : ∀ y, F y ≤ C * V y)
    {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) :
    IntervalIntegrable (fun t => F (x * Real.exp (-t)) / V (x * Real.exp (-t))) volume a b := by
  have hanti : Antitone fun t : ℝ => x * Real.exp (-t) :=
    fun p q hpq => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx
  have hm : Measurable fun t => F (x * Real.exp (-t)) / V (x * Real.exp (-t)) :=
    ((hF.comp_antitone hanti).measurable).div ((V_mono.comp_antitone hanti).measurable)
  refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  show ‖F (x * Real.exp (-t)) / V (x * Real.exp (-t))‖ ≤ C
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF0 _) (V_nonneg _))]
  exact div_le_of_le_mul₀ (V_nonneg _) hC (hFV _)

lemma W_mono : Monotone W := fun y z h =>
  Finset.sum_le_sum_of_subset_of_nonneg (S_mono h) fun v hv _ => (g_bounds (mem_S.mp hv).2).1

lemma W_nonneg (y : ℝ) : 0 ≤ W y := Finset.sum_nonneg fun v hv => (g_bounds (mem_S.mp hv).2).1

lemma W_le_V (y : ℝ) : W y ≤ V y := by
  rw [V_eq_card]
  calc W y ≤ ∑ v ∈ S y, (1 : ℝ) := Finset.sum_le_sum fun v hv => (g_bounds (mem_S.mp hv).2).2
    _ = _ := by simp

lemma Wr_mono {r : ℕ → ℝ} (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 2) : Monotone (Wr r) := fun y z h =>
  Finset.sum_le_sum_of_subset_of_nonneg (S_mono h) fun v _ _ => (hr v).1

lemma Wr_nonneg {r : ℕ → ℝ} (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 2) (y : ℝ) : 0 ≤ Wr r y :=
  Finset.sum_nonneg fun v _ => (hr v).1

lemma Wr_le_V {r : ℕ → ℝ} (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 2) (y : ℝ) : Wr r y ≤ 2 * V y := by
  calc Wr r y ≤ ∑ v ∈ S y, (2 : ℝ) := Finset.sum_le_sum fun v _ => (hr v).2
    _ = 2 * V y := by rw [Finset.sum_const, nsmul_eq_mul, V_eq_card, mul_comm]

/-- indicator sums over `S y` are at most the counts -/
lemma ind_sum_le (Y : ℕ → Prop) (y : ℝ) :
    ∑ v ∈ S y, (if Y v then (1 : ℝ) else 0) ≤ cnt Y y := by
  rw [Finset.sum_boole]
  unfold cnt
  exact_mod_cast Finset.card_le_card (fun v hv => by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨(mem_S.mp hv.1).1 |> fun h => Finset.mem_Icc.mpr h, hv.2⟩)

/-- **pointwise share inequality** at one scale -/
lemma share_ineq {κ : Type*} [Fintype κ] {X : κ → ℕ → Prop} {d : κ → ℝ} {k : κ → ℕ}
    {r : ℕ → ℝ} (hL : PointwiseLoss X d k r) {y : ℝ} (hV : 0 < V y) :
    1 - ∑ j, d j * mu (dil (k j) (X j)) y - Wr r y / V y ≤ W y / V y := by
  obtain ⟨hd, -, -, hpt⟩ := hL
  have hsum : ∑ v ∈ S y, (1 - ∑ j, d j * (if dil (k j) (X j) v then (1 : ℝ) else 0) - r v) ≤
      W y := Finset.sum_le_sum fun v hv => by linarith [hpt v (mem_S.mp hv).2]
  have e : ∑ v ∈ S y, (1 - ∑ j, d j * (if dil (k j) (X j) v then (1 : ℝ) else 0) - r v) =
      V y - ∑ j, d j * ∑ v ∈ S y, (if dil (k j) (X j) v then (1 : ℝ) else 0) - Wr r y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Wr, ← Finset.mul_sum]
    rw [V_eq_card]
  have hc : ∑ j, d j * ∑ v ∈ S y, (if dil (k j) (X j) v then (1 : ℝ) else 0) ≤
      ∑ j, d j * cnt (dil (k j) (X j)) y :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ind_sum_le _ y) (hd j)
  have hmu : ∑ j, d j * mu (dil (k j) (X j)) y = (∑ j, d j * cnt (dil (k j) (X j)) y) / V y := by
    rw [Finset.sum_div]; unfold mu; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hmu]
  rw [show 1 - (∑ j, d j * cnt (dil (k j) (X j)) y) / V y - Wr r y / V y =
      (V y - ∑ j, d j * cnt (dil (k j) (X j)) y - Wr r y) / V y by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hV.le

/-- **`AvgLossBound` from Henriksson's (5), the pointwise loss and the rough bound.** -/
theorem avgLossBound_of {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (d : κ → ℝ) (k : κ → ℕ) (r : ℕ → ℝ) (T15 : ℝ)
    (h5 : Henriksson5) (hL : PointwiseLoss X d k r) (hrough : RoughBound r T15) :
    AvgLossBound X (fun j => d j / k j) T15 := by
  intro ε hε
  obtain ⟨hd, hk, hr, hpt0⟩ := hL
  set D := ∑ j, d j with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => hd j
  set η := ε / (3 * (D + 1)) with hη
  have hηpos : 0 < η := by positivity
  choose Nd hNd0 hNd using fun j => dil_err_small (hk j) hηpos
  obtain ⟨Nr, hNr⟩ := hrough (ε / 3) (by positivity)
  refine ⟨∑ j, |Nd j| + |Nr| + 1, fun Nw hNw => ?_⟩
  have hs0 : 0 ≤ ∑ j, |Nd j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hNpos : 0 < Nw := by have := abs_nonneg Nr; linarith
  have hNj : ∀ j, Nd j ≤ Nw := fun j => by
    have := Finset.single_le_sum (f := fun j => |Nd j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have := le_abs_self (Nd j); have := abs_nonneg Nr; linarith
  have hNr' : Nr ≤ Nw := by have := le_abs_self Nr; linarith
  -- uniform Henriksson (5)
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp h5 (ε / 3) (by positivity))
  have hdil : ∀ᶠ x : ℝ in atTop, ∀ j,
      |nu Nw x (dil (k j) (X j)) - nu Nw x (X j) / k j| ≤
        η / 2 + 2 * Real.log (k j) / (k j * Nw) :=
    Filter.eventually_all.mpr fun j => nu_dil (hX j) (hk j) hNpos (half_pos hηpos)
  filter_upwards [hdil, hNr Nw hNr', eventually_ge_atTop (max Y0 1 * Real.exp Nw)]
    with x hxd hxr hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  -- window points are large
  have hwin : ∀ t ∈ Set.Icc (0 : ℝ) Nw, max Y0 1 ≤ x * Real.exp (-t) := by
    intro t ht
    have h1 : max Y0 1 * Real.exp Nw * Real.exp (-t) ≤ x * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    have h2 : max Y0 1 ≤ max Y0 1 * Real.exp Nw * Real.exp (-t) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [ht.2]))
    linarith
  set f : ℝ → ℝ := fun t => V' (x * Real.exp (-t)) / V (x * Real.exp (-t)) with hf
  set G : ℝ → ℝ := fun t => 1 - ∑ j, d j * mu (dil (k j) (X j)) (x * Real.exp (-t)) -
      Wr r (x * Real.exp (-t)) / V (x * Real.exp (-t)) - ε / 3 with hG
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Nw, G t ≤ f t := by
    intro t ht
    have hy := hwin t ht
    have hV : 0 < V (x * Real.exp (-t)) := V_pos_of_one_le ((le_max_right _ _).trans hy)
    have h1 := share_ineq ⟨hd, hk, hr, hpt0⟩ hV
    have h2 := hY0 _ ((le_max_left _ _).trans hy)
    rw [Real.dist_eq, sub_zero] at h2
    have := (abs_lt.mp h2).2
    simp only [hG, hf]
    linarith
  have iMu : ∀ j, IntervalIntegrable (fun t => d j * mu (dil (k j) (X j)) (x * Real.exp (-t)))
      volume 0 Nw := fun j => (mu_ii0 _ hx0 (cnt_dil_le_V (hk j) (hX j)) 0 Nw).const_mul _
  have iSum : IntervalIntegrable
      (fun t => ∑ j, d j * mu (dil (k j) (X j)) (x * Real.exp (-t))) volume 0 Nw := by
    have := IntervalIntegrable.sum (s := Finset.univ) (fun j _ => iMu j)
    convert this using 1; ext t; simp
  have iR : IntervalIntegrable (fun t => Wr r (x * Real.exp (-t)) / V (x * Real.exp (-t)))
      volume 0 Nw := ratio_ii_gen (Wr_mono hr) (Wr_nonneg hr) (by norm_num) (Wr_le_V hr) hx0 0 Nw
  have iG : IntervalIntegrable G volume 0 Nw :=
    ((intervalIntegrable_const.sub iSum).sub iR).sub intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on hNpos.le iG (ratio_ii hx0 0 Nw) hpt
  have eG : ∫ t in (0 : ℝ)..Nw, G t = Nw - ∑ j, d j * (nu Nw x (dil (k j) (X j)) * Nw) -
      (∫ t in (0 : ℝ)..Nw, Wr r (x * Real.exp (-t)) / V (x * Real.exp (-t))) - ε / 3 * Nw := by
    have hj : ∀ j, d j * ∫ t in (0 : ℝ)..Nw, mu (dil (k j) (X j)) (x * Real.exp (-t)) =
        d j * (nu Nw x (dil (k j) (X j)) * Nw) := fun j => by unfold nu; field_simp
    simp only [hG]
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub iSum).sub iR)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub iSum) iR,
      intervalIntegral.integral_sub intervalIntegrable_const iSum,
      intervalIntegral.integral_finsetSum (fun j _ => iMu j)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    simp only [hj]
    try ring
  rw [eG] at hint
  -- divide by Nw
  have hR' : (∫ t in (0 : ℝ)..Nw, Wr r (x * Real.exp (-t)) / V (x * Real.exp (-t))) ≤
      (T15 + ε / 3) * Nw := by rwa [div_le_iff₀ hNpos] at hxr
  have hnu : ∀ j, d j * nu Nw x (dil (k j) (X j)) ≤ d j / k j * nu Nw x (X j) + d j * η := by
    intro j
    have h1 := (abs_le.mp (hxd j)).2
    have h2 := hNd j Nw (hNj j)
    have hkR : (0 : ℝ) < k j := by exact_mod_cast hk j
    have : nu Nw x (dil (k j) (X j)) ≤ nu Nw x (X j) / k j + η := by linarith
    calc d j * nu Nw x (dil (k j) (X j)) ≤ d j * (nu Nw x (X j) / k j + η) :=
          mul_le_mul_of_nonneg_left this (hd j)
      _ = d j / k j * nu Nw x (X j) + d j * η := by ring
  have hsumnu : ∑ j, d j * nu Nw x (dil (k j) (X j)) ≤
      ∑ j, d j / k j * nu Nw x (X j) + D * η := by
    rw [hD, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hnu j
  have hDη : D * η ≤ ε / 3 := by
    rw [hη, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hfin : Nw - ∑ j, d j * (nu Nw x (dil (k j) (X j)) * Nw) =
      Nw * (1 - ∑ j, d j * nu Nw x (dil (k j) (X j))) := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfin] at hint
  have hsum2 : ∑ j, d j * nu Nw x (dil (k j) (X j)) ≤ ∑ j, d j / k j * nu Nw x (X j) + ε / 3 := by
    linarith
  have hm := mul_le_mul_of_nonneg_right hsum2 hNpos.le
  rw [le_div_iff₀ hNpos]
  have e2 : (1 - ∑ j, d j / k j * nu Nw x (X j) - T15 - ε) * Nw =
      Nw - (∑ j, d j / k j * nu Nw x (X j) + ε / 3) * Nw - (T15 + ε / 3) * Nw - ε / 3 * Nw := by ring
  rw [e2]
  nlinarith

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.share_ineq
#print axioms OAI.TotientAsymptotic.Erdos417F.avgLossBound_of
