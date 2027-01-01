import Erdos417.LPWorldProof

/-!
# Towards `LossLink` (agent BD-1, 25 Dec 2026)

`LPWorldProof.lean` reduces `LPWorld` to valid rows plus the named input `LossLink`:
at every phase `s`, for every `ε` and every long window `N`, there are arbitrarily large `x` with
`R(s) ≥ 1 − Σ_j c_j ν_{N,x}(X_j) − T15 − ε`.

Here `LossLink` is PROVED from three smaller inputs:
* `AvgLossBound` (NOT proved; Henriksson's (5) + the doubling-transport loss inequality + his `T`
  bound): the window average of `V′/V` is at least `1 − Σ c_j ν(X_j) − T15 − ε`;
* `RUscLeft` (NOT proved; implied by continuity of `R` on the circle, RESULTS item 3): `R` is
  upper semicontinuous from the left on the circle;
* `ThetaWindow` (phase drift over a window of fixed log-length tends to 0).
The rest (`V′/V − R(θ) → 0` uniformly on the window, every phase occurs) is Lean.
Continuity of `R` cannot be avoided this way: an average lower bound gives no pointwise bound
without it; only its one-sided form `RUscLeft` is used.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory intervalIntegral
open scoped Topology

/-- **Averaged loss bound** (NOT proved here). -/
def AvgLossBound {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (cv : κ → ℝ) (T15 : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℝ, ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
    1 - ∑ j, cv j * nu Nw x (X j) - T15 - ε ≤
      (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) / Nw

/-- **Left upper semicontinuity of `R` on the circle** (NOT proved here; follows from continuity of
`R` on the circle). -/
def RUscLeft : Prop :=
  ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s' ∈ Set.Ico (0 : ℝ) 1,
    ((s - δ < s' ∧ s' ≤ s) ∨ s + 1 - δ < s') → R s' ≤ R s + ε

/-- **Phase drift over a window**: for `t ∈ [0,N]`, `θ(x e^{-t})` is within `δ` to the left of
`θ(x)` on the circle, for all large `x`. -/
def ThetaWindow : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ Nw : ℝ, 0 < Nw → ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) Nw,
    (theta x - δ < theta (x * Real.exp (-t)) ∧ theta (x * Real.exp (-t)) ≤ theta x) ∨
      theta x + 1 - δ < theta (x * Real.exp (-t))

lemma V'_mono : Monotone V' := by
  intro y z h
  unfold V'
  exact_mod_cast Finset.card_le_card
    (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)))

lemma V'_le_V (y : ℝ) : V' y ≤ V y := by rw [V'_eq_M]; exact M_le_V y y

lemma ratio_ii {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) :
    IntervalIntegrable (fun t => V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) volume a b := by
  have hanti : Antitone fun t : ℝ => x * Real.exp (-t) :=
    fun p q hpq => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx
  have hm : Measurable fun t => V' (x * Real.exp (-t)) / V (x * Real.exp (-t)) :=
    ((V'_mono.comp_antitone hanti).measurable).div ((V_mono.comp_antitone hanti).measurable)
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  show ‖V' (x * Real.exp (-t)) / V (x * Real.exp (-t))‖ ≤ 1
  have h0 : 0 ≤ V' (x * Real.exp (-t)) := by unfold V'; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (V_nonneg _))]
  exact div_le_one_of_le₀ (V'_le_V _) (V_nonneg _)

/-- **`LossLink` from the averaged loss bound, left upper semicontinuity of `R`, and the phase
drift.** -/
theorem lossLink_of {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (cv : κ → ℝ) (T15 : ℝ)
    (hAvg : AvgLossBound X cv T15) (hR : RUscLeft) (hθ : ThetaWindow) :
    LossLink X cv T15 := by
  intro s hs ε hε
  obtain ⟨δ, hδ, hRδ⟩ := hR s hs (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hAvg (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hNw)
  -- uniform `V′/V − R(θ) → 0` and `θ ∈ [0,1)` beyond some `Y`
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp erdos417_unconditional.1 (ε / 3) (by positivity)).and theta_mem)
  have hev : ∀ᶠ x : ℝ in atTop,
      (1 - ∑ j, cv j * nu Nw x (X j) - T15 - ε / 3 ≤
        (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) / Nw) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) Nw,
        (theta x - δ < theta (x * Real.exp (-t)) ∧ theta (x * Real.exp (-t)) ≤ theta x) ∨
          theta x + 1 - δ < theta (x * Real.exp (-t))) ∧
      max Y0 1 * Real.exp Nw ≤ x :=
    (hN₀ Nw ((le_max_left _ _).trans hNw)).and ((hθ δ hδ Nw hNpos).and
      (eventually_ge_atTop _))
  refine ((phase_of_lam lam_pos s hs).and_eventually hev).mono ?_
  rintro x ⟨hxs, hA, hW, hx⟩
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Nw,
      V' (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤ R s + 2 * (ε / 3) := by
    intro t ht
    set y := x * Real.exp (-t) with hy
    have hyY : Y0 ≤ y := by
      have h1 : max Y0 1 * Real.exp Nw * Real.exp (-t) ≤ x * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      have h2 : max Y0 1 ≤ max Y0 1 * Real.exp Nw * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [ht.2]))
      linarith [le_max_left Y0 1]
    obtain ⟨hd, hθy⟩ := hY0 y hyY
    rw [Real.dist_eq, sub_zero] at hd
    have hRy : R (theta y) ≤ R s + ε / 3 := by
      apply hRδ _ hθy
      rw [← hxs]
      exact hW t ht
    have := (abs_lt.mp hd).2
    linarith
  have hint : (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) ≤
      ∫ t in (0 : ℝ)..Nw, (R s + 2 * (ε / 3)) :=
    intervalIntegral.integral_mono_on hNpos.le (ratio_ii hx0 0 Nw) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have havg : (∫ t in (0 : ℝ)..Nw, V' (x * Real.exp (-t)) / V (x * Real.exp (-t))) / Nw ≤
      R s + 2 * (ε / 3) := by
    rw [div_le_iff₀ hNpos]; linarith
  linarith


/-! ## `ThetaWindow` is a theorem -/

lemma psi_diff {b1 b2 : ℝ} (h2 : Real.exp 1 ≤ b2) (h12 : b2 ≤ b1) :
    0 ≤ psi b1 - psi b2 ∧ (psi b1 - psi b2) * (lam * b2) ≤ b1 - b2 := by
  have hb2pos : 0 < b2 := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hb1pos : 0 < b1 := lt_of_lt_of_le hb2pos h12
  have hl2 : 1 ≤ Real.log b2 := (Real.le_log_iff_exp_le hb2pos).mpr h2
  have hl12 : Real.log b2 ≤ Real.log b1 := Real.log_le_log hb2pos h12
  have hl2pos : 0 < Real.log b2 := by linarith
  have hl1pos : 0 < Real.log b1 := by linarith
  have hll : Real.log (Real.log b2) ≤ Real.log (Real.log b1) := Real.log_le_log hl2pos hl12
  have hllu : Real.log (Real.log b1) - Real.log (Real.log b2) ≤ Real.log b1 - Real.log b2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hl1pos hl2pos)
    rw [Real.log_div hl1pos.ne' hl2pos.ne'] at h
    have h' : Real.log b1 / Real.log b2 - 1 ≤ Real.log b1 - Real.log b2 := by
      rw [div_sub_one hl2pos.ne', div_le_iff₀ hl2pos]
      nlinarith
    linarith
  have hub : (Real.log b1 - Real.log b2) * b2 ≤ b1 - b2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb1pos hb2pos)
    rw [Real.log_div hb1pos.ne' hb2pos.ne'] at h
    have h' : (b1 / b2 - 1) * b2 = b1 - b2 := by field_simp
    nlinarith
  have hlam := lam_pos
  have e : psi b1 - psi b2 =
      ((Real.log b1 - Real.log b2) - (Real.log (Real.log b1) - Real.log (Real.log b2))) / lam := by
    unfold psi; ring
  refine ⟨by rw [e]; exact div_nonneg (by linarith) hlam.le, ?_⟩
  rw [e, div_mul_eq_mul_div, div_le_iff₀ hlam]
  have : ((Real.log b1 - Real.log b2) - (Real.log (Real.log b1) - Real.log (Real.log b2))) *
      (lam * b2) ≤ (Real.log b1 - Real.log b2) * (lam * b2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

lemma psi_nonneg_of {b : ℝ} (hb : Real.exp 1 ≤ b) : 0 ≤ psi b := by
  have hbpos : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hl : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hbpos).mpr hb
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log b)
  exact div_nonneg (by linarith) lam_pos.le

/-- **`ThetaWindow` holds.** -/
theorem thetaWindow_holds : ThetaWindow := by
  intro δ hδ Nw hN
  have hlam := lam_pos
  set δ' := min δ (1 / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  set K := Nw + Real.exp (Real.exp 1) + Nw / (lam * δ') + 1 with hK
  filter_upwards [eventually_ge_atTop (Real.exp K)] with x hx t ht
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos K) hx
  set L := Real.log x with hL
  have hLK : K ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hq : 0 < Nw / (lam * δ') := by positivity
  have hee : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have hLt : Real.exp (Real.exp 1) ≤ L - t := by linarith [ht.2]
  have hLtpos : 0 < L - t := lt_of_lt_of_le hee hLt
  have hlogy : Real.log (x * Real.exp (-t)) = L - t := by
    rw [Real.log_mul hxpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  set b1 := Real.log L with hb1
  set b2 := Real.log (L - t) with hb2
  have hB1 : B x = b1 := rfl
  have hB2 : B (x * Real.exp (-t)) = b2 := by
    show Real.log (Real.log (x * Real.exp (-t))) = b2
    rw [hlogy]
  have h2e : Real.exp 1 ≤ b2 := (Real.le_log_iff_exp_le hLtpos).mpr hLt
  have hLtL : L - t ≤ L := by linarith [ht.1]
  have h21 : b2 ≤ b1 := Real.log_le_log hLtpos hLtL
  have hLpos : 0 < L := lt_of_lt_of_le hLtpos hLtL
  -- `b1 − b2 ≤ t/(L − t)`
  have hbd : (b1 - b2) * (L - t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos (div_pos hLpos hLtpos)
    rw [Real.log_div hLpos.ne' hLtpos.ne'] at h
    have h' : (L / (L - t) - 1) * (L - t) = t := by field_simp; ring
    nlinarith
  obtain ⟨hd0, hd1⟩ := psi_diff h2e h21
  set P := psi (B x) with hP
  set P' := psi (B (x * Real.exp (-t))) with hP'
  have hPb : P = psi b1 := by rw [hP, hB1]
  have hPb' : P' = psi b2 := by rw [hP', hB2]
  have hb2one : 1 ≤ b2 := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h2e
  -- `d := P − P' < δ'`
  have hd : P - P' < δ' := by
    rw [hPb, hPb']
    set d := psi b1 - psi b2
    have hdl : d * lam ≤ b1 - b2 := by
      have : d * lam ≤ d * (lam * b2) := by
        rw [← mul_one (d * lam), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2one hlam.le) hd0
      linarith
    have hLN : Nw / (lam * δ') < L - t := by linarith [ht.2]
    have h3 : (b1 - b2) * (L - t) ≤ Nw := le_trans hbd ht.2
    have h4 : Nw < (L - t) * (lam * δ') := by
      rw [div_lt_iff₀ (by positivity)] at hLN; linarith
    have h5 : d * lam * (L - t) < (lam * δ') * (L - t) := by nlinarith
    have h6 : d * lam < lam * δ' := lt_of_mul_lt_mul_right h5 hLtpos.le
    nlinarith
  have hP0 : 0 ≤ P - P' := by rw [hPb, hPb']; exact hd0
  have hP'0 : 0 ≤ P' := by rw [hPb']; exact psi_nonneg_of h2e
  have hθx : theta x = P - ⌊P⌋₊ := rfl
  have hθy : theta (x * Real.exp (-t)) = P' - ⌊P'⌋₊ := rfl
  rw [hθx, hθy]
  have hf1 : ⌊P'⌋₊ ≤ ⌊P⌋₊ := Nat.floor_le_floor (by linarith)
  have hf2 : ⌊P⌋₊ ≤ ⌊P'⌋₊ + 1 := by
    rw [← Nat.floor_add_one hP'0]
    exact Nat.floor_le_floor (by linarith)
  rcases Nat.eq_or_lt_of_le hf1 with h | h
  · left
    rw [← h]
    constructor <;> linarith
  · right
    have h' : ⌊P⌋₊ = ⌊P'⌋₊ + 1 := by omega
    have hc : (⌊P⌋₊ : ℝ) = (⌊P'⌋₊ : ℝ) + 1 := by exact_mod_cast h'
    rw [hc]
    linarith

/-- **`LossLink` from the averaged loss bound and left upper semicontinuity of `R` alone.** -/
theorem lossLink_of' {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (cv : κ → ℝ) (T15 : ℝ)
    (hAvg : AvgLossBound X cv T15) (hR : RUscLeft) : LossLink X cv T15 :=
  lossLink_of X cv T15 hAvg hR thetaWindow_holds

/-- **The 1.1992347 bound with `LossLink` replaced by its three inputs.** -/
theorem limsup_lt_1_1992347_of_rows_avg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ) (X : κ → ℕ → Prop)
    (hrows : ∀ i, RowValid X (Mat i) (bv i))
    (hAvg : AvgLossBound X cv T15) (hR : RUscLeft) (hθ : ThetaWindow)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_of_rows Mat bv cv y T15 X hrows (lossLink_of X cv T15 hAvg hR hθ)
    hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.lossLink_of
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_of_rows_avg
#print axioms OAI.TotientAsymptotic.Erdos417F.thetaWindow_holds
#print axioms OAI.TotientAsymptotic.Erdos417F.lossLink_of'

namespace OAI.TotientAsymptotic.Erdos417F

/-- **The 1.1992347 bound, final form**: inputs are the valid rows, `AvgLossBound`, `RUscLeft` and
the certificate numbers (`ThetaWindow` is discharged by `thetaWindow_holds`). -/
theorem limsup_lt_1_1992347_final {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ) (X : κ → ℕ → Prop)
    (hrows : ∀ i, RowValid X (Mat i) (bv i))
    (hAvg : AvgLossBound X cv T15) (hR : RUscLeft)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_of_rows_avg Mat bv cv y T15 X hrows hAvg hR thetaWindow_holds
    hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_final
