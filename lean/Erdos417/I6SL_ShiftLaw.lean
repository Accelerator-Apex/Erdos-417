import Mathlib
import Erdos417.ExpThresholds

/-!
# Piece DELTA, item C2': 21B Lemma 5.1 (ShiftLaw) for the concrete union weight (helper IT-O, 26 Dec 2026)

21B notes §5: `E_h` iid Exp(1), `P_W(t) = Pr(⋃_{η ∈ W} ⋂_h {E_h ≥ t_{h,η}})`.
Here the concrete weight is the integral over `ℝ^H` of the density `exp(-Σ_h x_h)` on the event
`ev t = {x | ∃ η, ∀ h, t h η ≤ x h}`:

  `PW t = ∫ x, 1_{ev t}(x) · exp(-Σ_h x_h) dx`.

For `t ≥ 0` the event lies in `[0,∞)^H`, where `exp(-Σ x_h)` is the joint Exp(1) density, so `PW t`
is exactly 21B's `P_W(t)` (`ev_subset_nonneg`). Extending the density to all of `ℝ^H` makes the
shift law exact for every real `t` and `δ` (this is the form `ShiftLaw` in ExpThresholds.lean needs:
for the probability itself the law fails at negative thresholds).

PROVED: `PW_shift` (ShiftLaw), `PW_antitone` (Antitone'), `PW_pos` (0 < PW for W nonempty),
`PW_single` (closed form `exp(-Σ_h t_{h,η})` for one witness), and `lemma52_concrete`
(21B Lemma 5.2 with no named hypothesis).
-/

namespace Erdos417SL

open MeasureTheory Real Set

set_option linter.unusedSectionVars false

variable {H W : Type} [Fintype H] [Fintype W]

/-- the density `exp(-Σ_h x_h)` on `ℝ^H` -/
noncomputable def dens (x : H → ℝ) : ℝ := exp (-(∑ h, x h))

/-- the union event `⋃_η ⋂_h {x_h ≥ t_{h,η}}` -/
def ev (t : H → W → ℝ) : Set (H → ℝ) := {x | ∃ η, ∀ h, t h η ≤ x h}

/-- the box of one witness -/
def box (t : H → W → ℝ) (η : W) : Set (H → ℝ) := Set.pi univ (fun h => Ici (t h η))

/-- the concrete union weight of 21B §5 -/
noncomputable def PW (t : H → W → ℝ) : ℝ := ∫ x, (ev t).indicator dens x

theorem ev_subset_nonneg (t : H → W → ℝ) (ht : ∀ h η, 0 ≤ t h η) :
    ev t ⊆ {x | ∀ h, 0 ≤ x h} := by
  rintro x ⟨η, hη⟩ h; exact (ht h η).trans (hη h)

theorem ev_eq_iUnion (t : H → W → ℝ) : ev t = ⋃ η, box t η := by
  ext x; simp [ev, box, Pi.le_def]

theorem measurableSet_box (t : H → W → ℝ) (η : W) : MeasurableSet (box t η) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ici

theorem measurableSet_ev (t : H → W → ℝ) : MeasurableSet (ev t) := by
  rw [ev_eq_iUnion]; exact MeasurableSet.iUnion fun η => measurableSet_box t η

theorem continuous_dens : Continuous (dens : (H → ℝ) → ℝ) := by
  unfold dens; fun_prop

theorem dens_pos (x : H → ℝ) : 0 < dens x := exp_pos _

/-- one-variable factor `1_{[c,∞)}(y) e^{-y}` -/
noncomputable def f1 (c y : ℝ) : ℝ := (Ici c).indicator (fun y => exp (-y)) y

theorem f1_integrable (c : ℝ) : Integrable (f1 c) := by
  unfold f1
  rw [integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi c)

theorem f1_integral (c : ℝ) : ∫ y, f1 c y = exp (-c) := by
  unfold f1
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

theorem box_indicator_eq (t : H → W → ℝ) (η : W) (x : H → ℝ) :
    (box t η).indicator dens x = ∏ h, f1 (t h η) (x h) := by
  by_cases hx : x ∈ box t η
  · rw [indicator_of_mem hx]
    have hx' : ∀ h, x h ∈ Ici (t h η) := fun h => hx h (mem_univ h)
    simp only [f1, indicator_of_mem (hx' _)]
    unfold dens
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  · rw [indicator_of_notMem hx]
    have : ∃ h, x h ∉ Ici (t h η) := by
      by_contra hc; push Not at hc; exact hx (fun h _ => hc h)
    obtain ⟨h, hh⟩ := this
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ h) (by simp only [f1, indicator_of_notMem hh])

theorem box_integrable (t : H → W → ℝ) (η : W) : Integrable ((box t η).indicator dens) := by
  have : (box t η).indicator dens = fun x => ∏ h, f1 (t h η) (x h) := funext (box_indicator_eq t η)
  rw [this]
  exact Integrable.fintype_prod (μ := fun _ => volume) (fun h => f1_integrable (t h η))

/-- closed form for one witness: `∫ 1_{box} dens = exp(-Σ_h t_{h,η})` -/
theorem box_integral (t : H → W → ℝ) (η : W) :
    ∫ x, (box t η).indicator dens x = exp (-(∑ h, t h η)) := by
  have : (box t η).indicator dens = fun x => ∏ h, f1 (t h η) (x h) := funext (box_indicator_eq t η)
  rw [this, integral_fintype_prod_volume_eq_prod (fun h => f1 (t h η))]
  simp_rw [f1_integral]
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

theorem ev_integrable (t : H → W → ℝ) : Integrable ((ev t).indicator dens) := by
  have hsum : Integrable (fun x => ∑ η, (box t η).indicator dens x) :=
    integrable_finsetSum _ fun η _ => box_integrable t η
  refine hsum.mono (continuous_dens.measurable.indicator (measurableSet_ev t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hnn : ∀ η, 0 ≤ (box t η).indicator dens x := fun η =>
    indicator_nonneg (fun y _ => (dens_pos y).le) x
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun η _ => hnn η),
    Real.norm_of_nonneg (indicator_nonneg (fun y _ => (dens_pos y).le) x)]
  by_cases hx : x ∈ ev t
  · obtain ⟨η, hη⟩ := hx
    have hb : x ∈ box t η := fun h _ => hη h
    calc (ev t).indicator dens x = (box t η).indicator dens x := by
          rw [indicator_of_mem (show x ∈ ev t from ⟨η, hη⟩), indicator_of_mem hb]
      _ ≤ ∑ η, (box t η).indicator dens x :=
          Finset.single_le_sum (fun η _ => hnn η) (Finset.mem_univ η)
  · rw [indicator_of_notMem hx]; exact Finset.sum_nonneg fun η _ => hnn η

/-- **21B Lemma 5.1 (PROVED)**: common shifts factor out exactly (all real `t`, `δ`). -/
theorem PW_shift : Erdos417Exp.ShiftLaw (PW : (H → W → ℝ) → ℝ) := by
  intro t δ _
  unfold PW
  rw [← integral_add_right_eq_self (fun x => (ev (fun h η => t h η + δ h)).indicator dens x) δ]
  have hpt : ∀ x : H → ℝ, (ev (fun h η => t h η + δ h)).indicator dens (x + δ) =
      exp (-(∑ h, δ h)) * (ev t).indicator dens x := by
    intro x
    have hiff : x + δ ∈ ev (fun h η => t h η + δ h) ↔ x ∈ ev t := by
      simp only [ev, mem_ofPred_eq, Pi.add_apply, add_le_add_iff_right]
    by_cases hx : x ∈ ev t
    · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
      unfold dens
      simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add, exp_add]; ring
    · rw [indicator_of_notMem (fun h => hx (hiff.mp h)), indicator_of_notMem hx, mul_zero]
  simp_rw [hpt]
  exact integral_const_mul _ _

/-- `PW` is decreasing in every threshold (PROVED). -/
theorem PW_antitone : Erdos417Exp.Antitone' (PW : (H → W → ℝ) → ℝ) := by
  intro t t' htt
  unfold PW
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    indicator_nonneg (fun y _ => (dens_pos y).le) x) (ev_integrable t)
    (Filter.Eventually.of_forall fun x => ?_)
  refine indicator_le_indicator_of_subset ?_ (fun y => (dens_pos y).le) x
  rintro y ⟨η, hη⟩; exact ⟨η, fun h => (htt h η).trans (hη h)⟩

/-- one witness: `PW t ≥ exp(-Σ_h t_{h,η})` -/
theorem PW_ge_box (t : H → W → ℝ) (η : W) : exp (-(∑ h, t h η)) ≤ PW t := by
  rw [← box_integral t η]
  unfold PW
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    indicator_nonneg (fun y _ => (dens_pos y).le) x) (ev_integrable t)
    (Filter.Eventually.of_forall fun x => ?_)
  refine indicator_le_indicator_of_subset ?_ (fun y => (dens_pos y).le) x
  intro y hy; exact ⟨η, fun h => hy h (mem_univ h)⟩

/-- `0 < PW t` when there is at least one witness (PROVED). -/
theorem PW_pos [Nonempty W] (t : H → W → ℝ) : 0 < PW t :=
  (exp_pos _).trans_le (PW_ge_box t (Classical.arbitrary W))

/-- closed form for a single witness (`W = Unit`): `PW t = exp(-Σ_h t_h)` (PROVED). -/
theorem PW_single (t : H → Unit → ℝ) : PW t = exp (-(∑ h, t h ())) := by
  have : ev t = box t () := by
    ext x; simp only [ev, box, mem_ofPred_eq, mem_pi, mem_univ, mem_Ici, forall_const]
    exact ⟨fun ⟨u, hu⟩ => by cases u; exact hu, fun hx => ⟨(), hx⟩⟩
  unfold PW; rw [this, box_integral]

/-- **21B Lemma 5.2 for the concrete union weight, no named hypothesis (PROVED).** -/
theorem lemma52_concrete [Nonempty W] (t t' : H → W → ℝ) (D : H → ℝ) (hD0 : ∀ h, 0 ≤ D h)
    (hD : ∀ h η, |t h η - t' h η| ≤ D h) :
    |Real.log (PW t) - Real.log (PW t')| ≤ ∑ h, D h :=
  Erdos417Exp.lemma52 PW PW_pos PW_shift PW_antitone t t' D hD0 hD

end Erdos417SL

#print axioms Erdos417SL.PW_shift
#print axioms Erdos417SL.PW_antitone
#print axioms Erdos417SL.PW_pos
#print axioms Erdos417SL.PW_single
#print axioms Erdos417SL.lemma52_concrete
