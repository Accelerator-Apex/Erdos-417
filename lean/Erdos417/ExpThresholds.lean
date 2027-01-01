import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Piece DELTA, item C2: 21B Lemma 5.2 from Lemma 5.1 (agent Chopper, 25 Dec 2026)

DUET_23Dec/21B_L6/NOTES.md §5. `P_W(t) = Pr(⋃_{η ∈ W} ⋂_h {E_h ≥ t_{h,η}})` with `E_h` iid Exp(1).
* `ShiftLaw P` — 21B **Lemma 5.1** (common shifts factor out exactly, by memorylessness), here a NAMED
  HYPOTHESIS: `P(t + δ) = e^{−Σ δ_h} P(t)` for `δ ≥ 0`.
* `Antitone' P` — `P` decreases in every threshold (the events shrink).
* `lemma52` (PROVED): `|log P(t) − log P(t′)| ≤ Σ_h D_h` whenever `|t_{h,η} − t′_{h,η}| ≤ D_h` for all `η`,
  uniformly in `|W|`. This is **Lemma 5.2**.
-/

namespace Erdos417Exp

variable {H W : Type} [Fintype H]

/-- 21B Lemma 5.1 (named hypothesis). -/
def ShiftLaw (P : (H → W → ℝ) → ℝ) : Prop :=
  ∀ (t : H → W → ℝ) (δ : H → ℝ), (∀ h, 0 ≤ δ h) →
    P (fun h η => t h η + δ h) = Real.exp (-(∑ h, δ h)) * P t

/-- `P` is decreasing in the thresholds. -/
def Antitone' (P : (H → W → ℝ) → ℝ) : Prop :=
  ∀ t t' : H → W → ℝ, (∀ h η, t h η ≤ t' h η) → P t' ≤ P t

theorem one_side (P : (H → W → ℝ) → ℝ) (hpos : ∀ t, 0 < P t) (hS : ShiftLaw P) (hA : Antitone' P)
    (t t' : H → W → ℝ) (D : H → ℝ) (hD0 : ∀ h, 0 ≤ D h) (hD : ∀ h η, |t h η - t' h η| ≤ D h) :
    Real.log (P t) - ∑ h, D h ≤ Real.log (P t') := by
  have hle : P (fun h η => t h η + D h) ≤ P t' := by
    apply hA
    intro h η
    have := (abs_le.mp (hD h η)).1
    linarith
  rw [hS t D hD0] at hle
  have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) (hpos t)) hle
  rw [Real.log_mul (Real.exp_pos _).ne' (hpos t).ne', Real.log_exp] at h1
  linarith

/-- **21B Lemma 5.2**: the union weight is log-Lipschitz in the thresholds, uniformly in `|W|`. -/
theorem lemma52 (P : (H → W → ℝ) → ℝ) (hpos : ∀ t, 0 < P t) (hS : ShiftLaw P) (hA : Antitone' P)
    (t t' : H → W → ℝ) (D : H → ℝ) (hD0 : ∀ h, 0 ≤ D h) (hD : ∀ h η, |t h η - t' h η| ≤ D h) :
    |Real.log (P t) - Real.log (P t')| ≤ ∑ h, D h := by
  have a := one_side P hpos hS hA t t' D hD0 hD
  have b := one_side P hpos hS hA t' t D hD0 (fun h η => by rw [abs_sub_comm]; exact hD h η)
  rw [abs_le]; constructor <;> linarith

end Erdos417Exp

#print axioms Erdos417Exp.lemma52
