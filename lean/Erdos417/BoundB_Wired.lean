import Erdos417.BoundFinal
import Erdos417.BoundRB_Main
import Erdos417.BoundRB_T_ExactT15
import Erdos417.BoundH5_Henriksson

/-!
# The 1.1992347 bound with `Henriksson5`, `RoughBound` and the `T` constant discharged
(Duet thread B, 25 Dec 2026)

`limsup_lt_1_1992347_lp'` (BoundFinal.lean) with S = S65, `Henriksson5` from `henriksson5_holds`
(BoundH5_Henriksson.lean), `RoughBound` from `roughBound_lpRough` (BoundRB_Main.lean), and
`T15 = (3/2)·TsumRough S65 ≤ T15_up` from `three_halves_TsumRough_S65_le_T15_up` (BoundRB_T_ExactT15.lean).
Remaining inputs: the certificate's class maps, dominance (`hB`, `hS`, `hI`), the valid rows and the
dual certificate numbers.
-/

namespace OAI.TotientAsymptotic.Erdos417F

lemma two_mem_S65 : (2 : ℕ) ∈ S65 := by
  show 2 ∈ S65list
  decide

theorem limsup_lt_1_1992347_cert {ιr ι γ : Type*} [Fintype ιr] [Fintype ι] [Fintype γ]
    (cls0 src : ℕ → ι) (img : ℕ → γ) (cB cS : ι → ℝ) (cI : γ → ℝ)
    (hcB0 : ∀ i, 0 ≤ cB i) (hcS0 : ∀ i, 0 ≤ cS i) (hcI0 : ∀ g, 0 ≤ cI g)
    (hB : ∀ v, IsTotient v → lossB S65 (typ S65 v) ≤ cB (cls0 v))
    (hS : ∀ u, IsTotient u → l2 S65 (typ S65 u) ≤ cS (src u))
    (hI : ∀ u, IsTotient u → lossB S65 (typ S65 (2 * u)) ≤ cI (img u))
    (Mat : ιr → ι ⊕ (ι × γ) → ℝ) (bv : ιr → ℝ) (y : ιr → ℝ)
    (hrows : ∀ i, RowValid (lpSets cls0 src img) (Mat i) (bv i))
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef cB cS cI j / lpK j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_lp' S65 two_mem_S65 cls0 src img cB cS cI hcB0 hcS0 hcI0 hB hS hI
    Mat bv y ((3 / 2 : ℝ) * TsumRough S65) hrows henriksson5_holds (roughBound_lpRough S65)
    hy hATy hdual three_halves_TsumRough_S65_le_T15_up

-- exact statements of the three discharged inputs, checked against the PC's definitions
example : Henriksson5 := henriksson5_holds
example : RoughBound (lpRough S65) ((3 / 2 : ℝ) * TsumRough S65) := roughBound_lpRough S65
example : (3 / 2 : ℝ) * TsumRough S65 ≤ (Erdos417WeakDuality.T15_up : ℝ) :=
  three_halves_TsumRough_S65_le_T15_up

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.henriksson5_holds
#print axioms OAI.TotientAsymptotic.Erdos417F.roughBound_lpRough
#print axioms OAI.TotientAsymptotic.Erdos417F.V_div_le_uniform
#print axioms OAI.TotientAsymptotic.Erdos417F.TsumRough_S65_le_exact
#print axioms OAI.TotientAsymptotic.Erdos417F.three_halves_TsumRough_S65_le_T15_up
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_cert
