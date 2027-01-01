import Erdos417.PointwiseLossProof
import Erdos417.VpRegularProof

/-!
# The 1.1992347 bound with `V'Regular` discharged (coordinator, 25 Dec 2026)

`limsup_lt_1_1992347_lp` (BD-1, PointwiseLossProof.lean) with its hypothesis `V'Regular` supplied by
`V'Regular_holds` (LEP-86, VpRegularProof.lean). Remaining inputs: the valid rows, class-cost dominance
(`hB`, `hS`, `hI`), `Henriksson5`, `RoughBound` and the certificate numbers.
-/

namespace OAI.TotientAsymptotic.Erdos417F

theorem limsup_lt_1_1992347_lp' {ιr ι γ : Type*} [Fintype ιr] [Fintype ι] [Fintype γ]
    (S : Set ℕ) (h2 : 2 ∈ S) (cls0 src : ℕ → ι) (img : ℕ → γ) (cB cS : ι → ℝ) (cI : γ → ℝ)
    (hcB0 : ∀ i, 0 ≤ cB i) (hcS0 : ∀ i, 0 ≤ cS i) (hcI0 : ∀ g, 0 ≤ cI g)
    (hB : ∀ v, IsTotient v → lossB S (typ S v) ≤ cB (cls0 v))
    (hS : ∀ u, IsTotient u → l2 S (typ S u) ≤ cS (src u))
    (hI : ∀ u, IsTotient u → lossB S (typ S (2 * u)) ≤ cI (img u))
    (Mat : ιr → ι ⊕ (ι × γ) → ℝ) (bv : ιr → ℝ) (y : ιr → ℝ) (T15 : ℝ)
    (hrows : ∀ i, RowValid (lpSets cls0 src img) (Mat i) (bv i))
    (h5 : Henriksson5) (hrough : RoughBound (lpRough S) T15)
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef cB cS cI j / lpK j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_lp S h2 cls0 src img cB cS cI hcB0 hcS0 hcI0 hB hS hI Mat bv y T15 hrows
    h5 hrough V'Regular_holds hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.V'Regular_holds
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_lp'
