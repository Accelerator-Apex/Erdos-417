import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Piece DELTA, item C2: 21B Lemma 5.3 (Bonferroni, degree 2) (agent Chopper, 25 Dec 2026)

The union over witnesses (DO_I6/I6_STATUS.md §1, C2; DUET_23Dec/21B_L6/NOTES.md §5) uses
`0 ≤ S₁ − P(∪ F_i) ≤ S₂` with `S₁ = Σ_i P(F_i)` and `S₂ = Σ_{i<j} P(F_i ∩ F_j)`.
`bonferroni2` PROVES this for any finite measure and measurable events `F_0, …, F_{n−1}`.
(Lemmas 5.1/5.2, the exact shift factorisation and log-Lipschitz bound for exponential thresholds, and
C1, C3 are NOT here.)
-/

open MeasureTheory

namespace Erdos417Bonferroni

/-- **Bonferroni, degree 2**: `S₁ − S₂ ≤ μ(⋃ F_i) ≤ S₁`. -/
theorem bonferroni2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    (∑ i ∈ Finset.range n, μ.real (F i)) -
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, μ.real (F i ∩ F j) ≤
      μ.real (⋃ i ∈ Finset.range n, F i) ∧
    μ.real (⋃ i ∈ Finset.range n, F i) ≤ ∑ i ∈ Finset.range n, μ.real (F i) := by
  refine ⟨?_, measureReal_biUnion_finset_le _ _⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hU : MeasurableSet (⋃ i ∈ Finset.range n, F i) :=
      Finset.measurableSet_biUnion _ fun i _ => hF i
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
      Finset.sum_insert Finset.notMem_range_self]
    have hui := measureReal_union_add_inter (μ := μ) (s := F n) hU (measure_ne_top μ _) (measure_ne_top μ _)
    have hint : F n ∩ ⋃ i ∈ Finset.range n, F i = ⋃ i ∈ Finset.range n, F i ∩ F n := by
      rw [Set.inter_iUnion₂]
      refine Set.iUnion₂_congr fun i _ => Set.inter_comm _ _
    have hle : μ.real (F n ∩ ⋃ i ∈ Finset.range n, F i) ≤
        ∑ i ∈ Finset.range n, μ.real (F i ∩ F n) := by
      rw [hint]; exact measureReal_biUnion_finset_le _ _
    linarith

end Erdos417Bonferroni

#print axioms Erdos417Bonferroni.bonferroni2
