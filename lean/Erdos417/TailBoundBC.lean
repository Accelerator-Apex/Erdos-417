import Erdos417.LemmaBC

/-!
# Tail bounds into Lean — part 2: the omitted mass from Lemma BC (agent D-O, 25 Dec 2026)

`mass_le_of_BC` (PROVED from `Erdos417.BC.bc_tail_le`): split the primes `≤ Z` into `S1 = {p ≤ y0}` and
`S2 = {y0 < p ≤ Z}`. If for every truncation `M` the computable Lemma BC right-hand side
`Σ_{u ∈ V_{S1} ∩ [0,M]} (1/u) Σ_{w ∈ V_{S2} ∩ [0,M], B < u w} 1/w` is `≤ r` (the certified computation,
entered as the explicit hypothesis `hBC`), then every finite set of values of `V_Z` above `B` has
`Σ 1/v ≤ r`. This is exactly the hypothesis `hmass` of `Erdos417.Tail.tl_tsum` / `tl_k1`.
-/

namespace Erdos417.Tail

open Finset Erdos417.BC Classical

theorem mass_le_of_BC (y0 Z B : ℕ) (r : ℝ)
    (hBC : ∀ M : ℕ,
      ∑ u ∈ (range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ y0}), (1 / (u : ℝ)) *
        ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
          (fun w => B < u * w), (1 : ℝ) / w ≤ r)
    (V : Finset ℕ) (hV : ∀ v ∈ V, v ∈ VZ Z) :
    ∑ v ∈ V.filter (fun v => B < v), (1 : ℝ) / v ≤ r := by
  have hS : ({p | p ≤ y0} ∪ {p | y0 < p ∧ p ≤ Z} : Set ℕ) = {p | p ≤ Z} ∪ {p | p ≤ y0} := by
    ext p; simp only [Set.mem_union, Set.mem_setOf_eq]; omega
  have hsub : ∀ v ∈ V, v ∈ VS ({p | p ≤ y0} ∪ {p | y0 < p ∧ p ≤ Z}) := by
    intro v hv
    obtain ⟨n, hn, hP, rfl⟩ := hV v hv
    refine ⟨n, hn, fun p hp hd => ?_, rfl⟩
    rw [hS]; exact Or.inl (hP p hp hd)
  have h1 := bc_tail_le {p | p ≤ y0} {p | y0 < p ∧ p ≤ Z} (V.sup id) B
    (V := V) (U := (range (V.sup id + 1)).filter (fun u => u ∈ VS {p | p ≤ y0}))
    (W := (range (V.sup id + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z}))
    (fun v hv => ⟨hsub v hv, Finset.le_sup (f := id) hv⟩)
    (fun u hu huM => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩)
    (fun w hw hwM => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩)
  exact le_trans h1 (hBC _)

end Erdos417.Tail

#print axioms Erdos417.Tail.mass_le_of_BC
