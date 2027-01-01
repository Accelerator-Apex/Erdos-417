import Erdos417.TailBoundBC
import Erdos417.TailBCData

/-!
# Tail bounds into Lean — part 3: the value `r = R_3500(10^13) ≤ 249/10^5` from bucket data (D-O, 25 Dec 2026)

`hBC` of `mass_le_of_BC` is made concrete. The Lemma BC right-hand side is bounded bucket by bucket
(`bucket_bound`, PROVED): the values `u ∈ V_{S1}` are grouped by the first threshold `c_k ≥ u`
(`κ u = cs.findIdx (u ≤ ·)`), and for `u` in bucket `k` the inner sum over `w` is at most the
W2 bound at `c_k`. The inputs are explicit rational/integer data (`TailBCData.lean`):

* `hS`: bucket masses `Σ_{u ∈ V_1000, κ u = k} 1/u ≤ SI_k / 2^56` (exact enumeration of `V_1000` to `10^13`);
* `hSK`: the mass above `U = 10^13`, `≤ R1` (`R_1000(10^13)`, itself a Lemma BC bound);
* `hW`: `Σ_{w ∈ V_{(1000,3500]}, B < c_k w} 1/w ≤ WI_k / 2^60` (Gonk's W2 bound, checked by 0-0-0);
* `hWK`: `Σ_{w ∈ V_{(1000,3500]}} 1/w ≤ E2` (the Euler product, rounded up).

The final numeric step `Σ_k SI_k WI_k ≤ Nbound` (1352 buckets) is checked by `decide`, so
`bc_3500_1e13` gives `Σ_{v ∈ V, 10^13 < v} 1/v ≤ 249/10^5` for every finite `V ⊆ V_3500` with only the
data above as inputs.
-/

namespace Erdos417.Tail

open Finset Erdos417.BC Classical Erdos417.Tail.BCData

/-- **Bucket bound** (PROVED). -/
theorem bucket_bound (U : Finset ℕ) (κ : ℕ → ℕ) (K : ℕ) (Sb Wb inner : ℕ → ℝ)
    (hκ : ∀ u ∈ U, κ u ∈ range (K + 1)) (hpos : ∀ u ∈ U, 0 < u)
    (hin : ∀ u ∈ U, inner u ≤ Wb (κ u)) (hWb : ∀ k, 0 ≤ Wb k)
    (hS : ∀ k ∈ range (K + 1), ∑ u ∈ U.filter (fun u => κ u = k), (1 : ℝ) / u ≤ Sb k) :
    ∑ u ∈ U, (1 / (u : ℝ)) * inner u ≤ ∑ k ∈ range (K + 1), Sb k * Wb k := by
  rw [← Finset.sum_fiberwise_of_maps_to hκ]
  refine Finset.sum_le_sum fun k hk => ?_
  calc ∑ u ∈ U.filter (fun u => κ u = k), (1 / (u : ℝ)) * inner u
      ≤ ∑ u ∈ U.filter (fun u => κ u = k), (1 / (u : ℝ)) * Wb k := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨huU, hku⟩ := Finset.mem_filter.mp hu
        have h := hin u huU
        rw [hku] at h
        have hu0 : (0 : ℝ) < u := by exact_mod_cast hpos u huU
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = (∑ u ∈ U.filter (fun u => κ u = k), (1 : ℝ) / u) * Wb k := by
        rw [Finset.sum_mul]
    _ ≤ Sb k * Wb k := mul_le_mul_of_nonneg_right (hS k hk) (hWb k)

/-- `Σ_{k<n} l₁[k] l₂[k] = (zipWith (·*·) l₁ l₂).sum`. -/
theorem sum_range_getD_mul : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
    ∑ k ∈ range l1.length, l1.getD k 0 * l2.getD k 0 = (List.zipWith (· * ·) l1 l2).sum
  | [], _, _ => by simp
  | a :: l1, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.length_cons] at h
    rw [List.length_cons, Finset.sum_range_succ', List.zipWith_cons_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD_mul l1 l2 (by omega)]
    ring

/-- the bucket index: first threshold `≥ u` (`cs.length` if `u > U`). -/
def kapG (cs : List ℕ) (u : ℕ) : ℕ := cs.findIdx (fun c => decide (u ≤ c))

noncomputable def SbG (cs SI : List ℕ) (R1 : ℝ) (k : ℕ) : ℝ :=
  if k < cs.length then (SI.getD k 0 : ℝ) / 2 ^ 56 else R1
noncomputable def WbG (cs WI : List ℕ) (E2 : ℝ) (k : ℕ) : ℝ :=
  if k < cs.length then (WI.getD k 0 : ℝ) / 2 ^ 60 else E2

/-- **Generic bucket certificate** (PROVED): bucket data `cs, SI, WI` with
`Σ_k SI_k WI_k ≤ Nb` and `Nb/2^116 + R1 E2 ≤ r` turn the four count hypotheses into `R_Z(B) ≤ r`. -/
theorem bc_generic (y0 Z B : ℕ) (cs SI WI : List ℕ) (Nb : ℕ) (R1 E2 r : ℝ)
    (hl1 : SI.length = cs.length) (hl2 : WI.length = cs.length) (hE2 : 0 ≤ E2) (hR1 : 0 ≤ R1)
    (hnum : (List.zipWith (· * ·) SI WI).sum ≤ Nb) (hfin : (Nb : ℝ) / 2 ^ 116 + R1 * E2 ≤ r)
    (hS : ∀ M k, k < cs.length →
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ y0})).filter (fun u => kapG cs u = k),
        (1 : ℝ) / u ≤ (SI.getD k 0 : ℝ) / 2 ^ 56)
    (hSK : ∀ M,
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ y0})).filter
        (fun u => kapG cs u = cs.length), (1 : ℝ) / u ≤ R1)
    (hW : ∀ M k, k < cs.length →
      ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
        (fun w => B < cs.getD k 0 * w), (1 : ℝ) / w ≤ (WI.getD k 0 : ℝ) / 2 ^ 60)
    (hWK : ∀ M, ∑ w ∈ (range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z}),
        (1 : ℝ) / w ≤ E2)
    (V : Finset ℕ) (hV : ∀ v ∈ V, v ∈ VZ Z) :
    ∑ v ∈ V.filter (fun v => B < v), (1 : ℝ) / v ≤ r := by
  have hWb : ∀ k, 0 ≤ WbG cs WI E2 k := fun k => by unfold WbG; split_ifs <;> positivity
  have hsum : ∑ k ∈ range (cs.length + 1), SbG cs SI R1 k * WbG cs WI E2 k ≤ r := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ k ∈ range cs.length, SbG cs SI R1 k * WbG cs WI E2 k =
        ((∑ k ∈ range cs.length, SI.getD k 0 * WI.getD k 0 : ℕ) : ℝ) / 2 ^ 116 := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      simp only [SbG, WbG, hk', ite_true]
      push_cast; ring
    have h2 : (∑ k ∈ range cs.length, SI.getD k 0 * WI.getD k 0 : ℕ) ≤ Nb := by
      have := sum_range_getD_mul SI WI (by rw [hl1, hl2])
      rw [← hl1, this]; exact hnum
    have h3 : SbG cs SI R1 cs.length * WbG cs WI E2 cs.length = R1 * E2 := by
      simp [SbG, WbG]
    rw [h1, h3]
    have h2' : ((∑ k ∈ range cs.length, SI.getD k 0 * WI.getD k 0 : ℕ) : ℝ) ≤ (Nb : ℝ) := by
      exact_mod_cast h2
    have := div_le_div_of_nonneg_right h2' (by positivity : (0 : ℝ) ≤ 2 ^ 116)
    linarith
  refine mass_le_of_BC y0 Z B r (fun M => ?_) V hV
  refine le_trans (bucket_bound _ (kapG cs) cs.length (SbG cs SI R1) (WbG cs WI E2)
    (fun u => ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
      (fun w => B < u * w), (1 : ℝ) / w) ?_ ?_ ?_ hWb ?_) hsum
  · intro u _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le List.findIdx_le_length)
  · intro u hu
    obtain ⟨-, hu'⟩ := Finset.mem_filter.mp hu
    exact pos_of_mem_VS hu'
  · intro u _
    by_cases hk : kapG cs u < cs.length
    · have hc : u ≤ cs.getD (kapG cs u) 0 := by
        rw [List.getD_eq_getElem _ _ hk]
        have h := List.findIdx_getElem (xs := cs) (p := fun c => decide (u ≤ c)) (w := hk)
        exact of_decide_eq_true h
      calc ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
              (fun w => B < u * w), (1 : ℝ) / w
          ≤ ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
              (fun w => B < cs.getD (kapG cs u) 0 * w), (1 : ℝ) / w := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro w hw
              obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨hw1, lt_of_lt_of_le hw2 (Nat.mul_le_mul_right w hc)⟩
            · intro w _ _; positivity
        _ ≤ (WI.getD (kapG cs u) 0 : ℝ) / 2 ^ 60 := hW M (kapG cs u) hk
        _ = WbG cs WI E2 (kapG cs u) := by simp [WbG, hk]
    · have hk' : kapG cs u = cs.length := le_antisymm List.findIdx_le_length (not_lt.mp hk)
      calc ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z})).filter
              (fun w => B < u * w), (1 : ℝ) / w
          ≤ ∑ w ∈ (range (M + 1)).filter (fun w => w ∈ VS {p | y0 < p ∧ p ≤ Z}), (1 : ℝ) / w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => by positivity)
        _ ≤ E2 := hWK M
        _ = WbG cs WI E2 (kapG cs u) := by simp [WbG, hk']
  · intro k hk
    by_cases hkl : k < cs.length
    · have := hS M k hkl; simpa [SbG, hkl] using this
    · have hkK : k = cs.length := by have := Finset.mem_range.mp hk; omega
      subst hkK; have := hSK M; simpa [SbG] using this

set_option maxRecDepth 200000 in
theorem SI_len : SI.length = cs.length := by decide
set_option maxRecDepth 200000 in
theorem WI_len : WI.length = cs.length := by decide
set_option maxRecDepth 200000 in
theorem num_check : (List.zipWith (· * ·) SI WI).sum ≤ Nbound := by decide

theorem fin_check : (Nbound : ℝ) / 2 ^ 116 + ((R1num : ℝ) / R1den) * ((E2num : ℝ) / E2den) ≤ 249 / 100000 := by
  unfold Nbound R1num R1den E2num E2den; norm_num

/-- **`R_3500(10^13) ≤ 249/10^5`** from the bucket data: the inputs are only the four count
hypotheses `hS` (bucket masses of `V_1000`), `hSK` (`R_1000(10^13) ≤ R1`), `hW` (W2 bounds), `hWK` (Euler
product). -/
theorem bc_3500_1e13
    (hS : ∀ M k, k < cs.length →
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ 1000})).filter (fun u => kapG cs u = k),
        (1 : ℝ) / u ≤ (SI.getD k 0 : ℝ) / 2 ^ 56)
    (hSK : ∀ M,
      ∑ u ∈ ((range (M + 1)).filter (fun u => u ∈ VS {p | p ≤ 1000})).filter
        (fun u => kapG cs u = cs.length), (1 : ℝ) / u ≤ (R1num : ℝ) / R1den)
    (hW : ∀ M k, k < cs.length →
      ∑ w ∈ ((range (M + 1)).filter (fun w => w ∈ VS {p | 1000 < p ∧ p ≤ 3500})).filter
        (fun w => 10 ^ 13 < cs.getD k 0 * w), (1 : ℝ) / w ≤ (WI.getD k 0 : ℝ) / 2 ^ 60)
    (hWK : ∀ M, ∑ w ∈ (range (M + 1)).filter (fun w => w ∈ VS {p | 1000 < p ∧ p ≤ 3500}),
        (1 : ℝ) / w ≤ (E2num : ℝ) / E2den)
    (V : Finset ℕ) (hV : ∀ v ∈ V, v ∈ VZ 3500) :
    ∑ v ∈ V.filter (fun v => 10 ^ 13 < v), (1 : ℝ) / v ≤ 249 / 100000 :=
  bc_generic 1000 3500 (10 ^ 13) cs SI WI Nbound _ _ _ SI_len WI_len (by positivity) (by positivity)
    num_check fin_check hS hSK hW hWK V hV

end Erdos417.Tail

#print axioms Erdos417.Tail.bucket_bound
#print axioms Erdos417.Tail.num_check
#print axioms Erdos417.Tail.bc_generic
#print axioms Erdos417.Tail.bc_3500_1e13
