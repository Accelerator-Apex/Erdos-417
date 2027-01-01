import Mathlib.Analysis.Complex.Basic

/-!
# Lemma S (THEOREM_HL §4), the summation core (agent R2-Q5, 24 Dec 2026)

Lemma S turns the interval hypothesis HL_∪ (`|μ(I)| ≤ ε H(I)` on intervals of length ≥ δ₀) into the
bound `|∫ G dμ| ≤ ε ∫|G| dH + 4(1+ε) δ₀ ‖G′‖ H(B)`. After cutting `B` into intervals `I_i` with points `c_i`,
the proof is the following finite inequality; the per-interval measure facts are its hypotheses:
`total = Σ_i (G(c_i) μ(I_i) + r_i)` with `r_i = ∫_{I_i} (G − G(c_i)) dμ`,
`|μ(I_i)| ≤ ε H(I_i)` (HL_∪), `|G(c_i)| H(I_i) ≤ ∫_{I_i}|G| dH + 2δ₀‖G′‖ H(I_i)`,
`|r_i| ≤ 2δ₀‖G′‖ (2+ε) H(I_i)`.
-/

namespace Erdos417LemmaS

open Finset

theorem lemmaS_core {ι : Type*} (s : Finset ι) (g m r : ι → ℂ) (h J : ι → ℝ) (ε δM : ℝ) (total : ℂ)
    (hε : 0 ≤ ε)
    (htot : total = ∑ i ∈ s, (g i * m i + r i))
    (hm : ∀ i ∈ s, ‖m i‖ ≤ ε * h i)
    (hg : ∀ i ∈ s, ‖g i‖ * h i ≤ J i + 2 * δM * h i)
    (hr : ∀ i ∈ s, ‖r i‖ ≤ 2 * δM * (2 + ε) * h i) :
    ‖total‖ ≤ ε * ∑ i ∈ s, J i + 4 * (1 + ε) * δM * ∑ i ∈ s, h i := by
  rw [htot]
  have hterm : ∀ i ∈ s, ‖g i * m i + r i‖ ≤ ε * J i + 4 * (1 + ε) * δM * h i := by
    intro i hi
    have h1 : ‖g i * m i‖ ≤ ε * (J i + 2 * δM * h i) := by
      rw [norm_mul]
      calc ‖g i‖ * ‖m i‖ ≤ ‖g i‖ * (ε * h i) :=
            mul_le_mul_of_nonneg_left (hm i hi) (norm_nonneg _)
        _ = ε * (‖g i‖ * h i) := by ring
        _ ≤ ε * (J i + 2 * δM * h i) := mul_le_mul_of_nonneg_left (hg i hi) hε
    have h2 := norm_add_le (g i * m i) (r i)
    have h3 := hr i hi
    nlinarith
  calc ‖∑ i ∈ s, (g i * m i + r i)‖ ≤ ∑ i ∈ s, ‖g i * m i + r i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (ε * J i + 4 * (1 + ε) * δM * h i) := sum_le_sum hterm
    _ = ε * ∑ i ∈ s, J i + 4 * (1 + ε) * δM * ∑ i ∈ s, h i := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- The affine-in-`ρ` step used with Lemma S (Theorem 1, step 3/5): if `K^ρ = K_f − ρ K_1` and the bound
`A(G)` is subadditive and homogeneous, then `A(K^ρ) ≤ A(K^{ρ̂}) + |ρ − ρ̂| A(K_1)`; stated for norms. -/
theorem affine_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (Kf K1 : E) (ρ ρhat : ℝ) :
    ‖Kf - ρ • K1‖ ≤ ‖Kf - ρhat • K1‖ + |ρ - ρhat| * ‖K1‖ := by
  have : Kf - ρ • K1 = (Kf - ρhat • K1) - (ρ - ρhat) • K1 := by
    rw [sub_smul]; abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]

end Erdos417LemmaS

#print axioms Erdos417LemmaS.lemmaS_core
#print axioms Erdos417LemmaS.affine_bound
