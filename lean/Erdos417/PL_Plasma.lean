import Erdos417.PL_LimitPoints

/-!
# The Plasma AI wiki statements on Erdős #417, as named Lean theorems (R5-D4, 30 Dec 2026)

Source: erdosproblems.ai (Plasma AI wiki), Problem 417 page and the research notes L43, L65
(saved copies `research_notes/Erdos417 novelty recheck 30Dec/raw/plasma.txt`, `plp_L43_*.txt`,
`plp_L65_*.txt`). There they are tier-0 deductions conditional on the unrefereed OpenAI
manuscript. Here they are theorems on OpenAI's own Lean definitions (`V`, `ell`, `theta`, `A`,
`fk`) and OpenAI's compiled Lean proofs, with no hypotheses; `R s = A(f₀;s)/A(1;s)` on `[0,1)`
(`R_eq_A_f0_div`, `fk 0 r = f₀ r` for `r ≥ 1`).

* `plasma_L65`  : `V'(x)/V(x) − A(f₀;θ(x))/A(1;θ(x)) → 0`, the `f₀` coefficient exists
  (uniform limit of `A_H(f₀;·)`), and `lim V/V'` exists iff the quotient is constant.
* `plasma_L43`  : the quotient `R = A(f₀;·)/A(1;·)` is continuous on the phase circle `ℝ/ℤ`.
* `plasma_Prop417_2` : the limit points of `V/V'` form `[liminf V/V', limsup V/V']`.
* `plasma_Thm417_3`  : any limit of `V/V'` exceeds `1`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

/-- **L65 (Plasma), the conditional coefficient reduction, here unconditional.** -/
theorem plasma_L65 :
    TendstoUniformlyOn (fun H => AH H (fk 0)) (A (fk 0)) atTop (Ico (0 : ℝ) 1) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, R s = A (fk 0) s / A (fun _ => 1) s) ∧
    Tendsto (fun x => V' x / V x - A (fk 0) (theta x) / A (fun _ => 1) (theta x)) atTop (𝓝 0) ∧
    ((∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Ico (0 : ℝ) 1, R s = c) := by
  refine ⟨A_f0_exists.1, fun s hs => R_eq_A_f0_div s hs, ?_, erdos417_unconditional.2.1⟩
  refine erdos417_unconditional.1.congr' ?_
  filter_upwards [theta_mem] with x hx
  rw [R_eq_A_f0_div _ hx]

/-- **L43 (Plasma): the quotient is continuous on the phase circle** (wrap point included). -/
theorem plasma_L43 : Continuous (fun t : ℝ => R (Int.fract t)) := R_continuous

/-- L43, the two halves: continuity on `[0,1)` and `R(1−) = R(0)`. -/
theorem plasma_L43_parts :
    ContinuousOn R (Ico (0 : ℝ) 1) ∧ Tendsto R (𝓝[<] (1 : ℝ)) (𝓝 (R 0)) :=
  ⟨R_continuousOn_Ico, R_tendsto_wrap⟩

/-- **Prop 417.2 (Plasma): the limit points of `V/V'` form the closed interval
`[liminf, limsup]`**, and it is the image of the circle under `1/R`. -/
theorem plasma_Prop417_2 :
    {L : ℝ | MapClusterPt L atTop (fun x => V x / V' x)} =
      Icc (liminf (fun x => V x / V' x) atTop) (limsup (fun x => V x / V' x) atTop) ∧
    {L : ℝ | MapClusterPt L atTop (fun x => V x / V' x)} = (fun s => (R s)⁻¹) '' Ico (0 : ℝ) 1 := by
  refine ⟨limitPoints_eq_Icc, ?_⟩
  rw [limitPoints_eq_Icc_K, ← PL_K_Icc, PL_K_eq]

/-- **Thm 417.3 (Plasma): any limit of `V/V'` exceeds `1`** (part (ii) of `erdos417_unconditional`). -/
theorem plasma_Thm417_3 :
    ∀ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) → 1 < L :=
  erdos417_unconditional.2.2

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.plasma_L65
#print axioms OAI.TotientAsymptotic.Erdos417F.plasma_L43
#print axioms OAI.TotientAsymptotic.Erdos417F.plasma_L43_parts
#print axioms OAI.TotientAsymptotic.Erdos417F.plasma_Prop417_2
#print axioms OAI.TotientAsymptotic.Erdos417F.plasma_Thm417_3
