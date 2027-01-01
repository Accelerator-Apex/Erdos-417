import Erdos417.Final
import Erdos417.L73

/-! # Erdős #417 reduction with no hypotheses (agent K)

`HypL73` is discharged by agent L's `OAI.TotientAsymptotic.lemma_7_3` (`Erdos417/L73.lean`). -/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

theorem hypL73 : HypL73 := by
  intro ε hε
  obtain ⟨C, hC⟩ := lemma_7_3 ε hε
  exact ⟨C, hC⟩

/-- **Erdős #417 reduction, unconditional**: `V'(x)/V(x) − R(θ(x)) → 0`; `lim V/V'` exists iff
`R` is constant on `[0,1)`; and any such limit is `> 1`. -/
theorem erdos417_unconditional :
    Tendsto (fun x => V' x / V x - R (theta x)) atTop (𝓝 0) ∧
    ((∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) ∧
    ∀ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) → 1 < L :=
  erdos417_of_L73 hypL73

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.erdos417_unconditional
