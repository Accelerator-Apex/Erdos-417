import OAI.NumberTheory.TotientAsymptotic.UnconditionalMain
import OAI.NumberTheory.TotientAsymptotic.Main
import OAI.NumberTheory.TotientAsymptotic.Companion

/-! Agent K check: the four statements of ComparatorChallenges/TotientAsymptotic.lean, copied
verbatim (theorem names prefixed `chk_`), proved by `exact` from OpenAI's theorems.
The challenge definitions (IsTotient ... tupleNormalization) are textually identical to
OpenAI's Basic.lean / Normalization.lean / TupleCoefficient.lean definitions in the same
namespace `OAI.TotientAsymptotic`, so the challenge constants ARE these constants. -/

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace TotientAsymptotic

theorem chk_totient_asymptotic_formula
    :
    TendstoUniformlyOn (fun H => AH H (fun _ => 1)) (A (fun _ => 1))
      atTop (Set.Ico (0 : ℝ) 1) ∧
    (∃ cMinus cPlus : ℝ, 0 < cMinus ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
      cMinus ≤ A (fun _ => 1) s ∧ A (fun _ => 1) s ≤ cPlus) ∧
    Tendsto (fun x => V x/mainTerm x) atTop (nhds 1) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun x => V (c*x)/V x) atTop (nhds c) := by
  exact totient_asymptotic_formula

theorem chk_weighted_totient_asymptotic
    (k : ℕ) (hk : 1≤k) :
    TendstoUniformlyOn (fun H => AH H (fk k)) (A (fk k)) atTop (Set.Ico (0 : ℝ) 1) ∧
    Tendsto (fun x => normalizedCount (N k) x-A (fk k) (theta x)) atTop (nhds 0) ∧
    ((∃ d : ℕ, IsTotient d ∧ k*d<ell d) →
      ∃ cMinus cPlus : ℝ, 0<cMinus ∧ 0<cPlus ∧
        (∀ s∈Set.Ico (0 : ℝ) 1, cMinus≤A (fk k) s ∧ A (fk k) s≤cPlus) ∧
        Tendsto (fun x => N k x/(tupleNormalization x*A (fk k) (theta x))) atTop (nhds 1) ∧
        ∀ᶠ x : ℝ in atTop, (cMinus/cPlus)*V x≤N k x ∧ N k x≤V x) ∧
    ((¬∃ d : ℕ, IsTotient d ∧ k*d<ell d) →
      (∀ x : ℝ, 0<x → N k x=0) ∧ (∀ s∈Set.Ico (0 : ℝ) 1, A (fk k) s=0)) := by
  exact weighted_totient_asymptotic k hk

theorem chk_weighted_totient_one_two
    :
    ∀ k∈({1,2} : Finset ℕ), ∃ c : ℝ, 0<c ∧
      ∀ s∈Set.Ico (0 : ℝ) 1, c≤A (fk k) s := by
  exact weighted_totient_one_two

theorem chk_coefficient_nonnegative (H : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ AH H (fun _ => 1) s := by
  exact coefficient_nonnegative H hs

theorem chk_companion_zero_case (k : ℕ) (_hk : 0 < k)
    (hno : ¬ ∃ d : ℕ, IsTotient d ∧ k*d < ell d) :
    (∀ x : ℝ, 0 < x → N k x = 0) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, A (fk k) s = 0) := by
  exact companion_zero_case k _hk hno

end TotientAsymptotic
end
end OAI

#print axioms OAI.TotientAsymptotic.totient_asymptotic_formula
#print axioms OAI.TotientAsymptotic.chk_totient_asymptotic_formula
#print axioms OAI.TotientAsymptotic.weighted_totient_asymptotic
#print axioms OAI.TotientAsymptotic.chk_weighted_totient_asymptotic
#print axioms OAI.TotientAsymptotic.weighted_totient_one_two
#print axioms OAI.TotientAsymptotic.chk_weighted_totient_one_two
#print axioms OAI.TotientAsymptotic.coefficient_nonnegative
#print axioms OAI.TotientAsymptotic.chk_coefficient_nonnegative
#print axioms OAI.TotientAsymptotic.companion_zero_case
#print axioms OAI.TotientAsymptotic.chk_companion_zero_case
