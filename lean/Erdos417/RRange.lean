import Erdos417.F0

/-!
# `RRange`: the phase function `R` takes values in `[0, 1]`

Needed by `Theorem1LogicV2` (the tail bounds there are only required for `ρ ∈ [0,1]`, and the
`ρ₀` produced by Lemma 2b is the constant value of `R`).

Proof: `V' x ≤ V x` for every `x` (the image of `φ` on `[1, ⌊x⌋]` consists of totients `≤ ⌊x⌋`),
and `R s` is the limit of `V'/V` along the phase-`s` filter (as in `R_eq_A_f0_div`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

/-- `V' x ≤ V x`: every value `φ(n)`, `1 ≤ n ≤ x`, is a totient in `[1, ⌊x⌋]`. -/
lemma V'_le_V (x : ℝ) : V' x ≤ V x := by
  classical
  unfold V' V
  have hsub : (Finset.Icc 1 ⌊x⌋₊).image Nat.totient ⊆ (Finset.Icc 1 ⌊x⌋₊).filter IsTotient := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨n, by omega, rfl⟩⟩
    · exact Nat.totient_pos.mpr (by omega)
    · exact le_trans (Nat.totient_le n) h2
  exact_mod_cast Finset.card_le_card hsub

lemma V'_nonneg (x : ℝ) : 0 ≤ V' x := by
  unfold V'; positivity

/-- **RRange.** For every phase `s ∈ [0,1)`, `0 ≤ R s ≤ 1`. -/
theorem RRange : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ R s ∧ R s ≤ 1 := by
  intro s hs
  have hTA := totient_asymptotic_formula
  let F : Filter ℝ := atTop ⊓ 𝓟 {x | theta x = s}
  haveI : F.NeBot := frequently_iff_neBot.mp (phase_of_lam lam_pos s hs)
  have hθ : ∀ᶠ x in F, theta x = s := mem_inf_of_right (mem_principal_self _)
  have hF : F ≤ atTop := inf_le_left
  have e1 : Tendsto (fun x => V' x / V x) F (𝓝 (R s)) := by
    have h := (erdos417_unconditional.1).mono_left hF
    have h' := h.add (tendsto_const_nhds (x := R s))
    simp only [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hθ] with x hx
    rw [hx]; ring
  have hpos : ∀ᶠ x in F, 0 < V x := by
    filter_upwards [(ev_pos hTA).filter_mono hF] with x hx
    exact hx.2.2
  refine ⟨ge_of_tendsto e1 ?_, le_of_tendsto e1 ?_⟩
  · filter_upwards [hpos] with x hx
    exact div_nonneg (V'_nonneg x) hx.le
  · filter_upwards [hpos] with x hx
    exact (div_le_one hx).mpr (V'_le_V x)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.V'_le_V
#print axioms OAI.TotientAsymptotic.Erdos417F.RRange
