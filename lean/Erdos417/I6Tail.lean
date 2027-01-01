
import Erdos417.LemmaBC

/-!
# Piece TAIL split by error source; the bottom truncation through Lemma BC (agent Chopper, 25 Dec 2026)

The tail `t_k` of `I6Structure` (what is left of the true coefficient after the atom main term, the
δ-terms and the parity terms) is, in the paper (DO_I6/I6_STATUS.md §1, GAPS5–6), a sum of four
error sources:
* `tc`: the fixed-cut representation error (C5 / O2: `A` versus `Ã_{h0}`; OPEN, the core of I6);
* `ts`: bottom-to-upper re-splits above the cut (C4: Lemma X for candidates `t ≤ e^{u₀/2}`, PROVED;
  larger candidates OPEN, qualitatively OAI Prop 5.3);
* `td`: deep-tail collisions at levels `≥ h0` ((b1'): Lemma S2 for the sieve part, PROVED except
  Selberg's inequality, Lean core `SieveCore`; the allocation part OPEN);
* `tb`: the omitted bottom atoms `v > X` (O3b), bounded by Lemma TL by `K_sup · Σ_{v ∈ V_Z, v > X} 1/v`.
`tail_bound_of_split` adds the four bounds and replaces the bottom tail mass by the computable
Lemma BC double sum (`Erdos417.BC.bc_tail_le`, PROVED in Lean), exactly as `o3b_block*.py` does.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Set

/-- **Piece TAIL from its four sources.** -/
theorem tail_bound_of_split (t tc ts td tb : ℝ → ℂ) (Tc Ts Td Ksup : ℝ)
    (S1 S2 : Set ℕ) (M X : ℕ) (V U Wf : Finset ℕ)
    (hsplit : ∀ ρ ∈ Icc (0 : ℝ) 1, t ρ = tc ρ + ts ρ + td ρ + tb ρ)
    (hc : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖tc ρ‖ ≤ Tc)
    (hs : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ Ts)
    (hd : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td ρ‖ ≤ Td)
    (hK : 0 ≤ Ksup)
    (hTL : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖tb ρ‖ ≤ Ksup * ∑ v ∈ V.filter (fun v => X < v), (1 : ℝ) / v)
    (hV : ∀ v ∈ V, v ∈ Erdos417.BC.VS (S1 ∪ S2) ∧ v ≤ M)
    (hU : ∀ u ∈ Erdos417.BC.VS S1, u ≤ M → u ∈ U)
    (hW : ∀ w ∈ Erdos417.BC.VS S2, w ≤ M → w ∈ Wf) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖t ρ‖ ≤ Tc + Ts + Td +
      Ksup * ∑ u ∈ U, (1 / (u : ℝ)) * ∑ w ∈ Wf.filter (fun w => X < u * w), (1 : ℝ) / w := by
  intro ρ hρ
  have hbc := Erdos417.BC.bc_tail_le S1 S2 M X hV hU hW
  have hb : ‖tb ρ‖ ≤ Ksup * ∑ u ∈ U, (1 / (u : ℝ)) * ∑ w ∈ Wf.filter (fun w => X < u * w), (1 : ℝ) / w :=
    (hTL ρ hρ).trans (mul_le_mul_of_nonneg_left hbc hK)
  rw [hsplit ρ hρ]
  have a1 := norm_add_le (tc ρ + ts ρ + td ρ) (tb ρ)
  have a2 := norm_add_le (tc ρ + ts ρ) (td ρ)
  have a3 := norm_add_le (tc ρ) (ts ρ)
  linarith [hc ρ hρ, hs ρ hρ, hd ρ hρ]

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.tail_bound_of_split
