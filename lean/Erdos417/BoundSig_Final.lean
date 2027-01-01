import Erdos417.BoundSig_Euler

/-!
# `sig` for any `U` above the Euler-product expression (helper ZED-6-7, 25 Dec 2026)
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

theorem rowValid_mono_rhs {κ : Type*} [Fintype κ] {X : κ → ℕ → Prop} {a : κ → ℝ} {b b' : ℝ}
    (h : RowValid X a b) (hb : b ≤ b') : RowValid X a b' := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := h η hη
  exact ⟨N₀, hN₀, fun Nw hNw => (hN Nw hNw).mono fun x hx => by linarith⟩

attribute [local instance 2000] Classical.propDecidable

/-- **`sig` of `RowHyp`** for any `U ≥ ∏_{p∈S}(1 + p/(p−1)²) − Σ_{a ≤ M, S-composed, φ(a) ∈ Ts} 1/φ(a)`
(some `M`). With `Ts` = all `S`-totient values `≤ D` and `M` past every `S`-composed `a` with
`φ(a) ≤ D`, the subtracted sum is `Σ_{d ≤ D} N_d/d`, so this is C-3PO's `U(D)`. -/
theorem sig_rowValid_of_ge (C : CertTable) (SF : Finset ℕ) (hS : C.S = ↑SF)
    (hSF : ∀ p ∈ SF, p.Prime) (M : ℕ) (U : ℝ)
    (hU : ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ (Finset.Icc 1 M).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts),
          (1 : ℝ) / a.totient ≤ U) :
    RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0) U :=
  rowValid_mono_rhs (sig_rowValid_euler C SF hS hSF M) hU

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.sig_rowValid_of_ge
