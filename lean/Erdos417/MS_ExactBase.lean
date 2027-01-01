import Erdos417.MS_Main
import Erdos417.MS_ExactDef
/-! Table form of exact `mS` checks (ZED-6-7, 25 Dec 2026): a row `(d, m)` with
`mSB ps d (m+1) = m`, `m ≠ 0` gives `mS {q | q ∈ ps} d = m` (via `mS_eq_of_mSB`). -/
namespace Erdos417.MSK
open OAI.TotientAsymptotic.Erdos417F

theorem exOK_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    ∀ L : List (ℕ × ℕ), exOK ps L = true → ∀ x ∈ L, mS {q | q ∈ ps} x.1 = x.2
  | [], _, x, hx => by simp at hx
  | (d, m) :: t, h, x, hx => by
    simp only [exOK, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mS_eq_of_mSB hpr hnd (Nat.eq_of_beq_eq_true h1) (Nat.ne_of_beq_eq_false h2)
    · exact exOK_spec hpr hnd t h3 x hx

theorem S65_primeE : ∀ p ∈ S65, p.Prime := by
  intro p hp
  simp only [S65, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (subst h; norm_num)

theorem S65_nodupE : S65.Nodup := by decide +kernel


/-- gluing chunks -/
theorem exAll_append {P : ℕ × ℕ → Prop} {A B : List (ℕ × ℕ)} (hA : ∀ x ∈ A, P x)
    (hB : ∀ x ∈ B, P x) : ∀ x ∈ A ++ B, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact hA x h
  · exact hB x h

end Erdos417.MSK
#print axioms Erdos417.MSK.exOK_spec
#print axioms Erdos417.MSK.S65_primeE
#print axioms Erdos417.MSK.S65_nodupE
