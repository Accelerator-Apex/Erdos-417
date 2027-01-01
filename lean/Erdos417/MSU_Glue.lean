import Erdos417.MSU_RowSound
import Erdos417.LemmaBC

/-! Link Hs to the finite sum in BoundSig_Final.sig_rowValid_of_ge. -/
namespace MSU
open Erdos417.BC

theorem pow_le_two_fe {p : ℕ} (hp : p.Prime) (e : ℕ) : p ^ e ≤ 2 * fe p e := by
  unfold fe
  split_ifs with h
  · subst h; simp
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have h2 := hp.two_le
    simp only [Nat.add_sub_cancel, pow_succ]
    have : p ≤ 2 * (p - 1) := by omega
    calc p ^ k * p ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * ((p - 1) * p ^ k) := by ring

theorem A_le : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ {X a : ℕ}, a ∈ A ps X → a ≤ 2 ^ ps.length * X
  | [], _, X, a, ha => by
    simp only [A] at ha
    split_ifs at ha with h
    · rw [Finset.mem_singleton] at ha; subst ha; simpa using h
    · simp at ha
  | p :: ps, hps, X, a, ha => by
    simp only [A, Finset.mem_biUnion, Finset.mem_range] at ha
    obtain ⟨e, _, ha⟩ := ha
    split_ifs at ha with h1
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hp : p.Prime := hps p (by simp)
      have hb' := A_le ps (fun q hq => hps q (by simp [hq])) hb
      have hpe := pow_le_two_fe hp e
      calc p ^ e * b ≤ (2 * fe p e) * (2 ^ ps.length * (X / fe p e)) := Nat.mul_le_mul hpe hb'
        _ = 2 ^ (ps.length + 1) * (fe p e * (X / fe p e)) := by ring
        _ ≤ 2 ^ (ps.length + 1) * X := Nat.mul_le_mul_left _ (Nat.mul_div_le X _)
        _ = 2 ^ (p :: ps).length * X := by simp
    · simp at ha


section CL
attribute [local instance 2000] Classical.propDecidable

/-- Hs is a lower bound for the sum that sig_rowValid_of_ge subtracts. -/
theorem Hs_le_filter (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (SF : Finset ℕ)
    (hSF : ∀ p, p ∈ SF ↔ p ∈ ps) (Ts : Finset ℕ) (D M : ℕ) (hM : 2 ^ ps.length * D ≤ M)
    (hTs : ∀ a, 0 < a → PrimesIn ↑SF a → a.totient ≤ D → a.totient ∈ Ts) :
    Hs ps D ≤ ∑ a ∈ (Finset.Icc 1 M).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ Ts),
      (1 : ℝ) / a.totient := by
  unfold Hs
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨h0, hP, hX⟩ := A_mem ps hps hnd ha
    have hPS : PrimesIn ↑SF a := fun q hq hd => by
      simp only [Finset.mem_coe]; exact (hSF q).mpr (hP q hq hd)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h0, le_trans (A_le ps hps ha) hM⟩, hPS, hTs a h0 hPS hX⟩
  · intro _ _ _; positivity

end CL
end MSU
#print axioms MSU.Hs_le_filter
