import Erdos417.MS_Wit
/-! Packed witness rows, witness inside the numeral (ZED-6-7, 25 Dec 2026):
`x = d + 2^48 * m + 2^96 * c`, `c` lists pairs `(p, j)` in 18-bit fields `p + 2^12 * j`. -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def decW : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, c => bif c == 0 then [] else (c % 4096, (c / 4096) % 64) :: decW f (c / 262144)

def rowOK2 (ps : List ℕ) (x : ℕ) : Bool :=
  let w := decW 70 (x / 2 ^ 96)
  witOK ps w && witPhi w == x % 2 ^ 48 && witN w == (x / 2 ^ 48) % 2 ^ 48

theorem packed2_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) {L : List ℕ}
    (h : (L.all fun x => rowOK2 ps x) = true) :
    ∀ x ∈ L, mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48 := by
  intro x hx
  rw [List.all_eq_true] at h
  have h1 := h x hx
  simp only [rowOK2, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨hw, hd⟩, hm⟩ := h1
  rw [← hm]; exact mS_le_witN hpr hw hd

end Erdos417.MSK
