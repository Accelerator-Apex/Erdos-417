import Erdos417.MS_Wit
/-! Packed witness rows: a row is one numeral `x = d + 2^48 * m`; the kernel factors `m` over `ps`
by trial division and checks `φ`-value `d` (ZED-6-7, 25 Dec 2026). No proof about the factoriser is
needed: the check `witN w = m` closes the loop. -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def strip (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, c => (c, m)
  | f + 1, m, c => bif m % p == 0 then strip p f (m / p) (c + 1) else (c, m)

def facW : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, m =>
    match strip p 64 m 0 with
    | (0, m') => facW ps m'
    | (c + 1, m') => (p, c) :: facW ps m'

def rowOK (ps : List ℕ) (d m : ℕ) : Bool :=
  witOK ps (facW ps m) && witPhi (facW ps m) == d && witN (facW ps m) == m

theorem rowOK_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) {d m : ℕ} (h : rowOK ps d m = true) :
    mS {q | q ∈ ps} d ≤ m := by
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hw, hd⟩, hm⟩ := h
  rw [← hm]; exact mS_le_witN hpr hw hd

theorem packed_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) {L : List ℕ}
    (h : (L.all fun x => rowOK ps (x % 2 ^ 48) (x / 2 ^ 48)) = true) :
    ∀ x ∈ L, mS {q | q ∈ ps} (x % 2 ^ 48) ≤ x / 2 ^ 48 := by
  intro x hx
  rw [List.all_eq_true] at h
  exact rowOK_spec hpr (h x hx)

end Erdos417.MSK
