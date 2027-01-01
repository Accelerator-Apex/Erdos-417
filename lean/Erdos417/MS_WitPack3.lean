import Erdos417.MS_WitPack2
/-! Faster row check: membership via `Nat.beq` directly (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def memB (p : ℕ) : List ℕ → Bool
  | [] => false
  | q :: t => Nat.beq q p || memB p t

def noFst (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: t => !(Nat.beq x.1 p) && noFst p t

def witOK3 (ps : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: t => memB p ps && noFst p t && witOK3 ps t

lemma memB_spec {p : ℕ} : ∀ ps, memB p ps = true → p ∈ ps
  | [], h => by simp [memB] at h
  | q :: t, h => by
    simp only [memB, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Nat.eq_of_beq_eq_true h]
    · simp [memB_spec t h]

lemma noFst_spec {p : ℕ} : ∀ t, noFst p t = true → ∀ x ∈ t, ¬ x.1 = p
  | [], _ => by simp
  | x :: t, h => by
    simp only [noFst, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.ne_of_beq_eq_false h.1
    · exact noFst_spec t h.2 y hy

lemma witOK3_witOK (ps : List ℕ) : ∀ w, witOK3 ps w = true → witOK ps w = true
  | [], _ => rfl
  | (p, j) :: t, h => by
    simp only [witOK3, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [witOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      List.any_eq_false, beq_iff_eq]
    exact ⟨⟨memB_spec ps h1, noFst_spec t h2⟩, witOK3_witOK ps t h3⟩

def rowOK3 (ps : List ℕ) (x : ℕ) : Bool :=
  let w := decW 70 (x / 79228162514264337593543950336)
  witOK3 ps w && Nat.beq (witPhi w) (x % 281474976710656) &&
    Nat.beq (witN w) ((x / 281474976710656) % 281474976710656)

theorem packed3_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) {L : List ℕ}
    (h : (L.all fun x => rowOK3 ps x) = true) :
    ∀ x ∈ L, mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48 := by
  intro x hx
  rw [List.all_eq_true] at h
  have h1 := h x hx
  simp only [rowOK3, Bool.and_eq_true] at h1
  obtain ⟨⟨hw, hd⟩, hm⟩ := h1
  have hd := Nat.eq_of_beq_eq_true hd
  have hm := Nat.eq_of_beq_eq_true hm
  have e1 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  rw [e1, ← hm]; exact mS_le_witN hpr (witOK3_witOK ps _ hw) hd

end Erdos417.MSK
