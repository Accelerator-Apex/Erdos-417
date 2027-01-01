import Erdos417.MS_Wit
import Erdos417.MS_WitVecDef
/-! Soundness of positional witness rows (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def vecW : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, c => bif Nat.beq (c % 64) 0 then vecW ps (c / 64) else (p, c % 64 - 1) :: vecW ps (c / 64)

lemma vNP_eq : ∀ ps c, vNP ps c = (witN (vecW ps c), witPhi (vecW ps c))
  | [], c => by simp [vNP, vecW, witN, witPhi]
  | p :: ps, c => by
    have ih := vNP_eq ps (c / 64)
    by_cases h : c % 64 = 0
    · simp [vNP, vecW, h, ih]
    · have hb : Nat.beq (c % 64) 0 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
      simp only [vNP, vecW, hb, Bool.cond_false, ih, witN, witPhi]
      congr 2
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

lemma vecW_mem : ∀ ps c, ∀ x ∈ vecW ps c, x.1 ∈ ps
  | [], c, x, hx => by simp [vecW] at hx
  | p :: ps, c, x, hx => by
    by_cases h : c % 64 = 0
    · simp only [vecW, h, Nat.beq_refl, Bool.cond_true] at hx
      exact List.mem_cons_of_mem _ (vecW_mem ps _ x hx)
    · have hb : Nat.beq (c % 64) 0 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
      simp only [vecW, hb, Bool.cond_false, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (vecW_mem ps _ x hx)

lemma witOK_vecW (Q : List ℕ) : ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p ∈ Q) → ∀ c,
    witOK Q (vecW ps c) = true
  | [], _, _, c => by simp [vecW, witOK]
  | p :: ps, hnd, hQ, c => by
    have hnd' := (List.nodup_cons.mp hnd)
    have hQ' : ∀ q ∈ ps, q ∈ Q := fun q hq => hQ q (List.mem_cons_of_mem _ hq)
    by_cases h : c % 64 = 0
    · simp only [vecW, h, Nat.beq_refl, Bool.cond_true]; exact witOK_vecW Q ps hnd'.2 hQ' _
    · have hb : Nat.beq (c % 64) 0 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
      simp only [vecW, hb, Bool.cond_false, witOK, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_iff_mem, List.any_eq_false, beq_iff_eq]
      refine ⟨⟨hQ p (by simp), fun x hx hxp => hnd'.1 ?_⟩, witOK_vecW Q ps hnd'.2 hQ' _⟩
      rw [← hxp]; exact vecW_mem ps _ x hx

theorem rowV_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {x : ℕ}
    (h : rowV ps x = true) :
    mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48 := by
  simp only [rowV, Bool.and_eq_true, vNP_eq] at h
  obtain ⟨hd, hm⟩ := h
  have hd := Nat.eq_of_beq_eq_true hd
  have hm := Nat.eq_of_beq_eq_true hm
  have e1 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  rw [e1, ← hm]
  exact mS_le_witN hpr (witOK_vecW ps ps hnd (fun p hp => hp) _) hd

theorem allV_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    ∀ L : List ℕ, allV ps L = true → ∀ x ∈ L, mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48
  | [], _, x, hx => by simp at hx
  | y :: t, h, x, hx => by
    simp only [allV, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact rowV_spec hpr hnd h.1
    · exact allV_spec hpr hnd t h.2 x hx

end Erdos417.MSK
#print axioms Erdos417.MSK.allV_spec
