import Erdos417.MS_ExactBase
import Erdos417.MS_Wit
import Erdos417.MS_WitSpDef
/-! Soundness of sparse witness rows (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def spW : Nat → List ℕ → ℕ → Option (List (ℕ × ℕ))
  | 0, _, _ => some []
  | f + 1, ps, c =>
    bif Nat.beq c 0 then some [] else
    match ps.drop (c % 128 - 1) with
    | [] => none
    | p :: ps' => (spW f ps' (c / 8192)).map (fun w => (p, (c / 128) % 64) :: w)

lemma vSp_eq : ∀ f ps c N P, vSp f ps c N P =
    match spW f ps c with | none => (0, 0) | some w => (N * witN w, P * witPhi w)
  | 0, ps, c, N, P => by simp [vSp, spW, witN, witPhi]
  | f + 1, ps, c, N, P => by
    by_cases hc : c = 0
    · subst hc; simp [vSp, spW, witN, witPhi]
    · have hb : Nat.beq c 0 = false := Bool.eq_false_iff.mpr (fun h' => hc (Nat.eq_of_beq_eq_true h'))
      simp only [vSp, spW, hb, Bool.cond_false]
      cases hd : ps.drop (c % 128 - 1) with
      | nil => rfl
      | cons p ps' =>
        simp only
        rw [vSp_eq f ps' (c / 8192)]
        cases spW f ps' (c / 8192) with
        | none => rfl
        | some w => simp only [Option.map_some, witN, witPhi]; ring_nf

lemma spW_sub : ∀ f ps c w, spW f ps c = some w → (w.map Prod.fst).Sublist ps
  | 0, ps, c, w, h => by simp [spW] at h; subst h; simp
  | f + 1, ps, c, w, h => by
    by_cases hc : c = 0
    · subst hc; simp [spW] at h; subst h; simp
    · have hb : Nat.beq c 0 = false := Bool.eq_false_iff.mpr (fun h' => hc (Nat.eq_of_beq_eq_true h'))
      simp only [spW, hb, Bool.cond_false] at h
      cases hd : ps.drop (c % 128 - 1) with
      | nil => rw [hd] at h; simp at h
      | cons p ps' =>
        rw [hd] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨w', hw', rfl⟩ := h
        have h1 := spW_sub f ps' _ w' hw'
        have h2 : (p :: ps').Sublist ps := hd ▸ List.drop_sublist _ _
        simp only [List.map_cons]
        exact (h1.cons_cons p).trans h2

lemma witOK_of (Q : List ℕ) : ∀ w : List (ℕ × ℕ), (w.map Prod.fst).Nodup →
    (∀ x ∈ w, x.1 ∈ Q) → witOK Q w = true
  | [], _, _ => by simp [witOK]
  | (p, j) :: t, hnd, hQ => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [witOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      List.any_eq_false, beq_iff_eq]
    refine ⟨⟨hQ (p, j) (by simp), fun x hx hxp => hnd.1 ⟨x, hx, hxp⟩⟩,
      witOK_of Q t hnd.2 (fun x hx => hQ x (List.mem_cons_of_mem _ hx))⟩

theorem rowSp_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {x : ℕ}
    (h : rowSp ps x = true) :
    mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48 := by
  have e1 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  rw [e1]
  unfold rowSp at h
  rw [vSp_eq] at h
  cases hw : spW 65 ps (x / 79228162514264337593543950336) with
  | none => rw [hw] at h; simp at h
  | some w =>
    rw [hw] at h
    simp only [one_mul, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hd, hm⟩, _⟩ := h
    have hd := Nat.eq_of_beq_eq_true hd
    have hm := Nat.eq_of_beq_eq_true hm
    have hs := spW_sub _ _ _ _ hw
    rw [← hm]
    exact mS_le_witN hpr (witOK_of ps w (hs.nodup hnd) (fun y hy => hs.subset (List.mem_map_of_mem hy))) hd

theorem allSp_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    ∀ L : List ℕ, allSp ps L = true → ∀ x ∈ L, mS {q | q ∈ ps} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48
  | [], _, x, hx => by simp at hx
  | y :: t, h, x, hx => by
    simp only [allSp, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact rowSp_spec hpr hnd h.1
    · exact allSp_spec hpr hnd t h.2 x hx

theorem S65s_perm : S65s.Perm S65 := List.isPerm_iff.mp (by decide +kernel)

theorem S65s_set : {q | q ∈ S65s} = {q | q ∈ S65} := by
  ext q; simp only [Set.mem_ofPred_eq]; exact S65s_perm.mem_iff

theorem S65s_prime : ∀ p ∈ S65s, p.Prime := fun p hp => S65_primeE p (S65s_perm.subset hp)
theorem S65s_nodup : S65s.Nodup := S65s_perm.nodup_iff.mpr S65_nodupE

/-- consumer form: every row of a checked list gives `mS S65 d ≤ m` -/
theorem allSp_S65 {L : List ℕ} (h : allSp S65s L = true) :
    ∀ x ∈ L, mS {q | q ∈ S65} (x % 2 ^ 48) ≤ (x / 2 ^ 48) % 2 ^ 48 := by
  rw [← S65s_set]; exact allSp_spec S65s_prime S65s_nodup L h

end Erdos417.MSK
#print axioms Erdos417.MSK.allSp_S65
