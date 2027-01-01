import Erdos417.UD_TableCmd

/-! Assembly lemmas for the U(D) tables (SE-2). -/

namespace OAI.TotientAsymptotic.Erdos417F.UD

theorem good_foldr_appL {ps : List ℕ} : ∀ (cs : List (List ℕ)) (t : List ℕ),
    Good ps (cs.foldr appL []) → Good ps t → Good ps (cs.foldr appL t)
  | [], _, _, ht => ht
  | c :: cs, t, h, ht => by
      have h' : Good ps (appL c (cs.foldr appL [])) := h
      show Good ps (appL c (cs.foldr appL t))
      exact good_appL _ _ (good_appL_left _ _ h') (good_foldr_appL cs t (good_appL_right _ _ h') ht)

theorem good_foldr_drop {ps : List ℕ} : ∀ (n : ℕ) (cs : List (List ℕ)),
    Good ps (cs.foldr appL []) → Good ps ((cs.drop n).foldr appL [])
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, c :: cs, h => by
      have h' : Good ps (appL c (cs.foldr appL [])) := h
      exact good_foldr_drop n cs (good_appL_right _ _ h')

theorem allGood_nil (ps : List ℕ) : ∀ l ∈ ([] : List (List ℕ)), Good ps l := by
  intro l hl; exact absurd hl (by simp)

theorem allGood_cons {ps : List ℕ} {l : List ℕ} {ls : List (List ℕ)} (h : Good ps l)
    (hs : ∀ l' ∈ ls, Good ps l') : ∀ l' ∈ l :: ls, Good ps l' := by
  intro l' hl'
  rcases List.mem_cons.mp hl' with h' | h'
  · exact h' ▸ h
  · exact hs l' h'

/-- read off the top value. -/
theorem top_bound {ps : List ℕ} {c : ℕ} (h : Good ps [c]) :
    ((c % B : ℕ) : ℝ) ≤ (SC : ℝ) * Tm ps (c / B) := h c (List.mem_singleton_self _)

end OAI.TotientAsymptotic.Erdos417F.UD

namespace OAI.TotientAsymptotic.Erdos417F.UD

def AllGood (ps : List ℕ) (ls : List (List ℕ)) : Prop := ∀ l ∈ ls, Good ps l

theorem ag_nil (ps : List ℕ) : AllGood ps [] := allGood_nil ps

theorem ag_cons {ps : List ℕ} {l : List ℕ} {ls : List (List ℕ)} (h : Good ps l) (hs : AllGood ps ls) :
    AllGood ps (l :: ls) := allGood_cons h hs

theorem block_good' {ps : List ℕ} {p : ℕ} (hp : p.Prime) (blk : List ℕ) (ptrs : List (List ℕ))
    (hptrs : AllGood ps ptrs) (h : chk blk (go p (keysOf blk) ptrs) = true) : Good (p :: ps) blk :=
  block_good hp blk ptrs hptrs h

end OAI.TotientAsymptotic.Erdos417F.UD
