/-!
# Running-max patches along an odd-part list (helper EV-9D9, round 5, 26 Dec 2026). Core Lean only.

Along one odd-part list `h, 2h, 4h, …` (BT-16's order) the deficits `de_k` are met by patches
`incr_k = max(run, de_k) − run`, `run ← max(run, de_k)`, `run₀ = r` (BT-16: `r = 0`).
The patch at member `k` is a cap with key `d_k`, `κ = incr_k / SC`, covering the later members
`d_k · 2^i` (`capin_of_pow`). Member `i` gets the coverage `∑_{k ≤ i} incr_k`
(`incrL_take`: the patches of the prefix are the prefix of the patches), and that is at least `de_i`
(`le_r_add_sum`), every patch is `≥ 0` (`incrL_nonneg`).
-/

namespace Erdos417Chk

def incrL : Int → List Int → List Int
  | _, [] => []
  | r, x :: xs => (max r x - r) :: incrL (max r x) xs

theorem incrL_take (r : Int) (l : List Int) (n : Nat) :
    incrL r (l.take n) = (incrL r l).take n := by
  induction l generalizing r n with
  | nil => simp [incrL]
  | cons x xs ih =>
    cases n with
    | zero => simp [incrL]
    | succ n => simp [incrL, ih]

theorem incrL_nonneg (r : Int) (l : List Int) : ∀ y ∈ incrL r l, 0 ≤ y := by
  induction l generalizing r with
  | nil => simp [incrL]
  | cons x xs ih =>
    intro y hy
    simp only [incrL, List.mem_cons] at hy
    rcases hy with h | h
    · subst h; omega
    · exact ih _ y h

theorem sum_nonneg_of (l : List Int) (h : ∀ y ∈ l, 0 ≤ y) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem r_le_r_add_sum (r : Int) (l : List Int) : r ≤ r + (incrL r l).sum := by
  have := sum_nonneg_of _ (incrL_nonneg r l)
  omega

theorem le_r_add_sum (r : Int) (l : List Int) : ∀ x ∈ l, x ≤ r + (incrL r l).sum := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    simp only [incrL, List.sum_cons]
    have h2 := r_le_r_add_sum (max r x) xs
    simp only [List.mem_cons] at hy
    rcases hy with h | h
    · subst h; omega
    · have := ih (max r x) y h; omega

/-- **coverage of member `i` by the patches of members `0..i`** -/
theorem de_le_cov (l : List Int) (i : Nat) (hi : i < l.length) :
    l[i] ≤ ((incrL 0 l).take (i + 1)).sum := by
  have hm : l[i] ∈ l.take (i + 1) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take]; omega, by simp⟩
  have := le_r_add_sum 0 (l.take (i + 1)) _ hm
  rw [incrL_take] at this; omega

/-- the running value after member `i` equals the patch prefix sum -/
def runL : Int → List Int → List Int
  | _, [] => []
  | r, x :: xs => max r x :: runL (max r x) xs

theorem runL_length (r : Int) (l : List Int) : (runL r l).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih => simp [runL, ih]

theorem runL_eq (r : Int) (l : List Int) (i : Nat) (hi : i < l.length) :
    (runL r l)[i]'(by rw [runL_length]; exact hi) = r + ((incrL r l).take (i + 1)).sum := by
  induction l generalizing r i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [runL, incrL]; omega
    | succ i =>
      simp only [runL, incrL, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (max r x) i (by simp at hi; omega)]; omega

end Erdos417Chk

#print axioms Erdos417Chk.incrL_take
#print axioms Erdos417Chk.de_le_cov
#print axioms Erdos417Chk.runL_eq
