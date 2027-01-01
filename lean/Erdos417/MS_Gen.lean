import Mathlib
import Erdos417.MS_FunB
/-! Generic lemmas on "least element or 0" for the bounded search (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK

/-- `m` is the least `n` with `P n`, or `m = 0` and there is none -/
def IsL (P : ℕ → Prop) (m : ℕ) : Prop := (m = 0 ∧ ∀ n, ¬ P n) ∨ (P m ∧ ∀ n, P n → m ≤ n)

lemma IsL.congr {P Q : ℕ → Prop} {m : ℕ} (h : ∀ n, P n ↔ Q n) (hm : IsL P m) : IsL Q m := by
  rcases hm with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, fun n hn => h1 n ((h n).2 hn)⟩
  · exact Or.inr ⟨(h m).1 h0, fun n hn => h1 n ((h n).2 hn)⟩

lemma isL_false : IsL (fun _ => False) 0 := Or.inl ⟨rfl, fun _ h => h⟩

lemma isL_none {P : ℕ → Prop} (h : ∀ n, ¬ P n) : IsL P 0 := Or.inl ⟨rfl, h⟩

lemma isL_optMin {P Q : ℕ → Prop} {a b : ℕ} (hP : ∀ n, P n → 0 < n) (hQ : ∀ n, Q n → 0 < n)
    (ha : IsL P a) (hb : IsL Q b) : IsL (fun n => P n ∨ Q n) (optMin a b) := by
  unfold optMin
  rcases ha with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
  · subst ha0
    simp only [beq_self_eq_true, Bool.cond_true]
    exact hb.congr (fun n => by simp [ha1 n])
  · have hapos := hP a ha0
    have : (a == 0) = false := by simp; omega
    rw [this]; simp only [Bool.cond_false]
    rcases hb with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · subst hb0
      simp only [beq_self_eq_true, Bool.cond_true]
      exact Or.inr ⟨Or.inl ha0, fun n hn => by
        rcases hn with hn | hn
        · exact ha1 n hn
        · exact absurd hn (hb1 n)⟩
    · have hbpos := hQ b hb0
      have : (b == 0) = false := by simp; omega
      rw [this]; simp only [Bool.cond_false]
      refine Or.inr ⟨?_, fun n hn => ?_⟩
      · show P (min a b) ∨ Q (min a b)
        rcases le_total a b with h | h
        · rw [Nat.min_eq_left h]; exact Or.inl ha0
        · rw [Nat.min_eq_right h]; exact Or.inr hb0
      · rcases hn with hn | hn
        · exact le_trans (Nat.min_le_left _ _) (ha1 n hn)
        · exact le_trans (Nat.min_le_right _ _) (hb1 n hn)

lemma isL_scl {P : ℕ → Prop} {r pj : ℕ} (hP : ∀ n, P n → 0 < n) (hr : IsL P r) :
    IsL (fun n => ∃ b, P b ∧ n = pj * b) (scl pj r) := by
  unfold scl
  rcases hr with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
  · subst hr0
    simp only [beq_self_eq_true, Bool.cond_true]
    exact Or.inl ⟨rfl, fun n ⟨b, hb, _⟩ => hr1 b hb⟩
  · have hrpos := hP r hr0
    have : (r == 0) = false := by simp; omega
    rw [this]; simp only [Bool.cond_false]
    exact Or.inr ⟨⟨r, hr0, rfl⟩, fun n ⟨b, hb, hn⟩ => by
      subst hn; exact Nat.mul_le_mul_left _ (hr1 b hb)⟩

lemma ceil_lt_iff {pj b B : ℕ} (hpj : 0 < pj) : pj * b < B ↔ b < (B + pj - 1) / pj := by
  rw [Nat.lt_iff_add_one_le (m := b), Nat.le_div_iff_mul_le hpj, Nat.add_mul, one_mul,
    Nat.mul_comm b pj]
  omega

end Erdos417.MSK
