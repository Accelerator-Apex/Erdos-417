import Erdos417.MS_Gen
import Erdos417.PointwiseLossProof
/-! Correctness of the bounded search `mSB` against `mS` (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK
open Erdos417.BC

/-- positive `n < B`, all prime factors in `T`, `φ n = d` -/
def PS (T : Set ℕ) (d B n : ℕ) : Prop := 0 < n ∧ n < B ∧ PrimesIn T n ∧ n.totient = d

lemma loop_none {p d k : ℕ} {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ d' B' b, R d' B' b → 0 < d') {B n : ℕ}
    (h : ∀ j, k ≤ j → d < (p - 1) * p ^ j) :
    ¬ ∃ j, k ≤ j ∧ (p - 1) * p ^ j ∣ d ∧
      ∃ b, R (d / ((p - 1) * p ^ j)) ((B + p ^ (j + 1) - 1) / p ^ (j + 1)) b ∧ n = p ^ (j + 1) * b := by
  rintro ⟨j, hj, -, b, hb, -⟩
  have h1 := hR _ _ _ hb
  have h2 := h j hj
  rw [Nat.div_pos_iff] at h1
  omega

lemma loopB_spec (p : ℕ) (hp : 2 ≤ p) (f : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → Prop)
    (hR : ∀ d' B' b, R d' B' b → 0 < d' ∧ 0 < b) (hf : ∀ d' B', IsL (R d' B') (f d' B'))
    (d B : ℕ) : ∀ fuel k, d ≤ k + fuel →
    IsL (fun n => ∃ j, k ≤ j ∧ (p - 1) * p ^ j ∣ d ∧
      ∃ b, R (d / ((p - 1) * p ^ j)) ((B + p ^ (j + 1) - 1) / p ^ (j + 1)) b ∧ n = p ^ (j + 1) * b)
      (loopB p f d B fuel ((p - 1) * p ^ k) (p ^ (k + 1))) := by
  have hR1 : ∀ d' B' b, R d' B' b → 0 < d' := fun d' B' b h => (hR d' B' b h).1
  have hp1 : 1 ≤ p - 1 := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    simp only [loopB]
    refine isL_none (fun n => loop_none hR1 (fun j hj => ?_))
    have := Nat.lt_pow_self (n := j) (by omega : 1 < p)
    have : p ^ j ≤ (p - 1) * p ^ j := Nat.le_mul_of_pos_left _ hp1
    omega
  | succ fuel ih =>
    intro k hk
    simp only [loopB]
    cases hlt : Nat.blt d ((p - 1) * p ^ k)
    · have hge : (p - 1) * p ^ k ≤ d := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq] at hlt; omega
      simp only [Bool.cond_false]
      have e1 : (p - 1) * p ^ k * p = (p - 1) * p ^ (k + 1) := by ring
      have e2 : p ^ (k + 1) * p = p ^ (k + 1 + 1) := by ring
      rw [e1, e2]
      have IH := ih (k + 1) (by omega)
      cases hm : (d % ((p - 1) * p ^ k) == 0)
      · simp only [Bool.cond_false]
        refine IH.congr (fun n => ⟨fun ⟨j, hj, hd, b, hb, hn⟩ => ⟨j, by omega, hd, b, hb, hn⟩,
          fun ⟨j, hj, hd, b, hb, hn⟩ => ⟨j, ?_, hd, b, hb, hn⟩⟩)
        rcases Nat.eq_or_lt_of_le hj with h | h
        · subst h
          have : d % ((p - 1) * p ^ k) = 0 := Nat.mod_eq_zero_of_dvd hd
          simp [this] at hm
        · omega
      · simp only [Bool.cond_true]
        have hd : (p - 1) * p ^ k ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hm)
        have hpos : 0 < p ^ (k + 1) := by positivity
        have hA := isL_scl (pj := p ^ (k + 1)) (fun n hn => (hR _ _ _ hn).2)
          (hf (d / ((p - 1) * p ^ k)) ((B + p ^ (k + 1) - 1) / p ^ (k + 1)))
        have hO := isL_optMin (fun n ⟨b, hb, hn⟩ => by
            subst hn; exact Nat.mul_pos hpos (hR _ _ _ hb).2)
          (fun n ⟨j, _, _, b, hb, hn⟩ => by
            subst hn; exact Nat.mul_pos (by positivity) (hR _ _ _ hb).2) hA IH
        refine hO.congr (fun n => ⟨?_, ?_⟩)
        · rintro (⟨b, hb, hn⟩ | ⟨j, hj, hd', b, hb, hn⟩)
          · exact ⟨k, le_rfl, hd, b, hb, hn⟩
          · exact ⟨j, by omega, hd', b, hb, hn⟩
        · rintro ⟨j, hj, hd', b, hb, hn⟩
          rcases Nat.eq_or_lt_of_le hj with h | h
          · subst h; exact Or.inl ⟨b, hb, hn⟩
          · exact Or.inr ⟨j, h, hd', b, hb, hn⟩
    · have hlt' : d < (p - 1) * p ^ k := by rw [Nat.blt_eq] at hlt; exact hlt
      simp only [Bool.cond_true]
      refine isL_none (fun n => loop_none hR1 (fun j hj => ?_))
      have : p ^ k ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
      have : (p - 1) * p ^ k ≤ (p - 1) * p ^ j := Nat.mul_le_mul_left _ this
      omega

end Erdos417.MSK
