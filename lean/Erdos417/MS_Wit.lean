import Erdos417.MS_Main
/-! Witness (upper-bound) check for `mS`: `mS T d ≤ ∏ p^(j+1)` when `∏ (p-1) p^j = d`
(ZED-6-7, 25 Dec 2026). A witness is a list of pairs `(p, j)` meaning `p^(j+1)`. -/
namespace Erdos417.MSK
open Erdos417.BC OAI.TotientAsymptotic.Erdos417F

def witN : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, j) :: t => p ^ (j + 1) * witN t

def witPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, j) :: t => (p - 1) * p ^ j * witPhi t

def witOK (ps : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: t => ps.contains p && !(t.any fun x => x.1 == p) && witOK ps t

theorem witN_spec (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) : ∀ w : List (ℕ × ℕ),
    witOK ps w = true → 0 < witN w ∧ PrimesIn {q | q ∈ w.map Prod.fst} (witN w) ∧
      (∀ q ∈ w.map Prod.fst, q ∈ ps) ∧ (witN w).totient = witPhi w
  | [], _ => ⟨by simp [witN], primesIn_one _, by simp, by simp [witN, witPhi]⟩
  | (p, j) :: t, h => by
    simp only [witOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      List.any_eq_false, beq_iff_eq] at h
    obtain ⟨⟨hp, hnot⟩, ht⟩ := h
    obtain ⟨h0, hS, hps, hφ⟩ := witN_spec ps hpr t ht
    have hpp : p.Prime := hpr p (by simpa using hp)
    have hnd : ¬ p ∣ witN t := fun hd => by
      have := hS p hpp hd
      simp only [Set.mem_ofPred_eq, List.mem_map] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact hnot x hx rfl
    have hcop : Nat.Coprime (p ^ (j + 1)) (witN t) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).2 hnd)
    refine ⟨Nat.mul_pos (pow_pos hpp.pos _) h0, ?_, ?_, ?_⟩
    · refine primesIn_mul (fun q hq hqd => ?_) (primesIn_mono (fun q hq => ?_) hS)
      · have := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqd)
        simp [this]
      · simp only [Set.mem_ofPred_eq, List.map_cons, List.mem_cons] at hq ⊢; exact Or.inr hq
    · intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simpa using hp
      · exact hps q hq
    · simp only [witN, witPhi]
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hpp, hφ, mul_comm (p ^ j)]

/-- upper bound on `mS` from a witness -/
theorem mS_le_witN {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) {w : List (ℕ × ℕ)} {d : ℕ}
    (hw : witOK ps w = true) (hd : witPhi w = d) : mS {q | q ∈ ps} d ≤ witN w := by
  obtain ⟨h0, hS, hps, hφ⟩ := witN_spec ps hpr w hw
  have hS' : PrimesIn {q | q ∈ ps} (witN w) := primesIn_mono (fun q hq => hps q hq) hS
  exact (mS_spec ⟨_, h0, hS', hφ.trans hd⟩).2.2.2 _ h0 hS' (hφ.trans hd)

/-- a whole table of witnesses: every row `(d, m, w)` gives `mS d ≤ m` -/
def tblOK (ps : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (d, m, w) :: t => witOK ps w && witPhi w == d && witN w == m && tblOK ps t

theorem tblOK_spec {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) : ∀ tb, tblOK ps tb = true →
    ∀ x ∈ tb, mS {q | q ∈ ps} x.1 ≤ x.2.1
  | [], _, x, hx => by simp at hx
  | (d, m, w) :: t, h, x, hx => by
    simp only [tblOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hw, hd⟩, hm⟩, ht⟩ := h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [← hm]; exact mS_le_witN hpr hw hd
    · exact tblOK_spec hpr t ht x hx

end Erdos417.MSK
