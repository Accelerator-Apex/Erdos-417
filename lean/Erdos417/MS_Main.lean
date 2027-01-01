import Erdos417.MS_Proof
/-! `mSB ps d B` is the least `ps`-composed `n < B` with `φ n = d` (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK
open Erdos417.BC

lemma primesIn_nil {n : ℕ} (_hn : 0 < n) (h : PrimesIn {q | q ∈ ([] : List ℕ)} n) : n = 1 := by
  by_contra h1
  exact absurd (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd n)) (by simp)

theorem mSB_nil (d B : ℕ) : IsL (PS {q | q ∈ ([] : List ℕ)} d B) (mSB [] d B) := by
  simp only [mSB]
  cases h : (d == 1 && Nat.blt 1 B)
  · simp only [Bool.cond_false]
    refine isL_none (fun n ⟨hn0, hnB, hS, hφ⟩ => ?_)
    have := primesIn_nil hn0 hS
    subst this
    rw [Nat.totient_one] at hφ
    subst hφ
    have hb : Nat.blt 1 B = true := by rw [Nat.blt_eq]; exact hnB
    simp [hb] at h
  · simp only [Bool.cond_true]
    simp [Nat.blt_eq] at h
    refine Or.inr ⟨⟨by norm_num, h.2, primesIn_one _, by simp [h.1]⟩, fun n hn => hn.1⟩

/-- splitting off the prime `p` -/
lemma PS_cons_iff {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hnot : p ∉ ps) (d B n : ℕ) :
    PS {q | q ∈ p :: ps} d B n ↔ PS {q | q ∈ ps} d B n ∨
      ∃ j, 0 ≤ j ∧ (p - 1) * p ^ j ∣ d ∧
        ∃ b, PS {q | q ∈ ps} (d / ((p - 1) * p ^ j)) ((B + p ^ (j + 1) - 1) / p ^ (j + 1)) b ∧
          n = p ^ (j + 1) * b := by
  have hpowpos : ∀ j, 0 < p ^ (j + 1) := fun j => pow_pos hp.pos _
  constructor
  · rintro ⟨hn0, hnB, hS, hφ⟩
    by_cases hpn : p ∣ n
    · right
      have hn0' : n ≠ 0 := by omega
      obtain ⟨e, he⟩ : ∃ e, e = n.factorization p := ⟨_, rfl⟩
      have he1 : 1 ≤ e := he ▸ hp.factorization_pos_of_dvd hn0' hpn
      obtain ⟨b, hb⟩ : ∃ b, b = n / p ^ e := ⟨_, rfl⟩
      have hnb : p ^ e * b = n := by rw [hb, he]; exact Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime p b := by rw [hb, he]; exact Nat.coprime_ordCompl hp hn0'
      have hndb : ¬ p ∣ b := by rw [hb, he]; exact Nat.not_dvd_ordCompl hp hn0'
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · rw [h, mul_zero] at hnb; omega
        · exact h
      have hbS : PrimesIn {q | q ∈ ps} b := by
        intro q hq hqb
        have := hS q hq (Dvd.dvd.trans hqb ⟨p ^ e, by rw [← hnb, mul_comm]⟩)
        simp only [Set.mem_ofPred_eq, List.mem_cons] at this
        rcases this with h | h
        · subst h; exact absurd hqb hndb
        · exact h
      obtain ⟨j, hj⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
      subst hj
      have hφe : (p ^ (j + 1)).totient = (p - 1) * p ^ j := by
        rw [Nat.totient_prime_pow_succ hp, mul_comm]
      have hφn : n.totient = (p - 1) * p ^ j * b.totient := by
        rw [← hnb, Nat.totient_mul (Nat.Coprime.pow_left _ hcop), hφe]
      have hpj : 0 < (p - 1) * p ^ j := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
      refine ⟨j, Nat.zero_le _, ⟨b.totient, by rw [← hφ, hφn]⟩, b, ⟨hb0, ?_, hbS, ?_⟩, hnb.symm⟩
      · rw [← ceil_lt_iff (hpowpos j), hnb]; exact hnB
      · rw [← hφ, hφn, Nat.mul_div_cancel_left _ hpj]
    · left
      refine ⟨hn0, hnB, fun q hq hqn => ?_, hφ⟩
      have := hS q hq hqn
      simp only [Set.mem_ofPred_eq, List.mem_cons] at this
      rcases this with h | h
      · subst h; exact absurd hqn hpn
      · exact h
  · rintro (⟨hn0, hnB, hS, hφ⟩ | ⟨j, -, hdvd, b, ⟨hb0, hbB, hbS, hbφ⟩, rfl⟩)
    · exact ⟨hn0, hnB, primesIn_mono (fun q hq => by simp at hq ⊢; exact Or.inr hq) hS, hφ⟩
    · have hndb : ¬ p ∣ b := fun h => hnot (hbS p hp h)
      have hcop : Nat.Coprime (p ^ (j + 1)) b :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hndb)
      refine ⟨Nat.mul_pos (hpowpos j) hb0, (ceil_lt_iff (hpowpos j)).2 hbB, ?_, ?_⟩
      · refine primesIn_mul (fun q hq hqd => ?_) (primesIn_mono (fun q hq => ?_) hbS)
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
          simp [this]
        · simp at hq ⊢; exact Or.inr hq
      · rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp, hbφ, mul_comm (p ^ j),
          Nat.mul_div_cancel' hdvd]

theorem mSB_spec : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → ps.Nodup →
    ∀ d B, IsL (PS {q | q ∈ ps} d B) (mSB ps d B)
  | [], _, _, d, B => mSB_nil d B
  | p :: ps, hpr, hnd, d, B => by
    have hp : p.Prime := hpr p (by simp)
    have hnot : p ∉ ps := (List.nodup_cons.mp hnd).1
    have IH := mSB_spec ps (fun q hq => hpr q (by simp [hq])) (List.nodup_cons.mp hnd).2
    have hpos : ∀ d' B' n, PS {q | q ∈ ps} d' B' n → 0 < n := fun _ _ _ h => h.1
    simp only [mSB]
    cases hle : Nat.ble B d
    · simp only [Bool.cond_false]
      have hloop := loopB_spec p hp.two_le (mSB ps) (PS {q | q ∈ ps})
        (fun d' B' b ⟨hb0, _, _, hbφ⟩ => ⟨by rw [← hbφ]; exact Nat.totient_pos.mpr hb0, hb0⟩)
        IH d B d 0 (by omega)
      simp only [pow_zero, mul_one, zero_add, pow_one] at hloop
      have hO := isL_optMin (hpos d B) (fun n ⟨j, _, _, b, hb, hn⟩ => by
          subst hn; exact Nat.mul_pos (pow_pos hp.pos _) hb.1) (IH d B) hloop
      exact hO.congr (fun n => (PS_cons_iff hp hnot d B n).symm)
    · simp only [Bool.cond_true]
      rw [Nat.ble_eq] at hle
      exact isL_none (fun n ⟨_, hnB, _, hφ⟩ => by
        have := Nat.totient_le n; omega)

open OAI.TotientAsymptotic.Erdos417F in
/-- kernel-checkable certificate form: if the bounded search below `m+1` returns `m ≠ 0`,
then `m = mS` -/
theorem mS_eq_of_mSB {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {d m : ℕ}
    (h : mSB ps d (m + 1) = m) (hm : m ≠ 0) : mS {q | q ∈ ps} d = m := by
  have hs := mSB_spec ps hpr hnd d (m + 1)
  rw [h] at hs
  rcases hs with ⟨h0, _⟩ | ⟨⟨hm0, _, hmS, hmφ⟩, hmin⟩
  · exact absurd h0 hm
  · have hex : ∃ n, 0 < n ∧ PrimesIn {q | q ∈ ps} n ∧ n.totient = d := ⟨m, hm0, hmS, hmφ⟩
    obtain ⟨h1, h2, h3, h4⟩ := mS_spec hex
    have hle : mS {q | q ∈ ps} d ≤ m := h4 m hm0 hmS hmφ
    have hge : m ≤ mS {q | q ∈ ps} d := hmin _ ⟨h1, by omega, h2, h3⟩
    omega

open OAI.TotientAsymptotic.Erdos417F in
/-- exact equality for every bound above `mS` (covers the 0 convention when there is no preimage) -/
theorem mSB_eq_mS {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (d B : ℕ)
    (hB : mS {q | q ∈ ps} d < B) : mSB ps d B = mS {q | q ∈ ps} d := by
  have hs := mSB_spec ps hpr hnd d B
  by_cases hex : ∃ n, 0 < n ∧ PrimesIn {q | q ∈ ps} n ∧ n.totient = d
  · obtain ⟨h1, h2, h3, h4⟩ := mS_spec hex
    rcases hs with ⟨_, hnone⟩ | ⟨⟨hm0, hmB, hmS, hmφ⟩, hmin⟩
    · exact absurd ⟨h1, hB, h2, h3⟩ (hnone _)
    · have := hmin _ ⟨h1, hB, h2, h3⟩
      have := h4 _ hm0 hmS hmφ
      omega
  · have h0 : mS {q | q ∈ ps} d = 0 := by unfold mS; exact dif_neg hex
    rw [h0]
    rcases hs with ⟨h, _⟩ | ⟨⟨hm0, _, hmS, hmφ⟩, _⟩
    · exact h
    · exact absurd ⟨_, hm0, hmS, hmφ⟩ hex

end Erdos417.MSK
