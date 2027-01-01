import Erdos417.BoundRB_Defs

/-!
# `T(S) ≤ 0.000594215811250371` for `S` = primes `≤ 257` (Josepho's `P_y`, WRITEUP (7))

Machinery copied from thread B's `BoundRB_T_Core.lean` (helper ID9) with the `S65` test replaced by
`n ≤ 257`; numbers by K-2SO (`erdos417/K2SO/jo_T.py`). Josepho's bound: Josepho with ChatGPT,
`github.com/josepho-erdos/erdos-417-totient-bound`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

/-- `S` = the primes up to `y = 257` (Josepho's `y`). -/
def joS : Set ℕ := {p | p.Prime ∧ p ≤ 257}

end OAI.TotientAsymptotic.Erdos417F


namespace OAI.TotientAsymptotic.Erdos417F
namespace JORT

open Finset

/-! ## Computable part -/

/-- trial division by `2, …, TD+1` (divisors `d ≥ n` are skipped). -/
def trialOK (TD n : ℕ) : Bool :=
  (List.range' 2 TD).all (fun d => Nat.ble n d || !(Nat.beq (n % d) 0))

/-- candidate test. -/
def Cb (B TD Q n : ℕ) : Bool :=
  Nat.ble 2 n && cond (Nat.ble n B) (!(Nat.ble n 257) && trialOK TD n)
    (Nat.beq (Nat.gcd n Q) 1)

/-- scaled ceiling of `1/(n-1)^2` on candidates. -/
def Gnat (SC B TD Q n : ℕ) : ℕ :=
  cond (Cb B TD Q n) ((SC + (n - 1) ^ 2 - 1) / (n - 1) ^ 2) 0

def lsum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, a => f a + lsum f l (a + 1)

def bsum (f : ℕ → ℕ) (L : ℕ) : ℕ → ℕ → ℕ
  | 0, a => lsum f L a
  | d + 1, a => bsum f L d a + bsum f L d (a + L * 2 ^ d)

theorem lsum_eq (f : ℕ → ℕ) (l a : ℕ) : lsum f l a = ∑ i ∈ range l, f (a + i) := by
  induction l generalizing a with
  | zero => simp [lsum]
  | succ l ih =>
    rw [lsum, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega

theorem bsum_eq (f : ℕ → ℕ) (L d a : ℕ) :
    bsum f L d a = ∑ i ∈ range (L * 2 ^ d), f (a + i) := by
  induction d generalizing a with
  | zero => simp [bsum, lsum_eq]
  | succ d ih =>
    rw [bsum, ih, ih, show L * 2 ^ (d + 1) = L * 2 ^ d + L * 2 ^ d by ring,
      Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega

/-! ## Soundness: every prime outside `joS` is a candidate -/

theorem trialOK_of_prime (TD : ℕ) {p : ℕ} (hp : p.Prime) : trialOK TD p = true := by
  unfold trialOK
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range'_1] at hd
  by_cases hpd : p ≤ d
  · simp [Nat.ble_eq, hpd]
  · have hmod : p % d ≠ 0 := by
      intro h0
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
    have hb : Nat.beq (p % d) 0 = false := by
      rw [Bool.eq_false_iff]; intro h; exact hmod (Nat.eq_of_beq_eq_true h)
    simp [hpd, hb]

theorem Cb_of_prime (B TD Q : ℕ) (D : List ℕ) (hQ : Q = D.prod) (hD : ∀ x ∈ D, 0 < x ∧ x ≤ B)
    {p : ℕ} (hp : p.Prime) (hS : p ∉ joS) : Cb B TD Q p = true := by
  have h2 : 2 ≤ p := hp.two_le
  have h257 : ¬ p ≤ 257 := fun h => hS ⟨hp, h⟩
  have hb257 : p.ble 257 = false := by
    rw [Bool.eq_false_iff]; intro h; exact h257 (Nat.le_of_ble_eq_true h)
  unfold Cb
  by_cases hB : p ≤ B
  · simp [Nat.ble_eq, h2, hB, h257, hb257, trialOK_of_prime TD hp]
  · have hcop : Nat.gcd p Q = 1 := by
      have : Nat.Coprime p Q := by
        rw [Nat.Prime.coprime_iff_not_dvd hp, hQ]
        intro hdvd
        obtain ⟨x, hx, hpx⟩ := (Prime.dvd_prod_iff hp.prime).1 hdvd
        have := Nat.le_of_dvd (hD x hx).1 hpx
        have := (hD x hx).2
        omega
      exact this
    simp [Nat.ble_eq, h2, hB, hcop, Nat.beq_eq]

/-! ## Real-number estimates -/

theorem one_div_le_ceil (SC n : ℕ) (hSC : 0 < SC) (hn : 2 ≤ n) :
    1 / ((n : ℝ) - 1) ^ 2 ≤ (((SC + (n - 1) ^ 2 - 1) / (n - 1) ^ 2 : ℕ) : ℝ) / SC := by
  set e : ℕ := (n - 1) ^ 2 with he
  have he1 : 1 ≤ e := Nat.one_le_pow _ _ (by omega)
  have hcast : ((n : ℝ) - 1) ^ 2 = (e : ℝ) := by
    rw [he, Nat.cast_pow, Nat.cast_sub (by omega)]
    simp
  set q := (SC + e - 1) / e with hq
  have hdm := Nat.div_add_mod (SC + e - 1) e
  have hml := Nat.mod_lt (SC + e - 1) (show e > 0 by omega)
  have hkey : SC ≤ e * q := by
    rw [← hq] at hdm
    generalize e * q = X at hdm ⊢
    omega
  rw [hcast]
  have hepos : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hSCpos : (0 : ℝ) < SC := by exact_mod_cast hSC
  rw [div_le_div_iff₀ hepos hSCpos]
  have : (SC : ℝ) ≤ (e : ℝ) * q := by exact_mod_cast hkey
  linarith

/-- the tail majorant. -/
noncomputable def tailFun (m n : ℕ) : ℝ :=
  if 2 ≤ n ∧ Nat.Coprime n m then 1 / ((n : ℝ) - 1) ^ 2 else 0

theorem tailFun_nonneg (m n : ℕ) : 0 ≤ tailFun m n := by
  unfold tailFun; split_ifs <;> positivity

theorem inv_sq_le_four (n : ℕ) (hn : 2 ≤ n) : 1 / ((n : ℝ) - 1) ^ 2 ≤ 4 * (1 / (n : ℝ) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 := by nlinarith
  calc (1 : ℝ) = (n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by field_simp
    _ ≤ 4 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by gcongr
    _ = 4 * (1 / (n : ℝ) ^ 2) * ((n : ℝ) - 1) ^ 2 := by ring

theorem summable_four : Summable (fun n : ℕ => 4 * (1 / (n : ℝ) ^ 2)) :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 4

theorem tailFun_le_four (m n : ℕ) : tailFun m n ≤ 4 * (1 / (n : ℝ) ^ 2) := by
  unfold tailFun
  split_ifs with h
  · exact inv_sq_le_four n h.1
  · positivity

theorem summable_tailFun (m : ℕ) : Summable (tailFun m) :=
  Summable.of_nonneg_of_le (tailFun_nonneg m) (tailFun_le_four m) summable_four

theorem block_le (m k c : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hc : ((range m).filter (fun r => Nat.Coprime r m)).card ≤ c) :
    ∑ r ∈ range m, tailFun m (k * m + r) ≤ (c : ℝ) / ((k : ℝ) * m) ^ 2 := by
  have hkm : (0 : ℝ) < (k : ℝ) * m := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hterm : ∀ r ∈ range m, tailFun m (k * m + r) ≤
      (if Nat.Coprime r m then 1 / ((k : ℝ) * m) ^ 2 else 0) := by
    intro r _
    unfold tailFun
    have hiff : Nat.Coprime (k * m + r) m ↔ Nat.Coprime r m := by
      rw [show k * m + r = m * k + r by ring]
      exact Nat.coprime_mul_left_add_left r m k
    by_cases hr : Nat.Coprime r m
    · have hr0 : r ≠ 0 := by
        intro h0; subst h0
        simp [Nat.coprime_zero_left] at hr <;> omega
      rw [if_pos hr]
      split_ifs with h
      · have hge : (k : ℝ) * m ≤ ((k * m + r : ℕ) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
          push_cast; linarith
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hkm.le hge 2
      · positivity
    · rw [if_neg hr, if_neg]
      rintro ⟨_, h⟩; exact hr (hiff.1 h)
  calc ∑ r ∈ range m, tailFun m (k * m + r)
      ≤ ∑ r ∈ range m, (if Nat.Coprime r m then 1 / ((k : ℝ) * m) ^ 2 else 0) :=
        Finset.sum_le_sum hterm
    _ = (((range m).filter (fun r => Nat.Coprime r m)).card : ℝ) * (1 / ((k : ℝ) * m) ^ 2) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c : ℝ) * (1 / ((k : ℝ) * m) ^ 2) := by
        gcongr
    _ = (c : ℝ) / ((k : ℝ) * m) ^ 2 := by ring

theorem inv_sq_sum_le (K : ℕ) (hK : 2 ≤ K) (J : ℕ) :
    ∑ j ∈ range J, 1 / ((K : ℝ) + j) ^ 2 ≤ 1 / ((K : ℝ) - 1) - 1 / ((K : ℝ) + J - 1) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hstep : 1 / ((K : ℝ) + J) ^ 2 ≤ 1 / ((K : ℝ) + J - 1) - 1 / ((K : ℝ) + J) := by
      have ha : (0 : ℝ) < (K : ℝ) + J - 1 := by linarith
      have hb : (0 : ℝ) < (K : ℝ) + J := by linarith
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    have : (K : ℝ) + (J + 1) - 1 = (K : ℝ) + J := by ring
    rw [this]
    linarith

theorem block_sum (m K : ℕ) (J : ℕ) :
    ∑ i ∈ range (J * m), tailFun m (i + K * m) =
      ∑ j ∈ range J, ∑ r ∈ range m, tailFun m ((K + j) * m + r) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show (J + 1) * m = J * m + m by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring

theorem tail_bound (m K c : ℕ) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (hc : ((range m).filter (fun r => Nat.Coprime r m)).card ≤ c) :
    ∑' n, tailFun m (n + K * m) ≤ (c : ℝ) / ((m : ℝ) ^ 2 * ((K : ℝ) - 1)) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.tsum_le_of_sum_range_le (fun n => tailFun_nonneg m _)
  intro N
  have hsub : ∑ i ∈ range N, tailFun m (i + K * m) ≤ ∑ i ∈ range (N * m), tailFun m (i + K * m) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_subset_range.2
      nlinarith
    · intro i _ _; exact tailFun_nonneg m _
  refine hsub.trans ?_
  rw [block_sum]
  calc ∑ j ∈ range N, ∑ r ∈ range m, tailFun m ((K + j) * m + r)
      ≤ ∑ j ∈ range N, (c : ℝ) / (((K + j : ℕ) : ℝ) * m) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact block_le m (K + j) c hm (by omega) hc
    _ = ((c : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ range N, 1 / ((K : ℝ) + j) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        have : (0 : ℝ) < (K : ℝ) + j := by positivity
        field_simp
    _ ≤ ((c : ℝ) / (m : ℝ) ^ 2) * (1 / ((K : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := inv_sq_sum_le K hK N
        have : (0 : ℝ) ≤ 1 / ((K : ℝ) + N - 1) := by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          apply div_nonneg zero_le_one; linarith
        linarith
    _ = (c : ℝ) / ((m : ℝ) ^ 2 * ((K : ℝ) - 1)) := by
        field_simp

/-! ## The generic bound -/

theorem TsumRough_le_generic (SC B TD Q L d m K N c : ℕ) (D : List ℕ)
    (hQ : Q = D.prod) (hD : ∀ x ∈ D, 0 < x ∧ x ≤ B) (hSC : 0 < SC)
    (hm : 2 ≤ m) (hK : 2 ≤ K) (hR : K * m ≤ L * 2 ^ d)
    (hc : ((range m).filter (fun r => Nat.Coprime r m)).card ≤ c)
    (hN : bsum (Gnat SC B TD Q) L d 0 ≤ N) :
    TsumRough joS ≤ (N : ℝ) / SC + (c : ℝ) / ((m : ℝ) ^ 2 * ((K : ℝ) - 1)) := by
  classical
  set R := K * m with hRdef
  let f : ℕ → ℝ := fun p => if p.Prime ∧ p ∉ joS then 1 / ((p : ℝ) - 1) ^ 2 else 0
  let u : ℕ → ℝ := fun n => if n < R then (Gnat SC B TD Q n : ℝ) / SC else tailFun m n
  have hSCr : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n; simp only [u]; split_ifs
    · positivity
    · exact tailFun_nonneg m n
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n; simp only [f]; split_ifs <;> positivity
  have hfu : ∀ n, f n ≤ u n := by
    intro n
    simp only [f]
    split_ifs with hp
    · obtain ⟨hp, hS⟩ := hp
      simp only [u]
      split_ifs with hn
      · have hcb := Cb_of_prime B TD Q D hQ hD hp hS
        simp only [Gnat, hcb, cond_true]
        exact one_div_le_ceil SC n hSC hp.two_le
      · simp only [tailFun]
        have hcop : Nat.Coprime n m := by
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          have : 2 * m ≤ K * m := Nat.mul_le_mul_right m hK
          omega
        rw [if_pos ⟨hp.two_le, hcop⟩]
    · exact hu0 n
  have hsumTail : Summable (fun n => u (n + R)) := by
    have : (fun n => u (n + R)) = fun n => tailFun m (n + R) := by
      funext n; simp only [u]; rw [if_neg (by omega)]
    rw [this]
    exact (summable_nat_add_iff R).2 (summable_tailFun m)
  have hu : Summable u := (summable_nat_add_iff R).1 hsumTail
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hfu hu
  have hT : TsumRough joS = ∑' n, f n := rfl
  rw [hT]
  refine (Summable.tsum_le_tsum hfu hf hu).trans ?_
  rw [← hu.sum_add_tsum_nat_add R]
  have hfin : ∑ i ∈ range R, u i ≤ (N : ℝ) / SC := by
    calc ∑ i ∈ range R, u i = ∑ i ∈ range R, (Gnat SC B TD Q i : ℝ) / SC := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [u]; rw [if_pos (Finset.mem_range.1 hi)]
      _ ≤ ∑ i ∈ range (L * 2 ^ d), (Gnat SC B TD Q i : ℝ) / SC := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hR)
          intro i _ _; positivity
      _ = ((∑ i ∈ range (L * 2 ^ d), Gnat SC B TD Q i : ℕ) : ℝ) / SC := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ (N : ℝ) / SC := by
          apply div_le_div_of_nonneg_right _ hSCr.le
          have := bsum_eq (Gnat SC B TD Q) L d 0
          simp only [zero_add] at this
          rw [← this]; exact_mod_cast hN
  have htail : ∑' i, u (i + R) ≤ (c : ℝ) / ((m : ℝ) ^ 2 * ((K : ℝ) - 1)) := by
    have : (fun i => u (i + R)) = fun i => tailFun m (i + K * m) := by
      funext i; simp only [u]; rw [if_neg (by omega)]
    rw [this]
    exact tail_bound m K c hm hK hc
  linarith


def Qy : ℕ := 16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110
def Dy : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]
theorem Qy_eq : Qy = Dy.prod := by decide +kernel
theorem Dy_bd : ∀ x ∈ Dy, 0 < x ∧ x ≤ 257 := by decide +kernel
theorem card30030 : ((Finset.range 30030).filter (fun r => Nat.Coprime r 30030)).card ≤ 5760 := by
  decide +kernel
def Fy : ℕ → ℕ := Gnat (10 ^ 20) 257 0 Qy
theorem chunk_step (f : ℕ → ℕ) (j A B : ℕ) (h : ∑ i ∈ Finset.range (j * 131072), f i ≤ A)
    (hc : bsum f 64 11 (j * 131072) + A ≤ B) : ∑ i ∈ Finset.range ((j + 1) * 131072), f i ≤ B := by
  rw [show (j + 1) * 131072 = j * 131072 + 64 * 2 ^ 11 by ring, Finset.sum_range_add, ← bsum_eq]
  omega
theorem pre0 : ∑ i ∈ Finset.range (0 * 131072), Fy i ≤ 0 := by simp
theorem pre1 : ∑ i ∈ Finset.range (1 * 131072), Fy i ≤ 58444971301741181 :=
  chunk_step Fy 0 0 58444971301741181 pre0 (by decide +kernel)
theorem pre2 : ∑ i ∈ Finset.range (2 * 131072), Fy i ≤ 58481245793797851 :=
  chunk_step Fy 1 58444971301741181 58481245793797851 pre1 (by decide +kernel)

end JORT

open JORT in
/-- **`T(primes ≤ 257) ≤ 594215811250371/10^18`** (Josepho's `P_y` bound). -/
theorem TsumRough_joS_le : TsumRough joS ≤ 594215811250371 / 10 ^ 18 := by
  have hN : bsum Fy (2 * 131072) 0 0 ≤ 58481245793797851 := by
    rw [bsum_eq]; simpa using pre2
  have h := TsumRough_le_generic (10 ^ 20) 257 0 Qy (2 * 131072) 0 30030 8 58481245793797851 5760 Dy
    Qy_eq Dy_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) card30030 hN
  refine h.trans ?_
  norm_num

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TsumRough_joS_le
