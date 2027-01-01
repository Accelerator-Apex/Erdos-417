import Mathlib
import Erdos417.TailKS_BallDefs

/-!
# Soundness of the complex ball arithmetic (helper R7-A7)

`Mem x a` : the complex number `x` lies in the ball `a`.  Every operation of `TailKS_BallDefs` is sound:
`Mem x a → Mem y b → Mem (x op y) (op a b)`, and `Mem w W → Mem (exp w) (bexp W)`.
-/

namespace Erdos417.Ball

open Complex Finset

noncomputable def cen (a : CB) : ℂ := ⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩
noncomputable def rad (a : CB) : ℝ := (a.r : ℝ) / SC

def Mem (x : ℂ) (a : CB) : Prop := ‖x - cen a‖ ≤ rad a

lemma SC_pos : (0 : ℝ) < SC := by unfold SC; positivity
lemma SC_pos' : 0 < SC := by unfold SC; positivity

lemma norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

lemma norm_cen_le (a : CB) : ‖cen a‖ ≤ (nb a : ℝ) / SC := by
  refine (norm_le_re_im _).trans (le_of_eq ?_)
  unfold cen nb
  simp only
  rw [abs_div, abs_div, abs_of_pos SC_pos, Nat.cast_add, add_div]
  congr 1 <;> simp [Nat.cast_natAbs, Int.cast_abs]

lemma rad_nonneg (a : CB) : 0 ≤ rad a := div_nonneg (Nat.cast_nonneg _) SC_pos.le

lemma norm_le_of_mem {x : ℂ} {a : CB} (h : Mem x a) : ‖x‖ ≤ ((nb a + a.r : ℕ) : ℝ) / SC := by
  have := norm_sub_norm_le x (cen a)
  have h2 := norm_cen_le a
  unfold Mem rad at h
  rw [Nat.cast_add, add_div]; linarith

/-- integer floor division error -/
lemma ediv_err (x : ℤ) (n : ℕ) (hn : 0 < n) : |((x / (n : ℤ) : ℤ) : ℝ) - (x : ℝ) / n| ≤ 1 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.mul_ediv_add_emod x (n : ℤ)
  have h2 := Int.emod_nonneg x hn'.ne'
  have h3 := Int.emod_lt_of_pos x hn'
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (x : ℝ) = n * ((x / (n : ℤ) : ℤ) : ℝ) + ((x % (n : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) h1; push_cast at this; linarith
  have h2' : (0 : ℝ) ≤ ((x % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % (n : ℤ) : ℤ) : ℝ) < n := by exact_mod_cast h3
  rw [e, abs_le]; constructor
  · rw [add_div, mul_div_cancel_left₀ _ hnr.ne']
    have : ((x % (n : ℤ) : ℤ) : ℝ) / n < 1 := (div_lt_one hnr).2 h3'
    linarith
  · rw [add_div, mul_div_cancel_left₀ _ hnr.ne']
    have : 0 ≤ ((x % (n : ℤ) : ℤ) : ℝ) / n := div_nonneg h2' hnr.le
    linarith

lemma natdiv_le (a n : ℕ) (hn : 0 < n) : (a : ℝ) / n ≤ ((a / n : ℕ) : ℝ) + 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hnr]
  have h := Nat.lt_div_mul_add (a := a) hn
  have : (a : ℝ) < ((a / n : ℕ) : ℝ) * n + n := by exact_mod_cast h
  nlinarith

lemma norm_sub_le_two {z w : ℂ} {e : ℝ} (h1 : |z.re - w.re| ≤ e) (h2 : |z.im - w.im| ≤ e) :
    ‖z - w‖ ≤ 2 * e := by
  refine (norm_le_re_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]; linarith

/-- centre of a rounded quotient `⟨X / n, Y / n⟩` (n > 0) is within `2/SC` of `(X + Y i)/(n·SC)` -/
lemma round_cen (X Y : ℤ) (n : ℕ) (hn : 0 < n) (r : ℕ) :
    ‖cen ⟨X / (n : ℤ), Y / (n : ℤ), r⟩ - ⟨(X : ℝ) / n / SC, (Y : ℝ) / n / SC⟩‖ ≤ 2 / SC := by
  have key : ∀ Z : ℤ, |((Z / (n : ℤ) : ℤ) : ℝ) / SC - (Z : ℝ) / n / SC| ≤ 1 / SC := by
    intro Z
    rw [← sub_div, abs_div, abs_of_pos SC_pos]
    exact div_le_div_of_nonneg_right (ediv_err Z n hn) SC_pos.le
  have := norm_sub_le_two (z := cen ⟨X / (n : ℤ), Y / (n : ℤ), r⟩)
    (w := ⟨(X : ℝ) / n / SC, (Y : ℝ) / n / SC⟩) (key X) (key Y)
  rw [mul_one_div] at this; exact this

lemma mem_add {x y : ℂ} {a b : CB} (hx : Mem x a) (hy : Mem y b) : Mem (x + y) (add a b) := by
  unfold Mem at *
  have e : x + y - cen (add a b) = (x - cen a) + (y - cen b) := by
    unfold cen add; apply Complex.ext <;> simp <;> push_cast <;> ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  unfold rad add at *; simp only [Nat.cast_add, add_div]; linarith

lemma mem_neg {x : ℂ} {a : CB} (hx : Mem x a) : Mem (-x) (neg a) := by
  unfold Mem at *
  have e : -x - cen (neg a) = -(x - cen a) := by
    unfold cen neg; apply Complex.ext <;> simp <;> push_cast <;> ring
  rw [e, norm_neg]; exact hx

lemma mem_sub {x y : ℂ} {a b : CB} (hx : Mem x a) (hy : Mem y b) : Mem (x - y) (sub a b) := by
  unfold Mem at *
  have e : x - y - cen (sub a b) = (x - cen a) - (y - cen b) := by
    unfold cen sub; apply Complex.ext <;> simp <;> push_cast <;> ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  unfold rad sub at *; simp only [Nat.cast_add, add_div]; linarith

lemma mem_mulI {x : ℂ} {a : CB} (hx : Mem x a) : Mem (I * x) (mulI a) := by
  unfold Mem at *
  have e : I * x - cen (mulI a) = I * (x - cen a) := by
    unfold cen mulI; apply Complex.ext <;> simp <;> push_cast <;> ring
  rw [e, norm_mul, Complex.norm_I, one_mul]; exact hx

lemma mem_mulInt (k : ℤ) {x : ℂ} {a : CB} (hx : Mem x a) : Mem ((k : ℂ) * x) (mulInt k a) := by
  unfold Mem at *
  have e : (k : ℂ) * x - cen (mulInt k a) = (k : ℂ) * (x - cen a) := by
    unfold cen mulInt; apply Complex.ext <;> simp <;> push_cast <;> ring
  rw [e, norm_mul]
  have : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by
    rw [Complex.norm_intCast]; simp [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  unfold rad mulInt; push_cast
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

lemma mem_divNat {x : ℂ} {a : CB} (n : ℕ) (hn : 0 < n) (hx : Mem x a) : Mem (x / n) (divNat a n) := by
  unfold Mem at *
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : cen a / n = ⟨(a.re : ℝ) / n / SC, (a.im : ℝ) / n / SC⟩ := by
    apply Complex.ext
    · simp [cen, Complex.div_re]; field_simp
    · simp [cen, Complex.div_im]; field_simp
  have hr := round_cen a.re a.im n hn (a.r / n + 3)
  have h1 : ‖x / n - cen a / n‖ ≤ rad a / n := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hx hnr.le
  calc ‖x / n - cen (divNat a n)‖ ≤ ‖x / n - cen a / n‖ + ‖cen a / n - cen (divNat a n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ rad a / n + 2 / SC := by
        refine add_le_add h1 ?_
        rw [norm_sub_rev, e1]; exact hr
    _ ≤ rad (divNat a n) := by
        unfold rad divNat
        have := natdiv_le a.r n hn
        rw [div_div, mul_comm, ← div_div]
        have h3 : (a.r : ℝ) / n / SC ≤ (((a.r / n : ℕ) : ℝ) + 1) / SC :=
          div_le_div_of_nonneg_right this SC_pos.le
        push_cast
        have : (((a.r / n : ℕ) : ℝ) + 3) / SC = ((a.r / n : ℕ) : ℝ) / SC + 1 / SC + 2 / SC := by ring
        rw [this]
        rw [add_div] at h3
        linarith

lemma mem_mul {x y : ℂ} {a b : CB} (hx : Mem x a) (hy : Mem y b) : Mem (x * y) (mul a b) := by
  unfold Mem at *
  set ca := cen a; set cb := cen b
  have hSC : (0 : ℝ) < SC := SC_pos
  -- exact centre product
  have e1 : ca * cb = ⟨((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (SC : ℕ) / SC,
      ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (SC : ℕ) / SC⟩ := by
    apply Complex.ext <;> simp [ca, cb, cen] <;> field_simp <;> ring
  have hr := round_cen (a.re * b.re - a.im * b.im) (a.re * b.im + a.im * b.re) SC SC_pos'
    (rU (a.r * (nb b + b.r) + nb a * b.r) + 2)
  have hround : ‖ca * cb - cen (mul a b)‖ ≤ 2 / SC := by
    rw [norm_sub_rev, e1]; exact hr
  have hy' : ‖y‖ ≤ ((nb b + b.r : ℕ) : ℝ) / SC := norm_le_of_mem hy
  have hca := norm_cen_le a
  have hmain : ‖x * y - ca * cb‖ ≤ rad a * (((nb b + b.r : ℕ) : ℝ) / SC) + (nb a : ℝ) / SC * rad b := by
    have e : x * y - ca * cb = (x - ca) * y + ca * (y - cb) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hx hy' (norm_nonneg _) (rad_nonneg a))
      (mul_le_mul hca hy (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hSC.le))
  have hrU : rad a * (((nb b + b.r : ℕ) : ℝ) / SC) + (nb a : ℝ) / SC * rad b ≤
      ((rU (a.r * (nb b + b.r) + nb a * b.r) : ℕ) : ℝ) / SC := by
    unfold rad rU
    have := natdiv_le (a.r * (nb b + b.r) + nb a * b.r) SC SC_pos'
    have e : (a.r : ℝ) / SC * (((nb b + b.r : ℕ) : ℝ) / SC) + (nb a : ℝ) / SC * ((b.r : ℝ) / SC) =
        ((a.r * (nb b + b.r) + nb a * b.r : ℕ) : ℝ) / SC / SC := by
      push_cast; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by push_cast at this ⊢; linarith) hSC.le
  calc ‖x * y - cen (mul a b)‖ ≤ ‖x * y - ca * cb‖ + ‖ca * cb - cen (mul a b)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((rU (a.r * (nb b + b.r) + nb a * b.r) : ℕ) : ℝ) / SC + 2 / SC := add_le_add (hmain.trans hrU) hround
    _ = rad (mul a b) := by unfold rad mul; push_cast; ring

lemma mem_one : Mem 1 one := by
  unfold Mem one cen rad
  have : (1 : ℂ) - ⟨((SC : ℤ) : ℝ) / SC, ((0 : ℤ) : ℝ) / SC⟩ = 0 := by
    apply Complex.ext <;> simp [SC_pos.ne']
  rw [this]; simp

lemma mem_zero : Mem 0 zero := by
  unfold Mem zero cen rad
  have : (0 : ℂ) - ⟨((0 : ℤ) : ℝ) / SC, ((0 : ℤ) : ℝ) / SC⟩ = 0 := by
    apply Complex.ext <;> simp
  rw [this]; simp

lemma fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fac, ih, Nat.factorial_succ]

lemma mem_expLoop {z : ℂ} {Z : CB} (hz : Mem z Z) :
    ∀ (k m : ℕ) (T S : CB), Mem (z ^ m / (m.factorial : ℂ)) T →
      Mem (∑ j ∈ range m, z ^ j / (j.factorial : ℂ)) S →
      Mem (∑ j ∈ range (m + k), z ^ j / (j.factorial : ℂ)) (expLoop Z k m T S) := by
  intro k
  induction k with
  | zero => intro m T S _ hS; simpa [expLoop] using hS
  | succ k ih =>
    intro m T S hT hS
    simp only [expLoop]
    have e : m + (k + 1) = (m + 1) + k := by ring
    rw [e]
    apply ih
    · have h := mem_divNat (m + 1) (Nat.succ_pos m) (mem_mul hT hz)
      have e2 : z ^ m / (m.factorial : ℂ) * z / ((m + 1 : ℕ) : ℂ) = z ^ (m + 1) / ((m + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast
        have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
        field_simp; ring
      rw [← e2]; exact h
    · rw [Finset.sum_range_succ]; exact mem_add hS hT

lemma mem_sqIter {x : ℂ} {A : CB} (hx : Mem x A) : ∀ j : ℕ, Mem (x ^ (2 ^ j)) (sqIter A j) := by
  intro j
  induction j with
  | zero => simpa [sqIter] using hx
  | succ j ih =>
    simp only [sqIter]
    have := mem_mul ih ih
    rw [← pow_add, ← two_mul, ← pow_succ'] at this
    exact this

lemma remR_spec : ((1 : ℝ) / 2) ^ NT * ((NT.succ : ℝ) * ((NT.factorial : ℝ) * NT)⁻¹) ≤ (remR : ℝ) / SC := by
  unfold remR
  rw [← fac_eq]
  have hd : 0 < fac NT * NT * 2 ^ NT := by
    have : 0 < fac NT := by rw [fac_eq]; exact Nat.factorial_pos _
    unfold NT at *; positivity
  have h := natdiv_le (SC * (NT + 1)) (fac NT * NT * 2 ^ NT) hd
  rw [le_div_iff₀ SC_pos]
  have hdr : (0 : ℝ) < ((fac NT * NT * 2 ^ NT : ℕ) : ℝ) := by exact_mod_cast hd
  calc ((1 : ℝ) / 2) ^ NT * ((NT.succ : ℝ) * ((fac NT : ℝ) * NT)⁻¹) * SC
      = ((SC * (NT + 1) : ℕ) : ℝ) / ((fac NT * NT * 2 ^ NT : ℕ) : ℝ) := by
        push_cast; rw [div_pow, one_pow]; field_simp
    _ ≤ (((SC * (NT + 1) / (fac NT * NT * 2 ^ NT) : ℕ) : ℝ) + 1) := h
    _ = (((SC * (NT + 1) / (fac NT * NT * 2 ^ NT) + 1 : ℕ) : ℝ)) := by push_cast; ring

lemma exp_le_three_pow (x : ℝ) (k : ℕ) (hx : x ≤ k) : Real.exp x ≤ 3 ^ k := by
  calc Real.exp x ≤ Real.exp k := Real.exp_le_exp.mpr hx
    _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) k

lemma mem_widen {x y : ℂ} {a : CB} (e : ℕ) (hx : Mem x a) (hy : ‖y - x‖ ≤ (e : ℝ) / SC) :
    Mem y ⟨a.re, a.im, a.r + e⟩ := by
  unfold Mem at *
  have ec : cen ⟨a.re, a.im, a.r + e⟩ = cen a := rfl
  rw [ec]
  calc ‖y - cen a‖ ≤ ‖y - x‖ + ‖x - cen a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (e : ℝ) / SC + rad a := add_le_add hy hx
    _ = rad ⟨a.re, a.im, a.r + e⟩ := by unfold rad; push_cast; ring

lemma mem_exp_small {z : ℂ} {Z : CB} (hz : Mem z Z) (hc : 2 * (nb Z + Z.r) ≤ SC) (T : CB)
    (hT : Mem (∑ j ∈ range NT, z ^ j / (j.factorial : ℂ)) T) :
    Mem (Complex.exp z) ⟨T.re, T.im, T.r + remR⟩ := by
  have hzn : ‖z‖ ≤ 1 / 2 := by
    have h1 := norm_le_of_mem hz
    have : ((2 * (nb Z + Z.r) : ℕ) : ℝ) ≤ (SC : ℝ) := by exact_mod_cast hc
    push_cast at this h1
    rw [le_div_iff₀ SC_pos] at h1
    rw [← mul_le_mul_iff_of_pos_right SC_pos]; linarith
  have hb := Complex.exp_bound (x := z) (by linarith) (n := NT) (by unfold NT; norm_num)
  have hs : ∑ m ∈ range NT, z ^ m * ((m.factorial : ℂ))⁻¹ = ∑ j ∈ range NT, z ^ j / (j.factorial : ℂ) := by
    simp [div_eq_mul_inv]
  have hb2 : ‖z‖ ^ NT * ((NT.succ : ℝ) * ((NT.factorial : ℝ) * NT)⁻¹) ≤ (remR : ℝ) / SC := by
    refine le_trans ?_ remR_spec
    apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzn NT) (by positivity)
  exact mem_widen remR hT (hb.trans hb2)

lemma mem_exp_crude {w : ℂ} {W : CB} (hw : Mem w W) :
    Mem (Complex.exp w) ⟨0, 0, 3 ^ ((nb W + W.r) / SC + 1) * SC⟩ := by
  unfold Mem cen rad
  simp only [Int.cast_zero, zero_div]
  have e0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  rw [e0, sub_zero, Complex.norm_exp]
  have hk : w.re ≤ (((nb W + W.r) / SC + 1 : ℕ) : ℝ) := by
    have h1 := norm_le_of_mem hw
    have h2 := natdiv_le (nb W + W.r) SC SC_pos'
    have h3 := Complex.re_le_norm w
    push_cast at h1 h2 ⊢; linarith
  refine (exp_le_three_pow _ _ hk).trans (le_of_eq ?_)
  push_cast; field_simp [SC_pos.ne']

theorem mem_cexp {w : ℂ} {W : CB} (hw : Mem w W) : Mem (Complex.exp w) (bexp W) := by
  unfold bexp
  simp only
  generalize hs : halv W = s
  have hz : Mem (w / ((2 ^ s : ℕ) : ℂ)) (divNat W (2 ^ s)) := mem_divNat (2 ^ s) (by positivity) hw
  generalize divNat W (2 ^ s) = Z at hz ⊢
  split_ifs with hc
  · have hT := mem_expLoop hz NT 0 one zero (by simpa using mem_one) (by simpa using mem_zero)
    simp only [zero_add] at hT
    generalize expLoop Z NT 0 one zero = T at hT ⊢
    have hT' := mem_exp_small hz hc T hT
    generalize (⟨T.re, T.im, T.r + remR⟩ : CB) = T' at hT' ⊢
    have := mem_sqIter hT' s
    rw [← Complex.exp_nat_mul] at this
    have ew : ((2 ^ s : ℕ) : ℂ) * (w / ((2 ^ s : ℕ) : ℂ)) = w := by
      field_simp
    rw [ew] at this
    exact this
  · exact mem_exp_crude hw

end Erdos417.Ball

#print axioms Erdos417.Ball.mem_cexp
#print axioms Erdos417.Ball.mem_mul
