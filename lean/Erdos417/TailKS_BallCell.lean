import Erdos417.TailKS_Ball
import Erdos417.TailKS_NumCellC

/-!
# Ball-arithmetic cell checker for the shifted-line integral (helper R7-A7)

`cellC` evaluates, in complex ball arithmetic, the closed-form main term of `cell_complex`
(`e^p · h · sinh(u)/u`, `u = d h/2`) and an upper bound for its remainder; `sweep` sums over a
list of breakpoints.  `sweep_sound` : the checker's ball encloses `∫_{a₀}^{a_n} Gc(x + tI) dx`.
-/

namespace Erdos417.Ball

open Complex Finset MeasureTheory Erdos417.I6Lip Erdos417.I6Lip.TailKSNum

/-! ## computable part -/

/-- the real number `x ∈ [n1/d, n2/d]` -/
def ofIv (n1 n2 : Int) (d : Nat) : CB :=
  ⟨(n1 + n2) * (SC : Int) / ((2 * d : Nat) : Int), 0, (n2 - n1).natAbs * SC / (2 * d) + 2⟩

/-- `‖x‖ ≤ ub/SC` -/
def ub (a : CB) : Nat := nb a + a.r

def mulU (x y : Nat) : Nat := x * y / SC + 1
def divU (x n : Nat) : Nat := x / n + 1

def NS : Nat := 8

/-- remainder of the `sinh u / u` series, `2NS` exp-terms, `‖u‖ ≤ 1` -/
def remS : Nat := SC * (2 * NS + 1) / (fac (2 * NS) * (2 * NS)) + 1

/-- `Σ_{j} v^j/(2j+1)!` by term recurrence -/
def shcLoop (v : CB) : Nat → Nat → CB → CB → CB
  | 0, _, _, s => s
  | k + 1, i, t, s => shcLoop v k (i + 1) (divNat (mul t v) ((2 * i + 2) * (2 * i + 3))) (add s t)

structure Cst where
  lam : CB
  b : CB
  pi2 : CB
  sig : CB
  t : CB

structure CellR where
  main : CB
  err : Nat
  ok : Bool

/-- one cell `[A0/Dn, A1/Dn]` on the line `Im z = t` (`k = 1`) -/
def cellC (c : Cst) (Dn : Nat) (A0 A1 : Int) : CellR :=
  let M := ofIv (A0 + A1) (A0 + A1) (2 * Dn)
  let H := ofIv (A1 - A0) (A1 - A0) Dn
  let W := add M (mulI c.t)
  let E := bexp (neg (mul c.lam (sub W c.sig)))
  let Pp := sub (sub (sub (mul c.b W) (divNat (mul c.lam (mul W W)) 2)) E) (mul c.pi2 (mulI W))
  let D := sub (add (sub c.b (mul c.lam W)) (mul c.lam E)) (mulI c.pi2)
  let U := divNat (mul D H) 2
  let Sh := shcLoop (mul U U) NS 0 one zero
  let EP := bexp Pp
  let main := mul (mul EP H) ⟨Sh.re, Sh.im, Sh.r + remS⟩
  let hU := ub H
  let QU := divU (ub c.lam) 2 + divU (3 * mulU (mulU (ub c.lam) (ub c.lam)) (ub E)) 4
  let h2 := divU hU 2
  let argU := mulU (D.re.natAbs + D.r) h2 + mulU QU (mulU h2 h2)
  let eA := ub (bexp ⟨argU, 0, 0⟩)
  let h3 := divU (mulU (mulU hU hU) hU) 12
  let err := mulU (mulU (mulU (ub EP) eA) QU) h3
  ⟨main, err, decide (A0 < A1) && decide (A1 - A0 ≤ (Dn : Int)) && decide (ub U ≤ SC) &&
    decide (D.r < D.im.natAbs)⟩

/-- sum over consecutive breakpoints -/
def sweep (c : Cst) (Dn : Nat) : Int → List Int → CellR
  | _, [] => ⟨zero, 0, true⟩
  | a, b :: rest =>
    match cellC c Dn a b, sweep c Dn b rest with
    | ⟨m1, e1, o1⟩, ⟨m2, e2, o2⟩ => ⟨add m1 m2, e1 + e2, o1 && o2⟩

def lastD : Int → List Int → Int
  | a, [] => a
  | _, b :: rest => lastD b rest

/-! ## generic lemmas -/

lemma mem_congr {x y : ℂ} {a : CB} (h : x = y) (hx : Mem x a) : Mem y a := h ▸ hx

lemma mem_ofIv {x : ℝ} (n1 n2 : ℤ) (d : ℕ) (hd : 0 < d) (h1 : (n1 : ℝ) / d ≤ x) (h2 : x ≤ (n2 : ℝ) / d) :
    Mem (x : ℂ) (ofIv n1 n2 d) := by
  unfold Mem ofIv cen rad
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h2d : 0 < 2 * d := by omega
  set c : ℝ := (((n1 + n2) * (SC : ℤ) / ((2 * d : ℕ) : ℤ) : ℤ) : ℝ) / SC
  have hc : |c - ((n1 : ℝ) + n2) / (2 * d)| ≤ 1 / SC := by
    have := ediv_err ((n1 + n2) * (SC : ℤ)) (2 * d) h2d
    have e : (((n1 + n2) * (SC : ℤ) : ℤ) : ℝ) / ((2 * d : ℕ) : ℝ) / SC = ((n1 : ℝ) + n2) / (2 * d) := by
      push_cast; field_simp [SC_pos.ne']
    rw [← e, show c - (((n1 + n2) * (SC : ℤ) : ℤ) : ℝ) / ((2 * d : ℕ) : ℝ) / SC =
      ((((n1 + n2) * (SC : ℤ) / ((2 * d : ℕ) : ℤ) : ℤ) : ℝ) - (((n1 + n2) * (SC : ℤ) : ℤ) : ℝ) / ((2 * d : ℕ) : ℝ)) / SC
      by simp only [c]; ring, abs_div, abs_of_pos SC_pos]
    exact div_le_div_of_nonneg_right this SC_pos.le
  have hx : |x - ((n1 : ℝ) + n2) / (2 * d)| ≤ (((n2 - n1 : ℤ) : ℝ)) / (2 * d) := by
    have k1 : ((n1 : ℝ) + n2) / (2 * d) - ((n2 : ℝ) - n1) / (2 * d) = (n1 : ℝ) / d := by
      field_simp; ring
    have k2 : ((n1 : ℝ) + n2) / (2 * d) + ((n2 : ℝ) - n1) / (2 * d) = (n2 : ℝ) / d := by
      field_simp; ring
    push_cast
    rw [abs_le]; constructor <;> linarith
  have hnn : (((n2 - n1 : ℤ) : ℝ)) / (2 * d) ≤ (((n2 - n1).natAbs * SC / (2 * d) : ℕ) : ℝ) / SC + 1 / SC := by
    have := natdiv_le ((n2 - n1).natAbs * SC) (2 * d) h2d
    rw [← add_div, le_div_iff₀ SC_pos]
    have e : (((n2 - n1 : ℤ) : ℝ)) / (2 * d) * SC ≤ (((n2 - n1).natAbs * SC : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) := by
      push_cast
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ SC_pos.le
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact le_abs_self _
    linarith
  have hz : ((x : ℂ) - ⟨c, ((0 : ℤ) : ℝ) / SC⟩) = ((x - c : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hz, Complex.norm_real, Real.norm_eq_abs]
  have : |x - c| ≤ |x - ((n1 : ℝ) + n2) / (2 * d)| + |c - ((n1 : ℝ) + n2) / (2 * d)| := by
    rw [abs_sub_comm c]; exact abs_sub_le _ _ _
  push_cast at hnn hx ⊢
  rw [add_div, show (2 : ℝ) / SC = 1 / SC + 1 / SC by ring]
  linarith

lemma ub_spec {x : ℂ} {a : CB} (h : Mem x a) : ‖x‖ ≤ (ub a : ℝ) / SC := norm_le_of_mem h

lemma abs_re_le {x : ℂ} {a : CB} (h : Mem x a) : |x.re| ≤ ((a.re.natAbs + a.r : ℕ) : ℝ) / SC := by
  unfold Mem cen rad at h
  have h1 : |x.re - (a.re : ℝ) / SC| ≤ ‖x - ⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩‖ := by
    have := Complex.abs_re_le_norm (x - ⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩)
    simpa using this
  have h2 : |(a.re : ℝ) / SC| = (a.re.natAbs : ℝ) / SC := by
    rw [abs_div, abs_of_pos SC_pos, Nat.cast_natAbs, Int.cast_abs]
  have h3 := abs_sub_abs_le_abs_sub x.re ((a.re : ℝ) / SC)
  push_cast; rw [add_div]; linarith

lemma ne_zero_of_mem {x : ℂ} {a : CB} (h : Mem x a) (hr : a.r < a.im.natAbs) : x ≠ 0 := by
  intro hx
  rw [hx] at h
  unfold Mem cen rad at h
  rw [zero_sub, norm_neg] at h
  have h1 : |(a.im : ℝ) / SC| ≤ ‖(⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩ : ℂ)‖ := by
    have := Complex.abs_im_le_norm (⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩ : ℂ); simpa using this
  have h2 : |(a.im : ℝ) / SC| = (a.im.natAbs : ℝ) / SC := by
    rw [abs_div, abs_of_pos SC_pos, Nat.cast_natAbs, Int.cast_abs]
  have h3 : (a.r : ℝ) < a.im.natAbs := by exact_mod_cast hr
  have h4 : (a.r : ℝ) / SC < (a.im.natAbs : ℝ) / SC := div_lt_div_of_pos_right h3 SC_pos
  linarith

lemma mulU_spec {x y : ℝ} {X Y : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ (X : ℝ) / SC) (hy0 : 0 ≤ y)
    (hy : y ≤ (Y : ℝ) / SC) : x * y ≤ (mulU X Y : ℝ) / SC := by
  unfold mulU
  have := natdiv_le (X * Y) SC SC_pos'
  calc x * y ≤ (X : ℝ) / SC * ((Y : ℝ) / SC) := mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((X * Y : ℕ) : ℝ) / SC / SC := by push_cast; ring
    _ ≤ (((X * Y / SC : ℕ) : ℝ) + 1) / SC := div_le_div_of_nonneg_right this SC_pos.le
    _ = _ := by push_cast; ring

lemma divU_spec {x : ℝ} {X : ℕ} (n : ℕ) (hn : 0 < n) (hx : x ≤ (X : ℝ) / SC) :
    x / n ≤ (divU X n : ℝ) / SC := by
  unfold divU
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have := natdiv_le X n hn
  calc x / n ≤ (X : ℝ) / SC / n := div_le_div_of_nonneg_right hx hnr.le
    _ = (X : ℝ) / n / SC := by ring
    _ ≤ (((X / n : ℕ) : ℝ) + 1) / SC := div_le_div_of_nonneg_right this SC_pos.le
    _ = _ := by push_cast; ring

lemma mem_shcLoop {v : ℂ} {V : CB} (hv : Mem v V) :
    ∀ (k i : ℕ) (T S : CB), Mem (v ^ i / ((2 * i + 1).factorial : ℂ)) T →
      Mem (∑ j ∈ range i, v ^ j / ((2 * j + 1).factorial : ℂ)) S →
      Mem (∑ j ∈ range (i + k), v ^ j / ((2 * j + 1).factorial : ℂ)) (shcLoop V k i T S) := by
  intro k
  induction k with
  | zero => intro i T S _ hS; simpa [shcLoop] using hS
  | succ k ih =>
    intro i T S hT hS
    simp only [shcLoop]
    rw [show i + (k + 1) = (i + 1) + k by ring]
    apply ih
    · have h := mem_divNat ((2 * i + 2) * (2 * i + 3)) (by positivity) (mem_mul hT hv)
      refine mem_congr ?_ h
      have e : (2 * (i + 1) + 1).factorial = (2 * i + 3) * ((2 * i + 2) * (2 * i + 1).factorial) := by
        rw [show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by ring, Nat.factorial_succ,
          show 2 * i + 2 = (2 * i + 1) + 1 by ring, Nat.factorial_succ]
      rw [e]; push_cast
      have : ((2 * i + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; ring
    · rw [Finset.sum_range_succ]; exact mem_add hS hT

lemma odd_sum (u : ℂ) (n : ℕ) :
    ∑ m ∈ range (2 * n), u ^ m / (m.factorial : ℂ) - ∑ m ∈ range (2 * n), (-u) ^ m / (m.factorial : ℂ) =
      2 * u * ∑ j ∈ range n, (u ^ 2) ^ j / ((2 * j + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun m => (-u) ^ m / (m.factorial : ℂ)),
      Finset.sum_range_succ (fun m => (-u) ^ m / (m.factorial : ℂ)), Finset.sum_range_succ]
    have e1 : (-u) ^ (2 * n) = u ^ (2 * n) := by rw [pow_mul, pow_mul, neg_sq]
    have e2 : (-u) ^ (2 * n + 1) = -u ^ (2 * n + 1) := by rw [pow_succ, e1, pow_succ]; ring
    rw [e1, e2, mul_add, ← ih]
    rw [← pow_mul]; ring

lemma sinhc_err (u : ℂ) (hu0 : u ≠ 0) (hu : ‖u‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖(Complex.exp u - Complex.exp (-u)) / (2 * u) - ∑ j ∈ range n, (u ^ 2) ^ j / ((2 * j + 1).factorial : ℂ)‖ ≤
      ((2 * n).succ : ℝ) * (((2 * n).factorial : ℝ) * (2 * n : ℕ))⁻¹ := by
  have hN : 0 < 2 * n := by omega
  have b1 := Complex.exp_bound (x := u) hu hN
  have b2 := Complex.exp_bound (x := -u) (by rwa [norm_neg]) hN
  rw [norm_neg] at b2
  set c : ℝ := ((2 * n).succ : ℝ) * (((2 * n).factorial : ℝ) * (2 * n : ℕ))⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hs : ∀ v : ℂ, ∑ m ∈ range (2 * n), v ^ m * ((m.factorial : ℂ))⁻¹ =
      ∑ m ∈ range (2 * n), v ^ m / (m.factorial : ℂ) := fun v => by simp [div_eq_mul_inv]
  have key := odd_sum u n
  have h2u : (2 * u) ≠ 0 := mul_ne_zero two_ne_zero hu0
  have e : (Complex.exp u - Complex.exp (-u)) / (2 * u) - ∑ j ∈ range n, (u ^ 2) ^ j / ((2 * j + 1).factorial : ℂ) =
      ((Complex.exp u - ∑ m ∈ range (2 * n), u ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-u) - ∑ m ∈ range (2 * n), (-u) ^ m / (m.factorial : ℂ))) / (2 * u) := by
    rw [eq_div_iff h2u, sub_mul, div_mul_cancel₀ _ h2u]
    linear_combination key
  rw [e, norm_div]
  have hn2 : ‖(2 : ℂ) * u‖ = 2 * ‖u‖ := by rw [norm_mul]; simp
  rw [hn2]
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  rw [div_le_iff₀ (by positivity)]
  have h3 : ‖u‖ ^ (2 * n) ≤ ‖u‖ := by
    calc ‖u‖ ^ (2 * n) ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hu hN
      _ = ‖u‖ := pow_one _
  calc ‖(Complex.exp u - ∑ m ∈ range (2 * n), u ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-u) - ∑ m ∈ range (2 * n), (-u) ^ m / (m.factorial : ℂ))‖
      ≤ ‖u‖ ^ (2 * n) * c + ‖u‖ ^ (2 * n) * c := (norm_sub_le _ _).trans (add_le_add b1 b2)
    _ ≤ ‖u‖ * c + ‖u‖ * c := by gcongr
    _ = c * (2 * ‖u‖) := by ring

lemma remS_spec : ((2 * NS).succ : ℝ) * (((2 * NS).factorial : ℝ) * (2 * NS : ℕ))⁻¹ ≤ (remS : ℝ) / SC := by
  unfold remS
  rw [← fac_eq]
  have hd : 0 < fac (2 * NS) * (2 * NS) := by
    have : 0 < fac (2 * NS) := by rw [fac_eq]; exact Nat.factorial_pos _
    unfold NS at *; positivity
  have h := natdiv_le (SC * (2 * NS + 1)) (fac (2 * NS) * (2 * NS)) hd
  rw [le_div_iff₀ SC_pos]
  calc ((2 * NS).succ : ℝ) * (((fac (2 * NS)) : ℝ) * (2 * NS : ℕ))⁻¹ * SC
      = ((SC * (2 * NS + 1) : ℕ) : ℝ) / ((fac (2 * NS) * (2 * NS) : ℕ) : ℝ) := by
        push_cast; field_simp
    _ ≤ (((SC * (2 * NS + 1) / (fac (2 * NS) * (2 * NS)) : ℕ) : ℝ) + 1) := h
    _ = _ := by push_cast; ring

/-! ## cell soundness -/

structure CstOK (c : Cst) (b lam σ t : ℝ) : Prop where
  hlam : Mem (lam : ℂ) c.lam
  hb : Mem (b : ℂ) c.b
  hpi2 : Mem ((2 * Real.pi : ℝ) : ℂ) c.pi2
  hsig : Mem (σ : ℂ) c.sig
  ht : Mem (t : ℂ) c.t
  lpos : 0 < lam
  lle : lam ≤ 1

lemma mem_exact (n : ℕ) : Mem (((n : ℝ) / SC : ℝ) : ℂ) ⟨n, 0, 0⟩ := by
  unfold Mem cen rad
  have : ((((n : ℝ) / SC : ℝ) : ℂ) - ⟨((n : ℤ) : ℝ) / SC, ((0 : ℤ) : ℝ) / SC⟩) = 0 := by
    apply Complex.ext <;> simp
  rw [this]; simp

lemma main_eq (p d : ℂ) (h : ℝ) (hd : d ≠ 0) (hh : h ≠ 0) :
    Complex.exp p * h * ((Complex.exp (d * ((h / 2 : ℝ) : ℂ)) - Complex.exp (-(d * ((h / 2 : ℝ) : ℂ)))) /
      (2 * (d * ((h / 2 : ℝ) : ℂ)))) =
    Complex.exp p * ((Complex.exp (d * ((h / 2 : ℝ) : ℂ)) - Complex.exp (-(d * ((h / 2 : ℝ) : ℂ)))) / d) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  push_cast
  field_simp

theorem cellC_sound {c : Cst} {b lam σ t : ℝ} (hc : CstOK c b lam σ t) (Dn : ℕ) (hDn : 0 < Dn) (A0 A1 : ℤ)
    (hok : (cellC c Dn A0 A1).ok = true) :
    ‖(∫ x in ((A0 : ℝ) / Dn)..((A1 : ℝ) / Dn), Gc b lam σ 1 (x + t * I)) - cen (cellC c Dn A0 A1).main‖ ≤
      rad (cellC c Dn A0 A1).main + ((cellC c Dn A0 A1).err : ℝ) / SC := by
  have hDr : (0 : ℝ) < Dn := by exact_mod_cast hDn
  unfold cellC at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hA, hAD⟩, hU1⟩, hDne⟩ := hok
  simp only
  set m : ℝ := ((A0 : ℝ) / Dn + (A1 : ℝ) / Dn) / 2 with hm
  set h : ℝ := (A1 : ℝ) / Dn - (A0 : ℝ) / Dn with hh
  have hpos : 0 < h := by
    rw [hh, ← sub_div]; apply div_pos _ hDr
    have : (A0 : ℝ) < A1 := by exact_mod_cast hA
    linarith
  have hle1 : h ≤ 1 := by
    rw [hh, ← sub_div, div_le_one hDr]
    have : ((A1 - A0 : ℤ) : ℝ) ≤ ((Dn : ℤ) : ℝ) := by exact_mod_cast hAD
    push_cast at this; linarith
  have e0 : (A0 : ℝ) / Dn = m - h / 2 := by rw [hm, hh]; ring
  have e1 : (A1 : ℝ) / Dn = m + h / 2 := by rw [hm, hh]; ring
  rw [e0, e1]
  set w₀ : ℂ := (m : ℂ) + (t : ℂ) * I with hw₀
  -- balls
  have hM : Mem (m : ℂ) (ofIv (A0 + A1) (A0 + A1) (2 * Dn)) := by
    apply mem_ofIv _ _ _ (by omega)
    all_goals (apply le_of_eq; rw [hm]; push_cast; try field_simp; try ring)
  have hH : Mem (h : ℂ) (ofIv (A1 - A0) (A1 - A0) Dn) := by
    apply mem_ofIv _ _ _ hDn
    all_goals (apply le_of_eq; rw [hh]; push_cast; try field_simp)
  generalize ofIv (A0 + A1) (A0 + A1) (2 * Dn) = M at hM hU1 hDne ⊢
  generalize ofIv (A1 - A0) (A1 - A0) Dn = H at hH hU1 hDne ⊢
  have hW := mem_congr (show (m : ℂ) + I * (t : ℂ) = w₀ by rw [hw₀]; ring) (mem_add hM (mem_mulI hc.ht))
  generalize add M (mulI c.t) = W at hW hU1 hDne ⊢
  have hE := mem_cexp (mem_neg (mem_mul hc.hlam (mem_sub hW hc.hsig)))
  generalize bexp (neg (mul c.lam (sub W c.sig))) = E at hE hU1 hDne ⊢
  have hP := mem_sub (mem_sub (mem_sub (mem_mul hc.hb hW) (mem_divNat 2 (by norm_num)
    (mem_mul hc.hlam (mem_mul hW hW)))) hE) (mem_mul hc.hpi2 (mem_mulI hW))
  have hP' : Mem (pC b lam σ 1 w₀) _ := mem_congr (by unfold pC; push_cast; ring) hP
  generalize sub (sub (sub (mul c.b W) (divNat (mul c.lam (mul W W)) 2)) E) (mul c.pi2 (mulI W)) = Pb at hP' ⊢
  have hD := mem_sub (mem_add (mem_sub hc.hb (mem_mul hc.hlam hW)) (mem_mul hc.hlam hE)) (mem_mulI hc.hpi2)
  have hD' : Mem (dC b lam σ 1 w₀) _ := mem_congr (by unfold dC; push_cast; ring) hD
  generalize sub (add (sub c.b (mul c.lam W)) (mul c.lam E)) (mulI c.pi2) = Db at hD' hU1 hDne ⊢
  set d := dC b lam σ 1 w₀ with hd
  set p := pC b lam σ 1 w₀ with hp
  have hU := mem_divNat 2 (by norm_num) (mem_mul hD' hH)
  set u : ℂ := d * ((h / 2 : ℝ) : ℂ) with hu
  have hU' := mem_congr (show d * (h : ℂ) / ((2 : ℕ) : ℂ) = u by rw [hu]; push_cast; ring) hU
  generalize divNat (mul Db H) 2 = Ub at hU' hU1 ⊢
  have hdne : d ≠ 0 := ne_zero_of_mem hD' hDne
  have hu0 : u ≠ 0 := mul_ne_zero hdne (by exact_mod_cast (by linarith : h / 2 ≠ 0))
  have hun : ‖u‖ ≤ 1 := by
    have := ub_spec hU'
    exact this.trans ((div_le_one SC_pos).2 (by exact_mod_cast hU1))
  have hSh := mem_shcLoop (mem_mul hU' hU') NS 0 one zero (by simpa using mem_one) (by simpa using mem_zero)
  simp only [zero_add] at hSh
  generalize shcLoop (mul Ub Ub) NS 0 one zero = Sh at hSh ⊢
  have hShR := mem_widen (y := (Complex.exp u - Complex.exp (-u)) / (2 * u)) remS hSh (by
    have e : ∑ j ∈ range NS, (u * u) ^ j / ((2 * j + 1).factorial : ℂ) =
        ∑ j ∈ range NS, (u ^ 2) ^ j / ((2 * j + 1).factorial : ℂ) := by simp [sq]
    rw [e]
    exact (sinhc_err u hu0 hun NS (by unfold NS; norm_num)).trans remS_spec)
  have hEP := mem_cexp hP'
  generalize bexp Pb = EP at hEP ⊢
  have hmain := mem_mul (mem_mul hEP hH) hShR
  rw [main_eq p d h hdne hpos.ne'] at hmain
  -- the cell lemma
  have hcell := cell_complex b lam σ 1 hc.lpos t m h hpos (by nlinarith [hc.lle, hc.lpos]) hdne
  -- error bound
  set Q := lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ)) with hQ
  have hEn : Real.exp (-lam * (m - σ)) ≤ (ub E : ℝ) / SC := by
    have := ub_spec hE
    rw [Complex.norm_exp] at this
    convert this using 2
    rw [hw₀]; simp
  have hl1 : lam ≤ (ub c.lam : ℝ) / SC := by
    have := ub_spec hc.hlam; rwa [Complex.norm_real, Real.norm_of_nonneg hc.lpos.le] at this
  have hQU : Q ≤ ((divU (ub c.lam) 2 + divU (3 * mulU (mulU (ub c.lam) (ub c.lam)) (ub E)) 4 : ℕ) : ℝ) / SC := by
    have a1 := divU_spec 2 (by norm_num) hl1
    have a2 := mulU_spec (mul_nonneg hc.lpos.le hc.lpos.le) (mulU_spec hc.lpos.le hl1 hc.lpos.le hl1)
      (Real.exp_pos _).le hEn
    have a3 : 3 * (lam * lam * Real.exp (-lam * (m - σ))) ≤
        ((3 * mulU (mulU (ub c.lam) (ub c.lam)) (ub E) : ℕ) : ℝ) / SC := by
      push_cast; rw [mul_div_assoc]; linarith
    have a4 := divU_spec 4 (by norm_num) a3
    rw [hQ]; push_cast at a1 a4 ⊢
    have : lam / 2 + 3 / 4 * lam ^ 2 * Real.exp (-lam * (m - σ)) =
      lam / 2 + 3 * (lam * lam * Real.exp (-lam * (m - σ))) / 4 := by ring
    rw [this, add_div]; linarith
  generalize divU (ub c.lam) 2 + divU (3 * mulU (mulU (ub c.lam) (ub c.lam)) (ub E)) 4 = QN at hQU ⊢
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact add_nonneg (div_nonneg hc.lpos.le (by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le)
  have hh1 : h ≤ (ub H : ℝ) / SC := by
    have := ub_spec hH; rwa [Complex.norm_real, Real.norm_of_nonneg hpos.le] at this
  have hh2 := divU_spec 2 (by norm_num) hh1
  have hRe := abs_re_le hD'
  have harg : |d.re| * (h / 2) + Q * ((h / 2) * (h / 2)) ≤
      ((mulU (Db.re.natAbs + Db.r) (divU (ub H) 2) + mulU QN (mulU (divU (ub H) 2) (divU (ub H) 2)) : ℕ) : ℝ)
        / SC := by
    have := add_le_add (mulU_spec (abs_nonneg _) hRe (by positivity) hh2)
      (mulU_spec hQ0 hQU (by positivity) (mulU_spec (by positivity) hh2 (by positivity) hh2))
    push_cast at this ⊢; rw [add_div]; exact this
  have heA := ub_spec (mem_cexp (mem_exact
    (mulU (Db.re.natAbs + Db.r) (divU (ub H) 2) + mulU QN (mulU (divU (ub H) 2) (divU (ub H) 2)))))
  rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at heA
  have hexpA := (Real.exp_le_exp.mpr harg).trans heA
  have hEPn : Real.exp p.re ≤ (ub EP : ℝ) / SC := by
    have := ub_spec hEP; rwa [Complex.norm_exp] at this
  have hh3 := divU_spec 12 (by norm_num) (mulU_spec (by positivity) (mulU_spec hpos.le hh1 hpos.le hh1)
      hpos.le hh1)
  have herr := mulU_spec (by positivity) (mulU_spec (by positivity)
            (mulU_spec (Real.exp_pos _).le hEPn (Real.exp_pos _).le hexpA) hQ0 hQU) (by positivity) hh3
  have hexact : Real.exp (p.re + |d.re| * (h / 2)) * Q * Real.exp (Q * (h / 2) ^ 2) * (h ^ 3 / 12) =
      Real.exp p.re * Real.exp (|d.re| * (h / 2) + Q * ((h / 2) * (h / 2))) * Q * (h * h * h / 12) := by
    rw [Real.exp_add, Real.exp_add, sq]; ring
  rw [hexact] at hcell
  unfold Mem at hmain
  calc _ ≤ ‖(∫ x in (m - h / 2)..(m + h / 2), Gc b lam σ 1 (x + t * I)) -
        Complex.exp p * ((Complex.exp (d * ((h / 2 : ℝ) : ℂ)) - Complex.exp (-(d * ((h / 2 : ℝ) : ℂ)))) / d)‖ +
        ‖Complex.exp p * ((Complex.exp (d * ((h / 2 : ℝ) : ℂ)) - Complex.exp (-(d * ((h / 2 : ℝ) : ℂ)))) / d) -
          cen _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ + _ := add_le_add (hcell.trans herr) hmain
    _ = _ := add_comm _ _

#print axioms Erdos417.Ball.cellC_sound

lemma cen_add (a b : CB) : cen (add a b) = cen a + cen b := by
  unfold cen add; apply Complex.ext <;> simp <;> ring

lemma rad_add (a b : CB) : rad (add a b) = rad a + rad b := by
  unfold rad add; push_cast; ring

lemma contGc (b lam σ t : ℝ) : Continuous (fun x : ℝ => Gc b lam σ 1 (x + t * I)) :=
  (differentiable_Gc b lam σ 1).continuous.comp (continuous_ofReal.add continuous_const)

theorem sweep_sound {c : Cst} {b lam σ t : ℝ} (hc : CstOK c b lam σ t) (Dn : ℕ) (hDn : 0 < Dn) :
    ∀ (l : List ℤ) (a : ℤ), (sweep c Dn a l).ok = true →
      ‖(∫ x in ((a : ℝ) / Dn)..((lastD a l : ℝ) / Dn), Gc b lam σ 1 (x + t * I)) - cen (sweep c Dn a l).main‖ ≤
        rad (sweep c Dn a l).main + ((sweep c Dn a l).err : ℝ) / SC := by
  intro l
  induction l with
  | nil =>
    intro a _
    simp only [sweep, lastD, intervalIntegral.integral_same, zero_sub, norm_neg]
    unfold cen rad zero; simp only [Int.cast_zero, zero_div, Nat.cast_zero]
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl]; simp
  | cons bb rest ih =>
    intro a hok
    have hs : sweep c Dn a (bb :: rest) = ⟨add (cellC c Dn a bb).main (sweep c Dn bb rest).main,
        (cellC c Dn a bb).err + (sweep c Dn bb rest).err, (cellC c Dn a bb).ok && (sweep c Dn bb rest).ok⟩ := by
      simp only [sweep]
    rw [hs] at hok ⊢
    simp only [Bool.and_eq_true] at hok
    have h1 := cellC_sound hc Dn hDn a bb hok.1
    have h2 := ih bb hok.2
    simp only [lastD]
    rw [← intervalIntegral.integral_add_adjacent_intervals ((contGc b lam σ t).intervalIntegrable _ _)
      ((contGc b lam σ t).intervalIntegrable _ _), cen_add, rad_add]
    calc _ = ‖((∫ x in ((a : ℝ) / Dn)..((bb : ℝ) / Dn), Gc b lam σ 1 (x + t * I)) - cen (cellC c Dn a bb).main) +
          ((∫ x in ((bb : ℝ) / Dn)..((lastD bb rest : ℝ) / Dn), Gc b lam σ 1 (x + t * I)) -
            cen (sweep c Dn bb rest).main)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by push_cast; ring

end Erdos417.Ball

#print axioms Erdos417.Ball.sweep_sound
