import Erdos417.TailKS_BallCell
import Erdos417.TailKS_NumA

/-!
# One-point enclosure of `Ξ₁(σ)` from the ball checker (helper R7-A7)

`Ξ₁(σ) = ∫_{x ≤ a} + ∫_a^z (cells, `sweep_sound`) + ∫_{x > z}` on the line `Im = t`; the tails are bounded by
the log-concave tangent method (`left_tail_le`, `right_tail_le` at the shifted `σ' = σ + log(cos λt)/λ`).
`Xi_le_of_check` : a `true` checker run gives `‖Ξ₁(σ)‖ ≤ V`.
-/

namespace Erdos417.Ball

open Complex Finset MeasureTheory Set Erdos417.I6Lip Erdos417.I6Lip.TailKSNum

/-! ## computable part -/

/-- `Re` of a ball -/
def reB (a : CB) : CB := ⟨a.re, 0, a.r⟩

/-- tail bound at `A/Dn`; `left = true`: `∫_{x ≤ A/Dn}`, else `∫_{x > A/Dn}` -/
def tailB (c : Cst) (Dn : Nat) (A : Int) (left : Bool) : Nat × Bool :=
  let M := ofIv A A Dn
  let W := add M (mulI c.t)
  let E := bexp (neg (mul c.lam (sub W c.sig)))
  let Pp := sub (sub (sub (mul c.b W) (divNat (mul c.lam (mul W W)) 2)) E) (mul c.pi2 (mulI W))
  let G := bexp Pp
  let Dd0 := add (sub c.b (mul c.lam M)) (mul c.lam (reB E))
  let Dd := if left then Dd0 else neg Dd0
  let lo := Dd.re - (Dd.r : Int)
  (ub G * SC / lo.toNat + 1, decide (0 < lo))

/-- the full check: `‖Ξ₁(σ)‖ ≤ V/SC` -/
def xiCheck (c : Cst) (Dn : Nat) (A : Int) (l : List Int) (V : Nat) : Bool :=
  match sweep c Dn A l, tailB c Dn A true, tailB c Dn (lastD A l) false with
  | ⟨m, e, o⟩, ⟨tl, ol⟩, ⟨tr, or⟩ =>
    o && ol && or && decide (m.r + e + tl + tr ≤ V) &&
      decide (m.re * m.re + m.im * m.im ≤ ((V - (m.r + e + tl + tr) : Nat) : Int) ^ 2)

/-! ## real-variable tail lemmas -/

lemma mem_re {x : ℂ} {a : CB} (h : Mem x a) : Mem (x.re : ℂ) (reB a) := by
  unfold Mem cen rad reB at *
  have e : ((x.re : ℂ) - ⟨(a.re : ℝ) / SC, ((0 : ℤ) : ℝ) / SC⟩) = ((x.re - (a.re : ℝ) / SC : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ h
  have := Complex.abs_re_le_norm (x - ⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩)
  simpa using this

lemma re_ge_of_mem {x : ℂ} {a : CB} (h : Mem x a) : ((a.re - (a.r : ℤ) : ℤ) : ℝ) / SC ≤ x.re := by
  unfold Mem cen rad at h
  have := Complex.abs_re_le_norm (x - ⟨(a.re : ℝ) / SC, (a.im : ℝ) / SC⟩)
  simp only [Complex.sub_re] at this
  have h2 := (abs_le.1 (this.trans h)).1
  push_cast; rw [sub_div]; linarith

section tails
variable {b lam σ t : ℝ}

lemma cos_pos_of (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) : 0 < Real.cos (lam * t) := by
  rw [← Real.cos_abs, abs_mul, abs_of_pos hl]
  apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [abs_nonneg t, Real.pi_pos]

/-- the shifted `σ'` -/
noncomputable def sigP (lam σ t : ℝ) : ℝ := σ + Real.log (Real.cos (lam * t)) / lam

lemma exp_shift (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (x : ℝ) :
    Real.exp (-lam * (x - sigP lam σ t)) = Real.exp (-lam * (x - σ)) * Real.cos (lam * t) := by
  have hc := cos_pos_of hl ht
  unfold sigP
  rw [show -lam * (x - (σ + Real.log (Real.cos (lam * t)) / lam)) =
      -lam * (x - σ) + Real.log (Real.cos (lam * t)) by field_simp; ring,
    Real.exp_add, Real.exp_log hc]

lemma normGc_eq (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (x : ℝ) :
    ‖Gc b lam σ 1 (x + t * I)‖ = Real.exp (lam * t ^ 2 / 2 + 2 * Real.pi * t) *
      (Fk b lam x * gk lam (x - sigP lam σ t)) := by
  rw [norm_Gc, Fk, gk, ← Real.exp_add, ← Real.exp_add, exp_shift hl ht]
  congr 1; push_cast; ring

lemma normGc_eq_phi (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ) :
    ‖Gc b lam σ 1 (a + t * I)‖ = Real.exp (lam * t ^ 2 / 2 + 2 * Real.pi * t) *
      Real.exp (phi b lam (sigP lam σ t) a) := by
  rw [normGc_eq hl ht, Fk, gk, phi, ← Real.exp_add]
  simp only [sub_eq_add_neg]

lemma dphi_shift (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ) :
    dphi b lam (sigP lam σ t) a =
      b - lam * a + lam * (Complex.exp (-(lam : ℂ) * (((a : ℂ) + t * I) - σ))).re := by
  unfold dphi
  rw [exp_shift hl ht]
  congr 2
  have e : -(lam : ℂ) * (((a : ℂ) + t * I) - σ) = ((-lam * (a - σ) : ℝ) : ℂ) + ((-lam * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.exp_re]; simp [Real.cos_neg]

lemma left_tail_Gc (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ)
    (hd : 0 < dphi b lam (sigP lam σ t) a) :
    ‖∫ x in Iic a, Gc b lam σ 1 (x + t * I)‖ ≤ ‖Gc b lam σ 1 (a + t * I)‖ / dphi b lam (sigP lam σ t) a := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [normGc_eq_phi hl ht a]
  simp_rw [normGc_eq hl ht]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (left_tail_le b lam _ hl a hd) (Real.exp_pos _).le).trans (le_of_eq (by ring))

lemma right_tail_Gc (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ)
    (hd : dphi b lam (sigP lam σ t) a < 0) :
    ‖∫ x in Ioi a, Gc b lam σ 1 (x + t * I)‖ ≤ ‖Gc b lam σ 1 (a + t * I)‖ / (-dphi b lam (sigP lam σ t) a) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [normGc_eq_phi hl ht a]
  simp_rw [normGc_eq hl ht]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (right_tail_le b lam _ hl a hd) (Real.exp_pos _).le).trans (le_of_eq (by ring))

end tails

/-! ## soundness of the tail balls and of `xiCheck` -/

lemma tail_final {G den : ℝ} {g : ℕ} {lo : ℤ} (hG : G ≤ (g : ℝ) / SC) (hG0 : 0 ≤ G) (hlo : 0 < lo)
    (hden : (lo : ℝ) / SC ≤ den) : G / den ≤ ((g * SC / lo.toNat + 1 : ℕ) : ℝ) / SC := by
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hl2 : ((lo.toNat : ℕ) : ℝ) = lo := by
    have : ((lo.toNat : ℕ) : ℤ) = lo := Int.toNat_of_nonneg hlo.le
    exact_mod_cast this
  have hdpos : 0 < den := lt_of_lt_of_le (div_pos hlo' SC_pos) hden
  have hn : 0 < lo.toNat := by omega
  have h1 := natdiv_le (g * SC) lo.toNat hn
  rw [hl2] at h1
  calc G / den ≤ ((g : ℝ) / SC) / ((lo : ℝ) / SC) := div_le_div₀ (hG0.trans hG) hG (div_pos hlo' SC_pos) hden
    _ = ((g * SC : ℕ) : ℝ) / lo / SC := by push_cast; field_simp [SC_pos.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ SC_pos.le
      push_cast at h1 ⊢; linarith

lemma tailB_sound {c : Cst} {b lam σ t : ℝ} (hc : CstOK c b lam σ t) (ht : lam * |t| < Real.pi / 2)
    (Dn : ℕ) (hDn : 0 < Dn) (A : ℤ) (left : Bool) (hok : (tailB c Dn A left).2 = true) :
    (left = true → ‖∫ x in Iic ((A : ℝ) / Dn), Gc b lam σ 1 (x + t * I)‖ ≤ ((tailB c Dn A left).1 : ℝ) / SC) ∧
    (left = false → ‖∫ x in Ioi ((A : ℝ) / Dn), Gc b lam σ 1 (x + t * I)‖ ≤ ((tailB c Dn A left).1 : ℝ) / SC) := by
  set a : ℝ := (A : ℝ) / Dn with ha
  have hM : Mem (a : ℂ) (ofIv A A Dn) := mem_ofIv _ _ _ hDn le_rfl le_rfl
  unfold tailB at hok ⊢
  simp only [decide_eq_true_eq] at hok
  simp only
  generalize ofIv A A Dn = M at hM hok ⊢
  set w₀ : ℂ := (a : ℂ) + (t : ℂ) * I with hw₀
  have hW := mem_congr (show (a : ℂ) + I * (t : ℂ) = w₀ by rw [hw₀]; ring) (mem_add hM (mem_mulI hc.ht))
  generalize add M (mulI c.t) = W at hW hok ⊢
  have hE := mem_cexp (mem_neg (mem_mul hc.hlam (mem_sub hW hc.hsig)))
  generalize bexp (neg (mul c.lam (sub W c.sig))) = E at hE hok ⊢
  have hP := mem_sub (mem_sub (mem_sub (mem_mul hc.hb hW) (mem_divNat 2 (by norm_num)
    (mem_mul hc.hlam (mem_mul hW hW)))) hE) (mem_mul hc.hpi2 (mem_mulI hW))
  have hG := mem_cexp hP
  have hG' : Mem (Gc b lam σ 1 w₀) _ := mem_congr (by unfold Gc; congr 1; push_cast; ring) hG
  generalize bexp (sub (sub (sub (mul c.b W) (divNat (mul c.lam (mul W W)) 2)) E) (mul c.pi2 (mulI W))) = G
    at hG' ⊢
  have hDd := mem_add (mem_sub hc.hb (mem_mul hc.hlam hM)) (mem_mul hc.hlam (mem_re hE))
  have hden : ((b : ℂ) - lam * a + lam * ((Complex.exp (-(lam : ℂ) * (w₀ - σ))).re : ℂ)) =
      ((dphi b lam (sigP lam σ t) a : ℝ) : ℂ) := by
    rw [dphi_shift hc.lpos ht a, hw₀]; push_cast; ring
  rw [show -((lam : ℂ) * (w₀ - σ)) = -(lam : ℂ) * (w₀ - σ) by ring, hden] at hDd
  generalize add (sub c.b (mul c.lam M)) (mul c.lam (reB E)) = Dd0 at hDd hok ⊢
  have hGn := ub_spec hG'
  have hl := hc.lpos
  constructor
  · intro hleft
    subst hleft
    simp only [if_true] at hok ⊢
    have hre := re_ge_of_mem hDd
    simp only [Complex.ofReal_re] at hre
    have hd0 : 0 < dphi b lam (sigP lam σ t) a :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hok) SC_pos) hre
    refine (left_tail_Gc hl ht a hd0).trans ?_
    rw [hw₀] at hGn
    exact tail_final hGn (norm_nonneg _) hok hre
  · intro hleft
    subst hleft
    simp only [Bool.false_eq_true, if_false] at hok ⊢
    have hre := re_ge_of_mem (mem_neg hDd)
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hd0 : dphi b lam (sigP lam σ t) a < 0 := by
      have := lt_of_lt_of_le (div_pos (by exact_mod_cast hok) SC_pos) hre; linarith
    refine (right_tail_Gc hl ht a hd0).trans ?_
    rw [hw₀] at hGn
    exact tail_final hGn (norm_nonneg _) hok hre

lemma norm_cen_le_of_sq (m : CB) (X : ℕ) (h : m.re * m.re + m.im * m.im ≤ ((X : ℕ) : ℤ) ^ 2) :
    ‖cen m‖ ≤ (X : ℝ) / SC := by
  have h1 : ‖cen m‖ ^ 2 = ((m.re * m.re + m.im * m.im : ℤ) : ℝ) / SC ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; unfold cen; push_cast; field_simp
  have h2 : ((m.re * m.re + m.im * m.im : ℤ) : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast h
  have h3 : ‖cen m‖ ^ 2 ≤ ((X : ℝ) / SC) ^ 2 := by
    rw [h1, div_pow]; exact div_le_div_of_nonneg_right h2 (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h3

theorem xiCheck_sound {c : Cst} {b lam σ t : ℝ} (hc : CstOK c b lam σ t) (ht : lam * |t| < Real.pi / 2)
    (Dn : ℕ) (hDn : 0 < Dn) (A : ℤ) (l : List ℤ) (V : ℕ) (hok : xiCheck c Dn A l V = true) :
    ‖Xi b lam 1 σ‖ ≤ (V : ℝ) / SC := by
  unfold xiCheck at hok
  rcases h1 : sweep c Dn A l with ⟨m, e, o⟩
  rcases h2 : tailB c Dn A true with ⟨tl, ol⟩
  rcases h3 : tailB c Dn (lastD A l) false with ⟨tr, or⟩
  rw [h1, h2, h3] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨ho, hol⟩, hor⟩, hV⟩, hsq⟩ := hok
  have hS := sweep_sound hc Dn hDn l A (by rw [h1]; exact ho)
  rw [h1] at hS
  have hL := (tailB_sound hc ht Dn hDn A true (by rw [h2]; exact hol)).1 rfl
  rw [h2] at hL
  have hR := (tailB_sound hc ht Dn hDn (lastD A l) false (by rw [h3]; exact hor)).2 rfl
  rw [h3] at hR
  simp only at hS hL hR
  have hcen := norm_cen_le_of_sq m (V - (m.r + e + tl + tr)) hsq
  set f := fun x : ℝ => Gc b lam σ 1 (x + t * I) with hf
  have hI : Integrable f := integrable_Gc_line b lam σ 1 hc.lpos ht.le
  have hX : Xi b lam 1 σ = (∫ x in Iic ((A : ℝ) / Dn), f x) + ((∫ x in ((A : ℝ) / Dn)..((lastD A l : ℝ) / Dn), f x)
      + ∫ x in Ioi ((lastD A l : ℝ) / Dn), f x) := by
    rw [Xi_eq_shift b lam σ 1 hc.lpos ht.le, intervalIntegral.integral_interval_add_Ioi hI.integrableOn
      hI.integrableOn, intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn]
  rw [hX]
  have hmid : ‖∫ x in ((A : ℝ) / Dn)..((lastD A l : ℝ) / Dn), f x‖ ≤ ‖cen m‖ + (rad m + (e : ℝ) / SC) := by
    have := norm_sub_norm_le (∫ x in ((A : ℝ) / Dn)..((lastD A l : ℝ) / Dn), f x) (cen m)
    linarith
  calc _ ≤ ‖∫ x in Iic ((A : ℝ) / Dn), f x‖ + (‖∫ x in ((A : ℝ) / Dn)..((lastD A l : ℝ) / Dn), f x‖ +
        ‖∫ x in Ioi ((lastD A l : ℝ) / Dn), f x‖) := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (tl : ℝ) / SC + ((‖cen m‖ + (rad m + (e : ℝ) / SC)) + (tr : ℝ) / SC) :=
        add_le_add hL (add_le_add hmid hR)
    _ ≤ (tl : ℝ) / SC + ((((V - (m.r + e + tl + tr) : ℕ) : ℝ) / SC + (rad m + (e : ℝ) / SC)) + (tr : ℝ) / SC) := by
        gcongr
    _ = (V : ℝ) / SC := by
        unfold rad
        rw [Nat.cast_sub hV]; push_cast; ring

end Erdos417.Ball

#print axioms Erdos417.Ball.xiCheck_sound
