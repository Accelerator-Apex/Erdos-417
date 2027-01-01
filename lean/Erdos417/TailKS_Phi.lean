import Erdos417.TailKS_BallXi
import Erdos417.TailKS_Interp

/-!
# The translated integrand `Φ(x, u)` of `K(u) = e^{2πiu} Ξ₁(u)` (helper R7-A7)

`Φ(x,u) = exp(b(w+u) − λ(w+u)²/2 − e^{−λw} − 2πiw)`, `w = x + tI`.  Then `e^{2πiu}Ξ₁(u) = ∫ Φ(x,u) dx`,
`∂_u Φ = (b − λ(w+u))Φ`, `∂_u² Φ = ((b − λ(w+u))² − λ)Φ`, and `‖Φ(x,u)‖ = ‖Gc_u((x+u) + tI)‖`.
-/

namespace Erdos417.Ball

open Complex Finset MeasureTheory Set Erdos417.I6Lip Erdos417.I6Lip.TailKSNum

noncomputable def Phi (b lam t x u : ℝ) : ℂ :=
  Complex.exp ((b : ℂ) * ((x : ℂ) + t * I + u) - (lam : ℂ) * ((x : ℂ) + t * I + u) ^ 2 / 2
    - Complex.exp (-(lam : ℂ) * ((x : ℂ) + t * I)) - 2 * (Real.pi : ℂ) * I * ((x : ℂ) + t * I))

lemma Phi_eq (b lam t x u : ℝ) :
    Phi b lam t x u = Complex.exp (2 * Real.pi * I * u) * Gc b lam u 1 (((x + u : ℝ) : ℂ) + t * I) := by
  unfold Phi Gc
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_exp_2pi (u : ℝ) : ‖Complex.exp (2 * Real.pi * I * u)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_Phi (b lam t x u : ℝ) : ‖Phi b lam t x u‖ = ‖Gc b lam u 1 (((x + u : ℝ) : ℂ) + t * I)‖ := by
  rw [Phi_eq, norm_mul, norm_exp_2pi, one_mul]

lemma continuous_Phi (b lam t u : ℝ) : Continuous (fun x => Phi b lam t x u) := by
  unfold Phi; fun_prop

theorem K_eq (b lam : ℝ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| ≤ Real.pi / 2) (u : ℝ) :
    Complex.exp (2 * Real.pi * I * u) * Xi b lam 1 u = ∫ x, Phi b lam t x u := by
  rw [Xi_eq_shift b lam u 1 hl ht, ← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := volume) (fun x : ℝ => Complex.exp (2 * Real.pi * I * u) *
    Gc b lam u 1 (x + t * I)) u]
  congr 1; funext x; rw [Phi_eq]

lemma integrable_Phi (b lam : ℝ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| ≤ Real.pi / 2) (u : ℝ) :
    Integrable (fun x => Phi b lam t x u) := by
  have h := ((integrable_Gc_line b lam u 1 hl ht).comp_add_right u).const_mul (Complex.exp (2 * Real.pi * I * u))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Phi_eq, Complex.ofReal_add]

lemma norm_Xi_eq_K (b lam : ℝ) (hl : 0 < lam) {t : ℝ} (ht : lam * |t| ≤ Real.pi / 2) (u : ℝ) :
    ‖Xi b lam 1 u‖ = ‖∫ x, Phi b lam t x u‖ := by
  rw [← K_eq b lam hl ht u, norm_mul, norm_exp_2pi, one_mul]

/-- `u ↦ Φ(x,u)` derivative -/
noncomputable def Phi1 (b lam t x u : ℝ) : ℂ := ((b : ℂ) - lam * ((x : ℂ) + t * I + u)) * Phi b lam t x u
noncomputable def Phi2 (b lam t x u : ℝ) : ℂ :=
  (((b : ℂ) - lam * ((x : ℂ) + t * I + u)) ^ 2 - lam) * Phi b lam t x u

lemma hasDerivAt_Phi (b lam t x u : ℝ) : HasDerivAt (fun u => Phi b lam t x u) (Phi1 b lam t x u) u := by
  have hu : HasDerivAt (fun v : ℝ => ((x : ℂ) + t * I + (v : ℂ))) 1 u := by
    simpa using ((hasDerivAt_id u).ofReal_comp).const_add ((x : ℂ) + t * I)
  have hq : HasDerivAt (fun v : ℝ => (b : ℂ) * ((x : ℂ) + t * I + v) - (lam : ℂ) * ((x : ℂ) + t * I + v) ^ 2 / 2
      - Complex.exp (-(lam : ℂ) * ((x : ℂ) + t * I)) - 2 * (Real.pi : ℂ) * I * ((x : ℂ) + t * I))
      ((b : ℂ) - lam * ((x : ℂ) + t * I + u)) u := by
    have := (((hu.const_mul (b : ℂ)).sub ((hu.pow 2).const_mul (lam : ℂ) |>.div_const 2)).sub_const
      (Complex.exp (-(lam : ℂ) * ((x : ℂ) + t * I)))).sub_const (2 * (Real.pi : ℂ) * I * ((x : ℂ) + t * I))
    convert this using 1; push_cast; ring
  have := hq.cexp
  unfold Phi1 Phi
  convert this using 1; ring

lemma hasDerivAt_Phi1 (b lam t x u : ℝ) : HasDerivAt (fun u => Phi1 b lam t x u) (Phi2 b lam t x u) u := by
  have hu : HasDerivAt (fun v : ℝ => ((b : ℂ) - lam * ((x : ℂ) + t * I + v))) (-(lam : ℂ)) u := by
    have := (((hasDerivAt_id u).ofReal_comp).const_add ((x : ℂ) + t * I)).const_mul (lam : ℂ)
    simpa using this.const_sub (b : ℂ)
  have := hu.mul (hasDerivAt_Phi b lam t x u)
  unfold Phi2
  exact this.congr_deriv (by unfold Phi1; ring)

lemma norm_poly_le (b lam t x u : ℝ) (hl : 0 ≤ lam) :
    ‖((b : ℂ) - lam * ((x : ℂ) + t * I + u)) ^ 2 - lam‖ ≤ (b - lam * (x + u)) ^ 2 + lam ^ 2 * t ^ 2 + lam := by
  have e : ((b : ℂ) - lam * ((x : ℂ) + t * I + u)) = ((b - lam * (x + u) : ℝ) : ℂ) + ((-(lam * t)) : ℝ) * I := by
    push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl]
  have h2 : ‖((b - lam * (x + u) : ℝ) : ℂ) + ((-(lam * t)) : ℝ) * I‖ ^ 2 = (b - lam * (x + u)) ^ 2 + lam ^ 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]; ring
  rw [h2]

/-- the exact modulus of `Φ` -/
lemma norm_Phi_eq (b lam t x u : ℝ) : ‖Phi b lam t x u‖ =
    Real.exp (b * (x + u) - lam * ((x + u) ^ 2 - t ^ 2) / 2 - Real.exp (-lam * x) * Real.cos (lam * t)
      + 2 * Real.pi * t) := by
  rw [norm_Phi, norm_Gc]; congr 1; push_cast; ring_nf

/-- monotonicity in `u` of `‖Φ(x,u)‖` on each side of the peak `b/λ` -/
lemma norm_Phi_mono_left (b lam t x u v : ℝ) (hl : 0 < lam) (huv : u ≤ v) (hp : lam * (x + v) ≤ b) :
    ‖Phi b lam t x u‖ ≤ ‖Phi b lam t x v‖ := by
  rw [norm_Phi_eq, norm_Phi_eq]; apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hp), mul_nonneg hl.le (mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 huv))]

lemma norm_Phi_mono_right (b lam t x u v : ℝ) (hl : 0 < lam) (huv : u ≤ v) (hp : b ≤ lam * (x + u)) :
    ‖Phi b lam t x v‖ ≤ ‖Phi b lam t x u‖ := by
  rw [norm_Phi_eq, norm_Phi_eq]; apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hp), mul_nonneg hl.le (mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 huv))]

/-! ## tails of `∫ ‖Φ‖` via the shifted-line tail bounds -/

lemma setIntegral_Iic_add (f : ℝ → ℝ) (L c : ℝ) :
    ∫ x in Iic L, f (x + c) = ∫ y in Iic (L + c), f y := by
  have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding f (Iic (L + c))
  rw [Set.preimage_add_const_Iic, add_sub_cancel_right] at h
  exact h

lemma setIntegral_Ioi_add (f : ℝ → ℝ) (L c : ℝ) :
    ∫ x in Ioi L, f (x + c) = ∫ y in Ioi (L + c), f y := by
  have h := (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding f (Ioi (L + c))
  rw [Set.preimage_add_const_Ioi, add_sub_cancel_right] at h
  exact h

lemma left_tail_Gc_int {b lam σ t : ℝ} (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ)
    (hd : 0 < dphi b lam (sigP lam σ t) a) :
    ∫ x in Iic a, ‖Gc b lam σ 1 (x + t * I)‖ ≤ ‖Gc b lam σ 1 (a + t * I)‖ / dphi b lam (sigP lam σ t) a := by
  rw [normGc_eq_phi hl ht a]
  simp_rw [normGc_eq hl ht]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (left_tail_le b lam _ hl a hd) (Real.exp_pos _).le).trans (le_of_eq (by ring))

lemma right_tail_Gc_int {b lam σ t : ℝ} (hl : 0 < lam) (ht : lam * |t| < Real.pi / 2) (a : ℝ)
    (hd : dphi b lam (sigP lam σ t) a < 0) :
    ∫ x in Ioi a, ‖Gc b lam σ 1 (x + t * I)‖ ≤ ‖Gc b lam σ 1 (a + t * I)‖ / (-dphi b lam (sigP lam σ t) a) := by
  rw [normGc_eq_phi hl ht a]
  simp_rw [normGc_eq hl ht]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (right_tail_le b lam _ hl a hd) (Real.exp_pos _).le).trans (le_of_eq (by ring))

end Erdos417.Ball

#print axioms Erdos417.Ball.K_eq
#print axioms Erdos417.Ball.hasDerivAt_Phi1
