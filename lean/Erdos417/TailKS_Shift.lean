import Erdos417.I6Lip_Sharp
import Erdos417.TailFM_Link

/-!
# σ-shift reductions for the tail kernels (item 4a, part 1) — helper C2-B5, 26 Dec 2026

`r(y) = (γ/λ) e^{-λy}`, `K_{σ,k}(w) = ∫ F(y) g(y-σ) e^{-2πiky} r(y) e^{-r(y) w} dy`.
* `shift`        : `g(y-σ) e^{-r(y) a} = g(y - σ_a)`, `e^{λσ_a} = e^{λσ} + γ a/λ`.
* `tail_identity`: `∫_{w ≥ a} K_{σ,k}(w) dw = Ξ_k(σ_a)` (`a ≥ 0`), with integrability of `K`.
* `hT_of_sup`    : `sup_{σ ≥ σ*} ‖Ξ_k‖ ≤ S` gives the hypothesis `hT` of `tl_k1_factM` at every atom.
* `tl_k1_kernels`: `tl_k1_factM` applied with these kernels.
* `X0_reduction` : `‖∫_{w ≥ w_c} K_{v,0}‖ = Ξ₀(σ_{w_c}) ≤ Ξ₀(σ*)`.
* `Kk_eq`        : `K_{σ,k}(w) = (γ/λ) e^{-b+λ/2} Ξ_k(σ_w + 1)` (closed form, `w ≥ 0`).
* `P1_reduction` : `∫_{w ≥ w_c} ‖K_{v,k}‖ ≤ ∫_{σ ≥ σ*} ‖Ξ_k'‖` (with integrability of `‖Ξ_k'‖` on `[σ*, ∞)`).
-/

namespace Erdos417.TailKS

open MeasureTheory Set Real Complex
open Erdos417.I6Lip

/-- `r(y) = (γ/λ) e^{-λ y}`. -/
noncomputable def rr (lam γ : ℝ) (y : ℝ) : ℝ := (γ / lam) * Real.exp (-lam * y)

/-- `σ_a = (1/λ) log(e^{λσ} + γ a/λ)`. -/
noncomputable def sigA (lam γ σ a : ℝ) : ℝ :=
  (1 / lam) * Real.log (Real.exp (lam * σ) + γ * a / lam)

/-- The two-variable integrand `(w, y) ↦ F(y) g(y-σ) e^{-2πiky} r(y) e^{-r(y) w}`. -/
noncomputable def Kc (b lam γ σ : ℝ) (k : ℤ) (w y : ℝ) : ℂ :=
  ig b lam k σ y * ((rr lam γ y * Real.exp (-rr lam γ y * w) : ℝ) : ℂ)

/-- `K_{σ,k}(w) = ∫ F(y) g(y-σ) e^{-2πiky} r(y) e^{-r(y) w} dy`. -/
noncomputable def Kk (b lam γ σ : ℝ) (k : ℤ) (w : ℝ) : ℂ := ∫ y, Kc b lam γ σ k w y

variable {b lam γ : ℝ}

lemma rr_pos (hl : 0 < lam) (hg : 0 < γ) (y : ℝ) : 0 < rr lam γ y := by
  unfold rr; positivity

lemma continuous_rr (lam γ : ℝ) : Continuous (rr lam γ) := by
  unfold rr; fun_prop

lemma exp_lam_sigA (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (lam * sigA lam γ σ a) = Real.exp (lam * σ) + γ * a / lam := by
  unfold sigA
  rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul, Real.exp_log]
  positivity

/-- **σ-shift identity.** -/
theorem shift (hl : 0 < lam) (hg : 0 < γ) (y σ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    gk lam (y - σ) * Real.exp (-rr lam γ y * a) = gk lam (y - sigA lam γ σ a) := by
  unfold gk rr
  rw [← Real.exp_add]
  congr 1
  have h1 : -lam * (y - sigA lam γ σ a) = -lam * y + lam * sigA lam γ σ a := by ring
  have h2 : -lam * (y - σ) = -lam * y + lam * σ := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, exp_lam_sigA hl hg σ ha]
  ring

lemma ig_shift (hl : 0 < lam) (hg : 0 < γ) (k : ℤ) (σ y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ig b lam k σ y * ((Real.exp (-rr lam γ y * a) : ℝ) : ℂ) = ig b lam k (sigA lam γ σ a) y := by
  unfold ig
  rw [← shift hl hg y σ ha]
  push_cast
  ring

/-- `∫_{w ≥ a} r e^{-r w} dw = e^{-r a}` for `r > 0`. -/
lemma integral_exp_tail {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ w in Ici a, r * Real.exp (-r * w) = Real.exp (-r * a) := by
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  field_simp

lemma integrableOn_exp_tail {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun w => r * Real.exp (-r * w)) (Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (by linarith) a).const_mul r

lemma continuous_Kc (b lam γ σ : ℝ) (k : ℤ) : Continuous (Function.uncurry (Kc b lam γ σ k)) := by
  have h1 : Continuous fun p : ℝ × ℝ => ig b lam k σ p.2 :=
    (continuous_ig b lam k σ).comp continuous_snd
  have h2 : Continuous fun p : ℝ × ℝ => rr lam γ p.2 * Real.exp (-rr lam γ p.2 * p.1) := by
    unfold rr; fun_prop
  exact h1.mul (Complex.continuous_ofReal.comp h2)

lemma integral_Kc_w (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    ∫ w in Ici a, Kc b lam γ σ k w y = ig b lam k (sigA lam γ σ a) y := by
  unfold Kc
  rw [integral_const_mul, integral_complex_ofReal, integral_exp_tail (rr_pos hl hg y)]
  exact ig_shift hl hg k σ y ha

lemma integrableOn_Kc_w (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) (a y : ℝ) :
    IntegrableOn (fun w => Kc b lam γ σ k w y) (Ici a) := by
  unfold Kc
  exact ((integrableOn_exp_tail (rr_pos hl hg y) a).ofReal).const_mul _

/-- Joint integrability on `[a, ∞) × ℝ` (`a ≥ 0`). -/
theorem integrable_Kc_prod (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (Function.uncurry (Kc b lam γ σ k)) ((volume.restrict (Ici a)).prod volume) := by
  rw [integrable_prod_iff' (continuous_Kc b lam γ σ k).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => integrableOn_Kc_w hl hg σ k a y, ?_⟩
  have heq : (fun y => ∫ w in Ici a, ‖Function.uncurry (Kc b lam γ σ k) (w, y)‖) =
      fun y => ‖ig b lam k (sigA lam γ σ a) y‖ := by
    funext y
    have hn : ∀ w, ‖Function.uncurry (Kc b lam γ σ k) (w, y)‖ =
        ‖ig b lam k σ y‖ * (rr lam γ y * Real.exp (-rr lam γ y * w)) := by
      intro w
      simp only [Function.uncurry_apply_pair, Kc, norm_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (rr_pos hl hg y).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [hn]
    rw [integral_const_mul, integral_exp_tail (rr_pos hl hg y), ← ig_shift hl hg k σ y ha,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [heq]
  exact (integrable_ig b lam hl k _).norm

/-- `K_{σ,k}` is integrable on `[c, ∞)` for `c ≥ 0`. -/
theorem integrableOn_Kk (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (Kk b lam γ σ k) (Ici c) :=
  (integrable_Kc_prod hl hg σ k hc).integral_prod_left

/-- **Tail identity.** `∫_{w ≥ a} K_{σ,k}(w) dw = Ξ_k(σ_a)` for `a ≥ 0`. -/
theorem tail_identity (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ w in Ici a, Kk b lam γ σ k w = Xi b lam k (sigA lam γ σ a) := by
  unfold Kk Xi
  rw [integral_integral_swap (integrable_Kc_prod hl hg σ k ha)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => integral_Kc_w hl hg σ k ha y)

/-! ## Atoms -/

/-- `σ(v0)`, defined by `e^{λσ(v0)} = (γ/λ) v0/ρ`. -/
noncomputable def sigV (lam γ rho v0 : ℝ) : ℝ := (1 / lam) * Real.log ((γ / lam) * v0 / rho)

/-- `σ*`, defined by `e^{λσ*} = (γ/λ)(u_c + (1/ρ − a1) v_min)`. -/
noncomputable def sigStar (lam γ rho a1 uc vmin : ℝ) : ℝ :=
  (1 / lam) * Real.log ((γ / lam) * (uc + (1 / rho - a1) * vmin))

lemma exp_lam_sigV (hl : 0 < lam) (hg : 0 < γ) {rho v0 : ℝ} (hρ : 0 < rho) (hv : 0 < v0) :
    Real.exp (lam * sigV lam γ rho v0) = (γ / lam) * v0 / rho := by
  unfold sigV
  rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul, Real.exp_log]
  positivity

/-- Every shifted atom parameter `σ_x(v0)`, `x ≥ w_c(v0) = u_c − a1 v0`, lies in `[σ*, ∞)`. -/
theorem sigStar_le (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin v0 x : ℝ} (hρ : 0 < rho)
    (hvmin : 0 < vmin) (ha1 : a1 ≤ 1 / rho) (hv : v0 ∈ Icc vmin uc)
    (hx : uc - a1 * v0 ≤ x) (_hx0 : 0 ≤ x) :
    sigStar lam γ rho a1 uc vmin ≤ sigA lam γ (sigV lam γ rho v0) x := by
  have hv0 : 0 < v0 := lt_of_lt_of_le hvmin hv.1
  unfold sigA sigStar
  rw [exp_lam_sigV hl hg hρ hv0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : 0 ≤ 1 / rho - a1 := by linarith
  have hA : 0 < (γ / lam) * (uc + (1 / rho - a1) * vmin) := by
    have : 0 < uc := lt_of_lt_of_le hv0 hv.2
    have : 0 ≤ (1 / rho - a1) * vmin := mul_nonneg hd hvmin.le
    positivity
  apply Real.log_le_log hA
  have h1 : (1 / rho - a1) * vmin ≤ (1 / rho - a1) * v0 := mul_le_mul_of_nonneg_left hv.1 hd
  have h2 : uc + (1 / rho - a1) * vmin ≤ (1 / rho) * v0 + x := by nlinarith
  have h3 : (γ / lam) * v0 / rho + γ * x / lam = (γ / lam) * ((1 / rho) * v0 + x) := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `a1 = 2 ln 2 − 1 ≤ 1/ρ` for `ρ = e^{−λ}`, `λ ≥ 0`. -/
lemma a1_le_inv_rho {lam : ℝ} (hl : 0 ≤ lam) : 2 * Real.log 2 - 1 ≤ 1 / Real.exp (-lam) := by
  rw [one_div, ← Real.exp_neg, neg_neg]
  have := Real.log_two_lt_d9
  have := Real.add_one_le_exp lam
  linarith

/-- **Reduction for `Ŝ₁`** (any `k`): a sup bound over `σ ≥ σ*` gives the hypothesis `hT`
of `tl_k1_factM` at every atom `v0 ∈ [v_min, u_c]` (cut `c = w_c(v0) = u_c − a1 v0 ≥ 0`). -/
theorem hT_of_sup (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin S : ℝ} (k : ℤ) (hρ : 0 < rho)
    (hvmin : 0 < vmin) (ha1 : a1 ≤ 1 / rho)
    (hS : ∀ σ, sigStar lam γ rho a1 uc vmin ≤ σ → ‖Xi b lam k σ‖ ≤ S)
    {v0 : ℝ} (hv : v0 ∈ Icc vmin uc) (hwc : 0 ≤ uc - a1 * v0) :
    ∀ x ∈ Ici (uc - a1 * v0), ‖∫ w in Ici x, Kk b lam γ (sigV lam γ rho v0) k w‖ ≤ S := by
  intro x hx
  have hx0 : 0 ≤ x := hwc.trans hx
  rw [tail_identity hl hg _ k hx0]
  exact hS _ (sigStar_le hl hg hρ hvmin ha1 hv hx hx0)

/-- `tl_k1_factM` with the kernels `K_i = K_{σ(v0 i),1}`, cuts `c_i = u_c − a1 v0_i`. -/
theorem tl_k1_kernels {ι : Type*} (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ}
    (hρ : 0 < rho) (hvmin : 0 < vmin) (ha1 : a1 ≤ 1 / rho)
    (v0 : ι → ℝ) (hv : ∀ i, v0 i ∈ Icc vmin uc) (hwc : ∀ i, 0 ≤ uc - a1 * v0 i)
    (a f : ι → ℝ) (q dep : ι → ℝ → ℝ) (d : ι → ℝ) (e : ι → ℂ) (S1 P1 δ r ρ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hdep : ∀ i, MonotoneOn (dep i) (Set.Ici (uc - a1 * v0 i)))
    (hdd : ∀ i, ∀ w ∈ Set.Ici (uc - a1 * v0 i), d i ≤ dep i w)
    (hq : ∀ i, AntitoneOn (q i) (Set.Ici (d i)))
    (hq0 : ∀ i, ∀ w ∈ Set.Ici (uc - a1 * v0 i), 0 ≤ q i (dep i w))
    (hq1 : ∀ i, ∀ w ∈ Set.Ici (uc - a1 * v0 i), q i (dep i w) ≤ 1)
    (hS : ∀ σ, sigStar lam γ rho a1 uc vmin ≤ σ → ‖Xi b lam 1 σ‖ ≤ S1)
    (he : ∀ i, ‖e i‖ ≤ δ * P1) (hδP : 0 ≤ δ * P1)
    (hsum : Summable a) (hmass : ∀ s : Finset ι, ∑ i ∈ s, a i ≤ r)
    (hρ01 : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑' i, ((a i * (f i - ρ) : ℝ) : ℂ) *
        ((∫ w in Set.Ici (uc - a1 * v0 i),
            ((1 - q i (dep i w) : ℝ) : ℂ) * Kk b lam γ (sigV lam γ rho (v0 i)) 1 w) - e i)‖
      ≤ r * (S1 + δ * P1) := by
  have hS1 : 0 ≤ S1 := (norm_nonneg _).trans (hS _ le_rfl)
  exact Erdos417.TailFMLink.tl_k1_factM a f (fun i => Kk b lam γ (sigV lam γ rho (v0 i)) 1) q dep
    (fun i => uc - a1 * v0 i) d e S1 P1 δ r ρ ha hf
    (fun i => integrableOn_Kk hl hg _ 1 (hwc i)) hdep hdd hq hq0 hq1
    (fun i => hT_of_sup hl hg 1 hρ hvmin ha1 hS (hv i) (hwc i)) he hS1 hδP hsum hmass hρ01

/-- **Reduction for `X₀`** (`k = 0`). -/
theorem X0_reduction (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ} (hρ : 0 < rho)
    (hvmin : 0 < vmin) (ha1 : a1 ≤ 1 / rho) {v0 : ℝ} (hv : v0 ∈ Icc vmin uc)
    (hwc : 0 ≤ uc - a1 * v0) :
    (∫ w in Ici (uc - a1 * v0), Kk b lam γ (sigV lam γ rho v0) 0 w) =
        ((Xi0R b lam (sigA lam γ (sigV lam γ rho v0) (uc - a1 * v0)) : ℝ) : ℂ) ∧
      Xi0R b lam (sigA lam γ (sigV lam γ rho v0) (uc - a1 * v0)) ≤
        Xi0R b lam (sigStar lam γ rho a1 uc vmin) ∧
      ‖∫ w in Ici (uc - a1 * v0), Kk b lam γ (sigV lam γ rho v0) 0 w‖ ≤
        Xi0R b lam (sigStar lam γ rho a1 uc vmin) := by
  have h1 : (∫ w in Ici (uc - a1 * v0), Kk b lam γ (sigV lam γ rho v0) 0 w) =
      ((Xi0R b lam (sigA lam γ (sigV lam γ rho v0) (uc - a1 * v0)) : ℝ) : ℂ) := by
    rw [tail_identity hl hg _ 0 hwc, Xi_zero_eq]
  have h2 := Xi0R_antitone b lam hl (sigStar_le hl hg hρ hvmin ha1 hv le_rfl hwc)
  refine ⟨h1, h2, ?_⟩
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (Xi0R_nonneg b lam hl _)]
  exact h2

/-! ## Reduction for `P₁`: change of variables `w ↦ σ_w` -/

/-- `d/dw σ_w = (1/λ)·(γ/λ)/(e^{λσ} + γw/λ)`. -/
noncomputable def sigAd (lam γ σ w : ℝ) : ℝ :=
  (1 / lam) * ((γ / lam) / (Real.exp (lam * σ) + γ * w / lam))

lemma hasDerivAt_sigA (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (sigA lam γ σ) (sigAd lam γ σ w) w := by
  have hE : Real.exp (lam * σ) + γ * w / lam ≠ 0 := by positivity
  have h1 : HasDerivAt (fun w => Real.exp (lam * σ) + γ * w / lam) (γ / lam) w := by
    have := ((hasDerivAt_id w).const_mul (γ / lam)).const_add (Real.exp (lam * σ))
    convert this using 1
    · funext x; simp only [id]; ring
    · ring
  exact (h1.log hE).const_mul (1 / lam)

lemma sigA_strictMonoOn (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) :
    StrictMonoOn (sigA lam γ σ) (Ici 0) := by
  intro x hx y hy hxy
  unfold sigA
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hx' : (0 : ℝ) ≤ x := hx
  apply Real.log_lt_log (by positivity)
  have : γ * x / lam < γ * y / lam := by
    apply div_lt_div_of_pos_right _ hl
    exact mul_lt_mul_of_pos_left hxy hg
  linarith

lemma rr_mul_ig (_hl : 0 < lam) (k : ℤ) (s y : ℝ) (γ : ℝ) :
    ((rr lam γ y : ℝ) : ℂ) * ig b lam k s y =
      (((γ / lam) * Real.exp (-b + lam / 2) : ℝ) : ℂ) * ig b lam k (s + 1) (y + 1) := by
  unfold ig
  rw [Ek_add_one]
  have h1 : y + 1 - (s + 1) = y - s := by ring
  rw [h1]
  have h2 : rr lam γ y * Fk b lam y = ((γ / lam) * Real.exp (-b + lam / 2)) * Fk b lam (y + 1) := by
    unfold rr Fk
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h3 : ((rr lam γ y : ℝ) : ℂ) * (((Fk b lam y * gk lam (y - s) : ℝ) : ℂ) * Ek k y) =
      (((rr lam γ y * Fk b lam y) * gk lam (y - s) : ℝ) : ℂ) * Ek k y := by
    push_cast; ring
  rw [h3, h2]
  push_cast; ring

/-- Pointwise closed form: `K_{σ,k}(w) = (γ/λ) e^{-b+λ/2} Ξ_k(σ_w + 1)` for `w ≥ 0`. -/
theorem Kk_eq (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {w : ℝ} (hw : 0 ≤ w) :
    Kk b lam γ σ k w =
      (((γ / lam) * Real.exp (-b + lam / 2) : ℝ) : ℂ) * Xi b lam k (sigA lam γ σ w + 1) := by
  have hpt : ∀ y, Kc b lam γ σ k w y =
      (((γ / lam) * Real.exp (-b + lam / 2) : ℝ) : ℂ) * ig b lam k (sigA lam γ σ w + 1) (y + 1) := by
    intro y
    rw [← rr_mul_ig hl k _ y γ, ← ig_shift hl hg k σ y hw]
    unfold Kc
    push_cast; ring
  unfold Kk Xi
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun y => ig b lam k (sigA lam γ σ w + 1) y) 1]

lemma norm_deriv_Xi_eq (hl : 0 < lam) (k : ℤ) (s : ℝ) :
    ‖deriv (Xi b lam k) s‖ = lam * Real.exp (lam * s - b + lam / 2) * ‖Xi b lam k (s + 1)‖ := by
  rw [(hasDerivAt_Xi b lam hl k s).deriv, norm_mul, norm_neg, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `‖K_{σ,k}(w)‖ = |σ_w'| · ‖Ξ_k'(σ_w)‖` for `w ≥ 0`. -/
theorem norm_Kk_eq (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {w : ℝ} (hw : 0 ≤ w) :
    ‖Kk b lam γ σ k w‖ = |sigAd lam γ σ w| • ‖deriv (Xi b lam k) (sigA lam γ σ w)‖ := by
  rw [Kk_eq hl hg σ k hw, norm_deriv_Xi_eq hl, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have hE : 0 < Real.exp (lam * σ) + γ * w / lam := by positivity
  rw [abs_of_pos (by unfold sigAd; positivity)]
  have hx : Real.exp (lam * sigA lam γ σ w - b + lam / 2) =
      Real.exp (lam * sigA lam γ σ w) * Real.exp (-b + lam / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hx, exp_lam_sigA hl hg σ hw]
  unfold sigAd
  field_simp

/-- Change of variables: `∫_{w ≥ c} ‖K_{σ,k}‖ = ∫_{σ_w, w ≥ c} ‖Ξ_k'‖` (`c ≥ 0`). -/
theorem integral_norm_Kk_eq (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in Ici c, ‖Kk b lam γ σ k w‖ =
      ∫ s in sigA lam γ σ '' Ici c, ‖deriv (Xi b lam k) s‖ := by
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
    (fun w hw => (hasDerivAt_sigA hl hg σ (hc.trans hw)).hasDerivWithinAt)
    ((sigA_strictMonoOn hl hg σ).injOn.mono (Ici_subset_Ici.mpr hc))]
  exact setIntegral_congr_fun measurableSet_Ici fun w hw => norm_Kk_eq hl hg σ k (hc.trans hw)

lemma integrableOn_image_deriv (hl : 0 < lam) (hg : 0 < γ) (σ : ℝ) (k : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun s => ‖deriv (Xi b lam k) s‖) (sigA lam γ σ '' Ici c) := by
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
    (fun w hw => (hasDerivAt_sigA hl hg σ (hc.trans hw)).hasDerivWithinAt)
    ((sigA_strictMonoOn hl hg σ).injOn.mono (Ici_subset_Ici.mpr hc))]
  refine IntegrableOn.congr_fun (Integrable.norm (integrableOn_Kk (b := b) hl hg σ k hc))
    (fun w hw => ?_) measurableSet_Ici
  exact norm_Kk_eq hl hg σ k (hc.trans hw)

lemma exp_lam_sigStar (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ}
    (hpos : 0 < uc + (1 / rho - a1) * vmin) :
    Real.exp (lam * sigStar lam γ rho a1 uc vmin) = (γ / lam) * (uc + (1 / rho - a1) * vmin) := by
  unfold sigStar
  rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul, Real.exp_log]
  positivity

/-- `[σ*, ∞)` is the image of `[w_c(v_min), ∞)` under `w ↦ σ_w(v_min)`. -/
lemma Ici_sigStar_subset (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ} (hρ : 0 < rho)
    (hvmin : 0 < vmin) (hpos : 0 < uc + (1 / rho - a1) * vmin) :
    Ici (sigStar lam γ rho a1 uc vmin) ⊆
      sigA lam γ (sigV lam γ rho vmin) '' Ici (uc - a1 * vmin) := by
  intro s hs
  have hs' : sigStar lam γ rho a1 uc vmin ≤ s := hs
  have hE0 := exp_lam_sigV hl hg hρ hvmin
  have hes : (γ / lam) * (uc + (1 / rho - a1) * vmin) ≤ Real.exp (lam * s) := by
    rw [← exp_lam_sigStar hl hg hpos]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hl.le)
  refine ⟨(lam / γ) * (Real.exp (lam * s) - (γ / lam) * vmin / rho), ?_, ?_⟩
  · show uc - a1 * vmin ≤ (lam / γ) * (Real.exp (lam * s) - (γ / lam) * vmin / rho)
    have h1 : uc - a1 * vmin = (lam / γ) * ((γ / lam) * (uc + (1 / rho - a1) * vmin) -
        (γ / lam) * vmin / rho) := by
      field_simp; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · unfold sigA
    rw [hE0]
    have h2 : (γ / lam) * vmin / rho +
        γ * ((lam / γ) * (Real.exp (lam * s) - (γ / lam) * vmin / rho)) / lam =
        Real.exp (lam * s) := by
      field_simp; ring
    rw [h2, Real.log_exp, ← mul_assoc, one_div_mul_cancel hl.ne', one_mul]

/-- `‖Ξ_k'‖` is integrable on `[σ*, ∞)`. -/
theorem integrableOn_deriv_Xi (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ} (k : ℤ)
    (hρ : 0 < rho) (hvmin : 0 < vmin) (hpos : 0 < uc + (1 / rho - a1) * vmin)
    (hwc : 0 ≤ uc - a1 * vmin) :
    IntegrableOn (fun s => ‖deriv (Xi b lam k) s‖) (Ici (sigStar lam γ rho a1 uc vmin)) :=
  (integrableOn_image_deriv hl hg _ k hwc).mono_set (Ici_sigStar_subset hl hg hρ hvmin hpos)

/-- **Reduction for `P₁`** (any `k`): for every atom `v0 ∈ [v_min, u_c]`,
`∫_{w ≥ w_c(v0)} ‖K_{σ(v0),k}(w)‖ dw ≤ ∫_{σ ≥ σ*} ‖Ξ_k'(σ)‖ dσ`. -/
theorem P1_reduction (hl : 0 < lam) (hg : 0 < γ) {rho a1 uc vmin : ℝ} (k : ℤ) (hρ : 0 < rho)
    (hvmin : 0 < vmin) (ha1 : a1 ≤ 1 / rho) (ha10 : 0 ≤ a1) {v0 : ℝ} (hv : v0 ∈ Icc vmin uc)
    (hwc : 0 ≤ uc - a1 * v0) :
    ∫ w in Ici (uc - a1 * v0), ‖Kk b lam γ (sigV lam γ rho v0) k w‖ ≤
      ∫ s in Ici (sigStar lam γ rho a1 uc vmin), ‖deriv (Xi b lam k) s‖ := by
  have hpos : 0 < uc + (1 / rho - a1) * vmin := by
    have : 0 < uc := lt_of_lt_of_le hvmin (hv.1.trans hv.2)
    have : 0 ≤ (1 / rho - a1) * vmin := mul_nonneg (by linarith) hvmin.le
    linarith
  have hwcm : 0 ≤ uc - a1 * vmin := by
    have : a1 * vmin ≤ a1 * v0 := mul_le_mul_of_nonneg_left hv.1 ha10
    linarith
  rw [integral_norm_Kk_eq hl hg _ k hwc]
  refine setIntegral_mono_set (integrableOn_deriv_Xi hl hg k hρ hvmin hpos hwcm)
    (Filter.Eventually.of_forall fun s => norm_nonneg _) ?_
  refine HasSubset.Subset.eventuallyLE ?_
  rintro s ⟨x, hx, rfl⟩
  exact sigStar_le hl hg hρ hvmin ha1 hv hx (hwc.trans hx)

end Erdos417.TailKS

#print axioms Erdos417.TailKS.shift
#print axioms Erdos417.TailKS.tail_identity
#print axioms Erdos417.TailKS.integrableOn_Kk
#print axioms Erdos417.TailKS.hT_of_sup
#print axioms Erdos417.TailKS.tl_k1_kernels
#print axioms Erdos417.TailKS.X0_reduction
#print axioms Erdos417.TailKS.Kk_eq
#print axioms Erdos417.TailKS.integral_norm_Kk_eq
#print axioms Erdos417.TailKS.integrableOn_deriv_Xi
#print axioms Erdos417.TailKS.P1_reduction
