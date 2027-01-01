import Erdos417.LemmaAFF

/-!
# Lemma CAP (EV-9D9, D/EV9D9/NOTES.md sec. 3(a)) and the R2.3 midpoint form, on `I6Data`
(R1-J5, round 5, 26 Dec 2026)

**CAP absorption.** If the cap part of the deep-collision term is atom-uniform, i.e. it is
`-r̄ Σ_a (f_a − ρ) x^k_a` (cap rate `r̄` on every atom, `x⁰_a = w_a`, `x¹_a = z_a`), then it is
absorbed EXACTLY into `γ_k`: `γ_k' = (1 + γ_k)(1 − r̄) − 1`, and every other part of the bracket
(`δ`'s, parity terms, the rest of the tail) is divided by `1 − r̄`. This is `capAbsorb`.
* `capAbsorb_g1`: Lean's rotated `γ₁` (`g1 = (1+γ₁)ω − 1`) obeys the same rule.
* `capAbsorb_t0`, `capAbsorb_t1`: new tail `= (old tail + r̄·main(ρ)) / (1 − r̄)` (identities).
* `cap_absorb_k0`, `cap_absorb_k1`: if the true coefficient is `(1+γ_k)[main + E − Par − cap + τ]`
  with the uniform cap, the new tail is exactly `τ/(1 − r̄)`; `cap_tail_bound`: `≤ T/(1 − U)` if
  `‖τ‖ ≤ T`, `r̄ ≤ U < 1`. `cap_i6RepA`: `I6RepA` still holds (needs only `r̄ ≠ 1`).

**R2.3 midpoint form (upper bounds only).** Per-atom cap rates `0 ≤ c_a ≤ U` and per-atom transfers
`0 ≤ t_a ≤ U(1 − f_a)`. Absorb the midpoints `U/2` (cap) and `(U/2)(1 − f)` (transfer, affine, so
Lemma AFF rescales `D` by `1 − U/2`). The residual is at most
`(U/2) Σ_a (|f_a − ρ̂|‖ω⁻¹ z_a‖ + (1 − f_a)‖F_a‖)`, `F_a = ω⁻¹ z_a − κ w_a`
(`r23_residual`), and `≤ (U/2) L₁ Σ_a m_a (|f_a − ρ̂| + (1 − f_a))` when both kernels are
`≤ L₁ m_a` (`r23_residual_L1`). No lower bound and no comparison between atoms is used.
-/

namespace OAI.TotientAsymptotic.Erdos417F

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-! ## CAP absorption -/

/-- Absorb a uniform cap rate `r̄` into `γ₀, γ₁`; `δ`'s and parity terms divided by `1 − r̄`.
Atom masses, `f`, `ω`, `κ` and the claimed constants are unchanged. -/
noncomputable def capAbsorb (rb : ℝ) : I6Data ι :=
  { X with
    γ₀ := (1 + X.γ₀) * (1 - (rb : ℂ)) - 1
    γ₁ := (1 + X.γ₁) * (1 - (rb : ℂ)) - 1
    del0 := fun i => X.del0 i / (1 - (rb : ℂ))
    del1 := fun i => X.del1 i / (1 - (rb : ℂ))
    Par0 := fun ρ => X.Par0 ρ / (1 - (rb : ℂ))
    Par1 := fun ρ => X.Par1 ρ / (1 - (rb : ℂ)) }

variable (rb : ℝ)

theorem capAbsorb_γ₀ : (X.capAbsorb rb).γ₀ = (1 + X.γ₀) * (1 - (rb : ℂ)) - 1 := rfl
theorem capAbsorb_γ₁ : (X.capAbsorb rb).γ₁ = (1 + X.γ₁) * (1 - (rb : ℂ)) - 1 := rfl
@[simp] theorem capAbsorb_f (i : ι) : (X.capAbsorb rb).f i = X.f i := rfl
@[simp] theorem capAbsorb_w (i : ι) : (X.capAbsorb rb).w i = X.w i := rfl
@[simp] theorem capAbsorb_z (i : ι) : (X.capAbsorb rb).z i = X.z i := rfl
theorem capAbsorb_W : (X.capAbsorb rb).W = X.W := rfl
theorem capAbsorb_S1 : (X.capAbsorb rb).S1 = X.S1 := rfl
theorem capAbsorb_ω : (X.capAbsorb rb).ω = X.ω := rfl
theorem capAbsorb_κ : (X.capAbsorb rb).κ = X.κ := rfl
theorem capAbsorb_ρhat : (X.capAbsorb rb).ρhat = X.ρhat := rfl
theorem capAbsorb_D (ρ : ℝ) : (X.capAbsorb rb).D ρ = X.D ρ := rfl

/-- The rotated `γ₁` obeys the same rule: `g1' = (1 + g1)(1 − r̄) − 1`. -/
theorem capAbsorb_g1 : (X.capAbsorb rb).g1 = (1 + X.g1) * (1 - (rb : ℂ)) - 1 := by
  unfold g1; rw [capAbsorb_γ₁, capAbsorb_ω]; ring

theorem capAbsorb_E0 (ρ : ℝ) : (X.capAbsorb rb).E0 ρ = X.E0 ρ / (1 - (rb : ℂ)) := by
  unfold E0
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (((X.f i - ρ) * X.w i : ℝ) : ℂ) * (X.del0 i / (1 - (rb : ℂ))) = _
  ring

theorem capAbsorb_E1 (ρ : ℝ) : (X.capAbsorb rb).E1 ρ = X.E1 ρ / (1 - (rb : ℂ)) := by
  unfold E1
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((X.f i - ρ : ℝ) : ℂ) * X.z i * (X.del1 i / (1 - (rb : ℂ))) = _
  ring

theorem capAbsorb_Par1r (ρ : ℝ) : (X.capAbsorb rb).Par1r ρ = X.Par1r ρ / (1 - (rb : ℂ)) := by
  unfold Par1r
  show X.ω⁻¹ * (X.Par1 ρ / (1 - (rb : ℂ))) = _
  ring

theorem one_sub_rb_ne (hrb : rb ≠ 1) : (1 - (rb : ℂ)) ≠ 0 := by
  intro h; apply hrb; exact_mod_cast (sub_eq_zero.mp h).symm

/-- `γ₀' ≠ −1` needs only `γ₀ ≠ −1` and `r̄ ≠ 1` (e.g. `r̄ ≤ U < 1`). -/
theorem cap_γ₀_ne (hγ0 : X.γ₀ ≠ -1) (hrb : rb ≠ 1) : (X.capAbsorb rb).γ₀ ≠ -1 := by
  rw [capAbsorb_γ₀]
  intro h
  have h1 : (1 + X.γ₀) * (1 - (rb : ℂ)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hγ0 (by linear_combination h2)
  · exact one_sub_rb_ne rb hrb h2

theorem cap_γ₁_ne (hg1 : (1 + X.γ₁) * X.ω ≠ 0) (hrb : rb ≠ 1) :
    (1 + (X.capAbsorb rb).γ₁) * (X.capAbsorb rb).ω ≠ 0 := by
  rw [capAbsorb_γ₁, capAbsorb_ω]
  have : (1 + ((1 + X.γ₁) * (1 - (rb : ℂ)) - 1)) * X.ω = ((1 + X.γ₁) * X.ω) * (1 - (rb : ℂ)) := by
    ring
  rw [this]
  exact mul_ne_zero hg1 (one_sub_rb_ne rb hrb)

/-- `I6RepA` still holds after the absorption. -/
theorem cap_i6RepA (hγ0 : X.γ₀ ≠ -1) (hg1 : (1 + X.γ₁) * X.ω ≠ 0) (hrb : rb ≠ 1)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) : (X.capAbsorb rb).toTestData.I6RepA :=
  (X.capAbsorb rb).i6RepA_of_data (X.cap_γ₀_ne rb hγ0 hrb) (X.cap_γ₁_ne rb hg1 hrb) hrot

/-- Tail identity, `k = 0`: `t₀' = (t₀ + r̄ W(ρ̂ − ρ)) / (1 − r̄)`. -/
theorem capAbsorb_t0 (hγ0 : X.γ₀ ≠ -1) (hrb : rb ≠ 1) (ρ : ℝ) :
    (X.capAbsorb rb).t0 ρ
      = (X.t0 ρ + (rb : ℂ) * ((X.W : ℂ) * ((X.ρhat : ℂ) - ρ))) / (1 - (rb : ℂ)) := by
  have h1 : (1 + X.γ₀) ≠ 0 := fun h => hγ0 (by linear_combination h)
  have h2 := one_sub_rb_ne rb hrb
  unfold t0
  rw [capAbsorb_E0, capAbsorb_γ₀, capAbsorb_W, capAbsorb_ρhat]
  show (fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0) / (1 + ((1 + X.γ₀) * (1 - (rb : ℂ)) - 1)) -
      (X.W * (X.ρhat - ρ) + X.E0 ρ / (1 - (rb : ℂ)) - X.Par0 ρ / (1 - (rb : ℂ))) = _
  have h3 : (1 + ((1 + X.γ₀) * (1 - (rb : ℂ)) - 1)) = (1 + X.γ₀) * (1 - (rb : ℂ)) := by ring
  rw [h3]
  field_simp
  ring

/-- Tail identity, `k = 1`: `t₁' = (t₁ + r̄ D(ρ)) / (1 − r̄)`. -/
theorem capAbsorb_t1 (hg1 : (1 + X.γ₁) * X.ω ≠ 0) (hrb : rb ≠ 1) (ρ : ℝ) :
    (X.capAbsorb rb).t1 ρ = (X.t1 ρ + (rb : ℂ) * X.D ρ) / (1 - (rb : ℂ)) := by
  have h1 : (1 + X.g1) ≠ 0 := by
    unfold g1; intro h; apply hg1; linear_combination h
  have h2 := one_sub_rb_ne rb hrb
  unfold t1
  rw [capAbsorb_E1, capAbsorb_Par1r, capAbsorb_g1, capAbsorb_D]
  have h3 : (1 + ((1 + X.g1) * (1 - (rb : ℂ)) - 1)) = (1 + X.g1) * (1 - (rb : ℂ)) := by ring
  rw [h3]
  field_simp
  ring

/-- A uniform cap (rate `r̄` on every atom), `k = 0`: `Σ (f_a − ρ)(r̄ w_a) = r̄ W (ρ̂ − ρ)`. -/
theorem cap_uniform_k0 (hW : X.W ≠ 0) (ρ : ℝ) :
    ∑ i, (X.f i - ρ) * (rb * X.w i) = rb * (X.W * (X.ρhat - ρ)) := by
  have hs : ∑ i, (X.f i - ρ) * (rb * X.w i) = rb * (∑ i, X.f i * X.w i - ρ * X.W) := by
    unfold W
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hs]; unfold ρhat; field_simp

/-- A uniform cap, `k = 1` (rotated): `ω⁻¹ Σ (f_a − ρ)(r̄ z_a) = r̄ D(ρ)`. No hypothesis. -/
theorem cap_uniform_k1 (ρ : ℝ) :
    X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * ((rb : ℂ) * X.z i) = (rb : ℂ) * X.D ρ := by
  unfold D
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **CAP absorption, `k = 0`.** If the true coefficient is
`(1+γ₀)[W(ρ̂−ρ) + E₀ − Par₀ − Σ(f_a−ρ) r̄ w_a + τ]`, the absorbed data have tail exactly `τ/(1−r̄)`. -/
theorem cap_absorb_k0 (hγ0 : X.γ₀ ≠ -1) (hrb : rb ≠ 1) (hW : X.W ≠ 0) (ρ : ℝ) (τ : ℂ)
    (hc : fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0
      = (1 + X.γ₀) * ((X.W : ℂ) * ((X.ρhat : ℂ) - ρ) + X.E0 ρ - X.Par0 ρ
          - ((∑ i, (X.f i - ρ) * (rb * X.w i) : ℝ) : ℂ) + τ)) :
    (X.capAbsorb rb).t0 ρ = τ / (1 - (rb : ℂ)) := by
  have h1 : (1 + X.γ₀) ≠ 0 := fun h => hγ0 (by linear_combination h)
  rw [X.capAbsorb_t0 rb hγ0 hrb ρ]
  congr 1
  unfold t0
  rw [hc, X.cap_uniform_k0 rb hW ρ]
  field_simp
  push_cast
  ring

/-- **CAP absorption, `k = 1`.** If the true coefficient is
`(1+g1)[D(ρ) + E₁ − Par₁ − ω⁻¹Σ(f_a−ρ) r̄ z_a + τ]`, the absorbed data have tail exactly `τ/(1−r̄)`. -/
theorem cap_absorb_k1 (hg1 : (1 + X.γ₁) * X.ω ≠ 0) (hrb : rb ≠ 1) (ρ : ℝ) (τ : ℂ)
    (hc : fourierCoeff P0A 1 - ρ * fourierCoeff P1A 1
      = (1 + X.g1) * (X.D ρ + X.E1 ρ - X.Par1r ρ
          - X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * ((rb : ℂ) * X.z i) + τ)) :
    (X.capAbsorb rb).t1 ρ = τ / (1 - (rb : ℂ)) := by
  have h1 : (1 + X.g1) ≠ 0 := by
    unfold g1; intro h; apply hg1; linear_combination h
  rw [X.capAbsorb_t1 rb hg1 hrb ρ]
  congr 1
  unfold t1
  rw [hc, X.cap_uniform_k1 rb ρ]
  field_simp
  ring

/-- The rest is divided by `1 − r̄ ≥ 1 − U`: `‖τ/(1−r̄)‖ ≤ T/(1−U)` if `‖τ‖ ≤ T`, `r̄ ≤ U < 1`. -/
theorem cap_tail_bound (U T : ℝ) (τ : ℂ) (hrbU : rb ≤ U) (hU : U < 1) (hτ : ‖τ‖ ≤ T) :
    ‖τ / (1 - (rb : ℂ))‖ ≤ T / (1 - U) := by
  have hpos : 0 < 1 - rb := by linarith
  have hpos' : 0 < 1 - U := by linarith
  have hT : 0 ≤ T := (norm_nonneg _).trans hτ
  rw [norm_div, show (1 - (rb : ℂ)) = ((1 - rb : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos]
  calc ‖τ‖ / (1 - rb) ≤ T / (1 - rb) := by gcongr
    _ ≤ T / (1 - U) := by gcongr

/-! ## R2.3 midpoint form -/

/-- Per-atom transfer `f_a ↦ f_a + t_a` (atom masses, `ω`, `κ` unchanged). `transfer r g` is the
case `t_a = r g(f_a)` (`transfer_eq_transferV`). -/
def transferV (t : ι → ℝ) : I6Data ι := { X with f := fun i => X.f i + t i }

theorem transfer_eq_transferV (r : ℝ) (g : ℝ → ℝ) :
    X.transfer r g = X.transferV (fun i => r * g (X.f i)) := rfl

/-- Split for per-atom transfers: `D'(ρ̂') = (1 + c₁) D(ρ̂) + Σ (t_a − c₀ − c₁ f_a) F_a`. -/
theorem transferV_D_split (t : ι → ℝ) (hW : X.W ≠ 0) (hω : X.ω ≠ 0)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) (c0 c1 : ℝ) :
    (X.transferV t).D (X.transferV t).ρhat
      = ((1 + c1 : ℝ) : ℂ) * X.D X.ρhat
        + ∑ i, ((t i - c0 - c1 * X.f i : ℝ) : ℂ) * (X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)) := by
  set n : ι → ℝ := fun i => t i - c0 - c1 * X.f i with hn
  set Gn : ℝ := ∑ i, n i * X.w i with hGn
  have hf : ∀ i, (X.transferV t).f i = X.f i + t i := fun i => rfl
  have hw : ∀ i, (X.transferV t).w i = X.w i := fun i => rfl
  have hz : ∀ i, (X.transferV t).z i = X.z i := fun i => rfl
  have hrh : (X.transferV t).ρhat = X.ρhat + (c0 + c1 * X.ρhat) + Gn / X.W := by
    have hs : ∑ i, (X.transferV t).f i * (X.transferV t).w i
        = (1 + c1) * ∑ i, X.f i * X.w i + c0 * X.W + Gn := by
      simp only [hf, hw]
      unfold W
      rw [hGn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [hn]; ring
    have hW' : (X.transferV t).W = X.W := rfl
    unfold ρhat; rw [hs, hW']; field_simp; ring
  have hpt : ∀ i, (X.transferV t).f i - (X.transferV t).ρhat
      = (1 + c1) * (X.f i - X.ρhat) + (n i - Gn / X.W) := by
    intro i; rw [hrh, hf]; simp only [hn]; ring
  have hsum : ∑ i, (((X.transferV t).f i - (X.transferV t).ρhat : ℝ) : ℂ) * X.z i
      = ((1 + c1 : ℝ) : ℂ) * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * X.z i
        + ∑ i, (n i : ℂ) * X.z i - ((Gn / X.W : ℝ) : ℂ) * X.S1 := by
    unfold S1
    simp only [hpt]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  have hGnC : ((Gn : ℝ) : ℂ) = ∑ i, ((n i * X.w i : ℝ) : ℂ) := by rw [hGn]; push_cast; rfl
  have hWC : ((X.W : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW
  unfold D
  rw [show (X.transferV t).ω = X.ω from rfl]
  simp only [hz]
  rw [hsum, hrot]
  have hrhs : ∑ i, ((t i - c0 - c1 * X.f i : ℝ) : ℂ) *
        (X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ))
      = X.ω⁻¹ * ∑ i, (n i : ℂ) * X.z i - (X.κ : ℂ) * (Gn : ℂ) := by
    rw [hGnC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; simp only [hn]; push_cast; ring
  rw [hrhs]
  push_cast
  field_simp
  ring

/-- Midpoint bound for one atom: `0 ≤ t ≤ 2m` gives `|t − m| ≤ m`. -/
theorem abs_sub_mid_le {t m : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * m) : |t - m| ≤ m := by
  rw [abs_le]; constructor <;> linarith

/-- **Cap midpoint, `k = 1`.** Rates `0 ≤ c_a ≤ U`: the cap part is `(U/2) D(ρ)` (absorbed into
`γ₁` by `capAbsorb (U/2)`) plus a residual of norm `≤ (U/2) Σ |f_a − ρ| ‖ω⁻¹ z_a‖`. -/
theorem cap_mid_k1 (U : ℝ) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hcU : ∀ i, c i ≤ U) (ρ : ℝ) :
    X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * ((c i : ℂ) * X.z i)
        = ((U / 2 : ℝ) : ℂ) * X.D ρ
          + X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * (((c i - U / 2 : ℝ) : ℂ) * X.z i) ∧
      ‖X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * (((c i - U / 2 : ℝ) : ℂ) * X.z i)‖
        ≤ U / 2 * ∑ i, |X.f i - ρ| * ‖X.ω⁻¹ * X.z i‖ := by
  constructor
  · unfold D
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hm : |c i - U / 2| ≤ U / 2 := abs_sub_mid_le (hc0 i) (by linarith [hcU i])
    have heq : X.ω⁻¹ * (((X.f i - ρ : ℝ) : ℂ) * (((c i - U / 2 : ℝ) : ℂ) * X.z i))
        = (((X.f i - ρ) * (c i - U / 2) : ℝ) : ℂ) * (X.ω⁻¹ * X.z i) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_left hm (abs_nonneg (X.f i - ρ))
    calc |X.f i - ρ| * |c i - U / 2| * ‖X.ω⁻¹ * X.z i‖
        ≤ |X.f i - ρ| * (U / 2) * ‖X.ω⁻¹ * X.z i‖ := by gcongr
      _ = U / 2 * (|X.f i - ρ| * ‖X.ω⁻¹ * X.z i‖) := by ring

/-- **Transfer midpoint.** Transfers `0 ≤ t_a ≤ U(1 − f_a)`: `D'(ρ̂') = (1 − U/2) D(ρ̂) + R` with
`‖R‖ ≤ (U/2) Σ (1 − f_a) ‖F_a‖` (Lemma AFF with `c₀ = U/2`, `c₁ = −U/2`, plus the split). -/
theorem transfer_mid (U : ℝ) (t : ι → ℝ) (ht0 : ∀ i, 0 ≤ t i) (htU : ∀ i, t i ≤ U * (1 - X.f i))
    (hW : X.W ≠ 0) (hω : X.ω ≠ 0) (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) :
    ‖(X.transferV t).D (X.transferV t).ρhat - ((1 - U / 2 : ℝ) : ℂ) * X.D X.ρhat‖
      ≤ U / 2 * ∑ i, (1 - X.f i) * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖ := by
  rw [X.transferV_D_split t hW hω hrot (U / 2) (-(U / 2)),
    show (1 + -(U / 2) : ℝ) = 1 - U / 2 by ring, add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hm : |t i - U / 2 * (1 - X.f i)| ≤ U / 2 * (1 - X.f i) :=
    abs_sub_mid_le (ht0 i) (by linarith [htU i])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show t i - U / 2 - -(U / 2) * X.f i = t i - U / 2 * (1 - X.f i) by ring]
  calc |t i - U / 2 * (1 - X.f i)| * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖
      ≤ U / 2 * (1 - X.f i) * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖ := by gcongr
    _ = U / 2 * ((1 - X.f i) * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖) := by ring

/-- **R2.3 residual (upper bounds only).** Cap rates `0 ≤ c_a ≤ U`, transfers `0 ≤ t_a ≤ U(1−f_a)`.
After the two midpoints are taken out (cap: `(U/2) D(ρ̂)`, transfer: `−(U/2) D(ρ̂)`),
`signal = (1 − U) D(ρ̂) + R` with
`‖R‖ ≤ (U/2) Σ_a (|f_a − ρ̂| ‖ω⁻¹ z_a‖ + (1 − f_a) ‖F_a‖)`. -/
theorem r23_residual (U : ℝ) (c t : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hcU : ∀ i, c i ≤ U)
    (ht0 : ∀ i, 0 ≤ t i) (htU : ∀ i, t i ≤ U * (1 - X.f i))
    (hW : X.W ≠ 0) (hω : X.ω ≠ 0) (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) :
    ‖((X.transferV t).D (X.transferV t).ρhat
        - X.ω⁻¹ * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * ((c i : ℂ) * X.z i))
        - ((1 - U : ℝ) : ℂ) * X.D X.ρhat‖
      ≤ U / 2 * ∑ i, (|X.f i - X.ρhat| * ‖X.ω⁻¹ * X.z i‖
          + (1 - X.f i) * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖) := by
  obtain ⟨hcap, hcapb⟩ := X.cap_mid_k1 U c hc0 hcU X.ρhat
  have htr := X.transfer_mid U t ht0 htU hW hω hrot
  set Rc := X.ω⁻¹ * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * (((c i - U / 2 : ℝ) : ℂ) * X.z i)
  have hsplit : ((X.transferV t).D (X.transferV t).ρhat
        - X.ω⁻¹ * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * ((c i : ℂ) * X.z i))
        - ((1 - U : ℝ) : ℂ) * X.D X.ρhat
      = ((X.transferV t).D (X.transferV t).ρhat - ((1 - U / 2 : ℝ) : ℂ) * X.D X.ρhat) - Rc := by
    rw [hcap]; push_cast; ring
  rw [hsplit, Finset.sum_add_distrib, mul_add]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **R2.3 with a common kernel scale `L₁`:** if `‖ω⁻¹ z_a‖ ≤ L₁ m_a`, `‖F_a‖ ≤ L₁ m_a`,
`f_a ≤ 1`, `U ≥ 0`, the residual is `≤ (U/2) L₁ Σ m_a (|f_a − ρ̂| + (1 − f_a))`, i.e. EV-9D9's
`(U/2)(E|f − ρ̂| + E(1 − f)) L₁` with `E` the `m`-weighted sum. -/
theorem r23_residual_L1 (U L1 : ℝ) (m c t : ι → ℝ) (hU : 0 ≤ U) (hf1 : ∀ i, X.f i ≤ 1)
    (hz : ∀ i, ‖X.ω⁻¹ * X.z i‖ ≤ L1 * m i)
    (hF : ∀ i, ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖ ≤ L1 * m i)
    (hc0 : ∀ i, 0 ≤ c i) (hcU : ∀ i, c i ≤ U)
    (ht0 : ∀ i, 0 ≤ t i) (htU : ∀ i, t i ≤ U * (1 - X.f i))
    (hW : X.W ≠ 0) (hω : X.ω ≠ 0) (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) :
    ‖((X.transferV t).D (X.transferV t).ρhat
        - X.ω⁻¹ * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * ((c i : ℂ) * X.z i))
        - ((1 - U : ℝ) : ℂ) * X.D X.ρhat‖
      ≤ U / 2 * L1 * ∑ i, m i * (|X.f i - X.ρhat| + (1 - X.f i)) := by
  refine (X.r23_residual U c t hc0 hcU ht0 htU hW hω hrot).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ 1 - X.f i := by linarith [hf1 i]
  calc |X.f i - X.ρhat| * ‖X.ω⁻¹ * X.z i‖ + (1 - X.f i) * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖
      ≤ |X.f i - X.ρhat| * (L1 * m i) + (1 - X.f i) * (L1 * m i) := by
        gcongr
        · exact hz i
        · exact hF i
    _ = L1 * (m i * (|X.f i - X.ρhat| + (1 - X.f i))) := by ring

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.capAbsorb_g1
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_γ₀_ne
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_γ₁_ne
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_i6RepA
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.capAbsorb_t0
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.capAbsorb_t1
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_uniform_k0
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_uniform_k1
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_absorb_k0
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_absorb_k1
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_tail_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transferV_D_split
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.cap_mid_k1
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transfer_mid
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.r23_residual
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.r23_residual_L1
