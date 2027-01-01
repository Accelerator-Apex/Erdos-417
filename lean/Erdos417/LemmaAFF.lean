import Erdos417.I6Structure
import Erdos417.CertI8Room

/-!
# Lemma AFF (EV-9D9, D/EV9D9/NOTES.md R2.1), formalised on `I6Data` (R1-J5, round 4, 25 Dec 2026)

Paper statement: the collision transfer acts only in the `f₀` channel and adds `r·G_k`,
`G_k = Σ_a x^k_a g(f_a)`, to the `f`-weighted atom sums (`Wf = Σ f_a w_a`, `Zf = Σ f_a z_a`), over the
same net atom masses `w_a, z_a` whose totals are `W`, `S₁`. Equivalently the atom values move
`f_a ↦ f_a + r g(f_a)` with `w_a, z_a` (hence `W, S₁, ω, κ`) unchanged: this is `I6Data.transfer`.

* `transfer_Wf`, `transfer_Zf`: the transfer adds exactly `r G₀`, `r G₁` (the paper form).
* `aff_rhohat`: `ρ̂' = ρ̂ + r(c₀ + c₁ρ̂)` if `g x = c₀ + c₁x` (needs `W ≠ 0`).
* `aff_D_gen`: `D'(r c₀ + (1+r c₁)ρ) = (1 + r c₁) D(ρ)` for every `ρ` (no hypothesis).
* `aff_D` (**Lemma AFF**): `D'(ρ̂') = (1 + r c₁) D(ρ̂)` exactly.
* `transfer_D_split`: for ANY `g` and any `c₀, c₁`, with `g_nl = g − c₀ − c₁x`, `S₁ = ωκW`, `ω ≠ 0`, `W ≠ 0`:
  `D'(ρ̂') = (1 + r c₁) D(ρ̂) + r Σ_a g_nl(f_a)(ω⁻¹ z_a − κ w_a)`, and `transfer_D_nl_bound` bounds the
  last term by `|r| Σ |g_nl(f_a)| ‖ω⁻¹ z_a − κ w_a‖` (EV-9D9's `F_a`).
* `i8_room_d100_aff`, `i8_room_d200_aff`: I8 for a `TestData` whose signal is `(1 + r c₁)·D₀` with
  `cNormD ≤ ‖D₀‖`, when the room absorbs the extra `r|c₁|·cNormD` (with `r|c₁| ≤ 1`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

/-- The data after the transfer `f_a ↦ f_a + r g(f_a)`; every other field (atom masses, `ω`, `κ`,
`γ_k`, `δ`'s, parity terms, constants) is unchanged. -/
def transfer (r : ℝ) (g : ℝ → ℝ) : I6Data ι := { X with f := fun i => X.f i + r * g (X.f i) }

variable (r : ℝ) (g : ℝ → ℝ)

@[simp] theorem transfer_f (i : ι) : (X.transfer r g).f i = X.f i + r * g (X.f i) := rfl
@[simp] theorem transfer_w (i : ι) : (X.transfer r g).w i = X.w i := rfl
@[simp] theorem transfer_z (i : ι) : (X.transfer r g).z i = X.z i := rfl
theorem transfer_W : (X.transfer r g).W = X.W := rfl
theorem transfer_S1 : (X.transfer r g).S1 = X.S1 := rfl
theorem transfer_ω : (X.transfer r g).ω = X.ω := rfl
theorem transfer_κ : (X.transfer r g).κ = X.κ := rfl

/-- Paper form, `k = 0`: `Wf' = Wf + r G₀`, `G₀ = Σ w_a g(f_a)`. -/
theorem transfer_Wf :
    ∑ i, (X.transfer r g).f i * (X.transfer r g).w i
      = ∑ i, X.f i * X.w i + r * ∑ i, X.w i * g (X.f i) := by
  simp only [transfer_f, transfer_w]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Paper form, `k = 1`: `Zf' = Zf + r G₁`, `G₁ = Σ z_a g(f_a)`. -/
theorem transfer_Zf :
    ∑ i, ((X.transfer r g).f i : ℂ) * (X.transfer r g).z i
      = ∑ i, (X.f i : ℂ) * X.z i + (r : ℂ) * ∑ i, X.z i * (g (X.f i) : ℂ) := by
  simp only [transfer_f, transfer_z]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring

/-- Affine `g`: `ρ̂' = ρ̂ + r (c₀ + c₁ ρ̂)`. -/
theorem aff_rhohat (hW : X.W ≠ 0) (c0 c1 : ℝ) (hg : ∀ x, g x = c0 + c1 * x) :
    (X.transfer r g).ρhat = X.ρhat + r * (c0 + c1 * X.ρhat) := by
  have hs : ∑ i, (X.transfer r g).f i * (X.transfer r g).w i
      = (1 + r * c1) * ∑ i, X.f i * X.w i + r * c0 * X.W := by
    simp only [transfer_f, transfer_w, hg]
    unfold W
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hW' : (X.transfer r g).W = X.W := rfl
  unfold ρhat
  rw [hs, hW']
  field_simp
  ring

/-- Affine `g`, every `ρ`: `D'(r c₀ + (1 + r c₁) ρ) = (1 + r c₁) D(ρ)`. No hypothesis. -/
theorem aff_D_gen (c0 c1 : ℝ) (hg : ∀ x, g x = c0 + c1 * x) (ρ : ℝ) :
    (X.transfer r g).D (r * c0 + (1 + r * c1) * ρ) = ((1 + r * c1 : ℝ) : ℂ) * X.D ρ := by
  unfold D
  simp only [transfer_f, transfer_z, hg, transfer_ω]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- **Lemma AFF.** Affine `g` (`g x = c₀ + c₁ x`), `W ≠ 0`: the transfer leaves `W, S₁, ω, κ`
unchanged and the `k = 1` signal becomes exactly `D'(ρ̂') = (1 + r c₁) D(ρ̂)`. -/
theorem aff_D (hW : X.W ≠ 0) (c0 c1 : ℝ) (hg : ∀ x, g x = c0 + c1 * x) :
    (X.transfer r g).W = X.W ∧ (X.transfer r g).S1 = X.S1 ∧ (X.transfer r g).ω = X.ω ∧
    (X.transfer r g).κ = X.κ ∧
    (X.transfer r g).ρhat = X.ρhat + r * (c0 + c1 * X.ρhat) ∧
    (X.transfer r g).D (X.transfer r g).ρhat = ((1 + r * c1 : ℝ) : ℂ) * X.D X.ρhat := by
  refine ⟨rfl, rfl, rfl, rfl, X.aff_rhohat r g hW c0 c1 hg, ?_⟩
  rw [X.aff_rhohat r g hW c0 c1 hg, ← X.aff_D_gen r g c0 c1 hg X.ρhat]
  congr 1; ring

/-- The same rescaling seen in `toTestData` (the object Theorem 1 / I8 use). -/
theorem aff_D_testData (hW : X.W ≠ 0) (c0 c1 : ℝ) (hg : ∀ x, g x = c0 + c1 * x) :
    (X.transfer r g).toTestData.D (X.transfer r g).toTestData.ρhat
      = ((1 + r * c1 : ℝ) : ℂ) * X.toTestData.D X.toTestData.ρhat :=
  (X.aff_D r g hW c0 c1 hg).2.2.2.2.2

/-- **Non-affine split.** Any `g`, any `c₀, c₁`; `g_nl x = g x − c₀ − c₁ x`. With `S₁ = ωκW`,
`ω ≠ 0`, `W ≠ 0`: `D'(ρ̂') = (1 + r c₁) D(ρ̂) + r Σ g_nl(f_a)(ω⁻¹ z_a − κ w_a)`. -/
theorem transfer_D_split (hW : X.W ≠ 0) (hω : X.ω ≠ 0)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) (c0 c1 : ℝ) :
    (X.transfer r g).D (X.transfer r g).ρhat
      = ((1 + r * c1 : ℝ) : ℂ) * X.D X.ρhat
        + (r : ℂ) * ∑ i, ((g (X.f i) - c0 - c1 * X.f i : ℝ) : ℂ) *
            (X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)) := by
  set n : ι → ℝ := fun i => g (X.f i) - c0 - c1 * X.f i with hn
  set Gn : ℝ := ∑ i, n i * X.w i with hGn
  have hrh : (X.transfer r g).ρhat = X.ρhat + r * (c0 + c1 * X.ρhat) + r * (Gn / X.W) := by
    have hs : ∑ i, (X.transfer r g).f i * (X.transfer r g).w i
        = (1 + r * c1) * ∑ i, X.f i * X.w i + r * c0 * X.W + r * Gn := by
      simp only [transfer_f, transfer_w]
      unfold W
      rw [hGn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [hn]; ring
    have hW' : (X.transfer r g).W = X.W := rfl
    unfold ρhat; rw [hs, hW']; field_simp; ring
  -- pointwise: f'_i − ρ̂' = (1 + r c₁)(f_i − ρ̂) + r (n_i − Gn/W)
  have hpt : ∀ i, (X.transfer r g).f i - (X.transfer r g).ρhat
      = (1 + r * c1) * (X.f i - X.ρhat) + r * (n i - Gn / X.W) := by
    intro i; rw [hrh, transfer_f]; simp only [hn]; ring
  have hsum : ∑ i, (((X.transfer r g).f i - (X.transfer r g).ρhat : ℝ) : ℂ) * X.z i
      = ((1 + r * c1 : ℝ) : ℂ) * ∑ i, ((X.f i - X.ρhat : ℝ) : ℂ) * X.z i
        + (r : ℂ) * ∑ i, (n i : ℂ) * X.z i - (r : ℂ) * ((Gn / X.W : ℝ) : ℂ) * X.S1 := by
    unfold S1
    simp only [hpt]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  have hGnC : ((Gn : ℝ) : ℂ) = ∑ i, ((n i * X.w i : ℝ) : ℂ) := by rw [hGn]; push_cast; rfl
  have hWC : ((X.W : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW
  unfold D
  rw [show (X.transfer r g).ω = X.ω from rfl]
  simp only [transfer_z]
  rw [hsum, hrot]
  have hrhs : ∑ i, ((g (X.f i) - c0 - c1 * X.f i : ℝ) : ℂ) *
        (X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ))
      = X.ω⁻¹ * ∑ i, (n i : ℂ) * X.z i - (X.κ : ℂ) * (Gn : ℂ) := by
    rw [hGnC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; simp only [hn]; push_cast; ring
  rw [hrhs]
  push_cast
  field_simp
  ring

/-- The non-affine term costs at most `|r| Σ |g_nl(f_a)| ‖ω⁻¹ z_a − κ w_a‖`. -/
theorem transfer_D_nl_bound (hW : X.W ≠ 0) (hω : X.ω ≠ 0)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) (c0 c1 : ℝ) :
    ‖(X.transfer r g).D (X.transfer r g).ρhat - ((1 + r * c1 : ℝ) : ℂ) * X.D X.ρhat‖
      ≤ |r| * ∑ i, |g (X.f i) - c0 - c1 * X.f i| * ‖X.ω⁻¹ * X.z i - ((X.κ * X.w i : ℝ) : ℂ)‖ := by
  rw [X.transfer_D_split r g hW hω hrot c0 c1, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

end I6Data

namespace TestData
namespace ExactWorst_h16
namespace Room

/-- `‖(1 + r c₁) D₀‖ ≥ (1 − r|c₁|) cNormD` once `cNormD ≤ ‖D₀‖`, `r ≥ 0`, `r|c₁| ≤ 1`. -/
theorem norm_rescaled_ge (D0 : ℂ) (r c1 : ℝ) (hr0 : 0 ≤ r) (hr : r * |c1| ≤ 1)
    (hD0 : (cNormD : ℝ) ≤ ‖D0‖) :
    (1 - r * |c1|) * (cNormD : ℝ) ≤ ‖((1 + r * c1 : ℝ) : ℂ) * D0‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 1 - r * |c1| ≤ |1 + r * c1| := by
    have : -(r * |c1|) ≤ r * c1 := by
      rw [neg_le]; calc -(r * c1) = r * (-c1) := by ring
        _ ≤ r * |c1| := mul_le_mul_of_nonneg_left (neg_le_abs c1) hr0
    calc 1 - r * |c1| ≤ 1 + r * c1 := by linarith
      _ ≤ |1 + r * c1| := le_abs_self _
  have hc : (0 : ℝ) ≤ cNormD := by
    have : (0 : ℚ) ≤ cNormD := by unfold cNormD; norm_num
    exact_mod_cast this
  calc (1 - r * |c1|) * (cNormD : ℝ) ≤ (1 - r * |c1|) * ‖D0‖ :=
        mul_le_mul_of_nonneg_left hD0 (by linarith)
    _ ≤ |1 + r * c1| * ‖D0‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **I8 after an affine rescaling, at any certified `δ`.** If the signal is `(1 + r c₁) D₀` with
`cNormD ≤ ‖D₀‖`, and the room `R` covers `Tc1 + r|c₁|·cNormD + S·Tc0`, I8 holds. -/
theorem i8_room_aff (d : TestData) (δ R S : ℚ) (hq : ArithOK δ R S) (D0 : ℂ) (r c1 : ℝ)
    (hr0 : 0 ≤ r) (hr : r * |c1| ≤ 1) (hDd : d.D d.ρhat = ((1 + r * c1 : ℝ) : ℂ) * D0)
    (hD0 : (cNormD : ℝ) ≤ ‖D0‖) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + r * |c1| * (cNormD : ℝ) + (S : ℝ) * Tc0 ≤ (R : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat δ : ℝ))
    (h4 : d.Advone ≤ (aAdvone δ : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat δ : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (aAdv0one δ : ℝ)) : d.I8 := by
  obtain ⟨hden, ha4, hS, hR⟩ := hq
  have hdenR : (0 : ℝ) < (cW : ℝ) - cB0Sw - aAdv0one δ := by exact_mod_cast hden
  have ha4R : (0 : ℝ) ≤ (aAdvone δ : ℝ) := by exact_mod_cast ha4
  have hSR : (cKappa : ℝ) + (aAdvone δ : ℝ) / ((cW : ℝ) - cB0Sw - aAdv0one δ) ≤ (S : ℝ) := by
    exact_mod_cast hS
  have hRR : (cStr1 : ℝ) + cStr0 + aAdvhat δ
      + (((cB0SA0 : ℝ) + aAdv0hat δ + cT0) / ((cW : ℝ) - cB0Sw - aAdv0one δ)) * aAdvone δ
      + cT1 + cKappa * cT0 + R < cNormD := by exact_mod_cast hR
  set N : ℝ := (1 - r * |c1|) * (cNormD : ℝ) with hN
  have hRR' : (cStr1 : ℝ) + cStr0 + aAdvhat δ
      + (((cB0SA0 : ℝ) + aAdv0hat δ + cT0) / ((cW : ℝ) - cB0Sw - aAdv0one δ)) * aAdvone δ
      + cT1 + cKappa * cT0 + ((R : ℝ) - r * |c1| * cNormD) < N := by rw [hN]; linarith
  have hfin := room_hfin (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) (aAdv0hat δ) cB0SA0 cB0Sw
    (aAdv0one δ) cT1 cKappa cT0 cW N Tc1 Tc0 ((R : ℝ) - r * |c1| * cNormD) S hTc0 hSR hRR'
    (by linarith)
  have hDN : N ≤ ‖d.D d.ρhat‖ := by rw [hDd]; exact norm_rescaled_ge D0 r c1 hr0 hr hD0
  exact i8_of_consts d (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) ((cT1 : ℝ) + Tc1) cKappa
    ((cT0 : ℝ) + Tc0) cB0SA0 (aAdv0hat δ) cW cB0Sw (aAdv0one δ) N h1 h2 h3 h4 ha4R h5 h6 h7
    hT0 hnum0 hBS hA0 hW hBw hA1 hdenR hDN hfin

/-- `δ = 1/100`: room `Tc1 + r|c₁| cNormD + 4.723e-7·Tc0 ≤ 2.377e-8`. -/
theorem i8_room_d100_aff (d : TestData) (D0 : ℂ) (r c1 : ℝ)
    (hr0 : 0 ≤ r) (hr : r * |c1| ≤ 1) (hDd : d.D d.ρhat = ((1 + r * c1 : ℝ) : ℂ) * D0)
    (hD0 : (cNormD : ℝ) ≤ ‖D0‖) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + r * |c1| * (cNormD : ℝ) + (4723 / 10000000000 : ℝ) * Tc0 ≤ 2377 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) : d.I8 :=
  i8_room_aff d (1/100) (2377 / 100000000000) (4723 / 10000000000) arith_d100 D0 r c1 hr0 hr hDd hD0
    Tc1 Tc0 hTc0 (by push_cast; linarith) h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1

/-- `δ = 1/200`: room `Tc1 + r|c₁| cNormD + 4.278e-7·Tc0 ≤ 3.310e-8`. -/
theorem i8_room_d200_aff (d : TestData) (D0 : ℂ) (r c1 : ℝ)
    (hr0 : 0 ≤ r) (hr : r * |c1| ≤ 1) (hDd : d.D d.ρhat = ((1 + r * c1 : ℝ) : ℂ) * D0)
    (hD0 : (cNormD : ℝ) ≤ ‖D0‖) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + r * |c1| * (cNormD : ℝ) + (4278 / 10000000000 : ℝ) * Tc0 ≤ 3310 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) : d.I8 :=
  i8_room_aff d (1/200) (3310 / 100000000000) (4278 / 10000000000) arith_d200 D0 r c1 hr0 hr hDd hD0
    Tc1 Tc0 hTc0 (by push_cast; linarith) h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1

end Room
end ExactWorst_h16
end TestData

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transfer_Wf
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transfer_Zf
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.aff_rhohat
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.aff_D_gen
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.aff_D
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.aff_D_testData
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transfer_D_split
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.transfer_D_nl_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.norm_rescaled_ge
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room_aff
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room_d100_aff
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room_d200_aff
