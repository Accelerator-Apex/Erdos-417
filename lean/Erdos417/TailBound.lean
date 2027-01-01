import Erdos417.CertI8Z

/-!
# Tail bounds into Lean (agent D-O, 25 Dec 2026) — part 1: Lemma TL′ and the numeric T₀, T₁

The atoms `v ∈ V_Z`, `v > B` omitted by the nominal contribute `t_k(ρ) = Σ_v (1/v)(f_v − ρ) y_{v,k}`,
`y_{v,k} = ∫_{w ≥ w_c} K_{v,k}(w) (1 − q_v(w)) dw`.

* `tl_finite`, `tl_tsum` (PROVED): Lemma TL′ in abstract form: `f_v ∈ [0,1]`, `‖y_v‖ ≤ H`, omitted
  mass `≤ r` (on every finite subfamily) give `‖t(ρ)‖ ≤ r H` for every `ρ ∈ [0,1]`.
* `tl_k1` (PROVED): the `k = 1` split `y = u − e`, `‖u‖ ≤ Ŝ₁` (monotone HL deletion, "Fact M",
  a named hypothesis on each atom) and `‖e‖ ≤ δ P₁` (HL_∪⁺ deviation) give `‖t₁(ρ)‖ ≤ r (Ŝ₁ + δ P₁)`.
* `T_eq_h16`, `T_eq_h12` (norm_num): with `r = R_3500(10^13) ≤ 0.0024900` and the kernel constants of
  `DO_I6/T_corr.json`, `T₀ = s r X₀` and `T₁ = s r (Ŝ₁ + δ P₁)` (soft-wall factor `s`) are EXACTLY
  `CertI8Z`'s `cT0`, `cT1`.

Inputs outside Lean: `r` (Lemma BC computation, `DO_I6/GAPS6.md` Step 2(iii)); `X₀, Ŝ₁, P₁`
(floating point, 1% inflation, reproduced by 0-0-0); Fact M in continuum form; HL_∪⁺ for tail families.
-/

namespace Erdos417.Tail

open Finset

/-- `|f − ρ| ≤ 1` for `f, ρ ∈ [0,1]`. -/
theorem abs_sub_le_one {f ρ : ℝ} (hf : f ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    |f - ρ| ≤ 1 := by
  obtain ⟨hf0, hf1⟩ := hf; obtain ⟨hρ0, hρ1⟩ := hρ
  rw [abs_le]; constructor <;> linarith

theorem term_le {a f ρ H : ℝ} {y : ℂ} (ha : 0 ≤ a) (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hy : ‖y‖ ≤ H) :
    ‖((a * (f - ρ) : ℝ) : ℂ) * y‖ ≤ a * H := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  have h1 := abs_sub_le_one hf hρ
  calc a * |f - ρ| * ‖y‖ ≤ a * 1 * H := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 ha) hy (norm_nonneg _)
        exact mul_nonneg ha zero_le_one
    _ = a * H := by ring

/-- **Lemma TL′, finite form.** -/
theorem tl_finite {ι : Type*} (s : Finset ι) (a f : ι → ℝ) (y : ι → ℂ) (H r ρ : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ H)
    (hH : 0 ≤ H) (hmass : ∑ i ∈ s, a i ≤ r) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑ i ∈ s, ((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ ≤ r * H := by
  calc ‖∑ i ∈ s, ((a i * (f i - ρ) : ℝ) : ℂ) * y i‖
      ≤ ∑ i ∈ s, ‖((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, a i * H := Finset.sum_le_sum fun i hi => term_le (ha i hi) (hf i hi) hρ (hy i hi)
    _ = (∑ i ∈ s, a i) * H := by rw [Finset.sum_mul]
    _ ≤ r * H := mul_le_mul_of_nonneg_right hmass hH

/-- **Lemma TL′, `tsum` form** (mass bound on every finite subfamily, as Lemma BC gives it). -/
theorem tl_tsum {ι : Type*} (a f : ι → ℝ) (y : ι → ℂ) (H r ρ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, ‖y i‖ ≤ H) (hH : 0 ≤ H)
    (hsum : Summable a) (hmass : ∀ s : Finset ι, ∑ i ∈ s, a i ≤ r) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑' i, ((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ ≤ r * H := by
  have hb : ∀ i, ‖((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ ≤ a i * H :=
    fun i => term_le (ha i) (hf i) hρ (hy i)
  have hsH : Summable fun i => a i * H := hsum.mul_right H
  have hsn : Summable fun i => ‖((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsH
  have htr : ∑' i, a i ≤ r := hsum.tsum_le_of_sum_le hmass
  calc ‖∑' i, ((a i * (f i - ρ) : ℝ) : ℂ) * y i‖
      ≤ ∑' i, ‖((a i * (f i - ρ) : ℝ) : ℂ) * y i‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i, a i * H := hsn.tsum_le_tsum hb hsH
    _ = (∑' i, a i) * H := tsum_mul_right
    _ ≤ r * H := mul_le_mul_of_nonneg_right htr hH

/-- **The `k = 1` split** `y = u − e`: `‖u‖ ≤ Ŝ₁` (Fact M, named hypothesis), `‖e‖ ≤ δ P₁` (HL_∪⁺). -/
theorem tl_k1 {ι : Type*} (a f : ι → ℝ) (u e : ι → ℂ) (S1 P1 δ r ρ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ i, ‖u i‖ ≤ S1)
    (he : ∀ i, ‖e i‖ ≤ δ * P1) (hS1 : 0 ≤ S1) (hδP : 0 ≤ δ * P1)
    (hsum : Summable a) (hmass : ∀ s : Finset ι, ∑ i ∈ s, a i ≤ r) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑' i, ((a i * (f i - ρ) : ℝ) : ℂ) * (u i - e i)‖ ≤ r * (S1 + δ * P1) :=
  tl_tsum a f (fun i => u i - e i) (S1 + δ * P1) r ρ ha hf
    (fun i => le_trans (norm_sub_le _ _) (add_le_add (hu i) (he i))) (add_nonneg hS1 hδP)
    hsum hmass hρ

/-! ## Numbers (`DO_I6/T_corr.json`, `DO_I6/I8_z3500.json`) -/

/-- `R_3500(10^13) ≤ 0.0024900` (Lemma BC chain). -/
def r3500 : ℚ := 249 / 100000
def X0 : ℚ := 8481 / 10000
def S1hat : ℚ := 299 / 250000000
def P1 : ℚ := 1789 / 100000000
def deltaT : ℚ := 1 / 20
/-- soft-wall factors `sup_σ |1 + R_{h0}|` (K = 1), rounded up -/
def sf16 : ℚ := 502737 / 500000
def sf12 : ℚ := 105179 / 100000
def T0of (s : ℚ) : ℚ := s * r3500 * X0
def T1of (s : ℚ) : ℚ := s * r3500 * (S1hat + deltaT * P1)

open OAI.TotientAsymptotic.Erdos417F.TestData in
theorem T_eq_h16 : T0of sf16 = Z3500_h16_s1.cT0 ∧ T1of sf16 = Z3500_h16_s1.cT1 := by
  unfold T0of T1of sf16 r3500 X0 S1hat deltaT P1 Z3500_h16_s1.cT0 Z3500_h16_s1.cT1
  constructor <;> norm_num

open OAI.TotientAsymptotic.Erdos417F.TestData in
theorem T_eq_h12 : T0of sf12 = Z3500_h12_s1.cT0 ∧ T1of sf12 = Z3500_h12_s1.cT1 := by
  unfold T0of T1of sf12 r3500 X0 S1hat deltaT P1 Z3500_h12_s1.cT0 Z3500_h12_s1.cT1
  constructor <;> norm_num

end Erdos417.Tail

#print axioms Erdos417.Tail.tl_finite
#print axioms Erdos417.Tail.tl_tsum
#print axioms Erdos417.Tail.tl_k1
#print axioms Erdos417.Tail.T_eq_h16
#print axioms Erdos417.Tail.T_eq_h12
