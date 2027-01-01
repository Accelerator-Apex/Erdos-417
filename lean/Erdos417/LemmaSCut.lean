import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Lemma S (THEOREM_HL §4), full measure form incl. the interval-cutting step (agent Chopper, 24 Dec 2026)

`LemmaSCore.lean` proved only the finite inequality left after cutting. Here the cutting itself is
formalised. Setting: `N`, `H` finite Borel measures on `ℝ`, `B = (a, b]` with `b − a ≥ δ > 0`.
Hypothesis HL_∪ on half-open intervals: `|N(I) − H(I)| ≤ ε H(I)` for every `I = (x, y] ⊆ (a, b]` with
`y − x ≥ δ`. `G : ℝ → ℂ` continuous with `‖G s − G t‖ ≤ M |s − t|` on `[a, b]` (e.g. `M = ‖G′‖_∞`). Then
`‖∫_a^b G dN − ∫_a^b G dH‖ ≤ ε ∫_a^b ‖G‖ dH + 4(1+ε) δ M H((a, b])`.
Proof as in THEOREM_HL: `n = ⌊(b−a)/δ⌋` equal pieces of length `h ∈ [δ, 2δ]`, `c_i` the right end.
No atomlessness of `H` and no `ε ≤ 1` are needed (pieces are half-open).
-/

namespace Erdos417LemmaSCut

open MeasureTheory Set intervalIntegral

variable {N H : Measure ℝ} [IsFiniteMeasure N] [IsFiniteMeasure H]

/-- One piece `(x, y]`, `y − x ≤ 2δ`, with `c = y`. -/
theorem piece_bound (G : ℝ → ℂ) (hG : Continuous G) (x y ε δ M : ℝ)
    (hxy : x ≤ y) (hd : y - x ≤ 2 * δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hLip : ∀ t ∈ Ioc x y, ‖G t - G y‖ ≤ M * (y - x))
    (hHL : |N.real (Ioc x y) - H.real (Ioc x y)| ≤ ε * H.real (Ioc x y)) :
    ‖(∫ t in Ioc x y, G t ∂N) - ∫ t in Ioc x y, G t ∂H‖ ≤
      ε * ∫ t in Ioc x y, ‖G t‖ ∂H + 4 * (1 + ε) * δ * M * H.real (Ioc x y) := by
  have hIm : MeasurableSet (Ioc x y) := measurableSet_Ioc
  have iN : IntegrableOn G (Ioc x y) N := (hG.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have iH : IntegrableOn G (Ioc x y) H := (hG.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have cN : IntegrableOn (fun _ : ℝ => G y) (Ioc x y) N := (integrable_const (G y)).integrableOn
  have cH : IntegrableOn (fun _ : ℝ => G y) (Ioc x y) H := (integrable_const (G y)).integrableOn
  have eN : ∫ t in Ioc x y, G t ∂N =
      (∫ t in Ioc x y, (G t - G y) ∂N) + N.real (Ioc x y) • G y := by
    rw [integral_sub iN cN, setIntegral_const, sub_add_cancel]
  have eH : ∫ t in Ioc x y, G t ∂H =
      (∫ t in Ioc x y, (G t - G y) ∂H) + H.real (Ioc x y) • G y := by
    rw [integral_sub iH cH, setIntegral_const, sub_add_cancel]
  have bN : ‖∫ t in Ioc x y, (G t - G y) ∂N‖ ≤ (M * (y - x)) * N.real (Ioc x y) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top N _) hLip
  have bH : ‖∫ t in Ioc x y, (G t - G y) ∂H‖ ≤ (M * (y - x)) * H.real (Ioc x y) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top H _) hLip
  have hJ : ‖G y‖ * H.real (Ioc x y) ≤
      (∫ t in Ioc x y, ‖G t‖ ∂H) + M * (y - x) * H.real (Ioc x y) := by
    have cH' : IntegrableOn (fun _ : ℝ => M * (y - x)) (Ioc x y) H :=
      (integrable_const _).integrableOn
    have cH'' : IntegrableOn (fun _ : ℝ => ‖G y‖) (Ioc x y) H := (integrable_const _).integrableOn
    have h1 : ∫ t in Ioc x y, ‖G y‖ ∂H ≤ ∫ t in Ioc x y, (‖G t‖ + M * (y - x)) ∂H := by
      refine setIntegral_mono_on cH'' (iH.norm.add cH') hIm fun t ht => ?_
      have h2 : ‖G y‖ ≤ ‖G t‖ + ‖G t - G y‖ := by
        calc ‖G y‖ = ‖G t - (G t - G y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖G t‖ + ‖G t - G y‖ := norm_sub_le _ _
      linarith [hLip t ht]
    rw [setIntegral_const, integral_add iH.norm cH', setIntegral_const] at h1
    rw [smul_eq_mul, smul_eq_mul] at h1
    linarith
  have eX : (∫ t in Ioc x y, G t ∂N) - ∫ t in Ioc x y, G t ∂H =
      ((N.real (Ioc x y) - H.real (Ioc x y) : ℝ) : ℂ) * G y +
        ((∫ t in Ioc x y, (G t - G y) ∂N) - ∫ t in Ioc x y, (G t - G y) ∂H) := by
    rw [eN, eH, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have nX : ‖(∫ t in Ioc x y, G t ∂N) - ∫ t in Ioc x y, G t ∂H‖ ≤
      |N.real (Ioc x y) - H.real (Ioc x y)| * ‖G y‖ + (M * (y - x)) * N.real (Ioc x y) +
        (M * (y - x)) * H.real (Ioc x y) := by
    rw [eX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le (∫ t in Ioc x y, (G t - G y) ∂N) (∫ t in Ioc x y, (G t - G y) ∂H)]
  have hHnn : 0 ≤ H.real (Ioc x y) := measureReal_nonneg
  have hNle : N.real (Ioc x y) ≤ (1 + ε) * H.real (Ioc x y) := by
    have := (abs_le.mp hHL).2; linarith
  have hgn := norm_nonneg (G y)
  have hdx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hMd : 0 ≤ M * (y - x) := mul_nonneg hM hdx
  have k0 : |N.real (Ioc x y) - H.real (Ioc x y)| * ‖G y‖ ≤ ε * (‖G y‖ * H.real (Ioc x y)) := by
    calc |N.real (Ioc x y) - H.real (Ioc x y)| * ‖G y‖
        ≤ (ε * H.real (Ioc x y)) * ‖G y‖ := mul_le_mul_of_nonneg_right hHL hgn
      _ = ε * (‖G y‖ * H.real (Ioc x y)) := by ring
  have k1 : ε * (‖G y‖ * H.real (Ioc x y)) ≤
      ε * ((∫ t in Ioc x y, ‖G t‖ ∂H) + M * (y - x) * H.real (Ioc x y)) :=
    mul_le_mul_of_nonneg_left hJ hε
  have k2 : (M * (y - x)) * N.real (Ioc x y) ≤ (M * (y - x)) * ((1 + ε) * H.real (Ioc x y)) :=
    mul_le_mul_of_nonneg_left hNle hMd
  have k3 : (M * (y - x)) * (H.real (Ioc x y) * (2 + 2 * ε)) ≤
      (M * (2 * δ)) * (H.real (Ioc x y) * (2 + 2 * ε)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hHnn (by linarith))
    exact mul_le_mul_of_nonneg_left hd hM
  nlinarith [nX, k0, k1, k2, k3]

/-- **Lemma S** (THEOREM_HL §4), with the interval-cutting step. -/
theorem lemmaS (G : ℝ → ℂ) (hG : Continuous G) (a b ε δ M : ℝ) (hδ : 0 < δ) (hL : δ ≤ b - a)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖G s - G t‖ ≤ M * |s - t|)
    (hHL : ∀ x y : ℝ, a ≤ x → y ≤ b → δ ≤ y - x →
      |N.real (Ioc x y) - H.real (Ioc x y)| ≤ ε * H.real (Ioc x y)) :
    ‖(∫ t in a..b, G t ∂N) - ∫ t in a..b, G t ∂H‖ ≤
      ε * (∫ t in a..b, ‖G t‖ ∂H) + 4 * (1 + ε) * δ * M * H.real (Ioc a b) := by
  have hab : a ≤ b := by linarith
  set n : ℕ := ⌊(b - a) / δ⌋₊ with hn
  have hq1 : (1 : ℝ) ≤ (b - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hq1)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hnle : (n : ℝ) ≤ (b - a) / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
  have hlt : (b - a) / δ < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at hnle
  rw [div_lt_iff₀ hδ] at hlt
  set h : ℝ := (b - a) / n with hh
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  have hhδ : δ ≤ h := by rw [hh, le_div_iff₀ hnpos]; linarith
  have hh2 : h ≤ 2 * δ := by rw [hh, div_le_iff₀ hnpos]; nlinarith
  have hh0 : 0 ≤ h := by linarith
  set p : ℕ → ℝ := fun k => a + k * h with hp
  have hp0 : p 0 = a := by simp [hp]
  have hpn : p n = b := by simp only [hp]; linarith
  have hstep : ∀ k, p (k + 1) - p k = h := fun k => by simp only [hp]; push_cast; ring
  have hmono : ∀ k, p k ≤ p (k + 1) := fun k => by linarith [hstep k]
  have hlo : ∀ k, a ≤ p k := fun k => by
    simp only [hp]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hhi : ∀ k, k < n → p (k + 1) ≤ b := fun k hk => by
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    simp only [hp]
    nlinarith
  -- the four sums
  have eqN : ∫ t in a..b, G t ∂N = ∑ k ∈ Finset.range n, ∫ t in Ioc (p k) (p (k + 1)), G t ∂N := by
    have := sum_integral_adjacent_intervals (μ := N) (a := p) (n := n) (f := G)
      (fun k _ => hG.intervalIntegrable _ _)
    rw [hp0, hpn] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => integral_of_le (hmono k)
  have eqH : ∫ t in a..b, G t ∂H = ∑ k ∈ Finset.range n, ∫ t in Ioc (p k) (p (k + 1)), G t ∂H := by
    have := sum_integral_adjacent_intervals (μ := H) (a := p) (n := n) (f := G)
      (fun k _ => hG.intervalIntegrable _ _)
    rw [hp0, hpn] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => integral_of_le (hmono k)
  have eqJ : ∫ t in a..b, ‖G t‖ ∂H =
      ∑ k ∈ Finset.range n, ∫ t in Ioc (p k) (p (k + 1)), ‖G t‖ ∂H := by
    have := sum_integral_adjacent_intervals (μ := H) (a := p) (n := n) (f := fun t => ‖G t‖)
      (fun k _ => hG.norm.intervalIntegrable _ _)
    rw [hp0, hpn] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => integral_of_le (hmono k)
  have eqM : H.real (Ioc a b) = ∑ k ∈ Finset.range n, H.real (Ioc (p k) (p (k + 1))) := by
    have := sum_integral_adjacent_intervals (μ := H) (a := p) (n := n) (f := fun _ => (1 : ℝ))
      (fun k _ => continuous_const.intervalIntegrable _ _)
    rw [hp0, hpn, integral_const', Set.Ioc_eq_empty (not_lt.mpr hab), measureReal_empty] at this
    simp only [smul_eq_mul, mul_one, sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const', Set.Ioc_eq_empty (not_lt.mpr (hmono k)), measureReal_empty]
    simp
  rw [eqN, eqH, eqJ, eqM, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range n,
      ‖(∫ t in Ioc (p k) (p (k + 1)), G t ∂N) - ∫ t in Ioc (p k) (p (k + 1)), G t ∂H‖ ≤
        ε * (∫ t in Ioc (p k) (p (k + 1)), ‖G t‖ ∂H) +
          4 * (1 + ε) * δ * M * H.real (Ioc (p k) (p (k + 1))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hx := hlo k
    have hy := hhi k hk'
    refine piece_bound G hG (p k) (p (k + 1)) ε δ M (hmono k) (by rw [hstep k]; exact hh2) hε hM
      (fun t ht => ?_) (hHL _ _ hx hy (by rw [hstep k]; exact hhδ))
    have ht1 : t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : p (k + 1) ∈ Icc a b := ⟨by linarith [hmono k], hy⟩
    calc ‖G t - G (p (k + 1))‖ ≤ M * |t - p (k + 1)| := hLip t ht1 _ ht2
      _ ≤ M * (p (k + 1) - p k) := by
        apply mul_le_mul_of_nonneg_left _ hM
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
  calc ‖∑ k ∈ Finset.range n,
        ((∫ t in Ioc (p k) (p (k + 1)), G t ∂N) - ∫ t in Ioc (p k) (p (k + 1)), G t ∂H)‖
      ≤ ∑ k ∈ Finset.range n,
        ‖(∫ t in Ioc (p k) (p (k + 1)), G t ∂N) - ∫ t in Ioc (p k) (p (k + 1)), G t ∂H‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (ε * (∫ t in Ioc (p k) (p (k + 1)), ‖G t‖ ∂H) +
          4 * (1 + ε) * δ * M * H.real (Ioc (p k) (p (k + 1)))) := Finset.sum_le_sum hpiece
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Lemma S, C¹ form**: if `G` is differentiable with `‖G′‖ ≤ M` everywhere, the Lipschitz bound
holds with that `M`. -/
theorem lemmaS_C1 (G : ℝ → ℂ) (hdiff : Differentiable ℝ G) (a b ε δ M : ℝ) (hδ : 0 < δ)
    (hL : δ ≤ b - a) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hG' : ∀ t, ‖deriv G t‖ ≤ M)
    (hHL : ∀ x y : ℝ, a ≤ x → y ≤ b → δ ≤ y - x →
      |N.real (Ioc x y) - H.real (Ioc x y)| ≤ ε * H.real (Ioc x y)) :
    ‖(∫ t in a..b, G t ∂N) - ∫ t in a..b, G t ∂H‖ ≤
      ε * (∫ t in a..b, ‖G t‖ ∂H) + 4 * (1 + ε) * δ * M * H.real (Ioc a b) := by
  refine lemmaS G hdiff.continuous a b ε δ M hδ hL hε hM (fun s _ t _ => ?_) hHL
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := G) (s := Set.univ)
    (fun x _ => hdiff x) (fun x _ => hG' x) convex_univ (mem_univ t) (mem_univ s)
  rwa [Real.norm_eq_abs] at this

end Erdos417LemmaSCut

#print axioms Erdos417LemmaSCut.piece_bound
#print axioms Erdos417LemmaSCut.lemmaS
#print axioms Erdos417LemmaSCut.lemmaS_C1
