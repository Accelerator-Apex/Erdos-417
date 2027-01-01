import Mathlib

/-!
# Fact M in continuum form (layer-cake Abel summation)

If `g` is monotone on `[c, ∞)` with values in `[0,1]`, and every tail integral
`∫_{[a,∞)} K` (for `a ≥ c`) has norm at most `S`, then `‖∫_{[c,∞)} g K‖ ≤ S`.
Proof: layer cake `g w = ∫_{t ∈ (0,1]} 1{t < g w}`, Fubini, and the fact that each
super-level set `{w ≥ c | t < g w}` is empty, `[b,∞)` or `(b,∞)` for some `b ≥ c`.
-/

open MeasureTheory Set

namespace Erdos417.TailFM

instance : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := by
  infer_instance

/-- Layer cake for a number in `[0,1]`. -/
lemma layer_cake_unit (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (z : ℂ) :
    ∫ t in Ioc (0:ℝ) 1, (Iio x).indicator (fun _ => z) t = (x : ℂ) * z := by
  rw [setIntegral_indicator measurableSet_Iio, setIntegral_const]
  have hset : Ioc (0:ℝ) 1 ∩ Iio x = Ioo 0 x := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [hset, Real.volume_real_Ioo_of_le hx0, sub_zero, Complex.real_smul]

/-- An upper subset of `[c,∞)` has integral of `K` bounded by `S`. -/
lemma upper_bound_aux (K : ℝ → ℂ) (c S : ℝ) (hS : 0 ≤ S)
    (hT : ∀ a ∈ Set.Ici c, ‖∫ w in Set.Ici a, K w‖ ≤ S)
    (B : Set ℝ) (hBc : B ⊆ Ici c) (hBu : ∀ x ∈ B, ∀ y, x ≤ y → y ∈ B) :
    ‖∫ w in B, K w‖ ≤ S := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · simp [hB, hS]
  have hbdd : BddBelow B := ⟨c, fun x hx => hBc hx⟩
  set b := sInf B with hb
  have hbc : c ≤ b := le_csInf hB (fun x hx => hBc hx)
  have hsub : B ⊆ Ici b := fun x hx => csInf_le hbdd hx
  have hIoi : Ioi b ⊆ B := by
    intro x hx
    obtain ⟨y, hyB, hyx⟩ := exists_lt_of_csInf_lt hB (show sInf B < x from hx)
    exact hBu y hyB x hyx.le
  by_cases hbB : b ∈ B
  · have : B = Ici b := Subset.antisymm hsub (fun x hx => hBu b hbB x hx)
    rw [this]; exact hT b hbc
  · have : B = Ioi b := by
      refine Subset.antisymm (fun x hx => ?_) hIoi
      exact lt_of_le_of_ne (mem_Ici.mp (hsub hx)) (fun h => hbB (by rw [h]; exact hx))
    rw [this, ← integral_Ici_eq_integral_Ioi]; exact hT b hbc

/-- **Fact M, continuum form.** -/
theorem factM_cont (K : ℝ → ℂ) (g : ℝ → ℝ) (c S : ℝ)
    (hK : MeasureTheory.IntegrableOn K (Set.Ici c))
    (hg : MonotoneOn g (Set.Ici c)) (hg0 : ∀ w ∈ Set.Ici c, 0 ≤ g w)
    (hg1 : ∀ w ∈ Set.Ici c, g w ≤ 1)
    (hT : ∀ a ∈ Set.Ici c, ‖∫ w in Set.Ici a, K w‖ ≤ S) :
    ‖∫ w in Set.Ici c, (g w : ℂ) * K w‖ ≤ S := by
  have hS : 0 ≤ S := (norm_nonneg _).trans (hT c (mem_Ici.mpr le_rfl))
  -- monotone extension
  set g' : ℝ → ℝ := fun w => g (max w c) with hg'def
  have hmc : ∀ w, max w c ∈ Ici c := fun w => le_max_right w c
  have hg'mono : Monotone g' := fun x y hxy =>
    hg (hmc x) (hmc y) (max_le_max hxy le_rfl)
  have hg'meas : Measurable g' := hg'mono.measurable
  have hg'eq : ∀ w ∈ Ici c, g' w = g w := by
    intro w hw; simp only [hg'def, max_eq_left (show c ≤ w from hw)]
  -- integrand on (t, w)
  set F : ℝ → ℝ → ℂ := fun t w => {w' : ℝ | t < g' w'}.indicator K w with hF
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  set ν : Measure ℝ := volume.restrict (Ici c)
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    have h1 : Integrable (fun p : ℝ × ℝ => K p.2) (μ.prod ν) := hK.comp_snd μ
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < g' p.2} :=
      measurableSet_lt measurable_fst (hg'meas.comp measurable_snd)
    have heq : Function.uncurry F = {p : ℝ × ℝ | p.1 < g' p.2}.indicator (fun p => K p.2) := by
      funext p
      simp only [Function.uncurry, hF, indicator, mem_ofPred_eq]
    rw [heq]
    exact h1.indicator hset
  -- Step 1: rewrite LHS as iterated integral
  have hstep1 : ∫ w in Ici c, (g w : ℂ) * K w = ∫ w, ∫ t, F t w ∂μ ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ici (fun w hw => ?_)
    have hpt : ∀ t, F t w = (Iio (g' w)).indicator (fun _ => K w) t := by
      intro t; simp only [hF, indicator, mem_ofPred_eq, mem_Iio]
    simp_rw [hpt]
    rw [layer_cake_unit (g' w) (by rw [hg'eq w hw]; exact hg0 w hw)
      (by rw [hg'eq w hw]; exact hg1 w hw), hg'eq w hw]
  -- Step 2: Fubini
  rw [hstep1, ← integral_integral_swap hint]
  -- Step 3: bound each inner integral
  have hinner : ∀ t, ‖∫ w, F t w ∂ν‖ ≤ S := by
    intro t
    have hms : MeasurableSet {w' : ℝ | t < g' w'} := measurableSet_lt measurable_const hg'meas
    have : ∫ w, F t w ∂ν = ∫ w in Ici c ∩ {w' : ℝ | t < g' w'}, K w := by
      simp only [hF, ν]
      exact setIntegral_indicator hms
    rw [this]
    refine upper_bound_aux K c S hS hT _ inter_subset_left ?_
    rintro x ⟨hxc, hxt⟩ y hxy
    exact ⟨le_trans hxc hxy, lt_of_lt_of_le hxt (hg'mono hxy)⟩
  have hfin := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hinner)
  have hμ : μ.real univ = 1 := by
    simp only [μ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  rw [hμ, mul_one] at hfin
  exact hfin

/-- Corollary with weight `1 - q`, `q` antitone with values in `[0,1]`. -/
theorem factM_cont_q (K : ℝ → ℂ) (q : ℝ → ℝ) (c S : ℝ)
    (hK : MeasureTheory.IntegrableOn K (Set.Ici c))
    (hq : AntitoneOn q (Set.Ici c)) (hq0 : ∀ w ∈ Set.Ici c, 0 ≤ q w)
    (hq1 : ∀ w ∈ Set.Ici c, q w ≤ 1)
    (hT : ∀ a ∈ Set.Ici c, ‖∫ w in Set.Ici a, K w‖ ≤ S) :
    ‖∫ w in Set.Ici c, ((1 - q w : ℝ) : ℂ) * K w‖ ≤ S := by
  refine factM_cont K (fun w => 1 - q w) c S hK ?_ ?_ ?_ hT
  · intro x hx y hy hxy
    have := hq hx hy hxy
    simp only; linarith
  · intro w hw; have := hq1 w hw; show 0 ≤ 1 - q w; linarith
  · intro w hw; have := hq0 w hw; show 1 - q w ≤ 1; linarith

/-- Corollary with `q = qHL ∘ u`, `u` monotone on `[c,∞)` mapping into `[d,∞)`,
`qHL` antitone on `[d,∞)`, and `qHL (u w) ∈ [0,1]`. -/
theorem factM_cont_comp (K : ℝ → ℂ) (qHL u : ℝ → ℝ) (c d S : ℝ)
    (hK : MeasureTheory.IntegrableOn K (Set.Ici c))
    (hu : MonotoneOn u (Set.Ici c)) (hud : ∀ w ∈ Set.Ici c, d ≤ u w)
    (hq : AntitoneOn qHL (Set.Ici d))
    (hq0 : ∀ w ∈ Set.Ici c, 0 ≤ qHL (u w)) (hq1 : ∀ w ∈ Set.Ici c, qHL (u w) ≤ 1)
    (hT : ∀ a ∈ Set.Ici c, ‖∫ w in Set.Ici a, K w‖ ≤ S) :
    ‖∫ w in Set.Ici c, ((1 - qHL (u w) : ℝ) : ℂ) * K w‖ ≤ S := by
  refine factM_cont_q K (fun w => qHL (u w)) c S hK ?_ hq0 hq1 hT
  intro x hx y hy hxy
  exact hq (show d ≤ u x from hud x hx) (show d ≤ u y from hud y hy) (hu hx hy hxy)

end Erdos417.TailFM

#print axioms Erdos417.TailFM.factM_cont
#print axioms Erdos417.TailFM.factM_cont_q
#print axioms Erdos417.TailFM.factM_cont_comp
