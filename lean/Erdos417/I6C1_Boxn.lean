import Mathlib
import Erdos417.I6C1_Walls

/-!
# Piece DELTA, item C1''': 21B Lemma 3.1 for every `j`, general weights, convex walls
(helper IT-O, round 2, 26 Dec 2026)

21B notes §3, Lemma 3.1: `j ≥ 1` levels `I_i = (a_i, b_i]`, `K ⊆ ℝ^j` convex, `G` with `|G| ≤ M` and
variation `≤ V` along every coordinate segment; `S` the prime sum of `G 1_K`, `J` its Lebesgue integral:
`|S − J| ≤ Σ_i [e(a_i)(2M + V) + 2M exp(−e^{a_i})] Π_{l<i}(|I_l| + 2e(a_l)) Π_{l>i} |I_l|`.
Proof in 21B: telescoping through the hybrid products `μ_1 … μ_i λ_{i+1} … λ_j`, the `i`-th step
fixing the other coordinates (Fubini), where the section of `K` is an interval (Corollary 2.3).

Here, PROVED:
* `telescope_pi` (abstract, any finite measures on `ℝ`, any `j = n+1`): the hybrid telescoping with
  Fubini (`measurePreserving_piFinSuccAbove`, `integral_prod_symm`): if every one-variable section
  difference is `≤ ε_i`, then `|∫F d(Πρ¹) − ∫F d(Πρ²)| ≤ Σ_i ε_i Π_{l≠i} m_l` (`m_l` ≥ both masses).
* `boxn_wall` (from `DusartHyp`): the prime measures `μ_i = Σ_{a_i < u(p) ≤ b_i} p⁻¹ δ_{u(p)}`, Lebesgue on
  `(a_i, b_i]`, `F = G · 1_K` with `K` convex inside the closed box and `G` C¹ in each variable:
  `|∫F dΠμ − ∫F dΠλ| ≤ Σ_i [e(a_i)(2M+V) + 2M exp(−e^{a_i})] Π_{l≠i} ((b_l − a_l) + 2e(a_l))`.
  This is 21B Lemma 3.1 with the slightly weaker mass factor `|I_l| + 2e(a_l)` also for `l > i`.
-/

namespace Erdos417C1N

open MeasureTheory Set Real Erdos417C1 Erdos417C1G Erdos417C1W

variable {n : ℕ}

/-- hybrid measures: `ρ¹` on the coordinates `< m`, `ρ²` on the rest -/
noncomputable def hyb (ρ1 ρ2 : Fin (n + 1) → Measure ℝ) (m : ℕ) : Fin (n + 1) → Measure ℝ :=
  fun i => if (i : ℕ) < m then ρ1 i else ρ2 i

theorem hyb_fin (ρ1 ρ2 : Fin (n + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (ρ1 i)]
    [∀ i, IsFiniteMeasure (ρ2 i)] (m : ℕ) (i : Fin (n + 1)) : IsFiniteMeasure (hyb ρ1 ρ2 m i) := by
  unfold hyb; split_ifs <;> infer_instance

/-- Fubini at coordinate `i` for a product of finite measures -/
theorem pi_split (ν : Fin (n + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (i : Fin (n + 1))
    (F : (Fin (n + 1) → ℝ) → ℝ) (hF : Integrable F (Measure.pi ν)) :
    (∫ x, F x ∂(Measure.pi ν)) =
      ∫ w, ∫ t, F (Fin.insertNth i t w) ∂(ν i) ∂(Measure.pi fun j => ν (i.succAbove j)) ∧
    Integrable (fun w => ∫ t, F (Fin.insertNth i t w) ∂(ν i)) (Measure.pi fun j => ν (i.succAbove j)) := by
  have hmp := measurePreserving_piFinSuccAbove ν i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.insertNth i p.1 p.2 := fun p => rfl
  have h1 := hmp.integral_comp' (fun y => F (e.symm y))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  have hint : Integrable (fun y => F (e.symm y)) ((ν i).prod (Measure.pi fun j => ν (i.succAbove j))) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    simpa [Function.comp_def] using hF
  refine ⟨?_, ?_⟩
  · rw [h1, integral_prod_symm _ hint]
    simp only [hsymm]
  · simpa only [hsymm] using hint.integral_prod_right

/-- **Hybrid telescoping (PROVED)**: one-variable section bounds give the `n+1`-variable bound. -/
theorem telescope_pi (ρ1 ρ2 : Fin (n + 1) → Measure ℝ) [∀ i, IsFiniteMeasure (ρ1 i)]
    [∀ i, IsFiniteMeasure (ρ2 i)] (F : (Fin (n + 1) → ℝ) → ℝ) (hFm : Measurable F) (C : ℝ)
    (hC : ∀ x, ‖F x‖ ≤ C) (ε : Fin (n + 1) → ℝ)
    (hsec : ∀ i w, |(∫ t, F (Fin.insertNth i t w) ∂(ρ1 i)) - ∫ t, F (Fin.insertNth i t w) ∂(ρ2 i)| ≤ ε i)
    (mass : Fin (n + 1) → ℝ) (hm1 : ∀ i, (ρ1 i).real univ ≤ mass i)
    (hm2 : ∀ i, (ρ2 i).real univ ≤ mass i) :
    |(∫ x, F x ∂(Measure.pi ρ1)) - ∫ x, F x ∂(Measure.pi ρ2)| ≤
      ∑ i, ε i * ∏ j, mass (i.succAbove j) := by
  have hint : ∀ m, Integrable F (Measure.pi (hyb ρ1 ρ2 m)) := by
    intro m
    have := hyb_fin ρ1 ρ2 m
    exact Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all _ hC)
  set I : ℕ → ℝ := fun m => ∫ x, F x ∂(Measure.pi (hyb ρ1 ρ2 m))
  have hI1 : I (n + 1) = ∫ x, F x ∂(Measure.pi ρ1) := by
    have : hyb ρ1 ρ2 (n + 1) = ρ1 := funext fun i => if_pos i.isLt
    simp only [I, this]
  have hI0 : I 0 = ∫ x, F x ∂(Measure.pi ρ2) := by
    have : hyb ρ1 ρ2 0 = ρ2 := funext fun i => if_neg (Nat.not_lt_zero _)
    simp only [I, this]
  rw [← hI1, ← hI0, ← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range (fun m => I (m + 1) - I m)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  -- the i-th step
  have hA := hyb_fin ρ1 ρ2 (i + 1)
  have hB := hyb_fin ρ1 ρ2 i
  have e1 : hyb ρ1 ρ2 (i + 1) i = ρ1 i := if_pos (Nat.lt_succ_self _)
  have e2 : hyb ρ1 ρ2 i i = ρ2 i := if_neg (lt_irrefl _)
  have e3 : (fun j => hyb ρ1 ρ2 (i + 1) (i.succAbove j)) = fun j => hyb ρ1 ρ2 i (i.succAbove j) := by
    funext j
    have hne : ((i.succAbove j : Fin (n + 1)) : ℕ) ≠ i := Fin.val_ne_of_ne (Fin.succAbove_ne i j)
    unfold hyb
    by_cases h : ((i.succAbove j : Fin (n + 1)) : ℕ) < i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  obtain ⟨sA, iA⟩ := pi_split (hyb ρ1 ρ2 (i + 1)) i F (hint _)
  obtain ⟨sB, iB⟩ := pi_split (hyb ρ1 ρ2 i) i F (hint _)
  rw [e1, e3] at sA iA
  rw [e2] at sB iB
  set ν' := Measure.pi fun j => hyb ρ1 ρ2 i (i.succAbove j)
  have : ∀ j, IsFiniteMeasure (hyb ρ1 ρ2 i (i.succAbove j)) := fun j => hyb_fin ρ1 ρ2 i _
  show |I (i + 1) - I i| ≤ _
  simp only [I]
  rw [sA, sB, ← integral_sub iA iB]
  have hb := norm_integral_le_of_norm_le_const (μ := ν')
    (f := fun w => (∫ t, F (Fin.insertNth i t w) ∂(ρ1 i)) - ∫ t, F (Fin.insertNth i t w) ∂(ρ2 i))
    (C := ε i) (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hsec i w)
  rw [Real.norm_eq_abs] at hb
  refine hb.trans ?_
  have hε : 0 ≤ ε i := (abs_nonneg _).trans (hsec i (fun _ => 0))
  apply mul_le_mul_of_nonneg_left _ hε
  have hmass : ν'.real univ = ∏ j, (hyb ρ1 ρ2 i (i.succAbove j)).real univ := by
    simp only [ν', measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  rw [hmass]
  refine Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg) fun j _ => ?_
  unfold hyb
  split_ifs
  · exact hm1 _
  · exact hm2 _


/-! ## The prime and Lebesgue measures of one level -/

/-- prime measure of `(a, b]` in `u = ln ln` coordinates: `Σ_{a < u(p) ≤ b} p⁻¹ δ_{u(p)}` -/
noncomputable def μP (a b : ℝ) : Measure ℝ :=
  ∑ k ∈ Finset.Ioc ⌊exp (exp a)⌋₊ ⌊exp (exp b)⌋₊, ENNReal.ofReal (cP k) • Measure.dirac (uu k)

/-- Lebesgue measure of `(a, b]` -/
noncomputable def μL (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

instance μP_fin (a b : ℝ) : IsFiniteMeasure (μP a b) := by
  constructor
  unfold μP
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

instance μL_fin (a b : ℝ) : IsFiniteMeasure (μL a b) := by unfold μL; infer_instance

theorem integral_μP (a b : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(μP a b) = ∑ k ∈ Finset.Ioc ⌊exp (exp a)⌋₊ ⌊exp (exp b)⌋₊, f (uu k) * cP k := by
  unfold μP
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (cP_nonneg k), smul_eq_mul, mul_comm]
  · intro k _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mass_μP (B : ℝ) (hD : DusartHyp B) {a b : ℝ} (hab : a ≤ b) (ha : 10372 ≤ exp (exp a)) :
    (μP a b).real univ ≤ (b - a) + 2 * eD a := by
  have h := integral_μP a b (fun _ => 1)
  rw [integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  simpa using mass_le B hD hab ha

theorem mass_μL {a b : ℝ} (hab : a ≤ b) : (μL a b).real univ = b - a := by
  unfold μL
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab]

theorem mass_μL_le (B : ℝ) {a b : ℝ} (hab : a ≤ b) : (μL a b).real univ ≤ (b - a) + 2 * eD a := by
  rw [mass_μL hab]; linarith [eD_nonneg a]

/-! ## One-variable sections: convex wall times a C¹ weight -/

/-- **Section bound (PROVED from `DusartHyp`)**: for `L` order-connected, the prime measure against
Lebesgue on `(a, b]` for `1_L g`, `g` C¹ with `|g| ≤ M` on `[a,b]` and `∫_a^b |g'| ≤ V`. -/
theorem section_bound (B : ℝ) (hD : DusartHyp B) {a b M V : ℝ} (hab : a ≤ b)
    (ha : 10372 ≤ exp (exp a)) (L : Set ℝ) (hL : L.OrdConnected) (g g' : ℝ → ℝ)
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : Continuous g')
    (hM : ∀ u ∈ Icc a b, |g u| ≤ M) (hV : ∫ u in a..b, |g' u| ≤ V) :
    |(∫ t, L.indicator g t ∂(μP a b)) - ∫ t, L.indicator g t ∂(μL a b)| ≤
      eD a * (2 * M + V) + 2 * M * exp (-exp a) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u => (hg u).continuousAt
  have hLm : MeasurableSet L := hL.measurableSet
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hV0 : 0 ≤ V := (intervalIntegral.integral_nonneg hab fun u _ => abs_nonneg _).trans hV
  -- prime side as `SJ`
  set L' := Ioc a b ∩ L
  have hbnd : ∀ x, ‖L.indicator g x‖ ≤ ‖(Ioc a b).indicator g x‖ + ‖L.indicator g x‖ := fun x => by
    linarith [norm_nonneg ((Ioc a b).indicator g x)]
  have hP : ∫ t, L.indicator g t ∂(μP a b) = SJ L' ⌊exp (exp b)⌋₊ g := by
    have h1 : ∫ t, L.indicator g t ∂(μP a b) =
        ∑ k ∈ Finset.Ioc ⌊exp (exp a)⌋₊ ⌊exp (exp b)⌋₊, L.indicator g (uu k) * cP k := by
      unfold μP
      rw [integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (cP_nonneg k), smul_eq_mul,
          mul_comm]
      · intro k _
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [h1]
    have h2 := SJ_Ioc hab ha ⌊exp (exp b)⌋₊ le_rfl (L.indicator g)
    unfold SJ at h2 ⊢
    rw [indicator_indicator] at h2
    rw [h2]; rfl
  -- Lebesgue side
  have hLeb : ∫ t, L.indicator g t ∂(μL a b) = ∫ t in L', g t := by
    unfold μL; rw [setIntegral_indicator hLm]
  rw [hP, hLeb]
  have hL'oc : L'.OrdConnected := ordConnected_Ioc.inter hL
  rcases L'.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [SJ, indicator_empty, zero_mul, Finset.sum_const_zero, Measure.restrict_empty,
      integral_zero_measure, sub_zero, abs_zero]
    exact add_nonneg (mul_nonneg (eD_nonneg a) (by linarith)) (by positivity)
  have hsub : L' ⊆ Icc a b := fun x hx => ⟨hx.1.1.le, hx.1.2⟩
  have hb1 : BddBelow L' := ⟨a, fun x hx => (hsub hx).1⟩
  have hb2 : BddAbove L' := ⟨b, fun x hx => (hsub hx).2⟩
  obtain ⟨h1, h2⟩ := convex_section hL'oc hne hb1 hb2
  set c := sInf L'
  set d := sSup L'
  have hac : a ≤ c := le_csInf hne fun x hx => (hsub hx).1
  have hdb : d ≤ b := csSup_le hne fun x hx => (hsub hx).2
  have hcd : c ≤ d := csInf_le_csSup hne hb1 hb2
  have ha' : 10372 ≤ exp (exp c) := ha.trans (exp_le_exp.mpr (exp_le_exp.mpr hac))
  have hN' : ⌊exp (exp d)⌋₊ ≤ ⌊exp (exp b)⌋₊ := Nat.floor_le_floor (exp_le_exp.mpr (exp_le_exp.mpr hdb))
  have hw := wall_interval B hD hcd ha' L' h1 h2 _ hN' g g' hg hg'
  -- the set integral is the interval integral
  have hae : L' =ᵐ[volume] Icc c d :=
    (HasSubset.Subset.eventuallyLE h2).antisymm
      ((Ioo_ae_eq_Icc (μ := volume)).symm.le.trans (HasSubset.Subset.eventuallyLE h1))
  have hI : ∫ t in L', g t = ∫ u in c..d, g u := by
    rw [setIntegral_congr_set hae, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hcd]
  rw [hI]
  refine hw.trans ?_
  have hgc' : |g c| ≤ M := hM c ⟨hac, hcd.trans hdb⟩
  have hgd' : |g d| ≤ M := hM d ⟨hac.trans hcd, hdb⟩
  have hV' : ∫ u in c..d, |g' u| ≤ V := by
    refine le_trans ?_ hV
    exact intervalIntegral.integral_mono_interval hac hcd hdb (ae_of_all _ fun u => abs_nonneg _)
      (hg'.abs.intervalIntegrable _ _)
  have he : eD c ≤ eD a := eD_anti hac
  have hx : exp (-exp c) ≤ exp (-exp a) := exp_le_exp.mpr (by linarith [exp_le_exp.mpr hac])
  have p1 : 0 ≤ |g c| + |g d| + ∫ u in c..d, |g' u| :=
    add_nonneg (by positivity) (intervalIntegral.integral_nonneg hcd fun u _ => abs_nonneg _)
  calc eD c * (|g c| + |g d| + ∫ u in c..d, |g' u|) + (|g c| + |g d|) * exp (-exp c)
      ≤ eD a * (|g c| + |g d| + ∫ u in c..d, |g' u|) + (|g c| + |g d|) * exp (-exp a) := by
        gcongr
    _ ≤ eD a * (2 * M + V) + 2 * M * exp (-exp a) := by
        have := eD_nonneg a
        have := (exp_pos (-exp a)).le
        gcongr
        · linarith
        · linarith


/-! ## 21B Lemma 3.1 for every `j`, convex walls, general C¹ weights -/

/-- the section of `K` through `w` along coordinate `i` is convex -/
theorem convex_section_set {K : Set (Fin (n + 1) → ℝ)} (hK : Convex ℝ K) (i : Fin (n + 1))
    (w : Fin n → ℝ) : Convex ℝ {t : ℝ | Fin.insertNth i t w ∈ K} := by
  intro x hx y hy p q hp hq hpq
  have e : Fin.insertNth i (p • x + q • y) w = p • Fin.insertNth i x w + q • Fin.insertNth i y w := by
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with h | ⟨j, h⟩
    · subst h; simp [Fin.insertNth_apply_same]
    · subst h
      simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_mul, hpq, one_mul]
  show Fin.insertNth i (p • x + q • y) w ∈ K
  rw [e]
  exact hK hx hy hp hq hpq

/-- **21B Lemma 3.1, every number of levels `j = n+1`, convex walls, general weight (PROVED from
`DusartHyp`).** `μP`, `μL`: the prime and Lebesgue measures of the levels `(a_i, b_i]`; `K` convex and
measurable inside the closed box; `G` continuous, C¹ along every coordinate line (`Gd i w` the derivative
along coordinate `i` through `w`), `|G| ≤ M` on the box, variation `≤ V` on every coordinate segment. -/
theorem boxn_wall (B : ℝ) (hD : DusartHyp B) (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i ≤ b i)
    (ha : ∀ i, 10372 ≤ exp (exp (a i))) (K : Set (Fin (n + 1) → ℝ)) (hK : Convex ℝ K)
    (hKm : MeasurableSet K) (hKbox : K ⊆ Icc a b) (G : (Fin (n + 1) → ℝ) → ℝ) (hGc : Continuous G)
    (Gd : Fin (n + 1) → (Fin n → ℝ) → ℝ → ℝ)
    (hGd : ∀ i w t, HasDerivAt (fun t => G (Fin.insertNth i t w)) (Gd i w t) t)
    (hGdc : ∀ i w, Continuous (Gd i w)) (M V : ℝ) (hM : ∀ x ∈ Icc a b, |G x| ≤ M)
    (hV : ∀ i w, w ∈ Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)) →
      ∫ t in a i..b i, |Gd i w t| ≤ V) :
    |(∫ x, K.indicator G x ∂(Measure.pi fun i => μP (a i) (b i))) -
        ∫ x, K.indicator G x ∂(Measure.pi fun i => μL (a i) (b i))| ≤
      ∑ i, (eD (a i) * (2 * M + V) + 2 * M * exp (-exp (a i))) *
        ∏ j, ((b (i.succAbove j) - a (i.succAbove j)) + 2 * eD (a (i.succAbove j))) := by
  have hbox : a ∈ Icc a b := ⟨le_rfl, fun i => hab i⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a hbox)
  have hV0 : ∀ i : Fin (n + 1), 0 ≤ V := fun i => by
    have hw : (fun j => a (i.succAbove j)) ∈ Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)) :=
      ⟨le_rfl, fun j => hab _⟩
    exact (intervalIntegral.integral_nonneg (hab i) fun u _ => abs_nonneg _).trans (hV i _ hw)
  refine telescope_pi _ _ (K.indicator G) (hGc.measurable.indicator hKm) |M| (fun x => ?_) _
    (fun i w => ?_) _ (fun i => mass_μP B hD (hab i) (ha i)) (fun i => mass_μL_le B (hab i))
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact (hM x (hKbox hx)).trans (le_abs_self _)
    · rw [indicator_of_notMem hx, norm_zero]; exact abs_nonneg _
  · set Kw := {t : ℝ | Fin.insertNth i t w ∈ K}
    have hsec : (fun t => K.indicator G (Fin.insertNth i t w)) =
        Kw.indicator (fun t => G (Fin.insertNth i t w)) := by
      funext t; by_cases ht : Fin.insertNth i t w ∈ K
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Kw from ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ Kw from ht)]
    show |(∫ t, K.indicator G (Fin.insertNth i t w) ∂(μP (a i) (b i))) -
      ∫ t, K.indicator G (Fin.insertNth i t w) ∂(μL (a i) (b i))| ≤ _
    rw [show (fun t => K.indicator G (Fin.insertNth i t w)) = _ from hsec]
    by_cases hw : w ∈ Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j))
    · refine section_bound B hD (hab i) (ha i) Kw
        (convex_iff_ordConnected.1 (convex_section_set hK i w)) _ (Gd i w) (hGd i w) (hGdc i w)
        (fun u hu => hM _ (Fin.insertNth_mem_Icc.2 ⟨hu, hw⟩)) (hV i w hw)
    · have he : Kw = ∅ := by
        ext t
        simp only [Kw, mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro ht
        exact hw (Fin.insertNth_mem_Icc.1 (hKbox ht)).2
      rw [he, indicator_empty]
      simp only [integral_zero, sub_zero, abs_zero]
      exact add_nonneg (mul_nonneg (eD_nonneg _) (by linarith [hV0 i])) (by positivity)

end Erdos417C1N

#print axioms Erdos417C1N.telescope_pi
#print axioms Erdos417C1N.section_bound
#print axioms Erdos417C1N.boxn_wall
