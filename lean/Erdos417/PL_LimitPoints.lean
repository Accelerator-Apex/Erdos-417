import Erdos417.PL_Circle

/-!
# The limit points of `V/V'` form the closed interval `[liminf, limsup]` (R5-D4, 30 Dec 2026)

Plasma AI wiki Prop 417.2. With `R` continuous on the circle (`PL_Circle.lean`, L43), the set of
cluster points of `V/V'` at infinity is the image of the circle under `1/R`, a compact interval
`[sInf K, sSup K]`, and its ends are `liminf V/V'` and `limsup V/V'`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

/-- `R ≥ r₀ > 0` on `[0,1)` (from `R_lower`) -/
theorem PL_R_pos : ∃ r0 : ℝ, 0 < r0 ∧ ∀ s ∈ Ico (0 : ℝ) 1, r0 ≤ R s :=
  R_lower totient_asymptotic_formula (fun k hk => weighted_totient_asymptotic k hk) hypL73
    (phase_of_lam lam_pos)

lemma PL_Rbar_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Ico (0 : ℝ) 1, Rbar t = R s := by
  by_cases h1 : t = 1
  · exact ⟨0, ⟨le_rfl, one_pos⟩, by unfold Rbar; rw [if_pos h1]⟩
  · exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩, by unfold Rbar; rw [if_neg h1]⟩

lemma PL_Rbar_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < Rbar t := by
  obtain ⟨r0, hr0, hR⟩ := PL_R_pos
  obtain ⟨s, hs, e⟩ := PL_Rbar_val ht
  rw [e]; exact lt_of_lt_of_le hr0 (hR s hs)

/-- the image of the circle under `1/R` -/
noncomputable def PL_K : Set ℝ := (fun t => (Rbar t)⁻¹) '' Icc (0 : ℝ) 1

lemma PL_K_eq : PL_K = (fun s => (R s)⁻¹) '' Ico (0 : ℝ) 1 := by
  ext L; constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, e⟩ := PL_Rbar_val ht
    exact ⟨s, hs, by simp only [e]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1, hs.2.le⟩, by simp only [Rbar_eq hs.2]⟩

lemma PL_f_cont : ContinuousOn (fun t => (Rbar t)⁻¹) (Icc (0 : ℝ) 1) :=
  Rbar_continuousOn.inv₀ fun t ht => (PL_Rbar_pos ht).ne'

/-- `K` is a compact interval -/
theorem PL_K_Icc : PL_K = Icc (sInf PL_K) (sSup PL_K) :=
  ContinuousOn.image_Icc zero_le_one PL_f_cont

lemma PL_K_bdd : BddAbove PL_K ∧ BddBelow PL_K := by
  rw [PL_K_Icc]; exact ⟨bddAbove_Icc, bddBelow_Icc⟩

lemma PL_K_nonempty : PL_K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

lemma PL_K_pos {L : ℝ} (hL : L ∈ PL_K) : 0 < L := by
  obtain ⟨t, ht, rfl⟩ := hL; exact inv_pos.mpr (PL_Rbar_pos ht)

lemma PL_F_ge_one : ∀ᶠ x : ℝ in atTop, 1 ≤ V x / V' x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have ha : 0 < V' x := V'_pos_of_one_le hx
  rw [one_le_div ha]; exact PL_V'_le_V x

/-- every `1/R(s)` is a limit point (as in `LimitPoints.lean.unused`, coordinator 24 Dec) -/
theorem PL_inv_R_is_limit_point (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
    ∀ ε > 0, ∃ᶠ x : ℝ in atTop, dist (V x / V' x) (R s)⁻¹ < ε := by
  intro ε hε
  obtain ⟨r0, hr0, hR⟩ := PL_R_pos
  have hRs : R s ≠ 0 := ne_of_gt (lt_of_lt_of_le hr0 (hR s hs))
  have hcont : ContinuousAt (fun y : ℝ => y⁻¹) (R s) := continuousAt_inv₀ hRs
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have h2 : ∀ᶠ x : ℝ in atTop, dist (V' x / V x - R (theta x)) 0 < δ :=
    Metric.tendsto_nhds.mp erdos417_unconditional.1 δ hδ
  refine ((phase_of_lam lam_pos s hs).and_eventually h2).mono ?_
  rintro x ⟨hθ, hx⟩
  rw [hθ, Real.dist_eq, sub_zero] at hx
  have hd : dist (V' x / V x) (R s) < δ := by rw [Real.dist_eq]; exact hx
  have := hδε hd
  simpa [inv_div] using this

/-- **cluster points of `V/V'` = `K`** -/
theorem PL_clusterPt_iff (L : ℝ) :
    MapClusterPt L atTop (fun x => V x / V' x) ↔ L ∈ PL_K := by
  constructor
  · intro h
    obtain ⟨U, hU, hFU⟩ := mapClusterPt_iff_ultrafilter.mp h
    have hθ : ∀ᶠ x in (U : Filter ℝ), theta x ∈ Icc (0 : ℝ) 1 :=
      hU (theta_mem.mono fun x hx => ⟨hx.1, hx.2.le⟩)
    have hθ1 : ∀ᶠ x in (U : Filter ℝ), theta x < 1 := hU (theta_mem.mono fun x hx => hx.2)
    obtain ⟨t, ht, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map theta)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hθ)
    have hT : Tendsto theta (U : Filter ℝ) (𝓝 t) := by
      rw [Ultrafilter.coe_map] at hlim; exact hlim
    have hTw : Tendsto theta (U : Filter ℝ) (𝓝[Icc (0 : ℝ) 1] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT, hθ⟩
    have hRb : Tendsto (fun x => Rbar (theta x)) (U : Filter ℝ) (𝓝 (Rbar t)) :=
      (Rbar_continuousOn t ht).tendsto.comp hTw
    have hRθ : Tendsto (fun x => R (theta x)) (U : Filter ℝ) (𝓝 (Rbar t)) := by
      refine hRb.congr' ?_
      filter_upwards [hθ1] with x hx
      exact Rbar_eq hx
    have he : Tendsto (fun x => V' x / V x - R (theta x)) (U : Filter ℝ) (𝓝 0) :=
      erdos417_unconditional.1.mono_left hU
    have hG : Tendsto (fun x => V' x / V x) (U : Filter ℝ) (𝓝 (Rbar t)) := by
      have := he.add hRθ
      rw [zero_add] at this
      exact this.congr fun x => by ring
    have hL1 : 1 ≤ L := ge_of_tendsto hFU (hU PL_F_ge_one)
    have hinv : Tendsto (fun x => V' x / V x) (U : Filter ℝ) (𝓝 L⁻¹) :=
      (hFU.inv₀ (by linarith)).congr fun x => by simp [inv_div]
    have hE : L⁻¹ = Rbar t := tendsto_nhds_unique hinv hG
    refine ⟨t, ht, ?_⟩
    simp only [← hE, inv_inv]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, e⟩ := PL_Rbar_val ht
    rw [mapClusterPt_iff_frequently]
    intro W hW
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    refine (PL_inv_R_is_limit_point s hs ε hε).mono fun x hx => hball ?_
    simp only [e]; exact hx

/-- **Prop 417.2 (Plasma AI wiki), set form**: the limit points of `V/V'` at infinity form the
closed interval `[sInf K, sSup K]`, `K = {1/R(s) : s ∈ [0,1)}`. -/
theorem limitPoints_eq_Icc_K :
    {L : ℝ | MapClusterPt L atTop (fun x => V x / V' x)} = Icc (sInf PL_K) (sSup PL_K) := by
  ext L; rw [mem_setOf_eq, PL_clusterPt_iff, ← PL_K_Icc]

/-! ## the ends are `liminf` and `limsup` -/

lemma PL_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, V x / V' x ≤ sSup PL_K + ε := by
  set b := sSup PL_K
  have hb : 0 < b := lt_of_lt_of_le (PL_K_pos PL_K_nonempty.some_mem)
    (le_csSup PL_K_bdd.1 PL_K_nonempty.some_mem)
  have hbe : 0 < b + ε := by linarith
  set δ := b⁻¹ - (b + ε)⁻¹ with hδ
  have hδpos : 0 < δ := by rw [hδ, sub_pos]; exact inv_strictAnti₀ hb (by linarith)
  have h2 : ∀ᶠ x : ℝ in atTop, dist (V' x / V x - R (theta x)) 0 < δ :=
    Metric.tendsto_nhds.mp erdos417_unconditional.1 δ hδpos
  filter_upwards [h2, theta_mem, eventually_ge_atTop (1 : ℝ)] with x hx hθ h1
  rw [Real.dist_eq, sub_zero, abs_lt] at hx
  obtain ⟨r0, hr0, hR⟩ := PL_R_pos
  have hRpos : 0 < R (theta x) := lt_of_lt_of_le hr0 (hR _ hθ)
  have hmem : (R (theta x))⁻¹ ∈ PL_K := by rw [PL_K_eq]; exact ⟨theta x, hθ, rfl⟩
  have hle : (R (theta x))⁻¹ ≤ b := le_csSup PL_K_bdd.1 hmem
  have hRb : b⁻¹ ≤ R (theta x) := by
    have := inv_anti₀ (inv_pos.mpr hRpos) hle; rwa [inv_inv] at this
  have hq : (b + ε)⁻¹ ≤ V' x / V x := by linarith
  rw [← inv_div]
  exact inv_le_of_inv_le₀ hbe hq

lemma PL_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, sInf PL_K - ε ≤ V x / V' x := by
  set a := sInf PL_K
  by_cases hae : a - ε ≤ 0
  · filter_upwards [PL_F_ge_one] with x hx; linarith
  push_neg at hae
  set δ := (a - ε)⁻¹ - a⁻¹ with hδ
  have hapos : 0 < a := by linarith
  have hδpos : 0 < δ := by rw [hδ, sub_pos]; exact inv_strictAnti₀ hae (by linarith)
  have h2 : ∀ᶠ x : ℝ in atTop, dist (V' x / V x - R (theta x)) 0 < δ :=
    Metric.tendsto_nhds.mp erdos417_unconditional.1 δ hδpos
  filter_upwards [h2, theta_mem, eventually_ge_atTop (1 : ℝ)] with x hx hθ h1
  rw [Real.dist_eq, sub_zero, abs_lt] at hx
  obtain ⟨r0, hr0, hR⟩ := PL_R_pos
  have hRpos : 0 < R (theta x) := lt_of_lt_of_le hr0 (hR _ hθ)
  have hmem : (R (theta x))⁻¹ ∈ PL_K := by rw [PL_K_eq]; exact ⟨theta x, hθ, rfl⟩
  have hle : a ≤ (R (theta x))⁻¹ := csInf_le PL_K_bdd.2 hmem
  have hRa : R (theta x) ≤ a⁻¹ := by
    have := inv_anti₀ hapos hle; rwa [inv_inv] at this
  have hq : V' x / V x ≤ (a - ε)⁻¹ := by linarith
  have hqpos : 0 < V' x / V x := div_pos (V'_pos_of_one_le h1)
    (lt_of_lt_of_le (V'_pos_of_one_le h1) (PL_V'_le_V x))
  rw [← inv_div]
  have := inv_anti₀ hqpos hq
  rwa [inv_inv] at this

lemma PL_bddAbove : IsBoundedUnder (· ≤ ·) atTop (fun x => V x / V' x) :=
  isBoundedUnder_of_eventually_le (PL_eventually_le 1 one_pos)

lemma PL_bddBelow : IsBoundedUnder (· ≥ ·) atTop (fun x => V x / V' x) :=
  isBoundedUnder_of_eventually_ge PL_F_ge_one

theorem PL_limsup_eq : limsup (fun x => V x / V' x) atTop = sSup PL_K := by
  have hb : sSup PL_K ∈ PL_K := by
    have := right_mem_Icc.mpr (le_trans (csInf_le PL_K_bdd.2 PL_K_nonempty.some_mem)
      (le_csSup PL_K_bdd.1 PL_K_nonempty.some_mem))
    rwa [← PL_K_Icc] at this
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact limsup_le_of_le PL_bddBelow.isCoboundedUnder_le (PL_eventually_le ε hε)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc := (PL_clusterPt_iff _).mpr hb
    rw [mapClusterPt_iff_frequently] at hc
    have hf : ∃ᶠ x in atTop, sSup PL_K - ε ≤ V x / V' x :=
      (hc _ (Icc_mem_nhds (by linarith : sSup PL_K - ε < sSup PL_K)
        (by linarith : sSup PL_K < sSup PL_K + ε))).mono fun x hx => hx.1
    have := le_limsup_of_frequently_le hf PL_bddAbove
    linarith

theorem PL_liminf_eq : liminf (fun x => V x / V' x) atTop = sInf PL_K := by
  have ha : sInf PL_K ∈ PL_K := by
    have := left_mem_Icc.mpr (le_trans (csInf_le PL_K_bdd.2 PL_K_nonempty.some_mem)
      (le_csSup PL_K_bdd.1 PL_K_nonempty.some_mem))
    rwa [← PL_K_Icc] at this
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc := (PL_clusterPt_iff _).mpr ha
    rw [mapClusterPt_iff_frequently] at hc
    have hf : ∃ᶠ x in atTop, V x / V' x ≤ sInf PL_K + ε :=
      (hc _ (Icc_mem_nhds (by linarith : sInf PL_K - ε < sInf PL_K)
        (by linarith : sInf PL_K < sInf PL_K + ε))).mono fun x hx => hx.2
    exact liminf_le_of_frequently_le hf PL_bddBelow
  · have : ∀ ε > 0, sInf PL_K - ε ≤ liminf (fun x => V x / V' x) atTop := fun ε hε =>
      le_liminf_of_le PL_bddAbove.isCoboundedUnder_ge (PL_eventually_ge ε hε)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := this ε hε; linarith

/-- **Prop 417.2 (Plasma AI wiki)**: the set of limit points of `V(x)/V'(x)` as `x → ∞` is
exactly the closed interval `[liminf V/V', limsup V/V']`. -/
theorem limitPoints_eq_Icc :
    {L : ℝ | MapClusterPt L atTop (fun x => V x / V' x)} =
      Icc (liminf (fun x => V x / V' x) atTop) (limsup (fun x => V x / V' x) atTop) := by
  rw [PL_liminf_eq, PL_limsup_eq, limitPoints_eq_Icc_K]

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.limitPoints_eq_Icc_K
#print axioms OAI.TotientAsymptotic.Erdos417F.limitPoints_eq_Icc
