import Erdos417.Unconditional
import Erdos417.VpRegularProof

/-!
# `R` is continuous on the phase circle (R5-D4, 30 Dec 2026)

Plasma AI wiki L43 ("the quotient is continuous on the phase circle"), for our `R` (which is
`A(f₀;·)/A(1;·)` on `[0,1)` by `R_eq_A_f0_div`, F0.lean).

Route (RESULTS_417 Steps A5–A7, done with ratios only, no `G_m`, no `A_H`):
* `V'/V − R(θ) → 0` (`erdos417_unconditional`),
* `V(cx)/V(x) → c` (OpenAI) and `V'(cx)/V'(x) → c` (`V'Regular_holds`), with `V`, `V'` monotone,
  give: for `η > 0`, eventually in `y`, `|R(θ u) − R(θ y)| ≤ 3η` for all `u ∈ [y, (1+η)y]`;
* `ψ ∘ B` is continuous and strictly increasing for large `x`, so near an exact-phase point
  `θ(x) = s` every nearby phase is attained in `[x/(1+η), (1+η)x]` (IVT); at `s = 0` the points
  just below `x` carry the phases just below `1` (the wrap).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

/-! ## 1. monotonicity and the ratio oscillation -/

lemma PL_V_mono {x u : ℝ} (h : x ≤ u) : V x ≤ V u := by
  classical
  unfold V
  exact_mod_cast Finset.card_le_card (fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
    exact ⟨⟨hv.1.1, le_trans hv.1.2 (Nat.floor_mono h)⟩, hv.2⟩)

lemma PL_V'_mono {x u : ℝ} (h : x ≤ u) : V' x ≤ V' u := by
  unfold V'
  exact_mod_cast Finset.card_le_card
    (Finset.image_subset_image (Finset.Icc_subset_Icc_right (Nat.floor_mono h)))

lemma PL_V'_le_V (x : ℝ) : V' x ≤ V x := by
  rw [V'_eq_M]; exact M_le_V x x

/-- elementary ratio bound -/
lemma PL_ratio_osc {a b a' b' A Bc η : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (ha1 : a ≤ a') (ha2 : a' ≤ A) (hb1 : b ≤ b') (hb2 : b' ≤ Bc) (hη : 0 ≤ η)
    (hA : A ≤ (1 + 2 * η) * a) (hB : Bc ≤ (1 + 2 * η) * b) :
    |a' / b' - a / b| ≤ 2 * η := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hb1
  rw [div_sub_div _ _ hb'.ne' hb.ne', abs_div, abs_of_pos (mul_pos hb' hb),
    div_le_iff₀ (mul_pos hb' hb), abs_le]
  constructor
  · -- a' b − b' a ≥ −2η b' b, from b' ≤ (1+2η) b and a' ≥ a
    have h1 : b' * a ≤ (1 + 2 * η) * b * a := mul_le_mul_of_nonneg_right (le_trans hb2 hB) ha.le
    have h2 : a * b ≤ a' * b := mul_le_mul_of_nonneg_right ha1 hb.le
    have h3 : 2 * η * b * a ≤ 2 * η * b' * b := by
      have : b * a ≤ b' * b := by nlinarith
      nlinarith
    nlinarith
  · have h1 : a' * b ≤ (1 + 2 * η) * a * b := mul_le_mul_of_nonneg_right (le_trans ha2 hA) hb.le
    have h2 : a * b ≤ b' * a := by nlinarith
    have h3 : 2 * η * a * b ≤ 2 * η * b' * b := by
      have : a * b ≤ b' * b := by nlinarith
      nlinarith
    nlinarith

/-- **oscillation of `V'/V` over `[y, (1+η)y]`** -/
lemma PL_F_osc {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ u ∈ Icc y ((1 + η) * y), |V' u / V u - V' y / V y| ≤ 2 * η := by
  have hc : (0 : ℝ) < 1 + η := by linarith
  have h1 := (V'Regular_holds (1 + η) hc).eventually (gt_mem_nhds (by linarith : 1 + η < 1 + 2 * η))
  have h2 := (V_scaling (1 + η) hc).eventually (gt_mem_nhds (by linarith : 1 + η < 1 + 2 * η))
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with y hy1 hy2 hy
  intro u hu
  have ha : 0 < V' y := V'_pos_of_one_le hy
  have hb : 0 < V y := lt_of_lt_of_le ha (PL_V'_le_V y)
  have hA : V' ((1 + η) * y) ≤ (1 + 2 * η) * V' y := by
    have := (div_lt_iff₀ ha).mp hy1; linarith
  have hB : V ((1 + η) * y) ≤ (1 + 2 * η) * V y := by
    have := (div_lt_iff₀ hb).mp hy2; linarith
  exact PL_ratio_osc ha hb (PL_V'_le_V y) (PL_V'_mono hu.1) (PL_V'_mono hu.2) (PL_V_mono hu.1)
    (PL_V_mono hu.2) hη.le hA hB

/-- **oscillation of `R ∘ θ` over `[y, (1+η)y]`** -/
lemma PL_Rθ_osc {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ u ∈ Icc y ((1 + η) * y), |R (theta u) - R (theta y)| ≤ 3 * η := by
  have he := erdos417_unconditional.1
  have he' : ∀ᶠ x : ℝ in atTop, |V' x / V x - R (theta x)| < η / 2 := by
    have := (Metric.tendsto_nhds.mp he) (η / 2) (by linarith)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp he'
  filter_upwards [PL_F_osc hη, eventually_ge_atTop X] with y hy hyX
  intro u hu
  have hu1 := hX u (le_trans hyX hu.1)
  have hy1 := hX y hyX
  have := hy u hu
  calc |R (theta u) - R (theta y)|
      = |(V' u / V u - V' y / V y) - (V' u / V u - R (theta u)) + (V' y / V y - R (theta y))| := by
        ring_nf
    _ ≤ |V' u / V u - V' y / V y| + |V' u / V u - R (theta u)| + |V' y / V y - R (theta y)| := by
        refine le_trans (abs_add_le _ _) ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 3 * η := by linarith

/-! ## 2. the phase map `ψ ∘ B` -/

lemma PL_g_strictMonoOn :
    StrictMonoOn (fun b : ℝ => Real.log b - Real.log (Real.log b)) (Ici (Real.exp 1)) := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hcont : ContinuousOn (fun b : ℝ => Real.log b - Real.log (Real.log b)) (Ici (Real.exp 1)) := by
    intro b hb
    have hb0 : b ≠ 0 := (lt_of_lt_of_le he hb).ne'
    have hl : 1 ≤ Real.log b := by
      rw [← Real.log_exp 1]; exact Real.log_le_log he hb
    have hl0 : Real.log b ≠ 0 := by linarith
    exact ((continuousAt_id.log hb0).sub ((continuousAt_id.log hb0).log hl0)).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro b hb
  rw [interior_Ici] at hb
  have hbpos : 0 < b := lt_trans he hb
  have hl : 1 < Real.log b := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log he hb
  have hd : HasDerivAt (fun b : ℝ => Real.log b - Real.log (Real.log b))
      (b⁻¹ - b⁻¹ / Real.log b) b :=
    (Real.hasDerivAt_log hbpos.ne').sub ((Real.hasDerivAt_log hbpos.ne').log (by linarith))
  rw [hd.deriv, sub_pos]
  exact div_lt_self (inv_pos.mpr hbpos) hl

/-- threshold beyond which `ψ ∘ B` is continuous and strictly increasing -/
noncomputable def PL_X0 : ℝ := Real.exp (Real.exp (Real.exp 1))

lemma PL_B_ge {x : ℝ} (hx : PL_X0 ≤ x) : Real.exp 1 ≤ B x := by
  have h0 : 0 < PL_X0 := Real.exp_pos _
  have h1 : Real.exp (Real.exp 1) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_le_log h0 hx
  unfold B
  rw [← Real.log_exp (Real.exp 1)]
  exact Real.log_le_log (Real.exp_pos _) h1

lemma PL_logx_pos {x : ℝ} (hx : PL_X0 ≤ x) : 0 < Real.log x := by
  have h0 : 0 < PL_X0 := Real.exp_pos _
  have h1 : Real.exp (Real.exp 1) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_le_log h0 hx
  exact lt_of_lt_of_le (Real.exp_pos _) h1

lemma PL_psiB_strictMonoOn : StrictMonoOn (fun x => psi (B x)) (Ici PL_X0) := by
  intro x hx u hu hxu
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (show PL_X0 ≤ x from hx)
  have hBlt : B x < B u := by
    unfold B
    exact Real.log_lt_log (PL_logx_pos hx) (Real.log_lt_log hx0 hxu)
  have := PL_g_strictMonoOn (PL_B_ge hx) (PL_B_ge hu) hBlt
  unfold psi
  exact div_lt_div_of_pos_right this lam_pos

lemma PL_psiB_continuousOn : ContinuousOn (fun x => psi (B x)) (Ici PL_X0) := by
  intro x hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le (Real.exp_pos _) (show PL_X0 ≤ x from hx)).ne'
  have hl0 : Real.log x ≠ 0 := (PL_logx_pos hx).ne'
  have hB1 : 1 < B x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (1 : ℝ); linarith) (PL_B_ge hx)
  have hB0 : Real.log (Real.log x) ≠ 0 := by
    have : B x = Real.log (Real.log x) := rfl; linarith
  have hlB0 : Real.log (Real.log (Real.log x)) ≠ 0 := (Real.log_pos hB1).ne'
  have h3 : ContinuousAt (fun x => Real.log (Real.log (Real.log x))) x :=
    ((continuousAt_id.log hx0).log hl0).log hB0
  have h4 := h3.log hlB0
  exact ((h3.sub h4).div_const lam).continuousWithinAt

lemma PL_psiB_nonneg {x : ℝ} (hx : PL_X0 ≤ x) : 0 ≤ psi (B x) := by
  have hB1 : 1 < B x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (1 : ℝ); linarith) (PL_B_ge hx)
  have hlb : 0 < Real.log (B x) := Real.log_pos hB1
  have h1 : Real.log (Real.log (B x)) ≤ Real.log (B x) := by
    have := Real.log_le_sub_one_of_pos hlb; linarith
  exact div_nonneg (by linarith) lam_pos.le

lemma PL_theta_eq {u : ℝ} (hu : PL_X0 ≤ u) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : psi (B u) = (k : ℝ) + t) : theta u = t := by
  have hfl : ⌊psi (B u)⌋₊ = k := by
    rw [h, Nat.floor_eq_iff (by have := ht.1; positivity)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold theta m
  rw [hfl, h]; ring

/-- IVT on `[y, z]` for the phase map -/
lemma PL_hit {y z : ℝ} (hy : PL_X0 ≤ y) (hyz : y ≤ z) {c : ℝ}
    (hc : c ∈ Icc (psi (B y)) (psi (B z))) : ∃ u ∈ Icc y z, psi (B u) = c := by
  have hsub : Icc y z ⊆ Ici PL_X0 := fun u hu => le_trans hy hu.1
  exact intermediate_value_Icc hyz (PL_psiB_continuousOn.mono hsub) hc

/-! ## 3. continuity -/

/-- exact-phase points with room on both sides -/
lemma PL_exact_point {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (X : ℝ) :
    ∃ x, X ≤ x ∧ theta x = s :=
  ((phase_of_lam lam_pos s hs).and_eventually (eventually_ge_atTop X)).exists.imp
    fun _ h => ⟨h.2, h.1⟩

/-- local oscillation bound at an interior or left-end phase -/
theorem PL_R_osc_at (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ico (0 : ℝ) 1, |t - s| < δ → |R t - R s| ≤ ε := by
  set η := ε / 6 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp (PL_Rθ_osc hη)
  have hc : (0 : ℝ) < 1 + η := by linarith
  obtain ⟨x, hxX, hθx⟩ := PL_exact_point hs ((1 + η) * max X (max PL_X0 1))
  set y := x / (1 + η) with hydef
  set z := (1 + η) * x with hzdef
  have hM : max X (max PL_X0 1) ≤ y := by
    rw [hydef, le_div_iff₀ hc]; linarith [mul_comm (1 + η) (max X (max PL_X0 1))]
  have hyX : X ≤ y := le_trans (le_max_left _ _) hM
  have hy0 : PL_X0 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hy1 : 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hyx : (1 + η) * y = x := by rw [hydef]; field_simp
  have hylt : y < x := by rw [← hyx]; nlinarith
  have hxz : x < z := by rw [hzdef]; nlinarith
  have hx0 : PL_X0 ≤ x := le_trans hy0 hylt.le
  have hxX' : X ≤ x := le_trans hyX hylt.le
  -- every point of [y, z] is within 6η of R s
  have hclose : ∀ u ∈ Icc y z, |R (theta u) - R s| ≤ 6 * η := by
    intro u hu
    rw [← hθx]
    rcases le_total u x with hux | hxu
    · have h1 := hX y hyX u ⟨hu.1, by rw [hyx]; exact hux⟩
      have h2 := hX y hyX x ⟨hylt.le, by rw [hyx]⟩
      calc |R (theta u) - R (theta x)| = |(R (theta u) - R (theta y)) - (R (theta x) - R (theta y))| := by
            ring_nf
        _ ≤ |R (theta u) - R (theta y)| + |R (theta x) - R (theta y)| := abs_sub _ _
        _ ≤ 6 * η := by linarith
    · have := hX x hxX' u ⟨hxu, hu.2⟩
      linarith
  have hpy := PL_psiB_strictMonoOn hy0 hx0 hylt
  have hpz := PL_psiB_strictMonoOn hx0 (le_trans hx0 hxz.le) hxz
  have hφx : psi (B x) = (m x : ℝ) + s := by rw [← hθx]; unfold theta; ring
  refine ⟨min (psi (B x) - psi (B y)) (psi (B z) - psi (B x)), lt_min (by linarith) (by linarith), ?_⟩
  intro t ht htd
  rw [abs_lt] at htd
  have hd1 := min_le_left (psi (B x) - psi (B y)) (psi (B z) - psi (B x))
  have hd2 := min_le_right (psi (B x) - psi (B y)) (psi (B z) - psi (B x))
  obtain ⟨u, hu, hφu⟩ := PL_hit hy0 (le_trans hylt.le hxz.le)
    (c := (m x : ℝ) + t) ⟨by linarith, by linarith⟩
  have hθu : theta u = t := PL_theta_eq (le_trans hy0 hu.1) ht hφu
  have := hclose u hu
  rw [hθu] at this
  linarith

/-- the wrap: phases just below `1` are close to phase `0` -/
theorem PL_R_osc_wrap {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 1 - δ < t → t < 1 → |R t - R 0| ≤ ε := by
  set η := ε / 6 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp (PL_Rθ_osc hη)
  have hc : (0 : ℝ) < 1 + η := by linarith
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp ((psi_B_tendsto lam_pos).eventually_ge_atTop (1 : ℝ))
  obtain ⟨x, hxX, hθx⟩ := PL_exact_point (s := 0) ⟨le_rfl, one_pos⟩
    ((1 + η) * max X (max PL_X0 (max 1 X1)))
  set y := x / (1 + η) with hydef
  have hM : max X (max PL_X0 (max 1 X1)) ≤ y := by
    rw [hydef, le_div_iff₀ hc]; linarith [mul_comm (1 + η) (max X (max PL_X0 (max 1 X1)))]
  have hyX : X ≤ y := le_trans (le_max_left _ _) hM
  have hy0 : PL_X0 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hy1 : 1 ≤ y := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hyX1 : X1 ≤ y := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hyx : (1 + η) * y = x := by rw [hydef]; field_simp
  have hylt : y < x := by rw [← hyx]; nlinarith
  have hx0 : PL_X0 ≤ x := le_trans hy0 hylt.le
  have hclose : ∀ u ∈ Icc y x, |R (theta u) - R 0| ≤ 6 * η := by
    intro u hu
    rw [← hθx]
    have h1 := hX y hyX u ⟨hu.1, by rw [hyx]; exact hu.2⟩
    have h2 := hX y hyX x ⟨hylt.le, by rw [hyx]⟩
    calc |R (theta u) - R (theta x)| = |(R (theta u) - R (theta y)) - (R (theta x) - R (theta y))| := by
          ring_nf
      _ ≤ |R (theta u) - R (theta y)| + |R (theta x) - R (theta y)| := abs_sub _ _
      _ ≤ 6 * η := by linarith
  have hpy := PL_psiB_strictMonoOn hy0 hx0 hylt
  have hφx : psi (B x) = (m x : ℝ) := by
    have : theta x = psi (B x) - m x := rfl
    linarith
  have hm1 : 1 ≤ m x := by
    have h1 := hX1 x (le_trans hyX1 hylt.le)
    have : (1 : ℝ) ≤ (m x : ℝ) := by rw [← hφx]; exact h1
    exact_mod_cast this
  refine ⟨min 1 (psi (B x) - psi (B y)), lt_min one_pos (by linarith), ?_⟩
  intro t ht1 ht2
  have hd1 := min_le_left 1 (psi (B x) - psi (B y))
  have hd2 := min_le_right 1 (psi (B x) - psi (B y))
  have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith, ht2⟩
  have hk : (((m x - 1 : ℕ) : ℝ)) = (m x : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]; simp
  obtain ⟨u, hu, hφu⟩ := PL_hit hy0 hylt.le (c := ((m x - 1 : ℕ) : ℝ) + t)
    ⟨by rw [hk]; linarith, by rw [hk]; linarith⟩
  have hθu : theta u = t := PL_theta_eq (le_trans hy0 hu.1) ht0 hφu
  have := hclose u hu
  rw [hθu] at this
  linarith

/-- **`R` is continuous on `[0,1)`.** -/
theorem R_continuousOn_Ico : ContinuousOn R (Ico (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ, hδ, h⟩ := PL_R_osc_at s hs (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  rw [Real.dist_eq] at htd ⊢
  exact lt_of_le_of_lt (h t ht htd) (half_lt_self hε)

/-- **The wrap: `R(1−) = R(0)`.** -/
theorem R_tendsto_wrap : Tendsto R (𝓝[<] (1 : ℝ)) (𝓝 (R 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := PL_R_osc_wrap (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  rw [Real.dist_eq] at htd ⊢
  have ht1 : t < 1 := ht
  have : 1 - δ < t := by rw [abs_lt] at htd; linarith
  exact lt_of_le_of_lt (h t this ht1) (half_lt_self hε)

/-- `R` closed up at `1` by its value at `0` -/
noncomputable def Rbar (t : ℝ) : ℝ := if t = 1 then R 0 else R t

lemma Rbar_eq {t : ℝ} (ht : t < 1) : Rbar t = R t := by
  unfold Rbar; rw [if_neg ht.ne]

theorem Rbar_continuousOn : ContinuousOn Rbar (Icc (0 : ℝ) 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · -- t = 1: left limit
    subst h1
    have hIcc : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := by
      ext u; simp only [mem_Icc, mem_insert_iff, mem_Ico]; constructor
      · rintro ⟨h0, h1⟩; rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h0, h⟩
      · rintro (h | ⟨h0, h⟩)
        · subst h; norm_num
        · exact ⟨h0, h.le⟩
    rw [hIcc, ContinuousWithinAt, nhdsWithin_insert, Rbar, if_pos rfl]
    refine tendsto_sup.mpr ⟨?_, ?_⟩
    · rw [tendsto_pure_left]; intro U hU; simpa [Rbar] using mem_of_mem_nhds hU
    · have hR := R_tendsto_wrap.mono_left
        (nhdsWithin_mono (1 : ℝ) (show Ico (0 : ℝ) 1 ⊆ Iio 1 from fun u hu => hu.2))
      refine hR.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (Rbar_eq hu.2).symm
  · -- t < 1
    have hcR : ContinuousWithinAt R (Ico 0 1) t := R_continuousOn_Ico t ⟨ht.1, h1⟩
    have hloc : Icc (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] t := self_mem_nhdsWithin
    have hnear : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, u < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds h1)
    have hsame : 𝓝[Icc (0 : ℝ) 1] t = 𝓝[Ico (0 : ℝ) 1] t := by
      refine nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds h1) ?_
      ext u; simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_Iio]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, b.le⟩, c⟩
    rw [ContinuousWithinAt, hsame, Rbar_eq h1]
    refine hcR.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with u hu
    exact (Rbar_eq hu).symm

/-- **L43 (Plasma AI wiki): `R` is continuous on the phase circle `ℝ/ℤ`**, i.e. the
`1`-periodic function `t ↦ R(fract t)` is continuous on `ℝ` (this includes the wrap point). -/
theorem R_continuous : Continuous (fun t : ℝ => R (Int.fract t)) := by
  have h := Rbar_continuousOn.comp_fract'' (by simp [Rbar])
  refine h.congr fun t => ?_
  simp only [Function.comp]
  exact Rbar_eq (Int.fract_lt_one t)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.R_continuousOn_Ico
#print axioms OAI.TotientAsymptotic.Erdos417F.R_tendsto_wrap
#print axioms OAI.TotientAsymptotic.Erdos417F.R_continuous
