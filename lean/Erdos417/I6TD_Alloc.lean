import Erdos417.I6Tail

/-!
# Piece TAIL, part td ((b1') deep collisions): the allocation step (helper BD-72, 26 Dec 2026)

Paper: MSE6_b1/NOTES.md Steps 2b, 3, 5 (PC, 23 Dec). The (b1') piece `td` of `tail_bound_of_split` is bounded in
three deterministic steps, with the arithmetic inputs as named hypotheses.

* `pair_reduction` (**Lemma PS**, PROVED): `(Q − 1) m = (Q' − 1) m'`, `m, m' > 0`, `g = gcd m m'` give
  `Q = (m'/g) n + 1`, `Q' = (m/g) n + 1` for one `n`. A deep partner is a prime pair on two linear forms.
* `box_logcap` (**log-cap per box**, PROVED): for a box `B` of witnesses with weights `0 ≤ c ≤ c_B`,
  `Σ_{η ∈ B, N η ≥ 1} c η ≤ c_B · min(#B, Σ_B N)`, and with the upper-sieve input
  `Σ_B N ≤ K_B e^{−σ_B} #B` (hypothesis `hsieve`, count input) `≤ c_B #B min(1, K_B e^{−σ_B})`.
* `slack_integral_le` (**slack law**, PROVED): `λ > 0, K > 0`:
  `∫_{σ > 0} min(1, K e^{−σ}) λ e^{−λσ} dσ ≤ λ (1 + (log K)⁺)`.
* `alloc_split`, `alloc_lipschitz`, `alloc_avg`, `log_Ks_expL` (**allocation split**, PROVED):
  `log(K_s e^{L}) = log K_s + L`, `(a + L)⁺ ≤ a⁺ + L⁺`, `|(a+L)⁺ − (b+L)⁺| ≤ |a − b|`, and the average over the lower
  values `m` with weights `p_m ≥ 0`: `Σ p_m (log K_s + L_m)⁺ ≤ (Σ p_m)(log K_s)⁺ + Σ p_m L_m⁺`. So the sieve constant
  costs only `(log K_s)⁺` and the allocation fluctuation `L_m` enters only through `E[L_m⁺]`.
* `slack_alloc_le`: the two combined, `∫ min(1, K_s e^{L} e^{−σ}) λ e^{−λσ} ≤ λ(1 + (log K_s)⁺ + L⁺)`.
* `td_bound_of_boxes` and `tail_bound_of_split_alloc`: from the Step 2b reduction (hypothesis `h2b`:
  `‖td ρ‖ ≤ Σ_boxes Σ_{η: N η ≥ 1} c ρ η`, PROVED on paper by positivity and the triangle inequality, kept as a hypothesis
  because the witnesses are abstract here) and the per-box sieve input, `‖td ρ‖ ≤ Σ_b c_b #B_b min(1, K_b e^{−σ_b})`,
  inserted into `tail_bound_of_split`.
Named hypotheses (NOT proved here): `h2b` (Step 2b, paper PROVED), `hsieve` (pair sieve, Selberg / BT-1 Lemma E2:
the count input), the law of `L_m` and of the slack `σ` (model, EVIDENCE). This is not Lemma AFF (thread D),
which is the collision transfer `f ↦ f + r g(f)`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Set MeasureTheory Real

/-! ## 1. Lemma PS -/

/-- **Lemma PS, core.** `a m = a' m'`, `m, m' > 0`, `g = gcd m m'` ⇒ `a = (m'/g) n`, `a' = (m/g) n`. -/
theorem pair_reduction_core (a a' m m' : ℕ) (hm : 0 < m) (hm' : 0 < m') (h : a * m = a' * m') :
    ∃ n, a = m' / Nat.gcd m m' * n ∧ a' = m / Nat.gcd m m' * n := by
  set g := Nat.gcd m m' with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨u, hu⟩ : g ∣ m := Nat.gcd_dvd_left m m'
  obtain ⟨u', hu'⟩ : g ∣ m' := Nat.gcd_dvd_right m m'
  have hmu : m / g = u := by rw [hu]; exact Nat.mul_div_cancel_left u hg0
  have hmu' : m' / g = u' := by rw [hu']; exact Nat.mul_div_cancel_left u' hg0
  have hcop : Nat.Coprime u u' := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := m') hg0
    rwa [← hg, hmu, hmu'] at this
  have hu'0 : 0 < u' := by rw [← hmu']; exact Nat.div_pos (Nat.gcd_le_right _ hm') hg0
  have h2 : a * u = a' * u' := by
    have : g * (a * u) = g * (a' * u') := by
      calc g * (a * u) = a * (g * u) := by ring
        _ = a' * (g * u') := by rw [← hu, ← hu', h]
        _ = g * (a' * u') := by ring
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hdvd : u' ∣ a := by
    have : u' ∣ a * u := ⟨a', by rw [h2]; ring⟩
    exact (Nat.Coprime.dvd_mul_right hcop.symm).mp this
  obtain ⟨n, hn⟩ := hdvd
  refine ⟨n, ?_, ?_⟩
  · rw [hmu', hn]
  · rw [hmu]
    have : u' * a' = u' * (u * n) := by
      calc u' * a' = a * u := by rw [h2]; ring
        _ = u' * (u * n) := by rw [hn]; ring
    have := Nat.eq_of_mul_eq_mul_left hu'0 this
    rw [this]

/-- **Lemma PS** (MSE6 Step 5): a deep partner `Q'` of the top prime `Q` with lower values `m, m'`
(`(Q − 1) m = (Q' − 1) m'`) lies on the pair of linear forms `Q = (m'/g) n + 1`, `Q' = (m/g) n + 1`. -/
theorem pair_reduction (Q Q' m m' : ℕ) (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') (hm : 0 < m) (hm' : 0 < m')
    (h : (Q - 1) * m = (Q' - 1) * m') :
    ∃ n, Q = m' / Nat.gcd m m' * n + 1 ∧ Q' = m / Nat.gcd m m' * n + 1 := by
  obtain ⟨n, h1, h2⟩ := pair_reduction_core (Q - 1) (Q' - 1) m m' hm hm' h
  exact ⟨n, by omega, by omega⟩

/-! ## 2. Log-cap per box -/

/-- **Log-cap per box.** Witnesses `η ∈ B` with `N η ≥ 1` partners, weights `0 ≤ c η ≤ cB`. -/
theorem box_logcap {α : Type*} (B : Finset α) (N : α → ℕ) (c : α → ℝ) (cB : ℝ)
    (hc0 : ∀ η ∈ B, 0 ≤ c η) (hcB : ∀ η ∈ B, c η ≤ cB) :
    ∑ η ∈ B.filter (fun η => 1 ≤ N η), c η ≤ cB * min (B.card : ℝ) (∑ η ∈ B, (N η : ℝ)) := by
  set S := B.filter (fun η => 1 ≤ N η)
  have hcB0 : 0 ≤ cB ∨ S = ∅ := by
    by_cases hS : S = ∅
    · exact Or.inr hS
    · obtain ⟨η, hη⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hηB : η ∈ B := (Finset.mem_filter.mp hη).1
      exact Or.inl ((hc0 η hηB).trans (hcB η hηB))
  rcases hcB0 with hcB0 | hS
  · have h1 : ∑ η ∈ S, c η ≤ cB * S.card := by
      have := Finset.sum_le_sum (s := S) (fun η hη => hcB η (Finset.mem_filter.mp hη).1)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using this
    have h2 : (S.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_filter_le _ _
    have h3 : (S.card : ℝ) ≤ ∑ η ∈ B, (N η : ℝ) := by
      calc (S.card : ℝ) = ∑ η ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ η ∈ S, (N η : ℝ) := Finset.sum_le_sum fun η hη => by
            exact_mod_cast (Finset.mem_filter.mp hη).2
        _ ≤ ∑ η ∈ B, (N η : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left (le_min h2 h3) hcB0)
  · rw [hS, Finset.sum_empty]
    -- empty: right side is `cB * min (#B) (Σ N)`; need it ≥ 0
    by_cases hB : B = ∅
    · simp [hB]
    · -- every η ∈ B has N η = 0, so Σ N = 0
      have hN : ∀ η ∈ B, N η = 0 := by
        intro η hη
        by_contra hne
        have : η ∈ S := Finset.mem_filter.mpr ⟨hη, by omega⟩
        rw [hS] at this; simp at this
      have : ∑ η ∈ B, (N η : ℝ) = 0 := Finset.sum_eq_zero fun η hη => by simp [hN η hη]
      rw [this, min_eq_right (Nat.cast_nonneg _), mul_zero]

/-- **Log-cap with the upper-sieve input** `Σ_B N ≤ K e^{−σ} #B` (hypothesis `hsieve`). -/
theorem box_logcap_sieve {α : Type*} (B : Finset α) (N : α → ℕ) (c : α → ℝ) (cB K σ : ℝ)
    (hc0 : ∀ η ∈ B, 0 ≤ c η) (hcB : ∀ η ∈ B, c η ≤ cB) (hcB0 : 0 ≤ cB)
    (hsieve : ∑ η ∈ B, (N η : ℝ) ≤ K * exp (-σ) * B.card) :
    ∑ η ∈ B.filter (fun η => 1 ≤ N η), c η ≤ cB * B.card * min 1 (K * exp (-σ)) := by
  refine (box_logcap B N c cB hc0 hcB).trans ?_
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have : min (B.card : ℝ) (∑ η ∈ B, (N η : ℝ)) ≤ B.card * min 1 (K * exp (-σ)) := by
    rw [mul_min_of_nonneg _ _ hB, mul_one]
    exact min_le_min le_rfl (by linarith [hsieve])
  calc cB * min (B.card : ℝ) (∑ η ∈ B, (N η : ℝ)) ≤ cB * (B.card * min 1 (K * exp (-σ))) :=
        mul_le_mul_of_nonneg_left this hcB0
    _ = _ := by ring

/-! ## 3. The slack law -/

theorem integrableOn_slack (K lam c : ℝ) (hK : 0 < K) (hl : 0 < lam) :
    IntegrableOn (fun σ => min 1 (K * exp (-σ)) * (lam * exp (-lam * σ))) (Ioi c) := by
  have hg : IntegrableOn (fun σ => lam * exp (-lam * σ)) (Ioi c) :=
    (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) c).const_mul lam
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun σ => ?_)
  · exact (((continuous_const.min (continuous_const.mul (continuous_exp.comp continuous_neg))).mul
      (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
  · have h0 : 0 ≤ min 1 (K * exp (-σ)) := le_min zero_le_one (by positivity)
    have h1 : min 1 (K * exp (-σ)) ≤ 1 := min_le_left _ _
    have hp : 0 ≤ lam * exp (-lam * σ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hp)]
    calc min 1 (K * exp (-σ)) * (lam * exp (-lam * σ)) ≤ 1 * (lam * exp (-lam * σ)) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ = _ := one_mul _

/-- **Slack law.** `∫_{σ>0} min(1, K e^{−σ}) λ e^{−λσ} dσ ≤ λ (1 + (log K)⁺)`. -/
theorem slack_integral_le (K lam : ℝ) (hK : 0 < K) (hl : 0 < lam) :
    ∫ σ in Ioi (0 : ℝ), min 1 (K * exp (-σ)) * (lam * exp (-lam * σ)) ≤ lam * (1 + max (log K) 0) := by
  set s0 := max (log K) 0 with hs0
  have hs0n : 0 ≤ s0 := le_max_right _ _
  set f := fun σ : ℝ => min 1 (K * exp (-σ)) * (lam * exp (-lam * σ)) with hf
  have hI : ∫ σ in Ioi (0 : ℝ), f σ = (∫ σ in Ioc 0 s0, f σ) + ∫ σ in Ioi s0, f σ := by
    rw [← Ioc_union_Ioi_eq_Ioi hs0n]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_slack K lam 0 hK hl).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_slack K lam s0 hK hl))
  -- piece 1: f ≤ λ on (0, s0]
  have hA : ∫ σ in Ioc 0 s0, f σ ≤ lam * s0 := by
    have hb : ∀ σ ∈ Ioc (0 : ℝ) s0, ‖f σ‖ ≤ lam := by
      intro σ hσ
      have h0 : 0 ≤ min 1 (K * exp (-σ)) := le_min zero_le_one (by positivity)
      have h1 : min 1 (K * exp (-σ)) ≤ 1 := min_le_left _ _
      have he : exp (-lam * σ) ≤ 1 := by
        rw [exp_le_one_iff]; nlinarith [hσ.1]
      have hp : 0 ≤ lam * exp (-lam * σ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hp)]
      calc min 1 (K * exp (-σ)) * (lam * exp (-lam * σ)) ≤ 1 * (lam * 1) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left he hl.le) hp zero_le_one
        _ = lam := by ring
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) s0)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hb
    have hv : (volume : Measure ℝ).real (Ioc 0 s0) = s0 := by
      rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hv] at this
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
  -- piece 2: f ≤ K λ e^{−(1+λ)σ} on (s0, ∞)
  have hB : ∫ σ in Ioi s0, f σ ≤ lam := by
    have hmono : ∫ σ in Ioi s0, f σ ≤ ∫ σ in Ioi s0, K * lam * exp (-(1 + lam) * σ) := by
      refine setIntegral_mono_on (integrableOn_slack K lam s0 hK hl)
        ((integrableOn_exp_mul_Ioi (by linarith : -(1 + lam) < 0) s0).const_mul (K * lam))
        measurableSet_Ioi fun σ _ => ?_
      have h1 : min 1 (K * exp (-σ)) ≤ K * exp (-σ) := min_le_right _ _
      have hp : 0 ≤ lam * exp (-lam * σ) := by positivity
      calc f σ ≤ K * exp (-σ) * (lam * exp (-lam * σ)) := mul_le_mul_of_nonneg_right h1 hp
        _ = K * lam * (exp (-σ) * exp (-lam * σ)) := by ring
        _ = K * lam * exp (-(1 + lam) * σ) := by rw [← exp_add]; ring_nf
    have hval : ∫ σ in Ioi s0, K * lam * exp (-(1 + lam) * σ) =
        K * lam * (exp (-(1 + lam) * s0) / (1 + lam)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(1 + lam) < 0) s0]
      congr 1; field_simp
    have hKs : K * exp (-(1 + lam) * s0) ≤ 1 := by
      have hK' : K ≤ exp s0 := by
        calc K = exp (log K) := (exp_log hK).symm
          _ ≤ exp s0 := exp_le_exp.mpr (le_max_left _ _)
      have e : exp (-(1 + lam) * s0) = exp (-s0) * exp (-lam * s0) := by rw [← exp_add]; ring_nf
      rw [e]
      have h2 : exp (-lam * s0) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
      have h3 : K * exp (-s0) ≤ 1 := by
        calc K * exp (-s0) ≤ exp s0 * exp (-s0) := mul_le_mul_of_nonneg_right hK' (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
      calc K * (exp (-s0) * exp (-lam * s0)) = (K * exp (-s0)) * exp (-lam * s0) := by ring
        _ ≤ 1 * 1 := mul_le_mul h3 h2 (exp_pos _).le zero_le_one
        _ = 1 := by ring
    rw [hval] at hmono
    refine hmono.trans ?_
    have h1l : 0 < 1 + lam := by linarith
    have : K * lam * (exp (-(1 + lam) * s0) / (1 + lam)) =
        lam * (K * exp (-(1 + lam) * s0)) / (1 + lam) := by ring
    rw [this, div_le_iff₀ h1l]
    nlinarith [mul_le_mul_of_nonneg_left hKs hl.le]
  show ∫ σ in Ioi (0 : ℝ), f σ ≤ lam * (1 + s0)
  rw [hI]; linarith

/-! ## 4. The allocation split -/

theorem log_Ks_expL (Ks L : ℝ) (hKs : 0 < Ks) : log (Ks * exp L) = log Ks + L := by
  rw [log_mul hKs.ne' (exp_pos L).ne', log_exp]

theorem alloc_split (a L : ℝ) : max (a + L) 0 ≤ max a 0 + max L 0 :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem alloc_lipschitz (a b L : ℝ) : |max (a + L) 0 - max (b + L) 0| ≤ |a - b| := by
  have := abs_max_sub_max_le_abs (a + L) (b + L) 0
  simpa using this

/-- Average over the lower values `m`: the sieve constant costs `(log K_s)⁺`, the fluctuation `E[L⁺]`. -/
theorem alloc_avg {M : Type*} (S : Finset M) (p L : M → ℝ) (hp : ∀ m ∈ S, 0 ≤ p m) (a : ℝ) :
    ∑ m ∈ S, p m * max (a + L m) 0 ≤ (∑ m ∈ S, p m) * max a 0 + ∑ m ∈ S, p m * max (L m) 0 := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m hm => ?_
  have := mul_le_mul_of_nonneg_left (alloc_split a (L m)) (hp m hm)
  linarith

/-- Slack law with `K = K_s e^{L}`. -/
theorem slack_alloc_le (Ks L lam : ℝ) (hKs : 0 < Ks) (hl : 0 < lam) :
    ∫ σ in Ioi (0 : ℝ), min 1 (Ks * exp L * exp (-σ)) * (lam * exp (-lam * σ)) ≤
      lam * (1 + max (log Ks) 0 + max L 0) := by
  have h := slack_integral_le (Ks * exp L) lam (by positivity) hl
  rw [log_Ks_expL Ks L hKs] at h
  have := mul_le_mul_of_nonneg_left (alloc_split (log Ks) L) hl.le
  linarith

/-! ## 5. Assembly: td bound and the tail -/

/-- **td from boxes.** `h2b`: Step 2b reduction (hypothesis); `hsieve`: per-box upper sieve (count input). -/
theorem td_bound_of_boxes {α β : Type*} (td : ℝ → ℂ) (boxes : Finset β) (Bx : β → Finset α)
    (N : α → ℕ) (c : ℝ → α → ℝ) (cB K σ : β → ℝ)
    (h2b : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖td ρ‖ ≤ ∑ b ∈ boxes, ∑ η ∈ (Bx b).filter (fun η => 1 ≤ N η), c ρ η)
    (hc0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ boxes, ∀ η ∈ Bx b, 0 ≤ c ρ η)
    (hcB : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ boxes, ∀ η ∈ Bx b, c ρ η ≤ cB b)
    (hcB0 : ∀ b ∈ boxes, 0 ≤ cB b)
    (hsieve : ∀ b ∈ boxes, ∑ η ∈ Bx b, (N η : ℝ) ≤ K b * exp (-σ b) * (Bx b).card) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖td ρ‖ ≤
      ∑ b ∈ boxes, cB b * (Bx b).card * min 1 (K b * exp (-σ b)) := by
  intro ρ hρ
  refine (h2b ρ hρ).trans (Finset.sum_le_sum fun b hb => ?_)
  exact box_logcap_sieve (Bx b) N (c ρ) (cB b) (K b) (σ b) (hc0 ρ hρ b hb) (hcB ρ hρ b hb) (hcB0 b hb)
    (hsieve b hb)

/-- **Piece TAIL with td from the allocation step.** -/
theorem tail_bound_of_split_alloc {α β : Type*} (t tc ts td tb : ℝ → ℂ) (Tc Ts Ksup : ℝ)
    (S1 S2 : Set ℕ) (M X : ℕ) (V U Wf : Finset ℕ)
    (boxes : Finset β) (Bx : β → Finset α) (N : α → ℕ) (c : ℝ → α → ℝ) (cB K σ : β → ℝ)
    (hsplit : ∀ ρ ∈ Icc (0 : ℝ) 1, t ρ = tc ρ + ts ρ + td ρ + tb ρ)
    (hc : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖tc ρ‖ ≤ Tc)
    (hs : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖ts ρ‖ ≤ Ts)
    (h2b : ∀ ρ ∈ Icc (0 : ℝ) 1,
      ‖td ρ‖ ≤ ∑ b ∈ boxes, ∑ η ∈ (Bx b).filter (fun η => 1 ≤ N η), c ρ η)
    (hc0 : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ boxes, ∀ η ∈ Bx b, 0 ≤ c ρ η)
    (hcB : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ b ∈ boxes, ∀ η ∈ Bx b, c ρ η ≤ cB b)
    (hcB0 : ∀ b ∈ boxes, 0 ≤ cB b)
    (hsieve : ∀ b ∈ boxes, ∑ η ∈ Bx b, (N η : ℝ) ≤ K b * exp (-σ b) * (Bx b).card)
    (hK : 0 ≤ Ksup)
    (hTL : ∀ ρ ∈ Icc (0 : ℝ) 1, ‖tb ρ‖ ≤ Ksup * ∑ v ∈ V.filter (fun v => X < v), (1 : ℝ) / v)
    (hV : ∀ v ∈ V, v ∈ Erdos417.BC.VS (S1 ∪ S2) ∧ v ≤ M)
    (hU : ∀ u ∈ Erdos417.BC.VS S1, u ≤ M → u ∈ U)
    (hW : ∀ w ∈ Erdos417.BC.VS S2, w ≤ M → w ∈ Wf) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ‖t ρ‖ ≤ Tc + Ts +
      (∑ b ∈ boxes, cB b * (Bx b).card * min 1 (K b * exp (-σ b))) +
      Ksup * ∑ u ∈ U, (1 / (u : ℝ)) * ∑ w ∈ Wf.filter (fun w => X < u * w), (1 : ℝ) / w :=
  tail_bound_of_split t tc ts td tb Tc Ts _ Ksup S1 S2 M X V U Wf hsplit hc hs
    (td_bound_of_boxes td boxes Bx N c cB K σ h2b hc0 hcB hcB0 hsieve) hK hTL hV hU hW

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.pair_reduction
#print axioms OAI.TotientAsymptotic.Erdos417F.box_logcap_sieve
#print axioms OAI.TotientAsymptotic.Erdos417F.slack_integral_le
#print axioms OAI.TotientAsymptotic.Erdos417F.alloc_avg
#print axioms OAI.TotientAsymptotic.Erdos417F.alloc_lipschitz
#print axioms OAI.TotientAsymptotic.Erdos417F.slack_alloc_le
#print axioms OAI.TotientAsymptotic.Erdos417F.td_bound_of_boxes
#print axioms OAI.TotientAsymptotic.Erdos417F.tail_bound_of_split_alloc
