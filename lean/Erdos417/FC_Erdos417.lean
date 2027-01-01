import Erdos417.Unconditional

/-!
# Erdős #417 in the exact form of google-deepmind/formal-conjectures (coordinator, 30 Dec 2026)

`formal-conjectures` (FormalConjectures/ErdosProblems/417.lean, Apache-2.0, read on 30 Dec 2026 from the
main branch) states part (ii) as `∃ L > 1, Tendsto fcRatio atTop (𝓝 L)`, i.e. "the limit EXISTS and is
> 1". The existence half is part (i), which is open (our evidence points to NO). We therefore prove the
honest conditional form, in their exact formulation (ENNReal, `ncard`, numerator over `range totient`,
which contains `φ 0 = 0`):

  `fc_part_ii_conditional : ∀ L, Tendsto fcRatio atTop (𝓝 L) → 1 < L`,

and the reduction of their part (i) to the constancy of OpenAI's phase function `R`. Built on OpenAI's Lean
formalisation of "An asymptotic formula for the number of totients" (Sept 2026) and our reduction.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

/-- The ratio exactly as in formal-conjectures' `erdos_417.parts.i/ii`. -/
noncomputable def fcRatio (x : ℝ) : ENNReal :=
  ({ k | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x }.ncard : ENNReal) /
    ((Nat.totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ENNReal)

lemma fc_den_eq {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ℝ) = V' x := by
  have hset : Nat.totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x } =
      ↑((Finset.Icc 1 ⌊x⌋₊).image Nat.totient) := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨m, ⟨h1, Nat.le_floor h2⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨m, ⟨h1, (Nat.le_floor_iff hx).mp h2⟩, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  rfl

lemma fc_num_eq {x : ℝ} (hx : 0 ≤ x) :
    ({ k | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x }.ncard : ℝ) = V x + 1 := by
  classical
  have hset : { k | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x } =
      ↑(insert 0 ((Finset.Icc 1 ⌊x⌋₊).filter IsTotient)) := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_range, Finset.coe_insert, Finset.coe_filter,
      Finset.mem_Icc, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨n, rfl⟩, hk⟩
      by_cases h0 : n.totient = 0
      · exact Or.inl h0
      · refine Or.inr ⟨⟨Nat.pos_of_ne_zero h0, Nat.le_floor hk⟩, n, ?_, rfl⟩
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp at h0
        · exact hn
    · rintro (rfl | ⟨⟨h1, h2⟩, n, hn, rfl⟩)
      · exact ⟨⟨0, Nat.totient_zero⟩, by simpa using hx⟩
      · exact ⟨⟨n, rfl⟩, (Nat.le_floor_iff hx).mp h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem]
  · unfold V
    push_cast
    rfl
  · simp

lemma V'_ge_pow (n : ℕ) {x : ℝ} (hx : (2 : ℝ) ^ n ≤ x) : (n : ℝ) ≤ V' x := by
  unfold V'
  have hsub : (Finset.range n).image (fun j => 2 ^ j) ⊆ (Finset.Icc 1 ⌊x⌋₊).image Nat.totient := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    refine Finset.mem_image.mpr ⟨2 ^ (j + 1), Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, ?_⟩, ?_⟩
    · apply Nat.le_floor
      have h1 : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) hj
      exact h1.trans hx
    · rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp
  have hcard : ((Finset.range n).image (fun j => 2 ^ j)).card = n := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective le_rfl), Finset.card_range]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact_mod_cast this

lemma V'_tendsto_atTop : Tendsto V' atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(2 : ℝ) ^ (⌈b⌉₊), fun x hx => ?_⟩
  exact (Nat.le_ceil b).trans (V'_ge_pow _ hx)

/-- **formal-conjectures #417 (ii), honest conditional form**: if the ratio of `erdos_417.parts.ii`
converges (in `ENNReal`) to `L`, then `L > 1`. No hypotheses; standard axioms. -/
theorem fc_part_ii_conditional (L : ENNReal) (hL : Tendsto fcRatio atTop (𝓝 L)) : 1 < L := by
  rcases eq_or_ne L ⊤ with rfl | hLt
  · exact ENNReal.one_lt_top
  -- eventually the denominator is a positive real, so fcRatio = ofReal ((V+1)/V')
  have hV'big : ∀ᶠ x : ℝ in atTop, 1 ≤ V' x := V'_tendsto_atTop.eventually_ge_atTop 1
  have hx0 : ∀ᶠ x : ℝ in atTop, 0 ≤ x := eventually_ge_atTop 0
  have heq : ∀ᶠ x : ℝ in atTop, fcRatio x = ENNReal.ofReal ((V x + 1) / V' x) := by
    filter_upwards [hV'big, hx0] with x h1 h0
    have hd := fc_den_eq h0
    have hn := fc_num_eq h0
    unfold fcRatio
    have hdpos : (0 : ℝ) < V' x := by linarith
    rw [ENNReal.ofReal_div_of_pos hdpos, ← hn, ← hd, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hreal : Tendsto (fun x => (V x + 1) / V' x) atTop (𝓝 L.toReal) := by
    have h1 : Tendsto (fun x => (fcRatio x).toReal) atTop (𝓝 L.toReal) :=
      (ENNReal.tendsto_toReal hLt).comp hL
    refine h1.congr' ?_
    filter_upwards [heq, hV'big] with x hx h1x
    rw [hx, ENNReal.toReal_ofReal]
    have : (0 : ℝ) < V' x := by linarith
    have hV : 0 ≤ V x := by unfold V; positivity
    positivity
  have hinv : Tendsto (fun x => 1 / V' x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop V'_tendsto_atTop
  have hVV : Tendsto (fun x => V x / V' x) atTop (𝓝 L.toReal) := by
    have := hreal.sub hinv
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hV'big] with x h1x
    have : V' x ≠ 0 := by linarith
    field_simp
    ring
  have h1 := erdos417_unconditional.2.2 L.toReal hVV
  have h2 : ENNReal.ofReal 1 < ENNReal.ofReal L.toReal :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h1
  rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hLt] at h2

/-- **formal-conjectures #417 (i), reduced**: the ratio of `erdos_417.parts.i` has a finite limit iff
OpenAI's phase function `R` is constant on `[0,1)`. -/
theorem fc_part_i_iff_finite :
    (∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c :=
  erdos417_unconditional.2.1


/-- `fcRatio` agrees eventually with `ofReal ((V+1)/V')`. -/
lemma fc_eq_ofReal : ∀ᶠ x : ℝ in atTop, fcRatio x = ENNReal.ofReal ((V x + 1) / V' x) := by
  filter_upwards [V'_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop 0] with x h1 h0
  unfold fcRatio
  have hdpos : (0 : ℝ) < V' x := by linarith
  rw [ENNReal.ofReal_div_of_pos hdpos, ← fc_num_eq h0, ← fc_den_eq h0, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- **formal-conjectures #417 (i), exact form, reduced**: `erdos_417.parts.i` (an `ENNReal` limit of
their ratio exists) holds iff OpenAI's phase function `R` is constant on `[0,1)`. No hypotheses. -/
theorem fc_part_i_iff :
    (∃ L : ENNReal, Tendsto fcRatio atTop (𝓝 L)) ↔ ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c := by
  rw [← erdos417_unconditional.2.1]
  have hinv : Tendsto (fun x => 1 / V' x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop V'_tendsto_atTop
  have hV'big : ∀ᶠ x : ℝ in atTop, 1 ≤ V' x := V'_tendsto_atTop.eventually_ge_atTop 1
  have hsplit : ∀ᶠ x : ℝ in atTop, (V x + 1) / V' x = V x / V' x + 1 / V' x := by
    filter_upwards [hV'big] with x hx
    have : V' x ≠ 0 := by linarith
    field_simp
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨r0, hr0, hev⟩ := ev_lower (totient_asymptotic_formula : HypTA) hypL73
    -- the ratio is eventually bounded, so L ≠ ⊤
    have hbd : ∀ᶠ x : ℝ in atTop, fcRatio x ≤ ENNReal.ofReal (1 / r0 + 1) := by
      filter_upwards [fc_eq_ofReal, hev, hV'big, hsplit] with x hx he h1 hs
      rw [hx, hs]
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨hlo, -, hV⟩ := he
      have hV'pos : 0 < V' x := by linarith
      have hq : V x / V' x ≤ 1 / r0 := by
        rw [div_le_div_iff₀ hV'pos hr0]
        have := (le_div_iff₀ hV).mp hlo
        nlinarith
      have hinv1 : 1 / V' x ≤ 1 := by rw [div_le_one hV'pos]; exact h1
      linarith
    have hLt : L ≠ ⊤ := by
      intro hT
      subst hT
      have := (hL.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := 1 / r0 + 1))))
      obtain ⟨x, hx1, hx2⟩ := (this.and hbd).exists
      exact absurd hx2 (not_le.mpr hx1)
    refine ⟨L.toReal, ?_⟩
    have h1 : Tendsto (fun x => (V x + 1) / V' x) atTop (𝓝 L.toReal) := by
      refine ((ENNReal.tendsto_toReal hLt).comp hL).congr' ?_
      filter_upwards [fc_eq_ofReal, hV'big] with x hx h1x
      simp only [Function.comp, hx]
      rw [ENNReal.toReal_ofReal]
      have : (0 : ℝ) < V' x := by linarith
      have hV : 0 ≤ V x := by unfold V; positivity
      positivity
    have := h1.sub hinv
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hsplit] with x hx
    rw [hx]; ring
  · rintro ⟨L, hL⟩
    refine ⟨ENNReal.ofReal L, ?_⟩
    have h1 : Tendsto (fun x => (V x + 1) / V' x) atTop (𝓝 L) := by
      have := hL.add hinv
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [hsplit] with x hx
      rw [hx]
    exact ((ENNReal.continuous_ofReal.tendsto L).comp h1).congr' (fc_eq_ofReal.mono fun x hx => hx.symm)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.fc_part_ii_conditional
#print axioms OAI.TotientAsymptotic.Erdos417F.V'_tendsto_atTop
#print axioms OAI.TotientAsymptotic.Erdos417F.fc_part_i_iff_finite
#print axioms OAI.TotientAsymptotic.Erdos417F.fc_part_i_iff
