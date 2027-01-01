import Erdos417.LossLinkV2

/-!
# Uniform bound `V(y/k) ≤ C k^{-1/2} V(y)` (agent R3-S6, 25 Dec 2026)

From `V_scaling` at `c = 1/2` and `c = 2`, monotonicity of `V`, and `V z ≤ z` for `z ≥ 0`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
open Filter

lemma R3S6_V_le_self {z : ℝ} (hz : 0 ≤ z) : V z ≤ z := by
  classical
  rw [V_eq_card]
  have h1 : (S z).card ≤ ⌊z⌋₊ := by
    unfold S
    calc ((Finset.Icc 1 ⌊z⌋₊).filter IsTotient).card ≤ (Finset.Icc 1 ⌊z⌋₊).card :=
          Finset.card_filter_le _ _
      _ = ⌊z⌋₊ := by simp
  calc ((S z).card : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ z := Nat.floor_le hz

/-- the two scaling consequences used below -/
lemma R3S6_z0 : ∃ z₀ : ℝ, 1 ≤ z₀ ∧ ∀ z : ℝ, z₀ ≤ z →
    V (z / 2) ≤ 0.7 * V z ∧ 1.5 * V z ≤ V (2 * z) := by
  have hA := (tendsto_order.1 (V_scaling (1/2) (by norm_num))).2 0.7 (by norm_num)
  have hB := (tendsto_order.1 (V_scaling 2 (by norm_num))).1 1.5 (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hA.and hB)
  refine ⟨max a 1, le_max_right _ _, fun z hz => ?_⟩
  have hpos : 0 < V z := V_pos_of_one_le ((le_max_right _ _).trans hz)
  obtain ⟨h1, h2⟩ := ha z ((le_max_left _ _).trans hz)
  rw [div_lt_iff₀ hpos] at h1
  rw [lt_div_iff₀ hpos] at h2
  have : z / 2 = 1 / 2 * z := by ring
  rw [this]
  exact ⟨h1.le, h2.le⟩

theorem V_div_le_uniform : ∃ C Y : ℝ, 0 < C ∧ ∀ y : ℝ, Y ≤ y → ∀ k : ℕ, 1 ≤ k →
    V (y / k) ≤ C * (k : ℝ) ^ (-(1/2 : ℝ)) * V y := by
  obtain ⟨z₀, hz₀1, hz⟩ := R3S6_z0
  have hz₀pos : 0 < z₀ := by linarith
  have hVz₀ : 0 < V z₀ := V_pos_of_one_le hz₀1
  set c₁ : ℝ := V z₀ / Real.sqrt (2 * z₀) with hc₁
  have hc₁pos : 0 < c₁ := div_pos hVz₀ (Real.sqrt_pos.2 (by linarith))
  -- lower growth
  have hlow : ∀ n : ℕ, ∀ y : ℝ, z₀ ≤ y → y ≤ 2 ^ (n + 1) * z₀ → c₁ * Real.sqrt y ≤ V y := by
    intro n
    induction n with
    | zero =>
      intro y hy1 hy2
      have h2 : Real.sqrt y ≤ Real.sqrt (2 * z₀) := Real.sqrt_le_sqrt (by simpa using hy2)
      calc c₁ * Real.sqrt y ≤ c₁ * Real.sqrt (2 * z₀) :=
            mul_le_mul_of_nonneg_left h2 hc₁pos.le
        _ = V z₀ := by
            rw [hc₁, div_mul_cancel₀]; exact (Real.sqrt_pos.2 (by linarith)).ne'
        _ ≤ V y := V_mono hy1
    | succ n ih =>
      intro y hy1 hy2
      by_cases hyc : y ≤ 2 * z₀
      · exact ih y hy1 (hyc.trans (by
          have : (2:ℝ) ≤ 2 ^ (n+1) := by
            calc (2:ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith))
      · push Not at hyc
        have h1 : z₀ ≤ y / 2 := by linarith
        have h2 : y / 2 ≤ 2 ^ (n + 1) * z₀ := by
          rw [pow_succ] at hy2; linarith
        have hih := ih (y / 2) h1 h2
        have hstep := (hz (y / 2) h1).2
        have h2y : 2 * (y / 2) = y := by ring
        rw [h2y] at hstep
        have hy0 : 0 ≤ y := by linarith
        have hsq : Real.sqrt (y / 2) = Real.sqrt y / Real.sqrt 2 := Real.sqrt_div' y (by norm_num)
        have hs2 : Real.sqrt 2 ≤ 1.5 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hs2p : 0 < Real.sqrt 2 := by positivity
        have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
        rw [hsq] at hih
        -- c₁ √y ≤ 1.5 * c₁ √y / √2 ≤ 1.5 V(y/2) ≤ V y
        have key : c₁ * Real.sqrt y ≤ 1.5 * (c₁ * (Real.sqrt y / Real.sqrt 2)) := by
          rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hs2p]
          have : 0 ≤ c₁ * Real.sqrt y := mul_nonneg hc₁pos.le hsy
          nlinarith
        linarith
  have hlow' : ∀ y : ℝ, z₀ ≤ y → c₁ * Real.sqrt y ≤ V y := by
    intro y hy
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / z₀) (by norm_num : (1:ℝ) < 2)
    refine hlow n y hy ?_
    rw [div_lt_iff₀ hz₀pos] at hn
    have : (2:ℝ) ^ n ≤ 2 ^ (n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  -- iterated halving
  have hhalf : ∀ m : ℕ, ∀ y : ℝ, z₀ * 2 ^ m ≤ y → V (y / 2 ^ m) ≤ 0.7 ^ m * V y := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have hy0 : z₀ ≤ y := by
        have : (1:ℝ) ≤ 2 ^ (m+1) := one_le_pow₀ (by norm_num)
        nlinarith
      have h1 : z₀ * 2 ^ m ≤ y / 2 := by rw [pow_succ] at hy; linarith
      have := ih (y / 2) h1
      have he : y / 2 / 2 ^ m = y / 2 ^ (m + 1) := by rw [pow_succ]; field_simp
      rw [he] at this
      have h7 : (0:ℝ) ≤ 0.7 ^ m := by positivity
      calc V (y / 2 ^ (m+1)) ≤ 0.7 ^ m * V (y / 2) := this
        _ ≤ 0.7 ^ m * (0.7 * V y) := mul_le_mul_of_nonneg_left (hz y hy0).1 h7
        _ = 0.7 ^ (m+1) * V y := by ring
  refine ⟨Real.sqrt 2 + Real.sqrt z₀ / c₁, z₀, by positivity, ?_⟩
  intro y hy k hk
  have hy0 : 0 ≤ y := by linarith
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hVy : 0 ≤ V y := V_nonneg y
  have hrpow : (k : ℝ) ^ (-(1/2 : ℝ)) = 1 / Real.sqrt k := by
    rw [Real.rpow_neg hkpos.le, Real.sqrt_eq_rpow, one_div]; norm_num
  rw [hrpow]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  set m := Nat.log 2 k with hm
  have hm1 : ((2:ℝ) ^ m) ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hm2 : (k:ℝ) < 2 ^ (m+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
  have h2m : (0:ℝ) < 2 ^ m := by positivity
  by_cases hcase : z₀ * 2 ^ m ≤ y
  · -- many halvings
    have h1 : V (y / k) ≤ V (y / 2 ^ m) := V_mono (div_le_div_of_nonneg_left hy0 h2m hm1)
    have h2 := hhalf m y hcase
    -- 0.7^m ≤ √2 / √k
    have h3 : (0.7:ℝ) ^ m ≤ Real.sqrt 2 / Real.sqrt k := by
      rw [le_div_iff₀ hsk]
      have hsk2 : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt (2 ^ m) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by rw [pow_succ] at hm2; linarith)
      have hpm : Real.sqrt ((2:ℝ) ^ m) = Real.sqrt 2 ^ m := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (by norm_num)]
      rw [hpm] at hsk2
      have h07 : (0.7:ℝ) * Real.sqrt 2 ≤ 1 := by
        have : Real.sqrt 2 ≤ 1 / 0.7 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have := mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 0.7)
        linarith [show (0.7:ℝ) * (1/0.7) = 1 by norm_num]
      have hp : ((0.7:ℝ) * Real.sqrt 2) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) h07
      rw [mul_pow] at hp
      calc (0.7:ℝ) ^ m * Real.sqrt k ≤ 0.7 ^ m * (Real.sqrt 2 * Real.sqrt 2 ^ m) :=
            mul_le_mul_of_nonneg_left hsk2 (by positivity)
        _ = Real.sqrt 2 * (0.7 ^ m * Real.sqrt 2 ^ m) := by ring
        _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = Real.sqrt 2 := by ring
    calc V (y / k) ≤ 0.7 ^ m * V y := h1.trans h2
      _ ≤ (Real.sqrt 2 / Real.sqrt k) * V y := mul_le_mul_of_nonneg_right h3 hVy
      _ ≤ (Real.sqrt 2 + Real.sqrt z₀ / c₁) * (1 / Real.sqrt k) * V y := by
          rw [div_eq_mul_one_div (Real.sqrt 2)]
          apply mul_le_mul_of_nonneg_right _ hVy
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ Real.sqrt z₀ / c₁ := by positivity
          linarith
  · push Not at hcase
    have hyk : y < z₀ * k := lt_of_lt_of_le hcase (mul_le_mul_of_nonneg_left hm1 hz₀pos.le)
    have h1 : V (y / k) ≤ y / k := R3S6_V_le_self (div_nonneg hy0 hkpos.le)
    have hlo := hlow' y hy
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
    -- y / k ≤ (√z₀/√k) √y
    have h2 : y / k ≤ Real.sqrt z₀ / Real.sqrt k * Real.sqrt y := by
      have hy' : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy0).symm
      have hk' : (k:ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hkpos.le).symm
      have hsq : Real.sqrt y < Real.sqrt z₀ * Real.sqrt k := by
        rw [← Real.sqrt_mul hz₀pos.le]
        exact Real.sqrt_lt_sqrt hy0 hyk
      rw [div_le_iff₀ hkpos]
      calc y = Real.sqrt y * Real.sqrt y := hy'
        _ ≤ (Real.sqrt z₀ * Real.sqrt k) * Real.sqrt y :=
            mul_le_mul_of_nonneg_right hsq.le hsy.le
        _ = Real.sqrt z₀ / Real.sqrt k * Real.sqrt y * (Real.sqrt k * Real.sqrt k) := by
            field_simp
        _ = Real.sqrt z₀ / Real.sqrt k * Real.sqrt y * k := by rw [← hk']
    calc V (y / k) ≤ Real.sqrt z₀ / Real.sqrt k * Real.sqrt y := h1.trans h2
      _ = (Real.sqrt z₀ / c₁) * (1 / Real.sqrt k) * (c₁ * Real.sqrt y) := by
          field_simp
      _ ≤ (Real.sqrt z₀ / c₁) * (1 / Real.sqrt k) * V y :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ (Real.sqrt 2 + Real.sqrt z₀ / c₁) * (1 / Real.sqrt k) * V y := by
          apply mul_le_mul_of_nonneg_right _ hVy
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          linarith

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.V_div_le_uniform
