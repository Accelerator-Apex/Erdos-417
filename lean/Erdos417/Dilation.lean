import Erdos417.Final

/-!
# Dilation identity for the scale-averaged measure (coordinator, 24 Dec 2026)

This is the analytic step behind C-3PO's scale averaging.
* `dilation_count`: `#{v ≤ x : k ∣ v, P(v/k)} = #{u ≤ x/k : P u}`, exactly.
* `dilation_share`: for `P` inside the totients,
  `#{v ≤ x : k ∣ v, P(v/k)}/V(x) − (1/k)·#{u ≤ x/k : P u}/V(x/k) → 0`.
  Combined with OAI's `V(cx)/V(x) → c`, this gives `ν(kA) = ν(A)/k + o(1)` at every scale.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

/-- Number of `u ∈ [1, y]` with `P u`. -/
noncomputable def cnt (P : ℕ → Prop) [DecidablePred P] (y : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊y⌋₊).filter P).card : ℝ)

/-- Number of `v ∈ [1, x]` lying in `k · {P}`. -/
noncomputable def cntDil (k : ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun v => k ∣ v ∧ P (v / k))).card : ℝ)

theorem dilation_count {k : ℕ} (hk : 0 < k) (P : ℕ → Prop) [DecidablePred P] (x : ℝ) :
    cntDil k P x = cnt P (x / k) := by
  unfold cntDil cnt
  congr 1
  rw [Nat.floor_div_natCast]
  symm
  apply Finset.card_bij (fun u _ => k * u)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    obtain ⟨⟨h1, h2⟩, hP⟩ := hu
    refine ⟨⟨?_, ?_⟩, dvd_mul_right k u, ?_⟩
    · exact Nat.succ_le_of_lt (Nat.mul_pos hk h1)
    · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp h2
    · rw [Nat.mul_div_cancel_left u hk]; exact hP
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    obtain ⟨⟨h1, h2⟩, ⟨u, rfl⟩, hP⟩ := hv
    rw [Nat.mul_div_cancel_left u hk] at hP
    refine ⟨u, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hP⟩
    · rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at h1; omega
      · exact h
    · apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm]; exact h2

lemma cnt_le_V (P : ℕ → Prop) [DecidablePred P] (hP : ∀ u, P u → IsTotient u) (y : ℝ) :
    cnt P y ≤ V y := by
  classical
  rw [V_eq_card]
  unfold cnt
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  rw [mem_S]
  exact ⟨hu.1, hP u hu.2⟩

lemma cnt_nonneg (P : ℕ → Prop) [DecidablePred P] (y : ℝ) : 0 ≤ cnt P y := by
  unfold cnt; positivity

/-- **Dilation in measure form.** -/
theorem dilation_share {k : ℕ} (hk : 0 < k) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u, P u → IsTotient u) :
    Tendsto (fun x => cntDil k P x / V x - (1 / (k : ℝ)) * (cnt P (x / k) / V (x / k)))
      atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hscale := totient_asymptotic_formula.2.2.2 (1 / (k : ℝ)) hk'
  have hb : Tendsto (fun x => V (x / k) / V x - 1 / (k : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.mpr hscale).congr' (Filter.Eventually.of_forall fun x => ?_)
    show V (1 / (k : ℝ) * x) / V x - 1 / (k : ℝ) = V (x / k) / V x - 1 / (k : ℝ)
    rw [show (1 / (k : ℝ)) * x = x / k by ring]
  refine squeeze_zero_norm' (Filter.Eventually.of_forall (fun x => ?_)) (by simpa using hb.norm)
  rw [dilation_count hk P x]
  set c := cnt P (x / k)
  set Vk := V (x / k)
  set Vx := V x
  have hc0 : 0 ≤ c := cnt_nonneg P _
  have hcV : c ≤ Vk := cnt_le_V P hP _
  by_cases hVk : Vk = 0
  · have : c = 0 := le_antisymm (hVk ▸ hcV) hc0
    rw [this, hVk]; simp
  · have hVkpos : 0 < Vk := lt_of_le_of_ne (le_trans hc0 hcV) (Ne.symm hVk)
    have hsplit : c / Vx = (c / Vk) * (Vk / Vx) := by
      rw [div_mul_div_comm, mul_comm c Vk, mul_div_mul_left _ _ hVk]
    have ha0 : 0 ≤ c / Vk := div_nonneg hc0 hVkpos.le
    have ha1 : c / Vk ≤ 1 := (div_le_one hVkpos).mpr hcV
    rw [hsplit, show (c / Vk) * (Vk / Vx) - 1 / (k : ℝ) * (c / Vk)
        = (c / Vk) * (Vk / Vx - 1 / (k : ℝ)) by ring, norm_mul]
    have : ‖c / Vk‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg ha0]; exact ha1
    calc ‖c / Vk‖ * ‖Vk / Vx - 1 / (k : ℝ)‖ ≤ 1 * ‖Vk / Vx - 1 / (k : ℝ)‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = |Vk / Vx - (k : ℝ)⁻¹| := by rw [one_mul, Real.norm_eq_abs, one_div]

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.dilation_count
#print axioms OAI.TotientAsymptotic.Erdos417F.dilation_share
