import Erdos417.BoundSig_Core

/-!
# The sigma row `sig` of `RowHyp` (helper ZED-6-7, 25 Dec 2026)

PROVED: for a finite set `SF` of primes, a finite list `Ts` of types and a real `U` that bounds
every finite partial sum `Σ_{a ≤ L, a S-composed, φ(a) ∉ Ts} 1/φ(a)`, the share of totients with
unlisted type is asymptotically `≤ U` (`nu_unlisted_le`), and hence the field `sig` of `RowHyp`
holds for any certificate table with `C.S = SF` (`sig_rowValid`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

lemma bs_geom {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) : ∃ j : ℕ, c * (1 / 2) ^ j ≤ η / 2 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < η / 2 / (c + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨j, ?_⟩
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  rw [lt_div_iff₀ (by linarith)] at hj
  nlinarith

lemma bs_inv_pow_le {p : ℕ} (hp : p.Prime) (j : ℕ) : 1 / ((p ^ j : ℕ) : ℝ) ≤ (1 / 2) ^ j := by
  push_cast
  rw [one_div_pow, one_div_le_one_div (by have := hp.pos; positivity) (by positivity)]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) j

attribute [local instance 2000] Classical.propDecidable

/-- **The unlisted share.** -/
theorem nu_unlisted_le (SF : Finset ℕ) (hSF : ∀ p ∈ SF, p.Prime) (Ts : Finset ℕ) (U : ℝ)
    (hU : ∀ L : ℕ, ∑ a ∈ (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts),
      (1 : ℝ) / a.totient ≤ U) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
      nu Nw x (fun v => IsTotient v ∧ typ ↑SF v ∉ Ts) ≤ U + η := by
  intro η hη
  obtain ⟨j, hj⟩ := bs_geom (Nat.cast_nonneg (α := ℝ) SF.card) hη
  set L : ℕ := ∏ p ∈ SF, p ^ j with hL
  have hL0 : 0 < L := bs_prod_pos hSF j
  set A := (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts) with hA
  let k : ℕ ⊕ ℕ → ℕ := fun i => match i with
    | Sum.inl a => a.totient
    | Sum.inr p => p ^ j
  have hk : ∀ i ∈ A.disjSum SF, 0 < k i := by
    rintro (a | p) hi
    · rw [Finset.inl_mem_disjSum, hA, Finset.mem_filter, Finset.mem_Icc] at hi
      exact Nat.totient_pos.mpr hi.1.1
    · rw [Finset.inr_mem_disjSum] at hi
      exact pow_pos (hSF p hi).pos j
  have hcov : ∀ v, (IsTotient v ∧ typ ↑SF v ∉ Ts) →
      ∃ i ∈ A.disjSum SF, dil (k i) IsTotient v := by
    rintro v ⟨hv, hty⟩
    have hn := (ell_spec hv).1.1
    obtain ⟨hab, ha, -⟩ := split_spec (↑SF) hn
    obtain ⟨ha0, hb0⟩ := pos_parts (↑SF) hv
    by_cases hpow : ∀ p ∈ SF, ¬ p ^ (j + 1) ∣ aPart (↑SF) (ell v)
    · refine ⟨Sum.inl (aPart (↑SF) (ell v)), ?_, ?_⟩
      · rw [Finset.inl_mem_disjSum, hA, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨ha0, Nat.le_of_dvd hL0 (bs_dvd_prod ha0 ha hpow)⟩, ha, hty⟩
      · refine (dil_iff (Nat.totient_pos.mpr ha0) _ v).mpr
          ⟨(bPart (↑SF) (ell v)).totient, ⟨_, hb0, rfl⟩, v_eq_parts _ hv⟩
    · push Not at hpow
      obtain ⟨p, hp, hd⟩ := hpow
      refine ⟨Sum.inr p, Finset.inr_mem_disjSum.mpr hp, ?_⟩
      exact bs_mem_dil_pow hv (hSF p hp) (hd.trans ⟨_, hab.symm⟩)
  obtain ⟨N₀, hN₀, hN⟩ := nu_dil_union_le (A.disjSum SF) k hk _ (fun v h => h.1) hcov
    (η / 2) (half_pos hη)
  refine ⟨N₀, hN₀, fun Nw hNw => (hN Nw hNw).mono fun x hx => ?_⟩
  rw [Finset.sum_disjSum] at hx
  have h1 : ∑ a ∈ A, 1 / (k (Sum.inl a) : ℝ) ≤ U := hU L
  have h2 : ∑ p ∈ SF, 1 / (k (Sum.inr p) : ℝ) ≤ η / 2 := by
    calc ∑ p ∈ SF, 1 / (k (Sum.inr p) : ℝ) ≤ ∑ _p ∈ SF, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun p hp => bs_inv_pow_le (hSF p hp) j
      _ = SF.card * (1 / 2) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ η / 2 := hj
  linarith

lemma CertTable.tcls_none_iff (C : CertTable) (d : ℕ) : C.tcls d = none ↔ d ∉ C.Ts := by
  unfold CertTable.tcls
  by_cases h : d ∈ C.Ts
  · simp [h]
  · simp [h]

/-- **The sigma row `sig` of `RowHyp`.** -/
theorem sig_rowValid (C : CertTable) (SF : Finset ℕ) (hS : C.S = ↑SF)
    (hSF : ∀ p ∈ SF, p.Prime) (U : ℝ)
    (hU : ∀ L : ℕ, ∑ a ∈ (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ C.Ts),
      (1 : ℝ) / a.totient ≤ U) :
    RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0) U := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := nu_unlisted_le SF hSF C.Ts U hU η hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  filter_upwards [hN Nw hNw, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [sum_indicator_row]
  simp only [one_mul]
  rw [← nu_union_eq C.X C.X_tot hNpos hx0 _ (C.srcF_disj _)]
  rw [nu_congr Nw x (fun v => C.srcF_union _ v)]
  have he : ∀ v, (IsTotient v ∧ (C.src v).1 = none) ↔ (IsTotient v ∧ typ ↑SF v ∉ C.Ts) := by
    intro v
    show (IsTotient v ∧ C.tcls (typ C.S v) = none) ↔ _
    rw [C.tcls_none_iff, hS]
  rw [nu_congr Nw x he]
  exact hx

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.nu_unlisted_le
#print axioms OAI.TotientAsymptotic.Erdos417F.sig_rowValid
