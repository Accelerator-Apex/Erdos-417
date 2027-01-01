import Erdos417.BoundSig_Main

/-!
# The Euler-product side of `U(D)` (helper ZED-6-7, 25 Dec 2026)

PROVED:
* `bs_geom_p`: `Σ_{e ≤ L} 1/φ(p^e) ≤ 1 + p/(p−1)²` for a prime `p`;
* `bs_euler`: every finite partial sum `Σ_{a ≤ L, a S-composed} 1/φ(a) ≤ ∏_{p∈S} (1 + p/(p−1)²)`;
* `bs_U_bound`: for every `M`, `U := ∏_{p∈S} (1 + p/(p−1)²) − Σ_{a ≤ M, S-composed, φ(a) ∈ Ts} 1/φ(a)`
  meets the hypothesis `hU` of `sig_rowValid`;
* `sig_rowValid_euler`: the field `sig` of `RowHyp` with that `U`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

lemma bs_geom_r {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (L : ℕ) :
    ∑ e ∈ Finset.range L, r ^ e ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne L]
  have hr : 0 < 1 - r := by linarith
  have hp : 0 ≤ r ^ L := pow_nonneg h0 L
  have e : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

lemma bs_geom_p {p : ℕ} (hp : p.Prime) (L : ℕ) :
    ∑ e ∈ Finset.range (L + 1), (1 : ℝ) / (p ^ e).totient ≤ 1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [Finset.sum_range_succ']
  have hterm : ∀ e ∈ Finset.range L, (1 : ℝ) / (p ^ (e + 1)).totient =
      1 / ((p : ℝ) - 1) * (1 / (p : ℝ)) ^ e := by
    intro e _
    rw [Nat.totient_prime_pow_succ hp, one_div_pow]
    push_cast [Nat.cast_sub hp.one_le]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hg := bs_geom_r (r := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith) L
  have h1r : 1 / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  rw [h1r] at hg
  have : 1 / ((p : ℝ) - 1) * ∑ e ∈ Finset.range L, (1 / (p : ℝ)) ^ e ≤
      1 / ((p : ℝ) - 1) * ((p : ℝ) / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have e2 : 1 / ((p : ℝ) - 1) * ((p : ℝ) / ((p : ℝ) - 1)) = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    field_simp
  simp only [pow_zero, Nat.totient_one, Nat.cast_one, div_one]
  linarith

lemma bs_one_of_primesIn_empty {a : ℕ} (ha : 0 < a) (h : PrimesIn (↑(∅ : Finset ℕ)) a) :
    a = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd hne
  have := h q hq hqa
  simp at this

lemma bs_cover {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hpS : p ∉ S) {L a : ℕ}
    (ha1 : 1 ≤ a) (haL : a ≤ L) (ha : PrimesIn (insert p (↑S : Set ℕ)) a) :
    ∃ e b, e ≤ L ∧ 1 ≤ b ∧ b ≤ L ∧ PrimesIn ↑S b ∧ p ^ e * b = a := by
  have ha0 : a ≠ 0 := by omega
  refine ⟨a.factorization p, a / p ^ a.factorization p, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : a.factorization p < p ^ a.factorization p := Nat.lt_pow_self hp.one_lt
    have h2 : p ^ a.factorization p ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)
    omega
  · exact Nat.ordCompl_pos p ha0
  · exact (Nat.div_le_self _ _).trans haL
  · intro q hq hqb
    have hqa : q ∣ a := hqb.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd a p))
    have hmem := ha q hq hqa
    rw [Set.mem_insert_iff] at hmem
    rcases hmem with h | h
    · subst h
      exact absurd hqb (Nat.not_dvd_ordCompl hp ha0)
    · exact h
  · exact Nat.ordProj_mul_ordCompl_eq_self a p

attribute [local instance 2000] Classical.propDecidable

/-- **Euler-product bound for the partial sums of `Σ 1/φ(a)` over `S`-composed `a`.** -/
theorem bs_euler (SF : Finset ℕ) (hSF : ∀ p ∈ SF, p.Prime) (L : ℕ) :
    ∑ a ∈ (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a), (1 : ℝ) / a.totient ≤
      ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  induction SF using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    calc ∑ a ∈ (Finset.Icc 1 L).filter (fun a => PrimesIn ↑(∅ : Finset ℕ) a),
          (1 : ℝ) / a.totient ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / a.totient := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            rw [Finset.mem_singleton]
            exact bs_one_of_primesIn_empty ha.1.1 ha.2
          · intro _ _ _; positivity
      _ = 1 := by simp
  | insert p S hpS ih =>
    have hp : p.Prime := hSF p (Finset.mem_insert_self p S)
    have ih' := ih fun q hq => hSF q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    set B := (Finset.Icc 1 L).filter (fun b => PrimesIn ↑S b)
    set D := Finset.range (L + 1) ×ˢ B
    set g : ℕ × ℕ → ℕ := fun q => p ^ q.1 * q.2
    have hsub : (Finset.Icc 1 L).filter (fun a => PrimesIn ↑(insert p S) a) ⊆ D.image g := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      obtain ⟨e, b, he, hb1, hbL, hbS, hab⟩ := bs_cover hp hpS ha.1.1 ha.1.2
        (by have h := ha.2; rw [Finset.coe_insert] at h; exact h)
      rw [Finset.mem_image]
      refine ⟨(e, b), ?_, hab⟩
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le he, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbL⟩, hbS⟩⟩
    have hf0 : ∀ a : ℕ, (0 : ℝ) ≤ 1 / a.totient := fun a => by positivity
    have step1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hf0 a)
    have step2 : ∑ a ∈ D.image g, (1 : ℝ) / a.totient ≤ ∑ q ∈ D, (1 : ℝ) / (g q).totient :=
      Finset.sum_image_le_of_nonneg (fun a _ => hf0 a)
    have hsplit : ∀ q ∈ D, (1 : ℝ) / (g q).totient =
        (1 : ℝ) / (p ^ q.1).totient * ((1 : ℝ) / q.2.totient) := by
      rintro ⟨e, b⟩ hq
      rw [Finset.mem_product] at hq
      have hbS : PrimesIn ↑S b := (Finset.mem_filter.mp hq.2).2
      have hnd : ¬ p ∣ b := fun h => hpS (Finset.mem_coe.mp (hbS p hp h))
      have hcop : Nat.Coprime (p ^ e) b :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
      show (1 : ℝ) / (p ^ e * b).totient = _
      rw [Nat.totient_mul hcop]
      push_cast
      rw [one_div_mul_one_div]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_product] at step2
    simp only at step2
    rw [← Finset.sum_mul_sum] at step2
    have hgp := bs_geom_p hp L
    have hB0 : 0 ≤ ∑ b ∈ B, (1 : ℝ) / b.totient := Finset.sum_nonneg fun b _ => hf0 b
    have hE0 : 0 ≤ 1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      have : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    have := mul_le_mul hgp ih' hB0 hE0
    linarith

/-- **`U(D)` meets the hypothesis of `sig_rowValid`.** For any `M`, the number
`∏_{p∈S} (1 + p/(p−1)²) − Σ_{a ≤ M, S-composed, φ(a) ∈ Ts} 1/φ(a)` bounds every partial sum of
`Σ 1/φ(a)` over `S`-composed `a` with `φ(a) ∉ Ts`. -/
theorem bs_U_bound (SF : Finset ℕ) (hSF : ∀ p ∈ SF, p.Prime) (Ts : Finset ℕ) (M L : ℕ) :
    ∑ a ∈ (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts), (1 : ℝ) / a.totient ≤
      ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ (Finset.Icc 1 M).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ Ts),
          (1 : ℝ) / a.totient := by
  set L' := max L M
  have hf0 : ∀ a : ℕ, (0 : ℝ) ≤ 1 / a.totient := fun a => by positivity
  have hE := bs_euler SF hSF L'
  set FA := (Finset.Icc 1 L').filter (fun a => PrimesIn ↑SF a)
  set FT := (Finset.Icc 1 L').filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ Ts)
  set FU := (Finset.Icc 1 L').filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts)
  have hun : FT ∪ FU = FA := by
    ext a; simp only [FT, FU, FA, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint FT FU := Finset.disjoint_left.mpr fun a h1 h2 => by
    simp only [FT, FU, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  have hpart := Finset.sum_union hdisj (f := fun a => (1 : ℝ) / a.totient)
  rw [hun] at hpart
  have hsubU : (Finset.Icc 1 L).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts) ⊆
      (Finset.Icc 1 L').filter (fun a => PrimesIn ↑SF a ∧ a.totient ∉ Ts) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (le_max_left L M))
  have hsubT : (Finset.Icc 1 M).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ Ts) ⊆
      (Finset.Icc 1 L').filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ Ts) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (le_max_right L M))
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubU (fun a _ _ => hf0 a)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun a _ _ => hf0 a)
  linarith

/-- **The sigma row with `U = ∏ (1 + p/(p−1)²) − Σ_{listed S-composed a ≤ M} 1/φ(a)`.** -/
theorem sig_rowValid_euler (C : CertTable) (SF : Finset ℕ) (hS : C.S = ↑SF)
    (hSF : ∀ p ∈ SF, p.Prime) (M : ℕ) :
    RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0)
      (∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ (Finset.Icc 1 M).filter (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts),
          (1 : ℝ) / a.totient) :=
  sig_rowValid C SF hS hSF _ (fun L => bs_U_bound SF hSF C.Ts M L)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.bs_geom_p
#print axioms OAI.TotientAsymptotic.Erdos417F.bs_euler
#print axioms OAI.TotientAsymptotic.Erdos417F.bs_U_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.sig_rowValid_euler
