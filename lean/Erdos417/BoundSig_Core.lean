import Erdos417.BoundCert_Rows

/-!
# The sigma row of C-3PO's certificate (helper ZED-6-7, 25 Dec 2026)

For a finite set `SF` of primes and a finite set `Ts` of listed types, the share of totients
whose type `typ SF v = φ(S-part of ℓ(v))` is NOT listed is asymptotically at most `U`, where `U`
bounds every finite partial sum of `Σ 1/φ(a)` over `S`-composed `a` with `φ(a) ∉ Ts`.

Route: an unlisted `v` with `S`-part `a` either has all exponents of `a` at most `j`
(then `a ∣ ∏_{p∈S} p^j`, so `a` lies in a finite list, and `v = φ(a) φ(b) ∈ φ(a)·T`), or some
`p^{j+1} ∣ a ∣ ℓ(v)` (then `v ∈ p^j · T`). A finite union bound with `ν(kT) ≤ 1/k + o(1)`
(`nu_dil`) gives `≤ U + Σ_{p∈S} p^{-j} + o(1)`, and `Σ_p p^{-j} → 0`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

/-! ## Arithmetic helpers (before any classical instance) -/

lemma bs_tot_pow_mul {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) :
    ∀ j : ℕ, (p ^ j * m).totient = p ^ j * m.totient
  | 0 => by simp
  | j + 1 => by
    rw [show p ^ (j + 1) * m = p * (p ^ j * m) by ring,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hm _), bs_tot_pow_mul hp hm j]
    ring

lemma bs_pos_of_mul {a b : ℕ} (h : 0 < a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · rw [hb, mul_zero] at h; exact absurd h (lt_irrefl 0)
  · exact hb

/-- `p^{j+1} ∣ ℓ(v)` puts `v` in `p^j · T` -/
lemma bs_mem_dil_pow {v p j : ℕ} (hv : IsTotient v) (hp : p.Prime) (hd : p ^ (j + 1) ∣ ell v) :
    dil (p ^ j) IsTotient v := by
  obtain ⟨⟨hpos, hφ⟩, -⟩ := ell_spec hv
  obtain ⟨m, hm⟩ := hd
  have e : ell v = p ^ j * (p * m) := by rw [hm]; ring
  have hm0 : 0 < p * m := bs_pos_of_mul (a := p ^ j) (by rw [← e]; exact hpos)
  refine (dil_iff (pow_pos hp.pos j) _ v).mpr ⟨(p * m).totient, ⟨p * m, hm0, rfl⟩, ?_⟩
  rw [← hφ, e, bs_tot_pow_mul hp (dvd_mul_right p m) j]

/-- an `S`-composed `a` with no `p^{j+1}` divides `∏_{p∈S} p^j` -/
lemma bs_dvd_prod {S : Finset ℕ} {a j : ℕ} (ha0 : 0 < a) (ha : PrimesIn ↑S a)
    (hj : ∀ p ∈ S, ¬ p ^ (j + 1) ∣ a) : a ∣ ∏ p ∈ S, p ^ j := by
  have hsub : a.primeFactors ⊆ S := fun p hp => by
    rw [Nat.mem_primeFactors] at hp
    exact Finset.mem_coe.mp (ha p hp.1 hp.2.1)
  have hle : ∀ p ∈ a.primeFactors, a.factorization p ≤ j := fun p hp => by
    by_contra hc
    push Not at hc
    exact hj p (hsub hp) ((pow_dvd_pow p hc).trans (Nat.ordProj_dvd a p))
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha0.ne']
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hle p hp)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

lemma bs_prod_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (j : ℕ) : 0 < ∏ p ∈ S, p ^ j :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos j

lemma bs_ar1 {η m Nw : ℝ} (hη : 0 < η) (hm0 : 0 < m) (hNw : 4 * m / η ≤ Nw) (hNpos : 0 < Nw) :
    2 / Nw ≤ η / (2 * m) := by
  rw [div_le_div_iff₀ hNpos (by positivity)]
  rw [div_le_iff₀ hη] at hNw
  nlinarith

lemma bs_ar2 {η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) : c * (2 * (η / (2 * (c + 1)))) ≤ η := by
  have hm0 : 0 < c + 1 := by linarith
  have : c * (2 * (η / (2 * (c + 1)))) = η * (c / (c + 1)) := by field_simp
  rw [this]
  have : c / (c + 1) ≤ 1 := by rw [div_le_one hm0]; linarith
  nlinarith

lemma bs_ar3 {k Nw : ℝ} (hk : 0 < k) (hN : 0 < Nw) : 2 * Real.log k / (k * Nw) ≤ 2 / Nw := by
  rw [div_le_div_iff₀ (by positivity) hN]
  have := Real.log_le_sub_one_of_pos hk
  nlinarith

attribute [local instance 2000] Classical.propDecidable

/-! ## Finite union of dilations -/

/-- **Finite union bound for dilations of `T`.** If `Y ⊆ T` is covered by the `k_i T`, `i ∈ F`,
then for every `η > 0`, for all long windows, eventually `ν(Y) ≤ Σ_{i∈F} 1/k_i + η`. -/
theorem nu_dil_union_le {ι : Type*} (F : Finset ι) (k : ι → ℕ) (hk : ∀ i ∈ F, 0 < k i)
    (Y : ℕ → Prop) (hYT : ∀ v, Y v → IsTotient v)
    (hY : ∀ v, Y v → ∃ i ∈ F, dil (k i) IsTotient v) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Nw : ℝ, N₀ ≤ Nw → ∀ᶠ x : ℝ in atTop,
      nu Nw x Y ≤ ∑ i ∈ F, 1 / (k i : ℝ) + η := by
  intro η hη
  set m : ℝ := (F.card : ℝ) + 1 with hm
  have hm0 : 0 < m := by rw [hm]; exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  set ε : ℝ := η / (2 * m) with hε
  have hε0 : 0 < ε := by positivity
  have h4m : 0 < 4 * m / η := div_pos (mul_pos four_pos hm0) hη
  refine ⟨4 * m / η, h4m, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le h4m hNw
  have h2N : 2 / Nw ≤ ε := bs_ar1 hη hm0 hNw hNpos
  have hall : ∀ᶠ x : ℝ in atTop, ∀ i ∈ F,
      |nu Nw x (dil (k i) IsTotient) - nu Nw x IsTotient / (k i)| ≤
        ε + 2 * Real.log (k i) / ((k i) * Nw) :=
    (Filter.eventually_all_finset F).mpr fun i hi =>
      nu_dil (A := IsTotient) (fun u h => h) (hk i hi) hNpos hε0
  filter_upwards [hall, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  set Xf : ι → ℕ → Prop := fun i v => IsTotient v ∧ dil (k i) IsTotient v
  have hXT : ∀ i v, Xf i v → IsTotient v := fun i v h => h.1
  have hbB : ∀ y, cnt (fun v => ∃ i ∈ F, Xf i v) y ≤ V y :=
    cnt_le_V _ fun u ⟨i, _, h⟩ => h.1
  have h1 : nu Nw x Y ≤ nu Nw x (fun v => ∃ i ∈ F, Xf i v) :=
    nu_mono hNpos hx0 hbB fun v hv => by
      obtain ⟨i, hi, h⟩ := hY v hv
      exact ⟨i, hi, hYT v hv, h⟩
  have h2 := nu_union_le Xf hXT hNpos hx0 F
  have hT1 : nu Nw x IsTotient ≤ 1 := nu_le_one hNpos hx0 (fun u h => h)
  have h3 : ∀ i ∈ F, nu Nw x (Xf i) ≤ 1 / (k i : ℝ) + 2 * ε := by
    intro i hi
    have hki : (0 : ℝ) < k i := by exact_mod_cast hk i hi
    have hle : nu Nw x (Xf i) ≤ nu Nw x (dil (k i) IsTotient) :=
      nu_mono hNpos hx0 (cnt_dil_le_V (hk i hi) (fun u h => h)) fun v h => h.2
    have ha := (abs_le.mp (hx i hi)).2
    have hlog : 2 * Real.log (k i) / ((k i) * Nw) ≤ 2 / Nw := bs_ar3 hki hNpos
    have hdiv : nu Nw x IsTotient / (k i) ≤ 1 / (k i : ℝ) :=
      div_le_div_of_nonneg_right hT1 hki.le
    linarith
  have h4 : ∑ i ∈ F, nu Nw x (Xf i) ≤ ∑ i ∈ F, (1 / (k i : ℝ) + 2 * ε) :=
    Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : (F.card : ℝ) * (2 * ε) ≤ η := by
    rw [hε, hm]; exact bs_ar2 hη (Nat.cast_nonneg _)
  linarith

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.bs_mem_dil_pow
#print axioms OAI.TotientAsymptotic.Erdos417F.bs_dvd_prod
#print axioms OAI.TotientAsymptotic.Erdos417F.nu_dil_union_le
