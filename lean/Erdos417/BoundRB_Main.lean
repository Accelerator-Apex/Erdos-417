import Erdos417.BoundRB_Defs
import Erdos417.BoundRB_Unif

/-!
# Henriksson's rough-part bound `RoughBound (lpRough S) ((3/2)·T(S))` (agent FX-7, 25 Dec 2026)

PROVED (compiled, standard axioms only), for every set `S : Set ℕ` (no hypothesis on `S`):
* `rough_pointwise`: `1 − ρ(v) ≤ Σ_{p ∉ S prime, j ≥ 1} (1/p)·1[v ∈ φ(p^j)·T]` (finite range);
* `Ar_le`, `Wr_le_Ar`: `Wr(lpRough S)(y) ≤ A(y) + A(y/2)`, `A(y) ≤ Σ (1/p)·V(y/φ(p^j))`;
* `tendsto_Fr`: `Σ (1/p)·V(y/φ(p^j))/V(y) → T(S)` (Tannery, majorant from `V_div_le_uniform`);
* `tsum_gq`: `Σ_{p ∉ S, j ≥ 1} 1/(p·φ(p^j)) = Σ_{p ∉ S} 1/(p−1)² = TsumRough S`;
* `roughBound_lpRough_of_unif` (uniform bound as hypothesis) and `roughBound_lpRough`
  (hypothesis discharged by R3-S6's `V_div_le_uniform`, `BoundRB_Unif.lean`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory Erdos417.BC
open scoped Topology Classical

lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hP0 : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      Finset.prod_nonneg fun j hj => by linarith [h1 j (Finset.mem_insert_of_mem hj)]
    have hP1 : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => by linarith [h1 j (Finset.mem_insert_of_mem hj)])
        (fun j hj => by linarith [h0 j (Finset.mem_insert_of_mem hj)])
    have := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    have ha0 := h0 i (Finset.mem_insert_self i s)
    nlinarith

lemma one_sub_totient_div_le (n : ℕ) (hn : 0 < n) :
    1 - (n.totient : ℝ) / n ≤ ∑ p ∈ n.primeFactors, ((p : ℝ))⁻¹ := by
  have hQ := Nat.totient_eq_mul_prod_factors n
  have hR : ((n.totient : ℚ) : ℝ) = ((n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [hQ]
  push_cast at hR
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hR, mul_div_cancel_left₀ _ hn']
  apply one_sub_prod_le_sum
  · intro p _; positivity
  · intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact inv_le_one_of_one_le₀ this


/-- guard on the index `(p, j)` -/
def gd (Sp : Set ℕ) (q : ℕ × ℕ) : Prop := q.1.Prime ∧ q.1 ∉ Sp ∧ 1 ≤ q.2

/-- coefficient `1/p` on guarded indices -/
noncomputable def cf (Sp : Set ℕ) (q : ℕ × ℕ) : ℝ := if gd Sp q then ((q.1 : ℝ))⁻¹ else 0

/-- `k(p, j) = φ(p^j)` -/
def kq (q : ℕ × ℕ) : ℕ := (q.1 ^ q.2).totient

lemma cf_nonneg (Sp : Set ℕ) (q : ℕ × ℕ) : 0 ≤ cf Sp q := by
  unfold cf; split_ifs <;> positivity

lemma kq_pos {Sp : Set ℕ} {q : ℕ × ℕ} (h : gd Sp q) : 0 < kq q :=
  Nat.totient_pos.mpr (pow_pos h.1.pos _)

/-- the dilation membership for a prime factor of `ℓ(v)` -/
lemma dil_of_dvd {v p : ℕ} (hv : IsTotient v) (hp : p.Prime) :
    dil ((p ^ (ell v).factorization p).totient) IsTotient v := by
  obtain ⟨⟨hℓ, hφ⟩, _⟩ := ell_spec hv
  set ℓ := ell v
  set j := ℓ.factorization p
  have hcop : Nat.Coprime (p ^ j) (ℓ / p ^ j) :=
    Nat.Coprime.pow_left j (Nat.coprime_ordCompl hp hℓ.ne')
  have hsplit : p ^ j * (ℓ / p ^ j) = ℓ := Nat.ordProj_mul_ordCompl_eq_self ℓ p
  have hv' : v = (p ^ j).totient * (ℓ / p ^ j).totient := by
    rw [← hφ, ← Nat.totient_mul hcop, hsplit]
  have hpos : 0 < ℓ / p ^ j := Nat.pos_of_ne_zero (by
    intro h; rw [h, mul_zero] at hsplit; omega)
  have hk : 0 < (p ^ j).totient := Nat.totient_pos.mpr (pow_pos hp.pos _)
  refine ⟨⟨_, hv'⟩, ?_⟩
  rw [hv', Nat.mul_div_cancel_left _ hk]
  exact ⟨_, hpos, rfl⟩

/-- size bounds on an index whose `k` divides some `1 ≤ v ≤ N` -/
lemma idx_bound {p j v N : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hd : (p ^ j).totient ∣ v)
    (hv1 : 1 ≤ v) (hvN : v ≤ N) : p < N + 2 ∧ j < N + 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp] at hd
  have hk : p ^ i * (p - 1) ≤ N := (Nat.le_of_dvd (by omega) hd).trans hvN
  have hp2 := hp.two_le
  have h1 : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.pos
  have h2 : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp2 i
  have h3 : i < 2 ^ i := Nat.lt_two_pow_self
  have hm : 1 ≤ p - 1 := by omega
  have h4 : p ^ i ≤ p ^ i * (p - 1) := Nat.le_mul_of_pos_right _ hm
  have h5 : p - 1 ≤ p ^ i * (p - 1) := Nat.le_mul_of_pos_left _ h1
  constructor <;> omega

/-- **pointwise rough sieve** -/
lemma rough_pointwise (Sp : Set ℕ) {v N : ℕ} (hv : IsTotient v) (hv1 : 1 ≤ v) (hvN : v ≤ N) :
    1 - rho' Sp v ≤ ∑ q ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
      cf Sp q * (if dil (kq q) IsTotient v then (1 : ℝ) else 0) := by
  obtain ⟨⟨hℓ, _⟩, _⟩ := ell_spec hv
  obtain ⟨hab, -, hbS⟩ := split_spec Sp hℓ
  set ℓ := ell v
  set b := bPart Sp ℓ
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hab; omega)
  have h1 : 1 - rho' Sp v ≤ ∑ p ∈ b.primeFactors, ((p : ℝ))⁻¹ := one_sub_totient_div_le b hb0
  refine h1.trans ?_
  have hbl : b ∣ ℓ := Dvd.intro_left _ hab
  set f : ℕ → ℕ × ℕ := fun p => (p, ℓ.factorization p)
  have hinj : Set.InjOn f b.primeFactors := fun x _ y _ h => (Prod.mk.inj h).1
  have heq : ∑ p ∈ b.primeFactors, ((p : ℝ))⁻¹ = ∑ q ∈ b.primeFactors.image f,
      cf Sp q * (if dil (kq q) IsTotient v then (1 : ℝ) else 0) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpb := Nat.dvd_of_mem_primeFactors hp
    have hpl : p ∣ ℓ := hpb.trans hbl
    have hg : gd Sp (f p) := ⟨hpp, hbS p hpp hpb, hpp.factorization_pos_of_dvd hℓ.ne' hpl⟩
    have hdil : dil (kq (f p)) IsTotient v := dil_of_dvd hv hpp
    simp only [cf, if_pos hg, if_pos hdil, mul_one, f]
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpl : p ∣ ℓ := (Nat.dvd_of_mem_primeFactors hp).trans hbl
    have hd := (dil_of_dvd (p := p) hv hpp).1
    have := idx_bound hpp (hpp.factorization_pos_of_dvd hℓ.ne' hpl) hd hv1 hvN
    simp only [Finset.mem_product, Finset.mem_range, f]
    exact this
  · intro q _ _
    exact mul_nonneg (cf_nonneg Sp q) (by split_ifs <;> norm_num)

/-- `A(y) = Σ_{v ≤ y totient} (1 − ρ(v))` -/
noncomputable def Ar (Sp : Set ℕ) (y : ℝ) : ℝ := ∑ v ∈ S y, (1 - rho' Sp v)

lemma one_sub_rho_nonneg (Sp : Set ℕ) (v : ℕ) : 0 ≤ 1 - rho' Sp v := by
  linarith [(rho'_bounds Sp v).2]

lemma sum_ind_le_V (k : ℕ) (hk : 0 < k) (y : ℝ) :
    ∑ v ∈ S y, (if dil k IsTotient v then (1 : ℝ) else 0) ≤ V (y / k) := by
  rw [Finset.sum_boole, ← cnt_T, ← cnt_dil hk]
  unfold cnt
  have hsub : (S y).filter (dil k IsTotient) ⊆ (Finset.Icc 1 ⌊y⌋₊).filter (dil k IsTotient) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_Icc.mpr (mem_S.mp hv.1).1, hv.2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma Ar_le (Sp : Set ℕ) (y : ℝ) :
    Ar Sp y ≤ ∑ q ∈ Finset.range (⌊y⌋₊ + 2) ×ˢ Finset.range (⌊y⌋₊ + 2), cf Sp q * V (y / kq q) := by
  unfold Ar
  calc ∑ v ∈ S y, (1 - rho' Sp v)
      ≤ ∑ v ∈ S y, ∑ q ∈ Finset.range (⌊y⌋₊ + 2) ×ˢ Finset.range (⌊y⌋₊ + 2),
          cf Sp q * (if dil (kq q) IsTotient v then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨⟨h1, h2⟩, hT⟩ := mem_S.mp hv
        exact rough_pointwise Sp hT h1 h2
    _ = ∑ q ∈ Finset.range (⌊y⌋₊ + 2) ×ˢ Finset.range (⌊y⌋₊ + 2),
          cf Sp q * ∑ v ∈ S y, (if dil (kq q) IsTotient v then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q _
        by_cases hg : gd Sp q
        · exact mul_le_mul_of_nonneg_left (sum_ind_le_V _ (kq_pos hg) y) (cf_nonneg Sp q)
        · simp [cf, hg]

lemma Wr_le_Ar (Sp : Set ℕ) (y : ℝ) : Wr (lpRough Sp) y ≤ Ar Sp y + Ar Sp (y / 2) := by
  unfold Wr
  have hsplit : ∑ v ∈ S y, lpRough Sp v = ∑ v ∈ S y, (1 - rho' Sp v) +
      ∑ v ∈ (S y).filter inTwoT, (1 - rho' Sp (v / 2)) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold lpRough
    split_ifs <;> ring
  rw [hsplit]
  unfold Ar
  gcongr
  have hinj : Set.InjOn (fun v => v / 2) ((S y).filter inTwoT : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    have h2a := ha.2.1
    have h2b := hb.2.1
    simp only at h
    omega
  rw [← Finset.sum_image (f := fun u => 1 - rho' Sp u) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_filter] at hv
    obtain ⟨⟨h1, h2⟩, _⟩ := mem_S.mp hv.1
    obtain ⟨h2v, hT⟩ := hv.2
    rw [mem_S]
    have hfl : ⌊y / 2⌋₊ = ⌊y⌋₊ / 2 := by
      have := Nat.floor_div_natCast y 2
      simpa using this
    refine ⟨⟨?_, ?_⟩, hT⟩
    · omega
    · rw [hfl]; exact Nat.div_le_div_right h2
  · intro u _ _
    exact one_sub_rho_nonneg Sp u

lemma four_k_ge {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : p * 2 ^ j ≤ 4 * (p ^ j).totient := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp]
  have hp2 := hp.two_le
  have hA : p ≤ 2 * (p - 1) := by omega
  have hB : 2 ^ i ≤ p ^ i := Nat.pow_le_pow_left hp2 i
  calc p * 2 ^ (i + 1) = 2 * (p * 2 ^ i) := by ring
    _ ≤ 2 * ((2 * (p - 1)) * p ^ i) := by gcongr
    _ = 4 * (p ^ i * (p - 1)) := by ring

/-- the summable majorant `D q = cf q · k^{-1/2}` -/
noncomputable def Dq (Sp : Set ℕ) (q : ℕ × ℕ) : ℝ := cf Sp q * ((kq q : ℕ) : ℝ) ^ (-(1/2 : ℝ))

lemma Dq_nonneg (Sp : Set ℕ) (q : ℕ × ℕ) : 0 ≤ Dq Sp q :=
  mul_nonneg (cf_nonneg Sp q) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma Dq_le (Sp : Set ℕ) (q : ℕ × ℕ) :
    Dq Sp q ≤ 2 * (((q.1 : ℝ) ^ (3/2 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ ^ q.2) := by
  unfold Dq cf
  split_ifs with hg
  swap
  · simp only [zero_mul]; positivity
  obtain ⟨hp, -, hj⟩ := hg
  obtain ⟨p, j⟩ := q
  simp only at hp hj ⊢
  have hk1 : (1 : ℝ) ≤ ((kq (p, j) : ℕ) : ℝ) := by exact_mod_cast kq_pos (Sp := ∅) ⟨hp, by simp, hj⟩
  set k : ℝ := ((kq (p, j) : ℕ) : ℝ)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h4 : (p : ℝ) * 2 ^ j ≤ 4 * k := by
    have h := four_k_ge hp hj
    have h' : ((p * 2 ^ j : ℕ) : ℝ) ≤ ((4 * (p ^ j).totient : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    simpa [k, kq] using h'
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, inv_pow,
    show (p : ℝ) ^ (3/2 : ℝ) = p * Real.sqrt p by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hs2 : 0 < Real.sqrt 2 ^ j := pow_pos (Real.sqrt_pos.mpr (by norm_num)) j
  have key : Real.sqrt p * Real.sqrt 2 ^ j ≤ 2 * Real.sqrt k := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith), ← pow_mul,
      mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
    linarith
  rw [← mul_inv, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hp0.le]

lemma summable_Dq (Sp : Set ℕ) : Summable (Dq Sp) := by
  have hu : Summable (fun p : ℕ => ((p : ℝ) ^ (3/2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hw : Summable (fun j : ℕ => (Real.sqrt 2)⁻¹ ^ j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  have hprod := (hu.mul_of_nonneg hw (fun p => by positivity) (fun j => by positivity)).mul_left 2
  exact Summable.of_nonneg_of_le (Dq_nonneg Sp) (Dq_le Sp) hprod

/-- limit term `cf q / k q` -/
noncomputable def gq (Sp : Set ℕ) (q : ℕ × ℕ) : ℝ := cf Sp q * (1 / ((kq q : ℕ) : ℝ))

lemma gq_nonneg (Sp : Set ℕ) (q : ℕ × ℕ) : 0 ≤ gq Sp q :=
  mul_nonneg (cf_nonneg Sp q) (by positivity)

lemma gq_le_Dq (Sp : Set ℕ) (q : ℕ × ℕ) : gq Sp q ≤ Dq Sp q := by
  unfold gq Dq
  by_cases hg : gd Sp q
  · apply mul_le_mul_of_nonneg_left _ (cf_nonneg Sp q)
    have hk1 : (1 : ℝ) ≤ ((kq q : ℕ) : ℝ) := by exact_mod_cast kq_pos hg
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  · simp [cf, hg]

lemma summable_gq (Sp : Set ℕ) : Summable (gq Sp) :=
  Summable.of_nonneg_of_le (gq_nonneg Sp) (gq_le_Dq Sp) (summable_Dq Sp)

lemma tsum_gq (Sp : Set ℕ) : ∑' q, gq Sp q = TsumRough Sp := by
  rw [(summable_gq Sp).tsum_prod]
  unfold TsumRough
  congr 1
  funext p
  by_cases hp : p.Prime ∧ p ∉ Sp
  · rw [if_pos hp]
    have hs : Summable (fun j => gq Sp (p, j)) := (summable_gq Sp).prod_factor p
    rw [hs.tsum_eq_zero_add]
    have h0 : gq Sp (p, 0) = 0 := by simp [gq, cf, gd]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
    have hterm : ∀ i : ℕ, gq Sp (p, i + 1) = ((p : ℝ)⁻¹ * ((p : ℝ) - 1)⁻¹) * ((p : ℝ)⁻¹) ^ i := by
      intro i
      have hg : gd Sp (p, i + 1) := ⟨hp.1, hp.2, by omega⟩
      simp only [gq, cf, if_pos hg, kq, Nat.totient_prime_pow_succ hp.1]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.1.one_lt.le, Nat.cast_one]
      rw [inv_pow]
      field_simp
    rw [h0, zero_add]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · rw [if_neg hp]
    have : ∀ j, gq Sp (p, j) = 0 := fun j => by
      have hg : ¬ gd Sp (p, j) := fun h => hp ⟨h.1, h.2.1⟩
      simp [gq, cf, hg]
    simp [this]

/-- the hypothesis shape of `V_div_le_uniform` with explicit constants -/
def UnifAt (C Y : ℝ) : Prop :=
  ∀ y : ℝ, Y ≤ y → ∀ k : ℕ, 1 ≤ k → V (y / k) ≤ C * (k : ℝ) ^ (-(1/2 : ℝ)) * V y

/-- `F(y) = Σ_q cf q · V(y/k_q)/V(y)` -/
noncomputable def Fr (Sp : Set ℕ) (y : ℝ) : ℝ := ∑' q, cf Sp q * (V (y / kq q) / V y)

lemma f_bound (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y) {y : ℝ}
    (hy : Y ≤ y) (q : ℕ × ℕ) :
    0 ≤ cf Sp q * (V (y / kq q) / V y) ∧ cf Sp q * (V (y / kq q) / V y) ≤ C * Dq Sp q := by
  have hVy : 0 < V y := V_pos_of_one_le (hY.trans hy)
  refine ⟨mul_nonneg (cf_nonneg Sp q) (div_nonneg (V_nonneg _) hVy.le), ?_⟩
  by_cases hg : gd Sp q
  · have hV := hU y hy (kq q) (Nat.succ_le_of_lt (kq_pos hg))
    have : V (y / kq q) / V y ≤ C * ((kq q : ℕ) : ℝ) ^ (-(1/2 : ℝ)) := by
      rw [div_le_iff₀ hVy]; exact hV
    calc cf Sp q * (V (y / kq q) / V y) ≤ cf Sp q * (C * ((kq q : ℕ) : ℝ) ^ (-(1/2 : ℝ))) :=
          mul_le_mul_of_nonneg_left this (cf_nonneg Sp q)
      _ = C * Dq Sp q := by unfold Dq; ring
  · simp only [cf, if_neg hg, zero_mul]
    exact mul_nonneg hC.le (Dq_nonneg Sp q)

lemma tendsto_Fr (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y) :
    Tendsto (Fr Sp) atTop (𝓝 (TsumRough Sp)) := by
  rw [← tsum_gq]
  unfold Fr
  apply tendsto_tsum_of_dominated_convergence (bound := fun q => C * Dq Sp q)
    ((summable_Dq Sp).mul_left C)
  · intro q
    by_cases hg : gd Sp q
    · have hk : (0 : ℝ) < ((kq q : ℕ) : ℝ) := by exact_mod_cast kq_pos hg
      have h := V_scaling (1 / ((kq q : ℕ) : ℝ)) (by positivity)
      have h' : Tendsto (fun y => V (y / kq q) / V y) atTop (𝓝 (1 / ((kq q : ℕ) : ℝ))) := by
        refine h.congr fun y => ?_
        congr 2
        ring
      exact h'.const_mul _
    · simp only [gq, cf, if_neg hg, zero_mul]
      exact tendsto_const_nhds
  · rw [eventually_atTop]
    refine ⟨Y, fun y hy q => ?_⟩
    obtain ⟨h0, h1⟩ := f_bound Sp hC hY hU hy q
    rw [Real.norm_of_nonneg h0]
    exact h1

lemma summable_f (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y) {y : ℝ}
    (hy : Y ≤ y) : Summable (fun q => cf Sp q * (V (y / kq q) / V y)) :=
  Summable.of_nonneg_of_le (fun q => (f_bound Sp hC hY hU hy q).1)
    (fun q => (f_bound Sp hC hY hU hy q).2) ((summable_Dq Sp).mul_left C)

lemma Ar_div_le_Fr (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y) {y : ℝ}
    (hy : Y ≤ y) : Ar Sp y / V y ≤ Fr Sp y := by
  have hVy : 0 < V y := V_pos_of_one_le (hY.trans hy)
  refine (div_le_div_of_nonneg_right (Ar_le Sp y) hVy.le).trans ?_
  rw [Finset.sum_div]
  unfold Fr
  have := (summable_f Sp hC hY hU hy).sum_le_tsum
    (Finset.range (⌊y⌋₊ + 2) ×ˢ Finset.range (⌊y⌋₊ + 2))
    (fun q _ => (f_bound Sp hC hY hU hy q).1)
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

lemma eventually_Wr_div_le (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y) (hU : UnifAt C Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ y : ℝ, Y₁ ≤ y → Wr (lpRough Sp) y / V y ≤ (3 / 2 : ℝ) * TsumRough Sp + ε := by
  set T := TsumRough Sp
  have hF := tendsto_Fr Sp hC hY hU
  have hhalf : Tendsto (fun y : ℝ => y / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hF2 : Tendsto (fun y => Fr Sp (y / 2)) atTop (𝓝 T) := hF.comp hhalf
  have hV2 : Tendsto (fun y => V (y / 2) / V y) atTop (𝓝 (1 / 2)) :=
    (V_scaling (1 / 2) (by norm_num)).congr (fun y => by congr 2; ring)
  have hsum : Tendsto (fun y => Fr Sp y + Fr Sp (y / 2) * (V (y / 2) / V y)) atTop
      (𝓝 (T + T * (1 / 2))) := hF.add (hF2.mul hV2)
  have hlt : T + T * (1 / 2) < (3 / 2 : ℝ) * T + ε := by linarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((tendsto_order.1 hsum).2 _ hlt)
  refine ⟨max a (2 * Y), fun y hy => ?_⟩
  have hy2 : 2 * Y ≤ y := (le_max_right _ _).trans hy
  have hyY : Y ≤ y / 2 := by linarith
  have hyY' : Y ≤ y := by linarith
  have hVy : 0 < V y := V_pos_of_one_le (hY.trans hyY')
  have hVy2 : 0 < V (y / 2) := V_pos_of_one_le (hY.trans hyY)
  have h1 := Ar_div_le_Fr Sp hC hY hU hyY'
  have h2 := Ar_div_le_Fr Sp hC hY hU hyY
  have hW := Wr_le_Ar Sp y
  calc Wr (lpRough Sp) y / V y ≤ (Ar Sp y + Ar Sp (y / 2)) / V y :=
        div_le_div_of_nonneg_right hW hVy.le
    _ = Ar Sp y / V y + (Ar Sp (y / 2) / V (y / 2)) * (V (y / 2) / V y) := by
        field_simp
    _ ≤ Fr Sp y + Fr Sp (y / 2) * (V (y / 2) / V y) :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 (div_nonneg hVy2.le hVy.le))
    _ ≤ _ := (ha y ((le_max_left _ _).trans hy)).le

lemma TsumRough_nonneg (Sp : Set ℕ) : 0 ≤ TsumRough Sp :=
  tsum_nonneg fun p => by split_ifs <;> positivity

theorem roughBound_of_unifAt (Sp : Set ℕ) {C Y : ℝ} (hC : 0 < C) (hY : 1 ≤ Y)
    (hU : UnifAt C Y) : RoughBound (lpRough Sp) ((3 / 2 : ℝ) * TsumRough Sp) := by
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := eventually_Wr_div_le Sp hC hY hU hε
  have hM0 : 0 ≤ (3 / 2 : ℝ) * TsumRough Sp + ε := by
    have := TsumRough_nonneg Sp; positivity
  refine ⟨1, fun Nw hNw => ?_⟩
  rw [eventually_atTop]
  refine ⟨max 0 (Y₁ * Real.exp Nw), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : Y₁ * Real.exp Nw ≤ x := (le_max_right _ _).trans hx
  have hNw0 : 0 < Nw := by linarith
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Nw,
      Wr (lpRough Sp) (x * Real.exp (-t)) / V (x * Real.exp (-t)) ≤
        (3 / 2 : ℝ) * TsumRough Sp + ε := by
    intro t ht
    apply hY₁
    have hA : Y₁ ≤ x * Real.exp (-Nw) := by
      have := mul_le_mul_of_nonneg_right hx1 (Real.exp_pos (-Nw)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    exact hA.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hx0)
  by_cases hint : IntervalIntegrable
      (fun t => Wr (lpRough Sp) (x * Real.exp (-t)) / V (x * Real.exp (-t))) volume 0 Nw
  · have := intervalIntegral.integral_mono_on hNw0.le hint intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    rw [div_le_iff₀ hNw0]
    linarith
  · rw [intervalIntegral.integral_undef hint, zero_div]
    exact hM0

/-- **`RoughBound` for `lpRough S` with `T15 = (3/2)·T(S)`, from the uniform bound on
`V(y/k)/V(y)`** (taken as a hypothesis here). -/
theorem roughBound_lpRough_of_unif (S : Set ℕ)
    (hU : ∃ C Y : ℝ, 0 < C ∧ ∀ y : ℝ, Y ≤ y → ∀ k : ℕ, 1 ≤ k →
      V (y / k) ≤ C * (k : ℝ) ^ (-(1/2 : ℝ)) * V y) :
    RoughBound (lpRough S) ((3 / 2 : ℝ) * TsumRough S) := by
  obtain ⟨C, Y, hC, hU⟩ := hU
  exact roughBound_of_unifAt S hC (le_max_right Y 1)
    (fun y hy k hk => hU y ((le_max_left _ _).trans hy) k hk)

/-- **`RoughBound` for `lpRough S` with `T15 = (3/2)·T(S)`** (no hypothesis on `S`). -/
theorem roughBound_lpRough (S : Set ℕ) : RoughBound (lpRough S) ((3 / 2 : ℝ) * TsumRough S) :=
  roughBound_lpRough_of_unif S V_div_le_uniform

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.roughBound_lpRough_of_unif
#print axioms OAI.TotientAsymptotic.Erdos417F.roughBound_lpRough
