import Mathlib
import Erdos417.I6C1_General

/-!
# Piece DELTA, item C1'': 21B Corollary 2.3 (any endpoints, atom term) and convex walls in one variable
(helper IT-O, round 2, 26 Dec 2026)

21B notes §2, Corollary 2.3: for an interval `J` with endpoints `c < d`, `c ≥ u_D`, open or closed at
either end, and `g` continuous BV on `[c,d]`,
`|Σ_{u(p) ∈ J} g(u(p))/p − ∫_J g| ≤ e(c)(2M + V) + 2M exp(−e^c)`.
Here (PROVED from `DusartHyp`):
* `wall_interval`: `g` C¹, `J` any set with `Ioo c d ⊆ J ⊆ Icc c d` (so every interval with endpoints
  `c ≤ d`), error `e(c)(|g c| + |g d| + ∫|g'|) + (|g c| + |g d|) exp(−e^c)`; the second term is the
  `2M exp(−e^c)` atom term (the two possible endpoint primes `p = exp(e^c)`, `p = exp(e^d)`).
* `convex_section`: every nonempty bounded convex (= order-connected) subset of `ℝ` is such a `J` for
  `c = sInf`, `d = sSup`; `wall_convex`: the bound for `1_K · g` with `K ⊆ ℝ` convex, cut to `[a, b]`.
* `wall_pieces`: finitely many pieces `1_{J_m} g_m` (piecewise-C¹ weights with jumps: Gumbel steps,
  wall indicators), i.e. the bounded-variation weights that occur in (2.8), error summed over pieces.
-/

namespace Erdos417C1W

open Real MeasureTheory Set Erdos417LemmaZ Erdos417C1 Erdos417C1G intervalIntegral

/-- `u(k) = ln ln k` -/
noncomputable def uu (k : ℕ) : ℝ := log (log (k : ℝ))

/-- prime sum of `1_J · g` over `k ≤ N`: `Σ_{k ≤ N, u(k) ∈ J} g(u k)/k` on primes -/
noncomputable def SJ (J : Set ℝ) (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), J.indicator g (uu k) * cP k

theorem cP_le_zero_one {k : ℕ} (hk : k ≤ 1) : cP k = 0 := by
  unfold cP
  have : ¬ k.Prime := fun h => by have := h.two_le; omega
  simp [this]

theorem cP_le_inv (k : ℕ) : cP k ≤ 1 / (k : ℝ) := by
  unfold cP; split_ifs <;> [exact le_rfl; positivity]

theorem pos_of_dusart {c : ℝ} (ha : 10372 ≤ exp (exp c)) : 0 < c := by
  by_contra h
  push Not at h
  have h1 : exp c ≤ 1 := by simpa using exp_le_exp.mpr h
  have h2 : exp (exp c) ≤ exp 1 := exp_le_exp.mpr h1
  have h3 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  linarith

/-- for real `t > 1`: `ln ln t ≤ c ↔ t ≤ exp(e^c)` -/
theorem uu_le_iff {t c : ℝ} (ht : 1 < t) : log (log t) ≤ c ↔ t ≤ exp (exp c) := by
  have hl : 0 < log t := log_pos ht
  rw [log_le_iff_le_exp hl, log_le_iff_le_exp (by linarith)]

theorem uu_eq_imp {k : ℕ} {c : ℝ} (hc : 0 < c) (h : uu k = c) : (k : ℝ) = exp (exp c) := by
  have hk : 1 < k := by
    by_contra hk
    push Not at hk
    interval_cases k <;> simp [uu] at h <;> linarith
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 < log (k : ℝ) := log_pos hk'
  unfold uu at h
  rw [← h, exp_log hl, exp_log (by linarith)]

/-- the endpoint atom: total prime weight at `u = c` is at most `exp(−e^c)` -/
theorem atom_le (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ k ∈ Finset.range (N + 1), (if uu k = c then cP k else 0) ≤ exp (-exp c) := by
  rw [← Finset.sum_filter]
  set T := (Finset.range (N + 1)).filter (fun k => uu k = c)
  have hcard : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk m hm
    simp only [T, Finset.mem_filter] at hk hm
    have e1 := uu_eq_imp hc hk.2
    have e2 := uu_eq_imp hc hm.2
    exact_mod_cast e1.trans e2.symm
  have hterm : ∀ k ∈ T, cP k ≤ exp (-exp c) := by
    intro k hk
    simp only [T, Finset.mem_filter] at hk
    have e := uu_eq_imp hc hk.2
    refine (cP_le_inv k).trans (le_of_eq ?_)
    rw [e, exp_neg]; simp
  calc ∑ k ∈ T, cP k ≤ T.card • exp (-exp c) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 1 • exp (-exp c) := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (exp_pos _).le
    _ = exp (-exp c) := one_nsmul _

/-- the half-open sum equals the `Finset.Ioc` sum of `I6C1_General` -/
theorem SJ_Ioc {c d : ℝ} (hcd : c ≤ d) (ha : 10372 ≤ exp (exp c)) (N : ℕ)
    (hN : ⌊exp (exp d)⌋₊ ≤ N) (g : ℝ → ℝ) :
    SJ (Ioc c d) N g = ∑ k ∈ Finset.Ioc ⌊exp (exp c)⌋₊ ⌊exp (exp d)⌋₊, g (log (log k)) * cP k := by
  have hsub : Finset.Ioc ⌊exp (exp c)⌋₊ ⌊exp (exp d)⌋₊ ⊆ Finset.range (N + 1) := by
    intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
  have hpt : ∀ k ∈ Finset.range (N + 1), (Ioc c d).indicator g (uu k) * cP k =
      if k ∈ Finset.Ioc ⌊exp (exp c)⌋₊ ⌊exp (exp d)⌋₊ then g (log (log k)) * cP k else 0 := by
    intro k _
    split_ifs with hk
    · simp only [Finset.mem_Ioc] at hk
      have h0 : 0 ≤ exp (exp c) := (exp_pos _).le
      have hk1 : exp (exp c) < k := (Nat.floor_lt h0).1 hk.1
      have hk2 : (k : ℝ) ≤ exp (exp d) := (Nat.le_floor_iff (exp_pos _).le).1 hk.2
      have hkt : (1 : ℝ) < k := by linarith
      have hm : uu k ∈ Ioc c d := by
        constructor
        · by_contra h; push Not at h; exact absurd ((uu_le_iff hkt).1 h) (not_le.2 hk1)
        · exact (uu_le_iff hkt).2 hk2
      rw [indicator_of_mem hm]; rfl
    · by_cases hk1 : k ≤ 1
      · rw [cP_le_zero_one hk1, mul_zero]
      · push Not at hk1
        have hkt : (1 : ℝ) < k := by exact_mod_cast hk1
        have hm : uu k ∉ Ioc c d := by
          intro hm
          apply hk
          simp only [Finset.mem_Ioc]
          constructor
          · rw [Nat.floor_lt (exp_pos _).le]
            by_contra h; push Not at h; exact absurd ((uu_le_iff hkt).2 h) (not_le.2 hm.1)
          · rw [Nat.le_floor_iff (exp_pos _).le]; exact (uu_le_iff hkt).1 hm.2
        rw [indicator_of_notMem hm, zero_mul]
  unfold SJ
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

/-- **21B Corollary 2.3 (PROVED from `DusartHyp`)**: any interval `J` (`Ioo c d ⊆ J ⊆ Icc c d`),
C¹ weight `g`, sum over all `k ≤ N` with `N ≥ ⌊exp(e^d)⌋`. -/
theorem wall_interval (B : ℝ) (hD : DusartHyp B) {c d : ℝ} (hcd : c ≤ d)
    (ha : 10372 ≤ exp (exp c)) (J : Set ℝ) (hJ1 : Ioo c d ⊆ J) (hJ2 : J ⊆ Icc c d)
    (N : ℕ) (hN : ⌊exp (exp d)⌋₊ ≤ N) (g g' : ℝ → ℝ) (hg : ∀ u, HasDerivAt g (g' u) u)
    (hg' : Continuous g') :
    |SJ J N g - ∫ u in c..d, g u| ≤
      eD c * (|g c| + |g d| + ∫ u in c..d, |g' u|) + (|g c| + |g d|) * exp (-exp c) := by
  have hc0 := pos_of_dusart ha
  have hd0 : 0 < d := lt_of_lt_of_le hc0 hcd
  have hmain := weighted_interval B hD hcd ha g g' hg hg'
  rw [← SJ_Ioc hcd ha N hN g] at hmain
  -- difference of the indicators is supported on {c, d}
  have hpt : ∀ x : ℝ, |J.indicator g x - (Ioc c d).indicator g x| ≤
      (if x = c then |g c| else 0) + (if x = d then |g d| else 0) := by
    intro x
    by_cases hxc : x = c
    · subst hxc
      by_cases hxd : x = d
      · subst hxd
        simp only [if_true]
        have : |J.indicator g x - (Ioc x x).indicator g x| ≤ |g x| := by
          rw [Ioc_self, indicator_empty, sub_zero]
          by_cases hm : x ∈ J
          · rw [indicator_of_mem hm]
          · rw [indicator_of_notMem hm, abs_zero]; exact abs_nonneg _
        linarith [abs_nonneg (g x)]
      · have hnot : x ∉ Ioc x d := fun h => lt_irrefl _ h.1
        rw [indicator_of_notMem hnot, sub_zero, if_pos rfl, if_neg hxd, add_zero]
        by_cases hm : x ∈ J
        · rw [indicator_of_mem hm]
        · rw [indicator_of_notMem hm, abs_zero]; exact abs_nonneg _
    · by_cases hxd : x = d
      · subst hxd
        rw [if_neg hxc, if_pos rfl, zero_add]
        have hm2 : x ∈ Ioc c x := ⟨lt_of_le_of_ne hcd (Ne.symm hxc), le_rfl⟩
        rw [indicator_of_mem hm2]
        by_cases hm : x ∈ J
        · rw [indicator_of_mem hm, sub_self, abs_zero]; exact abs_nonneg _
        · rw [indicator_of_notMem hm, zero_sub, abs_neg]
      · rw [if_neg hxc, if_neg hxd, add_zero]
        have e : (x ∈ J ↔ x ∈ Ioc c d) := by
          constructor
          · intro h
            have := hJ2 h
            exact ⟨lt_of_le_of_ne this.1 (Ne.symm hxc), this.2⟩
          · intro h
            exact hJ1 ⟨h.1, lt_of_le_of_ne h.2 hxd⟩
        by_cases hm : x ∈ J
        · rw [indicator_of_mem hm, indicator_of_mem (e.1 hm), sub_self, abs_zero]
        · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (e.2 h)), sub_self, abs_zero]
  have hdiff : |SJ J N g - SJ (Ioc c d) N g| ≤ (|g c| + |g d|) * exp (-exp c) := by
    unfold SJ
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (N + 1), (J.indicator g (uu k) * cP k - (Ioc c d).indicator g (uu k) * cP k)|
        ≤ ∑ k ∈ Finset.range (N + 1), |J.indicator g (uu k) * cP k - (Ioc c d).indicator g (uu k) * cP k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            (|g c| * (if uu k = c then cP k else 0) + |g d| * (if uu k = d then cP k else 0)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (cP_nonneg k)]
          have := mul_le_mul_of_nonneg_right (hpt (uu k)) (cP_nonneg k)
          refine this.trans (le_of_eq ?_)
          split_ifs <;> ring
      _ = |g c| * ∑ k ∈ Finset.range (N + 1), (if uu k = c then cP k else 0) +
            |g d| * ∑ k ∈ Finset.range (N + 1), (if uu k = d then cP k else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ |g c| * exp (-exp c) + |g d| * exp (-exp c) := by
          have h1 := atom_le N hc0
          have h2 := atom_le N hd0
          have h3 : exp (-exp d) ≤ exp (-exp c) := exp_le_exp.mpr (by linarith [exp_le_exp.mpr hcd])
          gcongr
          exact h2.trans h3
      _ = (|g c| + |g d|) * exp (-exp c) := by ring
  calc |SJ J N g - ∫ u in c..d, g u|
      ≤ |SJ J N g - SJ (Ioc c d) N g| + |SJ (Ioc c d) N g - ∫ u in c..d, g u| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- a nonempty bounded order-connected (= convex) subset of `ℝ` lies between `Ioo` and `Icc`
of its `sInf`, `sSup` -/
theorem convex_section {K : Set ℝ} (hK : K.OrdConnected) (hne : K.Nonempty) (hb : BddBelow K)
    (ha : BddAbove K) : Ioo (sInf K) (sSup K) ⊆ K ∧ K ⊆ Icc (sInf K) (sSup K) := by
  refine ⟨fun x hx => ?_, subset_Icc_csInf_csSup hb ha⟩
  obtain ⟨p, hp, hpx⟩ := exists_lt_of_csInf_lt hne hx.1
  obtain ⟨q, hq, hxq⟩ := exists_lt_of_lt_csSup hne hx.2
  exact hK.out hp hq ⟨hpx.le, hxq.le⟩

/-- **Convex wall in one variable (PROVED from `DusartHyp`)**: `K` convex, its trace on `[a, b]`
nonempty with `inf = c`, `sup = d`; the prime sum of `1_{K ∩ [a,b]} g` against `∫_c^d g`, with
`e(c) ≤ e(a)`. -/
theorem wall_convex (B : ℝ) (hD : DusartHyp B) {a b : ℝ} (ha : 10372 ≤ exp (exp a))
    (K : Set ℝ) (hK : Convex ℝ K) (hne : (K ∩ Icc a b).Nonempty)
    (N : ℕ) (hN : ⌊exp (exp b)⌋₊ ≤ N) (g g' : ℝ → ℝ) (hg : ∀ u, HasDerivAt g (g' u) u)
    (hg' : Continuous g') :
    |SJ (K ∩ Icc a b) N g - ∫ u in sInf (K ∩ Icc a b)..sSup (K ∩ Icc a b), g u| ≤
      eD a * (|g (sInf (K ∩ Icc a b))| + |g (sSup (K ∩ Icc a b))| +
        ∫ u in sInf (K ∩ Icc a b)..sSup (K ∩ Icc a b), |g' u|) +
      (|g (sInf (K ∩ Icc a b))| + |g (sSup (K ∩ Icc a b))|) * exp (-exp a) := by
  set L := K ∩ Icc a b
  have hOC : L.OrdConnected := (convex_iff_ordConnected.1 hK).inter ordConnected_Icc
  have hb1 : BddBelow L := ⟨a, fun x hx => hx.2.1⟩
  have hb2 : BddAbove L := ⟨b, fun x hx => hx.2.2⟩
  obtain ⟨h1, h2⟩ := convex_section hOC hne hb1 hb2
  have hac : a ≤ sInf L := le_csInf hne fun x hx => hx.2.1
  have hdb : sSup L ≤ b := csSup_le hne fun x hx => hx.2.2
  have hcd : sInf L ≤ sSup L := csInf_le_csSup hne hb1 hb2
  have ha' : 10372 ≤ exp (exp (sInf L)) := ha.trans (exp_le_exp.mpr (exp_le_exp.mpr hac))
  have hN' : ⌊exp (exp (sSup L))⌋₊ ≤ N :=
    (Nat.floor_le_floor (exp_le_exp.mpr (exp_le_exp.mpr hdb))).trans hN
  have h := wall_interval B hD hcd ha' L h1 h2 N hN' g g' hg hg'
  have hint : 0 ≤ ∫ u in sInf L..sSup L, |g' u| :=
    intervalIntegral.integral_nonneg hcd fun u _ => abs_nonneg _
  have he : eD (sInf L) ≤ eD a := eD_anti hac
  have hx : exp (-exp (sInf L)) ≤ exp (-exp a) :=
    exp_le_exp.mpr (by linarith [exp_le_exp.mpr hac])
  refine h.trans ?_
  have p1 : 0 ≤ |g (sInf L)| + |g (sSup L)| + ∫ u in sInf L..sSup L, |g' u| := by positivity
  have p2 : 0 ≤ |g (sInf L)| + |g (sSup L)| := by positivity
  gcongr

/-- `SJ` is additive in the weight -/
theorem SJ_sum {ι : Type*} (s : Finset ι) (J : ι → Set ℝ) (N : ℕ) (g : ι → ℝ → ℝ) :
    ∑ m ∈ s, SJ (J m) N (g m) =
      ∑ k ∈ Finset.range (N + 1), (∑ m ∈ s, (J m).indicator (g m) (uu k)) * cP k := by
  unfold SJ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

/-- **Piecewise-C¹ (bounded-variation) weights (PROVED from `DusartHyp`)**: a weight
`G = Σ_m 1_{J_m} g_m` with finitely many interval pieces `J_m` (endpoints `c_m ≤ d_m`, any type)
and C¹ `g_m` (wall indicators, Gumbel steps, jumps): the prime sum of `G` against `Σ_m ∫_{c_m}^{d_m} g_m`,
error summed over the pieces. -/
theorem wall_pieces (B : ℝ) (hD : DusartHyp B) {ι : Type*} (s : Finset ι) (c d : ι → ℝ)
    (hcd : ∀ m, c m ≤ d m) (ha : ∀ m, 10372 ≤ exp (exp (c m))) (J : ι → Set ℝ)
    (hJ1 : ∀ m, Ioo (c m) (d m) ⊆ J m) (hJ2 : ∀ m, J m ⊆ Icc (c m) (d m)) (N : ℕ)
    (hN : ∀ m, ⌊exp (exp (d m))⌋₊ ≤ N) (g g' : ι → ℝ → ℝ)
    (hg : ∀ m u, HasDerivAt (g m) (g' m u) u) (hg' : ∀ m, Continuous (g' m)) :
    |∑ k ∈ Finset.range (N + 1), (∑ m ∈ s, (J m).indicator (g m) (uu k)) * cP k -
        ∑ m ∈ s, ∫ u in c m..d m, g m u| ≤
      ∑ m ∈ s, (eD (c m) * (|g m (c m)| + |g m (d m)| + ∫ u in c m..d m, |g' m u|) +
        (|g m (c m)| + |g m (d m)|) * exp (-exp (c m))) := by
  rw [← SJ_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  exact wall_interval B hD (hcd m) (ha m) (J m) (hJ1 m) (hJ2 m) N (hN m) (g m) (g' m) (hg m) (hg' m)

end Erdos417C1W

#print axioms Erdos417C1W.wall_interval
#print axioms Erdos417C1W.wall_convex
#print axioms Erdos417C1W.wall_pieces
