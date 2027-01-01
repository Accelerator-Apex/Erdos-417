import Mathlib
import Erdos417.C1Mertens

/-!
# Piece DELTA, item C1': 21B Lemma 2.2 (weighted interval form) from Dusart (helper IT-O, 26 Dec 2026)

21B notes §2, Lemma 2.2: for `u_D ≤ u0 < u1` and `g` of bounded variation `V`,
`|Σ_{u0 < u(p) ≤ u1} g(u(p))/p − ∫_{u0}^{u1} g| ≤ e(u0)(|g(u0+)| + |g(u1)| + V)`.
Here `g` is C¹ (`HasDerivAt g (g' u) u` everywhere, `g'` continuous), so `V = ∫_{u0}^{u1} |g'|`.
The proof is the one in 21B: Abel summation (Mathlib `sum_mul_eq_sub_sub_integral_mul`) in
`x = exp(e^u)`, split `Σ_{p≤x} 1/p = ln ln x + B + E(x)`, integrate the main part by parts and
substitute `u = ln ln x`; the `E` part is bounded by `e(u0)` through `DusartHyp`.
-/

namespace Erdos417C1G

open Real MeasureTheory Set Erdos417LemmaZ Erdos417C1 intervalIntegral

/-- prime weights `c_k = 1/k` on primes -/
noncomputable def cP (k : ℕ) : ℝ := if k.Prime then 1 / k else 0

theorem primeRecipSum_eq (x : ℝ) : primeRecipSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cP k := by
  unfold primeRecipSum cP
  rw [Finset.sum_filter]
  congr 1
  ext k; simp

theorem primeRecipSum_mono : Monotone primeRecipSum := by
  intro x y hxy
  unfold primeRecipSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k
    simp only [Finset.mem_filter, Finset.mem_range]
    rintro ⟨hk, hp⟩
    exact ⟨lt_of_lt_of_le hk (by have := Nat.floor_le_floor (R := ℝ) hxy; omega), hp⟩
  · intros; positivity

/-- `φ = ln ln` and its derivative -/
noncomputable def φ (t : ℝ) : ℝ := log (log t)
noncomputable def φ' (t : ℝ) : ℝ := t⁻¹ / log t

theorem hasDerivAt_φ {t : ℝ} (ht : 1 < t) : HasDerivAt φ (φ' t) t := by
  unfold φ φ'
  exact (hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos ht).ne'

theorem contAt_φ' {t : ℝ} (ht : 1 < t) : ContinuousAt φ' t := by
  unfold φ'
  exact (continuousAt_inv₀ (by linarith : t ≠ 0)).div (continuousAt_log (by linarith : t ≠ 0))
    (log_pos ht).ne'

theorem φ'_pos {t : ℝ} (ht : 1 < t) : 0 < φ' t := by
  unfold φ'; exact div_pos (inv_pos.mpr (by linarith)) (log_pos ht)

theorem φ_expexp (u : ℝ) : φ (exp (exp u)) = u := by simp [φ]

/-- Dusart's bound transported to every `t ≥ exp(e^{u0})`. -/
theorem E_bound (B : ℝ) (hD : DusartHyp B) {u0 t : ℝ} (ha : 10372 ≤ exp (exp u0))
    (hat : exp (exp u0) ≤ t) : |primeRecipSum t - φ t - B| ≤ eD u0 := by
  have ht1 : 1 < t := by linarith
  have hlog : 0 < log t := log_pos ht1
  have hee : exp (exp (φ t)) = t := by
    unfold φ; rw [exp_log hlog, exp_log (by linarith)]
  have h := dusart_u B hD (φ t) (by rw [hee]; linarith)
  rw [hee] at h
  have hmono : u0 ≤ φ t := by
    have h1 : 1 < exp (exp u0) := by linarith
    have := log_le_log (log_pos h1) (log_le_log (by linarith) hat)
    have e := φ_expexp u0
    unfold φ at e ⊢; rw [e] at this; exact this
  exact h.trans (eD_anti hmono)

/-- **21B Lemma 2.2 (weighted interval form), C¹ weights (PROVED from `DusartHyp`).**
`|Σ_{a < p ≤ b} g(ln ln p)/p − ∫_{u0}^{u1} g| ≤ e(u0)(|g u0| + |g u1| + ∫_{u0}^{u1} |g'|)`,
`a = exp(e^{u0})`, `b = exp(e^{u1})`; the sum runs over `k ∈ (⌊a⌋, ⌊b⌋]`, i.e. `a < k ≤ b`. -/
theorem weighted_interval (B : ℝ) (hD : DusartHyp B) {u0 u1 : ℝ} (hu : u0 ≤ u1)
    (ha : 10372 ≤ exp (exp u0)) (g g' : ℝ → ℝ) (hg : ∀ u, HasDerivAt g (g' u) u)
    (hg' : Continuous g') :
    |∑ k ∈ Finset.Ioc ⌊exp (exp u0)⌋₊ ⌊exp (exp u1)⌋₊, g (log (log k)) * cP k -
        ∫ u in u0..u1, g u| ≤
      eD u0 * (|g u0| + |g u1| + ∫ u in u0..u1, |g' u|) := by
  set a := exp (exp u0) with ha_def
  set b := exp (exp u1) with hb_def
  have hab : a ≤ b := exp_le_exp.mpr (exp_le_exp.mpr hu)
  have ha1 : 1 < a := by linarith
  have hφa : φ a = u0 := φ_expexp u0
  have hφb : φ b = u1 := φ_expexp u1
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u => (hg u).continuousAt
  set f : ℝ → ℝ := g ∘ φ with hf_def
  set F' : ℝ → ℝ := fun t => g' (φ t) * φ' t with hF'_def
  have hIcc : ∀ t ∈ Icc a b, 1 < t := fun t ht => lt_of_lt_of_le ha1 ht.1
  have hU : uIcc a b = Icc a b := uIcc_of_le hab
  have hf : ∀ t, 1 < t → HasDerivAt f (F' t) t := fun t ht =>
    (hg (φ t)).comp t (hasDerivAt_φ ht)
  have hF'on : ContinuousOn F' (Icc a b) := fun t ht =>
    ((hg'.continuousAt.comp (hasDerivAt_φ (hIcc t ht)).continuousAt).mul
      (contAt_φ' (hIcc t ht))).continuousWithinAt
  have hφ'on : ContinuousOn φ' (Icc a b) := fun t ht => (contAt_φ' (hIcc t ht)).continuousWithinAt
  have hφon : ContinuousOn φ (Icc a b) := fun t ht =>
    (hasDerivAt_φ (hIcc t ht)).continuousAt.continuousWithinAt
  -- Abel summation
  have hint : IntegrableOn (deriv f) (Icc a b) :=
    (hF'on.integrableOn_Icc).congr_fun (fun t ht => ((hf t (hIcc t ht)).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul cP (by positivity : (0:ℝ) ≤ a) hab
    (fun t ht => (hf t (hIcc t ht)).differentiableAt) hint
  simp_rw [← primeRecipSum_eq] at habel
  have hIoc : ∫ t in Ioc a b, deriv f t * primeRecipSum t = ∫ t in a..b, F' t * primeRecipSum t := by
    rw [integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hf t (lt_of_lt_of_le ha1 (le_of_lt ht.1))).deriv]
  rw [hIoc] at habel
  -- integration by parts on the main part
  have hibp : ∫ x in a..b, f x * φ' x =
      f b * (φ b + B) - f a * (φ a + B) - ∫ x in a..b, F' x * (φ x + B) := by
    refine integral_mul_deriv_eq_deriv_mul (fun x hx => hf x (hIcc x (hU ▸ hx)))
      (fun x hx => (hasDerivAt_φ (hIcc x (hU ▸ hx))).add_const B) ?_ ?_
    · exact (hU ▸ hF'on).intervalIntegrable
    · exact (hU ▸ hφ'on).intervalIntegrable
  -- change of variables
  have hcov : ∫ x in a..b, f x * φ' x = ∫ u in u0..u1, g u := by
    rw [← hφa, ← hφb]
    exact integral_comp_mul_deriv (fun x hx => hasDerivAt_φ (hIcc x (hU ▸ hx))) (hU ▸ hφ'on) hgc
  have hcovabs : ∫ x in a..b, |F' x| = ∫ u in u0..u1, |g' u| := by
    have e1 : ∫ x in a..b, |F' x| = ∫ x in a..b, ((fun u => |g' u|) ∘ φ) x * φ' x := by
      refine integral_congr fun x hx => ?_
      simp only [hF'_def, Function.comp, abs_mul, abs_of_pos (φ'_pos (hIcc x (hU ▸ hx)))]
    rw [e1, ← hφa, ← hφb]
    exact integral_comp_mul_deriv (fun x hx => hasDerivAt_φ (hIcc x (hU ▸ hx))) (hU ▸ hφ'on)
      (continuous_abs.comp hg')
  -- error part
  have hiA : IntervalIntegrable (fun x => F' x * primeRecipSum x) volume a b :=
    (primeRecipSum_mono.intervalIntegrable).continuousOn_mul (hU ▸ hF'on)
  have hiM : IntervalIntegrable (fun x => F' x * (φ x + B)) volume a b := by
    have := ContinuousOn.mul hF'on (hφon.add (continuousOn_const (c := B)))
    rw [← hU] at this
    exact this.intervalIntegrable
  have hR : (∫ x in a..b, F' x * primeRecipSum x) - ∫ x in a..b, F' x * (φ x + B) =
      ∫ x in a..b, F' x * (primeRecipSum x - φ x - B) := by
    rw [← integral_sub hiA hiM]; congr 1; ext x; ring
  have hRb : |∫ x in a..b, F' x * (primeRecipSum x - φ x - B)| ≤ eD u0 * ∫ u in u0..u1, |g' u| := by
    have := norm_integral_le_of_norm_le hab (f := fun x => F' x * (primeRecipSum x - φ x - B))
      (g := fun x => |F' x| * eD u0) (Filter.Eventually.of_forall fun x hx => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (E_bound B hD ha (le_of_lt hx.1)) (abs_nonneg _))
      (ContinuousOn.intervalIntegrable (μ := volume) (by
        rw [hU]; exact hF'on.abs.mul (continuousOn_const (c := eD u0))))
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hcovabs] at this
    linarith
  have hEa := E_bound B hD ha le_rfl
  have hEb := E_bound B hD ha hab
  have hfa : f a = g u0 := by simp [hf_def, hφa]
  have hfb : f b = g u1 := by simp [hf_def, hφb]
  have hS : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g (log (log k)) * cP k) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * cP k := rfl
  rw [hS, habel, ← hcov, hibp]
  have key : f b * primeRecipSum b - f a * primeRecipSum a - (∫ t in a..b, F' t * primeRecipSum t) -
      (f b * (φ b + B) - f a * (φ a + B) - (∫ x in a..b, F' x * (φ x + B))) =
      f b * (primeRecipSum b - φ b - B) - f a * (primeRecipSum a - φ a - B) -
        (∫ x in a..b, F' x * (primeRecipSum x - φ x - B)) := by
    rw [← hR]; ring
  rw [key, hfa, hfb]
  have h1 : |g u1 * (primeRecipSum b - φ b - B)| ≤ |g u1| * eD u0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hEb (abs_nonneg _)
  have h2 : |g u0 * (primeRecipSum a - φ a - B)| ≤ |g u0| * eD u0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hEa (abs_nonneg _)
  calc _ ≤ |g u1 * (primeRecipSum b - φ b - B) - g u0 * (primeRecipSum a - φ a - B)| +
        |∫ x in a..b, F' x * (primeRecipSum x - φ x - B)| := abs_sub _ _
    _ ≤ |g u1 * (primeRecipSum b - φ b - B)| + |g u0 * (primeRecipSum a - φ a - B)| +
        |∫ x in a..b, F' x * (primeRecipSum x - φ x - B)| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by nlinarith [h1, h2, hRb]


theorem eD_nonneg (u : ℝ) : 0 ≤ eD u := by unfold eD; positivity

/-- error function of `weighted_interval` -/
noncomputable def errW (u0 u1 : ℝ) (g g' : ℝ → ℝ) : ℝ :=
  eD u0 * (|g u0| + |g u1| + ∫ u in u0..u1, |g' u|)

/-- prime sum `Σ_{exp e^{u0} < k ≤ exp e^{u1}} g(ln ln k)/k` -/
noncomputable def Sg (u0 u1 : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc ⌊exp (exp u0)⌋₊ ⌊exp (exp u1)⌋₊, g (log (log k)) * cP k

/-- band mass with `g ≡ 1`: `Σ c_k ≤ (u1 − u0) + 2 e(u0)` -/
theorem mass_le (B : ℝ) (hD : DusartHyp B) {u0 u1 : ℝ} (hu : u0 ≤ u1)
    (ha : 10372 ≤ exp (exp u0)) :
    ∑ k ∈ Finset.Ioc ⌊exp (exp u0)⌋₊ ⌊exp (exp u1)⌋₊, cP k ≤ (u1 - u0) + 2 * eD u0 := by
  have h := weighted_interval B hD hu ha (fun _ => 1) (fun _ => 0) (fun u => hasDerivAt_const u 1)
    continuous_const
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_zero, abs_one,
    intervalIntegral.integral_zero, add_zero] at h
  have := (abs_le.mp h).2
  linarith

theorem cP_nonneg (k : ℕ) : 0 ≤ cP k := by unfold cP; split_ifs <;> positivity

/-- **21B Lemma 3.1 for product weights `G(u) = Π_i g_i(u_i)` on a full box (PROVED from
`DusartHyp`)**: with `S_i` the prime sums and `J_i = ∫_{a_i}^{b_i} g_i`, `err_i` as in
`weighted_interval`,
`|Π S_i − Π J_i| ≤ Σ_i err_i Π_{l<i}(|J_l| + err_l) Π_{l>i} |J_l|`.
(`Π_i S_i` is the box sum `Σ_{p_1..p_n} Π_i g_i(u(p_i))/p_i` by distributivity.) -/
theorem box_product (B : ℝ) (hD : DusartHyp B) (a b : ℕ → ℝ) (n : ℕ)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, 10372 ≤ exp (exp (a i))) (g g' : ℕ → ℝ → ℝ)
    (hg : ∀ i u, HasDerivAt (g i) (g' i u) u) (hg' : ∀ i, Continuous (g' i)) :
    |∏ i ∈ Finset.range n, Sg (a i) (b i) (g i) - ∏ i ∈ Finset.range n, ∫ u in a i..b i, g i u| ≤
      ∑ i ∈ Finset.range n, errW (a i) (b i) (g i) (g' i) *
        (∏ l ∈ Finset.range i, (|∫ u in a l..b l, g l u| + errW (a l) (b l) (g l) (g' l))) *
        ∏ l ∈ Finset.Ico (i + 1) n, |∫ u in a l..b l, g l u| := by
  have hI : ∀ i, |Sg (a i) (b i) (g i) - ∫ u in a i..b i, g i u| ≤ errW (a i) (b i) (g i) (g' i) :=
    fun i => weighted_interval B hD (hab i) (ha i) (g i) (g' i) (hg i) (hg' i)
  have hx : ∀ i, |Sg (a i) (b i) (g i)| ≤ |∫ u in a i..b i, g i u| + errW (a i) (b i) (g i) (g' i) := by
    intro i
    have := abs_sub_abs_le_abs_sub (Sg (a i) (b i) (g i)) (∫ u in a i..b i, g i u)
    linarith [hI i]
  refine (telescope (fun i => Sg (a i) (b i) (g i)) (fun i => ∫ u in a i..b i, g i u) n).trans
    (Finset.sum_le_sum fun i _ => ?_)
  beta_reduce
  have p1 : ∏ l ∈ Finset.range i, |Sg (a l) (b l) (g l)| ≤
      ∏ l ∈ Finset.range i, (|∫ u in a l..b l, g l u| + errW (a l) (b l) (g l) (g' l)) :=
    Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l _ => hx l)
  have q0 : 0 ≤ ∏ l ∈ Finset.Ico (i + 1) n, |∫ u in a l..b l, g l u| :=
    Finset.prod_nonneg fun l _ => abs_nonneg _
  have q1 : 0 ≤ ∏ l ∈ Finset.range i, |Sg (a l) (b l) (g l)| :=
    Finset.prod_nonneg fun l _ => abs_nonneg _
  have := mul_le_mul (hI i) p1 q1 ((abs_nonneg _).trans (hI i))
  exact mul_le_mul_of_nonneg_right this q0

/-- **21B Lemma 3.1, `j = 2`, general C¹ weight `G` on a full box (PROVED from `DusartHyp`)**:
`|Σ_{p,q} G(u(p),u(q))/(pq) − ∫∫ G| ≤ e(a₂)(2M+V)(|I₁| + 2e(a₁)) + e(a₁)(2M+V)|I₂|`,
`M = sup|G|` on the box and `V` bounds the variation `∫|∂_i G|` along every coordinate segment. -/
theorem box2_general (B : ℝ) (hD : DusartHyp B) {a1 b1 a2 b2 M V : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (ha1 : 10372 ≤ exp (exp a1)) (ha2 : 10372 ≤ exp (exp a2)) (G G1 G2 : ℝ → ℝ → ℝ)
    (hGc : Continuous (Function.uncurry G))
    (hG1 : ∀ u v, HasDerivAt (fun u => G u v) (G1 u v) u) (hG1c : ∀ v, Continuous fun u => G1 u v)
    (hG2 : ∀ u v, HasDerivAt (G u) (G2 u v) v) (hG2c : ∀ u, Continuous (G2 u))
    (hM : ∀ u v, u ∈ Icc a1 b1 → v ∈ Icc a2 b2 → |G u v| ≤ M)
    (hV1 : ∀ v ∈ Icc a2 b2, ∫ u in a1..b1, |G1 u v| ≤ V)
    (hV2 : ∀ u ∈ Icc a1 b1, ∫ v in a2..b2, |G2 u v| ≤ V) :
    |∑ k ∈ Finset.Ioc ⌊exp (exp a1)⌋₊ ⌊exp (exp b1)⌋₊, ∑ m ∈ Finset.Ioc ⌊exp (exp a2)⌋₊ ⌊exp (exp b2)⌋₊,
        G (log (log k)) (log (log m)) * cP k * cP m -
      ∫ u in a1..b1, ∫ v in a2..b2, G u v| ≤
      eD a2 * (2 * M + V) * ((b1 - a1) + 2 * eD a1) + eD a1 * (2 * M + V) * (b2 - a2) := by
  set s1 := Finset.Ioc ⌊exp (exp a1)⌋₊ ⌊exp (exp b1)⌋₊
  set s2 := Finset.Ioc ⌊exp (exp a2)⌋₊ ⌊exp (exp b2)⌋₊
  have hGcu : ∀ u, Continuous (G u) := fun u => hGc.comp (Continuous.prodMk_right u)
  have hGcv : ∀ v, Continuous fun u => G u v := fun v => hGc.comp (Continuous.prodMk_left v)
  -- the prime points lie in the box
  have hin : ∀ (c d : ℝ), c ≤ d → 10372 ≤ exp (exp c) → ∀ k ∈ Finset.Ioc ⌊exp (exp c)⌋₊ ⌊exp (exp d)⌋₊,
      log (log (k : ℝ)) ∈ Icc c d := by
    intro c d hcd hc k hk
    rw [Finset.mem_Ioc] at hk
    have hA : exp (exp c) < k := (Nat.floor_lt (by positivity)).mp hk.1
    have hB : (k : ℝ) ≤ exp (exp d) := (Nat.le_floor_iff (by positivity)).mp hk.2 |>.trans' le_rfl
    have hk1 : 1 < (k : ℝ) := by linarith
    have hc1 : 1 < exp (exp c) := by linarith
    constructor
    · have := log_le_log (log_pos hc1) (log_le_log (by linarith) hA.le)
      simpa using this
    · have := log_le_log (log_pos hk1) (log_le_log (by linarith) hB)
      simpa using this
  have eM : 0 ≤ M := (abs_nonneg _).trans (hM a1 a2 ⟨le_rfl, h1⟩ ⟨le_rfl, h2⟩)
  -- step A: inner sums
  have hA : ∀ k ∈ s1, |∑ m ∈ s2, G (log (log k)) (log (log m)) * cP m - ∫ v in a2..b2, G (log (log k)) v|
      ≤ eD a2 * (2 * M + V) := by
    intro k hk
    have hu := hin a1 b1 h1 ha1 k hk
    have := weighted_interval B hD h2 ha2 (G (log (log k))) (G2 (log (log k))) (hG2 _) (hG2c _)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (eD_nonneg _))
    have := hM _ _ hu ⟨le_rfl, h2⟩
    have := hM _ _ hu ⟨h2, le_rfl⟩
    have := hV2 _ hu
    linarith
  -- step B: outer sum against the v-integral, after Fubini
  have hfub : ∫ u in a1..b1, ∫ v in a2..b2, G u v = ∫ v in a2..b2, ∫ u in a1..b1, G u v := by
    simp only [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : ∑ k ∈ s1, cP k * ∫ v in a2..b2, G (log (log k)) v =
      ∫ v in a2..b2, ∑ k ∈ s1, G (log (log k)) v * cP k := by
    rw [intervalIntegral.integral_finsetSum (μ := volume) (a := a2) (b := b2) (s := s1)
      (f := fun (k : ℕ) v => G (log (log (k:ℝ))) v * cP k) fun (k : ℕ) _ =>
      (((hGcu (log (log (k:ℝ)))).mul continuous_const :
        Continuous fun v => G (log (log (k:ℝ))) v * cP k).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hBc : Continuous fun v => ∫ u in a1..b1, G u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun v u => G u v)
      (hGc.comp continuous_swap) a1 b1
  have hB : |(∫ v in a2..b2, ∑ k ∈ s1, G (log (log k)) v * cP k) - ∫ v in a2..b2, ∫ u in a1..b1, G u v|
      ≤ eD a1 * (2 * M + V) * (b2 - a2) := by
    rw [← intervalIntegral.integral_sub
      ((continuous_finsetSum s1 fun (k : ℕ) _ => ((hGcu (log (log (k:ℝ)))).mul continuous_const :
        Continuous fun v => G (log (log (k:ℝ))) v * cP k) :
        Continuous fun v => ∑ k ∈ s1, G (log (log (k:ℝ))) v * cP k).intervalIntegrable _ _)
      (hBc.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v => ∑ k ∈ s1, G (log (log k)) v * cP k - ∫ u in a1..b1, G u v)
      (C := eD a1 * (2 * M + V)) (a := a2) (b := b2) (fun v hv => by
        rw [uIoc_of_le h2] at hv
        have hv' : v ∈ Icc a2 b2 := ⟨hv.1.le, hv.2⟩
        have := weighted_interval B hD h1 ha1 (fun u => G u v) (fun u => G1 u v) (fun u => hG1 u v)
          (hG1c v)
        rw [Real.norm_eq_abs]
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (eD_nonneg _))
        have := hM _ _ ⟨le_rfl, h1⟩ hv'
        have := hM _ _ ⟨h1, le_rfl⟩ hv'
        have := hV1 _ hv'
        linarith)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ b2 - a2)] at this
  -- combine
  have hsplit : (∑ k ∈ s1, ∑ m ∈ s2, G (log (log k)) (log (log m)) * cP k * cP m) -
      ∑ k ∈ s1, cP k * ∫ v in a2..b2, G (log (log k)) v =
      ∑ k ∈ s1, cP k * (∑ m ∈ s2, G (log (log k)) (log (log m)) * cP m -
        ∫ v in a2..b2, G (log (log k)) v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hAsum : |∑ k ∈ s1, cP k * (∑ m ∈ s2, G (log (log k)) (log (log m)) * cP m -
        ∫ v in a2..b2, G (log (log k)) v)| ≤ ((b1 - a1) + 2 * eD a1) * (eD a2 * (2 * M + V)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ s1, |cP k * (∑ m ∈ s2, G (log (log k)) (log (log m)) * cP m -
          ∫ v in a2..b2, G (log (log k)) v)|
        ≤ ∑ k ∈ s1, cP k * (eD a2 * (2 * M + V)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (cP_nonneg k)]
          exact mul_le_mul_of_nonneg_left (hA k hk) (cP_nonneg k)
      _ = (∑ k ∈ s1, cP k) * (eD a2 * (2 * M + V)) := by rw [Finset.sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mass_le B hD h1 ha1) ?_
          have : 0 ≤ V := (intervalIntegral.integral_nonneg h1 (fun u _ => abs_nonneg _)).trans
            (hV1 a2 ⟨le_rfl, h2⟩)
          have := eD_nonneg a2
          positivity
  rw [hfub]
  have e : (∑ k ∈ s1, ∑ m ∈ s2, G (log (log k)) (log (log m)) * cP k * cP m) -
      ∫ v in a2..b2, ∫ u in a1..b1, G u v =
      ((∑ k ∈ s1, ∑ m ∈ s2, G (log (log k)) (log (log m)) * cP k * cP m) -
        ∑ k ∈ s1, cP k * ∫ v in a2..b2, G (log (log k)) v) +
      ((∫ v in a2..b2, ∑ k ∈ s1, G (log (log k)) v * cP k) -
        ∫ v in a2..b2, ∫ u in a1..b1, G u v) := by rw [hswap]; ring
  rw [e, hsplit]
  refine (abs_add_le _ _).trans ?_
  nlinarith [hAsum, hB]

end Erdos417C1G

#print axioms Erdos417C1G.weighted_interval
#print axioms Erdos417C1G.mass_le
#print axioms Erdos417C1G.box_product
#print axioms Erdos417C1G.box2_general
