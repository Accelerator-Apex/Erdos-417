import Mathlib

/-!
# 21B Lemma 6.4, tail form, from its block form (helper IT-O, round 3, 26 Dec 2026)

Paper source: DUET_23Dec/21B_L6/NOTES.md §6b, Lemma 6.4 and the tiling argument of Corollary 6.3.

* `L64Block A C M` — **NAMED PAPER INPUT, NOT in Lean (21B Lemma 6.4, first sentence; PROVED on paper by Brun's pure
  sieve with Dusart arXiv:1002.0442v1 Thms 6.10 and 6.12, cross-checked numerically in scripts/sieve_AC.py):**
  for `u ≥ 12`, `X = exp(e^u)`, `A² ≤ X`: the `1/Q`-sum over primes `Q ∈ (X+1, 2X+1]` with `A ∣ Q − 1` and
  `C(Q−1)/A + 1` prime is `≤ ln(1 + ln2/ln X) · 26500 M u² e^{−u}/A` (`M = M_{A,C}`).
* `lemma64_tail` (PROVED here from `L64Block`, standard axioms only): for `u₀ ≥ 12.01`, `A ≥ 1`, `A² ≤ e^{e^{u₀}} − 1`,
  and every `N`, the `1/Q`-sum over such primes `Q ≤ N` with `Q > e^{e^{u₀}}` (i.e. `lnln Q > u₀`) is
  `≤ 26501 (M/A) e^{−u₀}(u₀² + 2u₀ + 2)` — the second sentence of 21B Lemma 6.4, the form `hL64X`/`hL643` use.
  Proof: dyadic tiling `X_j = 2^j(e^{e^{u₀}} − 1)`, the block length `ln(1 + ln2/ln X_j) = u_{j+1} − u_j` exactly,
  the shifted Riemann sum against `F(u) = e^{−u}(u² + 2u + 2)` (`F' = −u² e^{−u}`), and `F(u₀ − 2·10⁻⁵) ≤ (26501/26500) F(u₀)`.
-/

namespace Erdos417Paper

open Real Finset

/-- the event of 21B §6b: `Q` prime, `A ∣ Q − 1`, `C(Q−1)/A + 1` prime -/
def Ev (A C Q : ℕ) : Prop := Q.Prime ∧ A ∣ Q - 1 ∧ (C * ((Q - 1) / A) + 1).Prime

open Classical in
/-- block sum over `Q ∈ (X+1, 2X+1]` -/
noncomputable def blockSum (A C : ℕ) (X : ℝ) : ℝ :=
  ∑ Q ∈ (range (⌊2 * X + 1⌋₊ + 1)).filter (fun Q : ℕ => X + 1 < (Q : ℝ) ∧ Ev A C Q), (1 : ℝ) / Q

open Classical in
/-- tail sum over `Q ≤ N`, `Q > e^{e^{u₀}}` -/
noncomputable def tailSum (A C : ℕ) (u0 : ℝ) (N : ℕ) : ℝ :=
  ∑ Q ∈ (range (N + 1)).filter (fun Q : ℕ => exp (exp u0) < (Q : ℝ) ∧ Ev A C Q), (1 : ℝ) / Q

/-- **NAMED PAPER INPUT (21B Lemma 6.4, block form; Brun's pure sieve + Dusart Thms 6.10/6.12; NOT in Lean).** -/
def L64Block (A C : ℕ) (M : ℝ) : Prop :=
  ∀ u : ℝ, 12 ≤ u → ((A : ℝ) ^ 2 ≤ exp (exp u)) →
    blockSum A C (exp (exp u)) ≤ log (1 + log 2 / log (exp (exp u))) * (26500 * M * u ^ 2 * exp (-u) / A)

/-! ## 1. Analysis: `g(u) = u² e^{−u}` and `F(u) = e^{−u}(u² + 2u + 2)` -/

noncomputable def gF (u : ℝ) : ℝ := u ^ 2 * exp (-u)
noncomputable def FF (u : ℝ) : ℝ := exp (-u) * (u ^ 2 + 2 * u + 2)

theorem gF_anti {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : gF b ≤ gF a := by
  unfold gF
  set t := b - a
  have ht : 0 ≤ t := by simp [t]; linarith
  have h1 : 1 + t / 2 ≤ exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : b ≤ a * (1 + t / 2) := by simp only [t]; nlinarith
  have h3 : b ^ 2 ≤ a ^ 2 * exp t := by
    have : (a * (1 + t / 2)) ^ 2 ≤ (a * exp (t / 2)) ^ 2 := by
      gcongr
    have e : (a * exp (t / 2)) ^ 2 = a ^ 2 * exp t := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h2 2]
  have e2 : exp (-a) = exp t * exp (-b) := by rw [← Real.exp_add]; congr 1; simp only [t]; ring
  rw [e2]
  have := Real.exp_pos (-b)
  nlinarith

theorem FF_hasDeriv (u : ℝ) : HasDerivAt FF (-(gF u)) u := by
  unfold FF gF
  have h1 : HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := by
    have := (hasDerivAt_neg u).exp
    convert this using 1; ring
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2 + 2 * u + 2) (2 * u + 2) u := by
    have := ((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul 2)).add_const 2
    simpa using this
  convert h1.mul h2 using 1
  ring

theorem FF_nonneg (u : ℝ) : 0 ≤ FF u := by
  unfold FF; have : 0 ≤ u ^ 2 + 2 * u + 2 := by nlinarith [sq_nonneg (u + 1)]
  positivity

/-- `(b − a) g(b) ≤ F(a) − F(b)` for `2 ≤ a ≤ b`. -/
theorem FF_drop {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : (b - a) * gF b ≤ FF a - FF b := by
  -- φ(x) = F x + x g(b) is antitone on [2, b]
  let φ : ℝ → ℝ := fun x => FF x + x * gF b
  have hφd : ∀ x, HasDerivAt φ (-(gF x) + gF b) x := fun x => by
    have h := (FF_hasDeriv x).add ((hasDerivAt_id' x).mul_const (gF b))
    simp only [one_mul] at h
    exact h
  have hanti : AntitoneOn φ (Set.Icc 2 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 2 b) ?_ ?_ ?_
    · exact fun x _ => (hφd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hφd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφd x).deriv]
      have := gF_anti (by linarith [hx.1] : 2 ≤ x) hx.2.le
      linarith
  have := hanti ⟨ha, hab⟩ ⟨by linarith, le_rfl⟩ hab
  simp only [φ] at this
  linarith

/-- **Shifted Riemann sum.** `v` increasing from `v 0 ≥ 2` with antitone increments:
`Σ_{j<J} (v(j+2) − v(j+1)) g(v(j+1)) ≤ F(v 0)`. -/
theorem riemann_le (v : ℕ → ℝ) (h0 : 2 ≤ v 0) (hmono : ∀ i, v i ≤ v (i + 1))
    (hinc : ∀ i, v (i + 2) - v (i + 1) ≤ v (i + 1) - v i) (J : ℕ) :
    ∑ j ∈ range J, (v (j + 2) - v (j + 1)) * gF (v (j + 1)) ≤ FF (v 0) := by
  have hv2 : ∀ i, 2 ≤ v i := by
    intro i; induction i with
    | zero => exact h0
    | succ n ih => exact ih.trans (hmono n)
  have hg0 : ∀ u, 0 ≤ gF u := fun u => by unfold gF; positivity
  have hterm : ∀ j, (v (j + 2) - v (j + 1)) * gF (v (j + 1)) ≤ FF (v j) - FF (v (j + 1)) := by
    intro j
    calc (v (j + 2) - v (j + 1)) * gF (v (j + 1)) ≤ (v (j + 1) - v j) * gF (v (j + 1)) :=
          mul_le_mul_of_nonneg_right (hinc j) (hg0 _)
      _ ≤ FF (v j) - FF (v (j + 1)) := FF_drop (hv2 j) (hmono j)
  calc _ ≤ ∑ j ∈ range J, (FF (v j) - FF (v (j + 1))) := Finset.sum_le_sum fun j _ => hterm j
    _ = FF (v 0) - FF (v J) := by
        rw [Finset.sum_range_sub' (fun j => FF (v j))]
    _ ≤ FF (v 0) := by linarith [FF_nonneg (v J)]

/-! ## 2. Covering by dyadic blocks -/

theorem sum_biUnion_le_nonneg {α ι : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- every `Q` with `X₀ + 1 < Q ≤ N` lies in some block `(2^j X₀ + 1, 2^{j+1} X₀ + 1]`, `j < N`. -/
theorem exists_block (X0 : ℝ) (hX0 : 1 ≤ X0) (Q N : ℕ) (hQ : X0 + 1 < Q) (hQN : Q ≤ N) :
    ∃ j < N, 2 ^ j * X0 + 1 < (Q : ℝ) ∧ (Q : ℝ) ≤ 2 * (2 ^ j * X0) + 1 := by
  classical
  have hN : 1 ≤ N := by
    have : (1 : ℝ) < Q := by linarith
    have : 1 < Q := by exact_mod_cast this
    omega
  have hex : ∃ i, (Q : ℝ) ≤ 2 * (2 ^ i * X0) + 1 := by
    refine ⟨N, ?_⟩
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (Q : ℝ) ≤ N := by exact_mod_cast hQN
    have : (2 : ℝ) ^ N ≤ 2 ^ N * X0 := le_mul_of_one_le_right (by positivity) hX0
    nlinarith
  let j := Nat.find hex
  have hj : (Q : ℝ) ≤ 2 * (2 ^ j * X0) + 1 := Nat.find_spec hex
  refine ⟨j, ?_, ?_, hj⟩
  · have : j ≤ N - 1 := Nat.find_min' hex (by
      have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h2 : (Q : ℝ) ≤ N := by exact_mod_cast hQN
      have e : (2 : ℝ) * (2 ^ (N - 1) * X0) = 2 ^ N * X0 := by
        rw [← mul_assoc, ← pow_succ']; congr 2; omega
      rw [e]
      have : (2 : ℝ) ^ N ≤ 2 ^ N * X0 := le_mul_of_one_le_right (by positivity) hX0
      linarith)
    omega
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simpa using hQ
    · have hlt : j - 1 < j := by omega
      have hn := Nat.find_min hex hlt
      push Not at hn
      have e : (2 : ℝ) * (2 ^ (j - 1) * X0) = 2 ^ j * X0 := by
        rw [← mul_assoc, ← pow_succ']; congr 2; omega
      rw [e] at hn; exact hn

/-! ## 3. Numbers -/

theorem exp12_ge : (160000 : ℝ) ≤ exp 12 := by
  have := Real.exp_one_gt_d9
  have e : exp (12 : ℝ) = exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (160000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 12 := by norm_num
    _ ≤ exp 1 ^ 12 := by gcongr

theorem log4_le : log 4 ≤ (1.4 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4)
  have e : exp (1.4 : ℝ) = exp 1 * exp 0.4 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

/-- `lnln((Y − 1)/2) ≥ u₀ − 2·10⁻⁵` for `Y = e^{e^{u₀}}`, `u₀ ≥ 12`. -/
theorem v0_ge (u0 : ℝ) (hu : 12 ≤ u0) : u0 - 2e-5 ≤ log (log ((exp (exp u0) - 1) / 2)) := by
  set E := exp u0 with hE
  have hE12 : 160000 ≤ E := exp12_ge.trans (Real.exp_le_exp.mpr hu)
  set Y := exp E
  have hY : 2 ≤ Y := by
    have := Real.add_one_le_exp E; simp only [Y]; linarith
  -- (Y − 1)/2 ≥ Y/4
  have h1 : Y / 4 ≤ (Y - 1) / 2 := by linarith
  have hlog1 : E - log 4 ≤ log ((Y - 1) / 2) := by
    have : log (Y / 4) = E - log 4 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    rw [← this]; exact Real.log_le_log (by positivity) h1
  have hl4 := log4_le
  have hl40 : 0 ≤ log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hpos : 0 < E - log 4 := by linarith
  have hlog2 : log (E - log 4) ≤ log (log ((Y - 1) / 2)) := Real.log_le_log hpos hlog1
  -- log(E − log4) = u₀ + log(1 − x), x = log4/E
  set x := log 4 / E
  have hx : x ≤ 1.4 / 160000 := by
    simp only [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have e1 : E - log 4 = E * (1 - x) := by simp only [x]; field_simp
  have h1x : 0 < 1 - x := by linarith
  have e2 : log (E - log 4) = u0 + log (1 - x) := by
    rw [e1, Real.log_mul (by positivity) h1x.ne', hE, Real.log_exp]
  have h3 : 1 - (1 - x)⁻¹ ≤ log (1 - x) := Real.one_sub_inv_le_log_of_pos h1x
  have h4 : (1 - x)⁻¹ ≤ 1 + 2e-5 := by
    rw [inv_le_iff_one_le_mul₀ h1x]; nlinarith
  linarith

theorem final_num (u0 v0 : ℝ) (hu : 12 ≤ u0) (hv : u0 - 2e-5 ≤ v0) (hv2 : v0 ≤ u0) :
    26500 * FF v0 ≤ 26501 * (exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)) := by
  unfold FF
  have hv0 : 0 ≤ v0 := by linarith
  have hp : v0 ^ 2 + 2 * v0 + 2 ≤ u0 ^ 2 + 2 * u0 + 2 := by nlinarith
  have he : exp (-v0) ≤ exp (2e-5) * exp (-u0) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have he2 : exp (2e-5 : ℝ) ≤ 1 + 3e-5 := by
    have := Real.exp_bound' (x := (2e-5 : ℝ)) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hp0 : 0 ≤ v0 ^ 2 + 2 * v0 + 2 := by positivity
  have hu0 : 0 < exp (-u0) := Real.exp_pos _
  have hq : 0 ≤ u0 ^ 2 + 2 * u0 + 2 := by positivity
  calc 26500 * (exp (-v0) * (v0 ^ 2 + 2 * v0 + 2))
      ≤ 26500 * ((1 + 3e-5) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)) := by
        gcongr
        calc exp (-v0) ≤ exp (2e-5) * exp (-u0) := he
          _ ≤ (1 + 3e-5) * exp (-u0) := by gcongr
    _ ≤ 26501 * (exp (-u0) * (u0 ^ 2 + 2 * u0 + 2)) := by nlinarith [mul_nonneg hu0.le hq]

/-! ## 4. Lemma 6.4, tail form -/

/-- **21B Lemma 6.4, tail form (PROVED from the block form `L64Block`).** -/
theorem lemma64_tail (A C : ℕ) (M : ℝ) (hM : 0 ≤ M) (hA : 1 ≤ A) (hB : L64Block A C M) (u0 : ℝ)
    (hu : 12.01 ≤ u0) (hA2 : (A : ℝ) ^ 2 ≤ exp (exp u0) - 1) (N : ℕ) :
    tailSum A C u0 N ≤ 26501 * (M / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2) := by
  classical
  set Y := exp (exp u0) with hYdef
  have hE12 : 160000 ≤ exp u0 := exp12_ge.trans (Real.exp_le_exp.mpr (by linarith))
  have hY : 160001 ≤ Y := by
    have := Real.add_one_le_exp (exp u0); simp only [Y]; linarith
  set X0 := Y - 1 with hX0def
  have hX0 : 160000 ≤ X0 := by linarith
  -- blocks X_j = 2^j X0 = Xs (j+1), Xs i = 2^i (X0/2)
  let Xs : ℕ → ℝ := fun i => 2 ^ i * (X0 / 2)
  let v : ℕ → ℝ := fun i => log (log (Xs i))
  have hXs1 : ∀ i, 80000 ≤ Xs i := by
    intro i
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    simp only [Xs]; nlinarith
  have hlogXs : ∀ i, 1 < log (Xs i) := by
    intro i
    rw [Real.lt_log_iff_exp_lt (by linarith [hXs1 i])]
    have : exp (1 : ℝ) < 3 := by have := Real.exp_one_lt_d9; linarith
    linarith [hXs1 i]
  have hXs_succ : ∀ i, Xs (i + 1) = 2 * Xs i := fun i => by simp only [Xs]; rw [pow_succ]; ring
  have hlog_succ : ∀ i, log (Xs (i + 1)) = log 2 + log (Xs i) := fun i => by
    rw [hXs_succ, Real.log_mul (by norm_num) (by linarith [hXs1 i])]
  have hl2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hinc_eq : ∀ i, v (i + 1) - v i = log (1 + log 2 / log (Xs i)) := by
    intro i
    simp only [v]
    rw [← Real.log_div (by linarith [hlogXs (i + 1)]) (by linarith [hlogXs i]), hlog_succ]
    have hL : log (Xs i) ≠ 0 := (by linarith [hlogXs i] : (0:ℝ) < log (Xs i)).ne'
    congr 1; field_simp; ring
  have hmono : ∀ i, v i ≤ v (i + 1) := by
    intro i
    have := hinc_eq i
    have : 0 ≤ log (1 + log 2 / log (Xs i)) :=
      Real.log_nonneg (by have : 0 ≤ log 2 / log (Xs i) := div_nonneg hl2.le (by linarith [hlogXs i])
                          linarith)
    linarith
  have hinc : ∀ i, v (i + 2) - v (i + 1) ≤ v (i + 1) - v i := by
    intro i
    rw [hinc_eq, hinc_eq]
    have hA' : 0 < 1 + log 2 / log (Xs (i + 1)) := by
      have : 0 ≤ log 2 / log (Xs (i + 1)) := div_nonneg hl2.le (by linarith [hlogXs (i + 1)])
      linarith
    refine Real.log_le_log hA' ?_
    have : log 2 / log (Xs (i + 1)) ≤ log 2 / log (Xs i) := by
      refine div_le_div_of_nonneg_left hl2.le (by linarith [hlogXs i]) ?_
      rw [hlog_succ]; linarith
    linarith
  -- v 0 ≥ u0 − 2e-5 and v 1 ≤ u0
  have hv0 : u0 - 2e-5 ≤ v 0 := by
    have := v0_ge u0 (by linarith); simpa [v, Xs, X0, Y] using this
  have hv0u : v 0 ≤ u0 := by
    simp only [v, Xs, pow_zero, one_mul]
    have h1 : X0 / 2 ≤ Y := by linarith
    have h2 : log (X0 / 2) ≤ exp u0 := by
      calc log (X0 / 2) ≤ log Y := Real.log_le_log (by linarith) h1
        _ = exp u0 := Real.log_exp _
    have h3 : 1 < log (X0 / 2) := by simpa [Xs] using hlogXs 0
    calc log (log (X0 / 2)) ≤ log (exp u0) := Real.log_le_log (by linarith) h2
      _ = u0 := Real.log_exp _
  have hexpv : ∀ i, exp (exp (v i)) = Xs i := by
    intro i; simp only [v]
    rw [Real.exp_log (by linarith [hlogXs i]), Real.exp_log (by linarith [hXs1 i])]
  -- each block
  have hblock : ∀ j, blockSum A C (Xs (j + 1)) ≤
      (v (j + 2) - v (j + 1)) * ((26500 * M / A) * gF (v (j + 1))) := by
    intro j
    have hu12 : 12 ≤ v (j + 1) := by
      have := (hmono 0).trans (Nat.rec le_rfl (fun n ih => ih.trans (hmono (n + 1))) j :
        v 1 ≤ v (j + 1)); linarith
    have hA2' : (A : ℝ) ^ 2 ≤ exp (exp (v (j + 1))) := by
      rw [hexpv]
      have : X0 ≤ Xs (j + 1) := by
        simp only [Xs]
        have : (2 : ℝ) ≤ 2 ^ (j + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith
    have h := hB (v (j + 1)) hu12 hA2'
    rw [hexpv, ← hinc_eq] at h
    calc blockSum A C (Xs (j + 1)) ≤ (v (j + 1 + 1) - v (j + 1)) *
          (26500 * M * v (j + 1) ^ 2 * exp (-v (j + 1)) / A) := h
      _ = _ := by unfold gF; ring
  -- covering
  have hsub : (range (N + 1)).filter (fun Q : ℕ => Y < (Q : ℝ) ∧ Ev A C Q) ⊆
      (range N).biUnion (fun j => (range (⌊2 * Xs (j + 1) + 1⌋₊ + 1)).filter
        (fun Q : ℕ => Xs (j + 1) + 1 < (Q : ℝ) ∧ Ev A C Q)) := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_range] at hQ
    obtain ⟨j, hjN, h1, h2⟩ := exists_block X0 (by linarith) Q N (by linarith [hQ.2.1]) (by omega)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjN, ?_⟩
    have hXj : Xs (j + 1) = 2 ^ j * X0 := by simp only [Xs]; rw [pow_succ]; ring
    rw [Finset.mem_filter, Finset.mem_range, hXj]
    refine ⟨?_, h1, hQ.2.2⟩
    have : Q ≤ ⌊2 * (2 ^ j * X0) + 1⌋₊ := Nat.le_floor h2
    omega
  have hf0 : ∀ Q : ℕ, (0 : ℝ) ≤ 1 / Q := fun Q => by positivity
  have hsum : tailSum A C u0 N ≤ ∑ j ∈ range N, blockSum A C (Xs (j + 1)) := by
    unfold tailSum blockSum
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Q _ _ => hf0 Q)).trans
      (sum_biUnion_le_nonneg _ _ _ hf0)
  have hc : 0 ≤ 26500 * M / A := by positivity
  have hR := riemann_le v (by linarith) hmono hinc N
  have hfin := final_num u0 (v 0) (by linarith) hv0 hv0u
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  calc tailSum A C u0 N ≤ ∑ j ∈ range N, blockSum A C (Xs (j + 1)) := hsum
    _ ≤ ∑ j ∈ range N, (v (j + 2) - v (j + 1)) * ((26500 * M / A) * gF (v (j + 1))) :=
        Finset.sum_le_sum fun j _ => hblock j
    _ = (26500 * M / A) * ∑ j ∈ range N, (v (j + 2) - v (j + 1)) * gF (v (j + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (26500 * M / A) * FF (v 0) := mul_le_mul_of_nonneg_left hR hc
    _ = (M / A) * (26500 * FF (v 0)) := by ring
    _ ≤ (M / A) * (26501 * (exp (-u0) * (u0 ^ 2 + 2 * u0 + 2))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 26501 * (M / A) * exp (-u0) * (u0 ^ 2 + 2 * u0 + 2) := by ring

end Erdos417Paper

#print axioms Erdos417Paper.FF_drop
#print axioms Erdos417Paper.riemann_le
#print axioms Erdos417Paper.lemma64_tail
