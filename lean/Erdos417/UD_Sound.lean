import Erdos417.UD_Defs
import Erdos417.LemmaBC

/-!
# Soundness of the `Tm` recursion (CB-23, Duet thread B, 26 Dec 2026)

`Tm ps x` is at most the sum of `1/φ(a)` over `a ∈ [1, M]` whose prime factors lie in `SF` and
with `φ(a) ≤ x`, once `M ≥ Kb ps * x`, where `Kb ps = ∏_{p ∈ ps} p`
(every `ps`-smooth `a ≥ 1` has `a ≤ Kb ps * φ(a)`).
-/

namespace OAI.TotientAsymptotic.Erdos417F
open Erdos417.BC



/-- crude constant: every `ps`-smooth `a ≥ 1` satisfies `a ≤ Kb ps * φ a`. -/
def Kb (ps : List ℕ) : ℕ := ∏ p ∈ ps.toFinset, p

theorem le_Kb_mul_totient (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (a : ℕ) (ha : 1 ≤ a)
    (hsm : ∀ q, q.Prime → q ∣ a → q ∈ ps) : a ≤ Kb ps * a.totient := by
  have hsub : a.primeFactors ⊆ ps.toFinset := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    exact List.mem_toFinset.2 (hsm q hq.1 hq.2.1)
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors, (p - 1) := by
    apply Nat.one_le_iff_ne_zero.2
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ a.primeFactors, p ≤ Kb ps := by
    unfold Kb
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    intro p hp _
    exact (hpr p (List.mem_toFinset.1 hp)).one_lt.le
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * ∏ p ∈ a.primeFactors, (p - 1) := Nat.mul_le_mul_left _ h1
    _ = a.totient * ∏ p ∈ a.primeFactors, p := (Nat.totient_mul_prod_primeFactors a).symm
    _ ≤ a.totient * Kb ps := Nat.mul_le_mul_left _ h2
    _ = Kb ps * a.totient := mul_comm _ _

lemma factorization_pow_mul_self {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hpa : ¬ p ∣ a) (e : ℕ) :
    (p ^ e * a).factorization p = e := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
    hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpa]
  simp

/-- Existence of a finite set of smooth `a` with `φ a ≤ x` whose `1/φ` sum dominates `Tm`. -/
theorem Tm_exists (ps : List ℕ) (hps : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    ∀ x : ℕ, ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ (∀ q, q.Prime → q ∣ a → q ∈ ps) ∧ a.totient ≤ x) ∧
      Tm ps x ≤ ∑ a ∈ A, (1 : ℝ) / a.totient := by
  induction ps with
  | nil =>
    intro x
    by_cases hx : 1 ≤ x
    · refine ⟨{1}, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_singleton] at ha
        subst ha
        refine ⟨le_refl _, ?_, by simpa using hx⟩
        intro q hq hd
        exact absurd (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)
      · simp [Tm, hx]
    · refine ⟨∅, by simp, ?_⟩
      simp [Tm, hx]
  | cons p ps ih =>
    intro x
    have hp : p.Prime := hpr p List.mem_cons_self
    have hpn : p ∉ ps := (List.nodup_cons.1 hps).1
    have hps' : ps.Nodup := (List.nodup_cons.1 hps).2
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    choose A hA hAle using ih hps' hpr'
    -- the `e`-th piece
    let A' : ℕ → Finset ℕ := fun e => A (x / (p ^ e).totient)
    have hndvd : ∀ e, ∀ a ∈ A' e, ¬ p ∣ a := by
      intro e a ha hd
      exact hpn ((hA _ a ha).2.1 p hp hd)
    have hne : ∀ e, ∀ a ∈ A' e, a ≠ 0 := by
      intro e a ha
      have := (hA _ a ha).1
      omega
    have htp : ∀ e, 0 < (p ^ e).totient := fun e =>
      Nat.totient_pos.2 (pow_pos hp.pos e)
    have hcop : ∀ e, ∀ a ∈ A' e, Nat.Coprime (p ^ e) a := by
      intro e a ha
      exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 (hndvd e a ha))
    have htot : ∀ e, ∀ a ∈ A' e, (p ^ e * a).totient = (p ^ e).totient * a.totient := by
      intro e a ha
      exact Nat.totient_mul (hcop e a ha)
    let B : Finset ℕ := (Finset.range (x + 1)).biUnion (fun e => (A' e).image (fun a => p ^ e * a))
    refine ⟨B, ?_, ?_⟩
    · intro b hb
      simp only [B, Finset.mem_biUnion, Finset.mem_image] at hb
      obtain ⟨e, -, a, ha, rfl⟩ := hb
      obtain ⟨ha1, hasm, hatot⟩ := hA _ a ha
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega))
      · intro q hq hd
        rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
        · have := Nat.prime_dvd_prime_iff_eq hq hp |>.1 (hq.dvd_of_dvd_pow h)
          subst this
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hasm q hq h)
      · rw [htot e a ha]
        have := (Nat.le_div_iff_mul_le (htp e)).1 hatot
        linarith [mul_comm a.totient (p ^ e).totient]
    · -- sum over B
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (x + 1)))
          (fun e => (A' e).image (fun a => p ^ e * a)) := by
        intro e1 _ e2 _ h12
        rw [Function.onFun, Finset.disjoint_left]
        intro b hb1 hb2
        rw [Finset.mem_image] at hb1 hb2
        obtain ⟨a1, ha1, rfl⟩ := hb1
        obtain ⟨a2, ha2, heq⟩ := hb2
        apply h12
        have k1 := factorization_pow_mul_self hp (hne e1 a1 ha1) (hndvd e1 a1 ha1) e1
        have k2 := factorization_pow_mul_self hp (hne e2 a2 ha2) (hndvd e2 a2 ha2) e2
        rw [heq] at k2
        omega
      rw [Finset.sum_biUnion hdisj]
      simp only [Tm]
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.sum_image (fun a1 _ a2 _ h =>
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h)]
      have hle := hAle (x / (p ^ e).totient)
      calc Tm ps (x / (p ^ e).totient) / ((p ^ e).totient : ℝ)
          ≤ (∑ a ∈ A' e, (1 : ℝ) / a.totient) / ((p ^ e).totient : ℝ) :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = ∑ a ∈ A' e, (1 : ℝ) / (p ^ e * a).totient := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro a ha
            rw [htot e a ha]
            push_cast
            rw [div_div, mul_comm]

/-- **Soundness of `Tm`**: the recursion is at most the true sum over `[1, M]`. -/
theorem Tm_le_sum (ps : List ℕ) (hps : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) (SF : Finset ℕ)
    (hsub : ∀ p ∈ ps, p ∈ SF) (x M : ℕ) (hM : Kb ps * x ≤ M) :
    Tm ps x ≤ ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑SF a ∧ a.totient ≤ x)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 M), (1 : ℝ) / a.totient := by
  obtain ⟨A, hA, hle⟩ := Tm_exists ps hps hpr x
  refine hle.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro a ha
    obtain ⟨ha1, hsm, htot⟩ := hA a ha
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_Icc]
    refine ⟨⟨ha1, ?_⟩, ?_, htot⟩
    · calc a ≤ Kb ps * a.totient := le_Kb_mul_totient ps hpr a ha1 hsm
        _ ≤ Kb ps * x := Nat.mul_le_mul_left _ htot
        _ ≤ M := hM
    · intro q hq hd
      exact Finset.mem_coe.2 (hsub q (hsm q hq hd))
  · intro a _ _
    positivity

theorem S65desc_nodup : S65desc.Nodup := by decide

theorem S65desc_prime : ∀ p ∈ S65desc, p.Prime := by
  intro p hp
  simp only [S65desc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

/-- Corollary for `S65desc` with `SF = S65list.toFinset`. -/
theorem Tm_S65_le_sum (x M : ℕ) (hM : Kb S65desc * x ≤ M) :
    Tm S65desc x ≤ ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑S65list.toFinset a ∧ a.totient ≤ x)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 M), (1 : ℝ) / a.totient :=
  Tm_le_sum S65desc S65desc_nodup S65desc_prime S65list.toFinset
    (fun p hp => List.mem_toFinset.2 (S65desc_perm.subset hp)) x M hM

#print axioms Tm_le_sum
#print axioms Tm_S65_le_sum
