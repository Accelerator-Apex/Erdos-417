import Mathlib

/-! Semantic side of the U(D) lower bound (ZED-6-7 round 4). Mathlib only. -/
namespace MSU

/-- f p e = φ(p^e) for prime p -/
def fe (p e : ℕ) : ℕ := if e = 0 then 1 else (p - 1) * p ^ (e - 1)

/-- S-composed numbers (S = ps) with φ ≤ X, built by exponent of the head prime (fuel 64) -/
def A : List ℕ → ℕ → Finset ℕ
  | [], X => if 1 ≤ X then {1} else ∅
  | p :: ps, X => (Finset.range 64).biUnion
      (fun e => if fe p e ≤ X then (A ps (X / fe p e)).image (fun b => p ^ e * b) else ∅)

theorem A_mono : ∀ (ps : List ℕ) {X Y : ℕ}, X ≤ Y → A ps X ⊆ A ps Y
  | [], X, Y, h => by
    simp only [A]; split_ifs <;> first | exact le_refl _ | exact Finset.empty_subset _ | omega
  | p :: ps, X, Y, h => by
    simp only [A]
    intro a ha
    simp only [Finset.mem_biUnion, Finset.mem_range] at ha ⊢
    obtain ⟨e, he, ha⟩ := ha
    refine ⟨e, he, ?_⟩
    split_ifs at ha with h1
    · have h2 : fe p e ≤ Y := le_trans h1 h
      rw [if_pos h2]
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨b, A_mono ps (Nat.div_le_div_right h) hb, rfl⟩
    · simp at ha

theorem fe_eq_totient {p : ℕ} (hp : p.Prime) (e : ℕ) : fe p e = (p ^ e).totient := by
  unfold fe
  split_ifs with h
  · subst h; simp
  · rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero h)]; ring

theorem fe_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < fe p e := by
  rw [fe_eq_totient hp]; exact Nat.totient_pos.mpr (pow_pos hp.pos e)

/-- members: positive, prime factors in ps, φ ≤ X -/
theorem A_mem : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ps.Nodup → ∀ {X a : ℕ}, a ∈ A ps X →
    0 < a ∧ (∀ q, q.Prime → q ∣ a → q ∈ ps) ∧ a.totient ≤ X
  | [], _, _, X, a, ha => by
    simp only [A] at ha
    split_ifs at ha with h
    · rw [Finset.mem_singleton] at ha; subst ha
      refine ⟨by norm_num, fun q hq hd => ?_, by simpa using h⟩
      exact absurd (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)
    · simp at ha
  | p :: ps, hps, hnd, X, a, ha => by
    simp only [A, Finset.mem_biUnion, Finset.mem_range] at ha
    obtain ⟨e, _, ha⟩ := ha
    split_ifs at ha with h1
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hp : p.Prime := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hpn : p ∉ ps := (List.nodup_cons.mp hnd).1
      obtain ⟨hb0, hbS, hbX⟩ := A_mem ps hps' hnd' hb
      have hcop : Nat.Coprime (p ^ e) b := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd; exact hpn (hbS p hp hd)
      refine ⟨Nat.mul_pos (pow_pos hp.pos e) hb0, ?_, ?_⟩
      · intro q hq hd
        rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h); simp [this]
        · simp [hbS q hq h]
      · rw [Nat.totient_mul hcop, ← fe_eq_totient hp]
        have hf := fe_pos hp e
        calc fe p e * b.totient ≤ fe p e * (X / fe p e) := Nat.mul_le_mul_left _ hbX
          _ ≤ X := Nat.mul_div_le X (fe p e)
    · simp at ha

/-- the sum over A -/
noncomputable def Hs (ps : List ℕ) (X : ℕ) : ℝ := ∑ a ∈ A ps X, (1 : ℝ) / a.totient

theorem Hs_mono (ps : List ℕ) {X Y : ℕ} (h : X ≤ Y) : Hs ps X ≤ Hs ps Y :=
  Finset.sum_le_sum_of_subset_of_nonneg (A_mono ps h) (fun _ _ _ => by positivity)

theorem Hs_one (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) : ∀ {X : ℕ}, 1 ≤ X → 1 ≤ Hs ps X := by
  induction ps with
  | nil => intro X hX; simp [Hs, A, hX]
  | cons p ps ih =>
    intro X hX
    have h1 : (1 : ℕ) ∈ A (p :: ps) X := by
      simp only [A, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨0, by norm_num, ?_⟩
      have : fe p 0 ≤ X := by simp [fe]; exact hX
      rw [if_pos this]
      refine Finset.mem_image.mpr ⟨1, ?_, by simp⟩
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      -- 1 ∈ A ps (X / 1)
      have key : ∀ (qs : List ℕ) {Y : ℕ}, 1 ≤ Y → (1 : ℕ) ∈ A qs Y := by
        intro qs
        induction qs with
        | nil => intro Y hY; simp [A, hY]
        | cons q qs ihq =>
          intro Y hY
          simp only [A, Finset.mem_biUnion, Finset.mem_range]
          refine ⟨0, by norm_num, ?_⟩
          have : fe q 0 ≤ Y := by simp [fe]; exact hY
          rw [if_pos this]
          exact Finset.mem_image.mpr ⟨1, ihq (by simp [fe]; exact hY), by simp⟩
      exact key ps (by simp [fe]; exact hX)
    have := Finset.single_le_sum (f := fun a : ℕ => (1 : ℝ) / a.totient)
      (fun _ _ => by positivity) h1
    simpa [Hs] using this

/-- the recursion, lower-bound direction -/
theorem Hs_cons_ge (p : ℕ) (ps : List ℕ) (hps : ∀ q ∈ p :: ps, q.Prime) (hnd : (p :: ps).Nodup) (X : ℕ) :
    ∑ e ∈ (Finset.range 64).filter (fun e => fe p e ≤ X), Hs ps (X / fe p e) / fe p e ≤ Hs (p :: ps) X := by
  have hp : p.Prime := hps p (by simp)
  have := Fact.mk hp
  have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
  have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
  have hpn : p ∉ ps := (List.nodup_cons.mp hnd).1
  have hndvd : ∀ {Y b}, b ∈ A ps Y → ¬ p ∣ b := by
    intro Y b hb hd; exact hpn ((A_mem ps hps' hnd' hb).2.1 p hp hd)
  set F : ℕ → Finset ℕ := fun e => if fe p e ≤ X then (A ps (X / fe p e)).image (fun b => p ^ e * b) else ∅
  have hdisj : ((Finset.range 64 : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro e _ e' _ hne
    simp only [Function.onFun, F]
    split_ifs <;> try simp
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp ha'
    have hb0 := (A_mem ps hps' hnd' hb).1
    have hb0' := (A_mem ps hps' hnd' hb').1
    have v1 : padicValNat p (p ^ e * b) = e := by
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hb0.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (hndvd hb)]; simp
    have v2 : padicValNat p (p ^ e' * b') = e' := by
      rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hb0'.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (hndvd hb')]; simp
    rw [hbb] at v2; exact hne (v1.symm.trans v2)
  have hA : A (p :: ps) X = (Finset.range 64).biUnion F := rfl
  rw [Hs, hA, Finset.sum_biUnion hdisj, ← Finset.sum_filter_add_sum_filter_not (Finset.range 64) (fun e => fe p e ≤ X)]
  have hrest : 0 ≤ ∑ x ∈ (Finset.range 64).filter (fun e => ¬ fe p e ≤ X), ∑ i ∈ F x, (1 : ℝ) / i.totient :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hrest)
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hfe : fe p e ≤ X := (Finset.mem_filter.mp he).2
  simp only [F, if_pos hfe]
  rw [Finset.sum_image (fun b _ b' _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h)]
  rw [Hs, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hcop : Nat.Coprime (p ^ e) b := by
    apply Nat.Coprime.pow_left; rw [Nat.Prime.coprime_iff_not_dvd hp]; exact hndvd hb
  rw [Nat.totient_mul hcop, ← fe_eq_totient hp]
  push_cast
  rw [div_div, mul_comm]

end MSU
#print axioms MSU.Hs_cons_ge
#print axioms MSU.Hs_one
#print axioms MSU.A_mono
#print axioms MSU.A_mem
