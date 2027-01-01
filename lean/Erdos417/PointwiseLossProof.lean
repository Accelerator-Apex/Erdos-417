import Erdos417.AvgLossProof
import Erdos417.MatchingM

/-!
# The pointwise loss inequalities behind `PointwiseLoss` (agent BD-1, 25 Dec 2026)

For a set `S` of primes, split the least preimage `ℓ(v) = a · b` into its `S`-part `a` and its
`S`-rough part `b` (`LemmaBC.split_exists`). The **type** of `v` is `d(v) = φ(a)`, the rough
factor is `ρ(v) = φ(b)/b`, and `m_S(d)` is the least `S`-composed `n` with `φ(n) = d`.

PROVED:
* `a_eq_mS`: `a = m_S(d(v))` (least-preimage minimality; Henriksson's Lemma 2 step);
* `g_eq`: `v/ℓ(v) = (d/m_S(d)) · ρ(v)`;
* `loss_le_type`: `1 − v/ℓ(v) ≤ lossB(d(v)) + (1 − ρ(v))`, `lossB(d) = 1 − d/m_S(d)`;
* `loss_double` (doubling transport, `2 ∈ S`): `1 − 2u/ℓ(2u) ≤ l2(d(u)) + (1 − ρ(u))`,
  `l2(d) = 1 − 2d/m_S(2d)`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Erdos417.BC
open scoped Classical

/-- `S`-part of `n` -/
noncomputable def aPart (S : Set ℕ) (n : ℕ) : ℕ :=
  if h : 0 < n then Classical.choose (split_exists S n h) else 1

/-- `S`-rough part of `n` -/
noncomputable def bPart (S : Set ℕ) (n : ℕ) : ℕ :=
  if h : 0 < n then Classical.choose (Classical.choose_spec (split_exists S n h)) else 1

lemma split_spec (S : Set ℕ) {n : ℕ} (hn : 0 < n) :
    aPart S n * bPart S n = n ∧ PrimesIn S (aPart S n) ∧ PrimesIn Sᶜ (bPart S n) := by
  unfold aPart bPart
  rw [dif_pos hn, dif_pos hn]
  exact Classical.choose_spec (Classical.choose_spec (split_exists S n hn))

/-- least `S`-composed preimage of `d` (0 if none) -/
noncomputable def mS (S : Set ℕ) (d : ℕ) : ℕ :=
  if h : ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = d then Nat.find h else 0

lemma mS_spec {S : Set ℕ} {d : ℕ} (h : ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = d) :
    0 < mS S d ∧ PrimesIn S (mS S d) ∧ (mS S d).totient = d ∧
      ∀ n, 0 < n → PrimesIn S n → n.totient = d → mS S d ≤ n := by
  unfold mS
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2,
    fun n h1 h2 h3 => Nat.find_min' h ⟨h1, h2, h3⟩⟩

/-- the type `d(v) = φ(S-part of ℓ(v))` -/
noncomputable def typ (S : Set ℕ) (v : ℕ) : ℕ := (aPart S (ell v)).totient

/-- the rough factor `ρ(v) = φ(b)/b` -/
noncomputable def rho' (S : Set ℕ) (v : ℕ) : ℝ :=
  ((bPart S (ell v)).totient : ℝ) / bPart S (ell v)

noncomputable def lossB (S : Set ℕ) (d : ℕ) : ℝ := 1 - (d : ℝ) / mS S d
noncomputable def l2 (S : Set ℕ) (d : ℕ) : ℝ := 1 - (2 * d : ℝ) / mS S (2 * d)

lemma pos_parts (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    0 < aPart S (ell v) ∧ 0 < bPart S (ell v) := by
  have hn := (ell_spec hv).1.1
  have hab := (split_spec S hn).1
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.pos_of_ne_zero fun h => ?_⟩
  · rw [h, zero_mul] at hab; omega
  · rw [h, mul_zero] at hab; omega

lemma v_eq_parts (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    v = (aPart S (ell v)).totient * (bPart S (ell v)).totient := by
  have hn := (ell_spec hv).1.1
  obtain ⟨hab, ha, hb⟩ := split_spec S hn
  rw [← Nat.totient_mul (coprime_of_primesIn_compl ha hb), hab, (ell_spec hv).1.2]

/-- **The `S`-part of `ℓ(v)` is the least `S`-composed preimage of its totient.** -/
theorem a_eq_mS (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    aPart S (ell v) = mS S (typ S v) := by
  have hn := (ell_spec hv).1.1
  obtain ⟨hab, ha, hb⟩ := split_spec S hn
  obtain ⟨ha0, hb0⟩ := pos_parts S hv
  have hex : ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = typ S v := ⟨_, ha0, ha, rfl⟩
  obtain ⟨hm0, hmS, hmφ, hmin⟩ := mS_spec hex
  refine le_antisymm ?_ (hmin _ ha0 ha rfl)
  have hφ : (mS S (typ S v) * bPart S (ell v)).totient = v := by
    rw [Nat.totient_mul (coprime_of_primesIn_compl hmS hb), hmφ, typ, ← v_eq_parts S hv]
  have hle := ell_le (Nat.mul_pos hm0 hb0) hφ
  have h2 : aPart S (ell v) * bPart S (ell v) ≤ mS S (typ S v) * bPart S (ell v) := by
    rw [hab]; exact hle
  exact Nat.le_of_mul_le_mul_right h2 hb0

lemma ratio_bounds (n : ℕ) : 0 ≤ ((n.totient : ℝ) / n) ∧ ((n.totient : ℝ) / n) ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact (div_le_one (by exact_mod_cast h)).mpr (by exact_mod_cast Nat.totient_le n)

lemma rho'_bounds (S : Set ℕ) (v : ℕ) : 0 ≤ rho' S v ∧ rho' S v ≤ 1 := ratio_bounds _

/-- **`v/ℓ(v) = (d/m_S(d)) ρ(v)`** -/
theorem g_eq (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    (v : ℝ) / ell v = ((typ S v : ℝ) / mS S (typ S v)) * rho' S v := by
  have hn := (ell_spec hv).1.1
  obtain ⟨hab, -, -⟩ := split_spec S hn
  obtain ⟨ha0, hb0⟩ := pos_parts S hv
  have hv' := v_eq_parts S hv
  rw [← a_eq_mS S hv, rho', typ]
  set a := aPart S (ell v) with hadef
  set b := bPart S (ell v) with hbdef
  have hden : (ell v : ℝ) = (a : ℝ) * b := by rw [← hab]; push_cast; ring
  have hnum : (v : ℝ) = (a.totient : ℝ) * b.totient := by rw [hv']; push_cast; ring
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have hb : (0 : ℝ) < b := by exact_mod_cast hb0
  rw [hden, hnum]
  field_simp

/-- **Basic loss**: `1 − v/ℓ(v) ≤ lossB(d(v)) + (1 − ρ(v))`. -/
theorem loss_le_type (S : Set ℕ) {v : ℕ} (hv : IsTotient v) :
    1 - (v : ℝ) / ell v ≤ lossB S (typ S v) + (1 - rho' S v) := by
  rw [g_eq S hv, lossB]
  have hB : 0 ≤ (typ S v : ℝ) / mS S (typ S v) ∧ (typ S v : ℝ) / mS S (typ S v) ≤ 1 := by
    rw [← a_eq_mS S hv, typ]; exact ratio_bounds _
  obtain ⟨r0, r1⟩ := rho'_bounds S v
  nlinarith [mul_nonneg (sub_nonneg.mpr hB.2) (sub_nonneg.mpr r1)]

/-- an `S`-composed preimage of `2 φ(a)` exists when `2 ∈ S` -/
lemma exists_double (S : Set ℕ) (h2 : 2 ∈ S) {a : ℕ} (ha0 : 0 < a) (ha : PrimesIn S a) :
    ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = 2 * a.totient := by
  have hp2 : PrimesIn S 2 := primesIn_prime Nat.prime_two h2
  by_cases he : 2 ∣ a
  · refine ⟨2 * a, by omega, primesIn_mul hp2 ha, ?_⟩
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two he]
  · refine ⟨4 * a, by omega, ?_, ?_⟩
    · have : PrimesIn S 4 := by
        have := primesIn_mul hp2 hp2; simpa using this
      exact primesIn_mul this ha
    · have hcop : Nat.Coprime 4 a := by
        have : Nat.Coprime 2 a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr he
        simpa using Nat.Coprime.pow_left 2 this
      rw [Nat.totient_mul hcop]
      have : (4 : ℕ).totient = 2 := by decide
      rw [this]

/-- **Doubling-transport loss** (`2 ∈ S`): `1 − 2u/ℓ(2u) ≤ l2(d(u)) + (1 − ρ(u))`. -/
theorem loss_double (S : Set ℕ) (h2 : 2 ∈ S) {u : ℕ} (hu : IsTotient u) :
    1 - ((2 * u : ℕ) : ℝ) / ell (2 * u) ≤ l2 S (typ S u) + (1 - rho' S u) := by
  have hn := (ell_spec hu).1.1
  obtain ⟨hab, ha, hb⟩ := split_spec S hn
  obtain ⟨ha0, hb0⟩ := pos_parts S hu
  obtain ⟨hm0, hmS, hmφ, -⟩ := mS_spec (exists_double S h2 ha0 ha)
  set a := aPart S (ell u)
  set b := bPart S (ell u)
  set m := mS S (2 * a.totient)
  have hφ : (m * b).totient = 2 * u := by
    rw [Nat.totient_mul (coprime_of_primesIn_compl hmS hb), hmφ, v_eq_parts S hu]; ring
  have hle := ell_le (Nat.mul_pos hm0 hb0) hφ
  have h2u : IsTotient (2 * u) := ⟨m * b, Nat.mul_pos hm0 hb0, hφ⟩
  have hl0 : (0 : ℝ) < ell (2 * u) := by exact_mod_cast (ell_spec h2u).1.1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hleR : (ell (2 * u) : ℝ) ≤ (m : ℝ) * b := by exact_mod_cast hle
  have hnum : ((2 * u : ℕ) : ℝ) = 2 * (a.totient : ℝ) * b.totient := by
    rw [v_eq_parts S hu]; push_cast; ring
  have hg : (2 * (a.totient : ℝ) / m) * rho' S u ≤ ((2 * u : ℕ) : ℝ) / ell (2 * u) := by
    rw [rho']
    have e : (2 * (a.totient : ℝ) / m) * ((b.totient : ℝ) / b) = ((2 * u : ℕ) : ℝ) / (m * b) := by
      rw [hnum]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl0 hleR
  have hB : 2 * (a.totient : ℝ) / m ≤ 1 := by
    rw [div_le_one hmR]
    have := Nat.totient_le m
    rw [hmφ] at this
    exact_mod_cast this
  have hB0 : 0 ≤ 2 * (a.totient : ℝ) / m := by positivity
  obtain ⟨r0, r1⟩ := rho'_bounds S u
  have hl2 : l2 S (typ S u) = 1 - 2 * (a.totient : ℝ) / m := by
    unfold l2 typ; push_cast; try rfl
  rw [hl2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr r1)]

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.a_eq_mS
#print axioms OAI.TotientAsymptotic.Erdos417F.g_eq
#print axioms OAI.TotientAsymptotic.Erdos417F.loss_le_type
#print axioms OAI.TotientAsymptotic.Erdos417F.loss_double

namespace OAI.TotientAsymptotic.Erdos417F

open scoped Classical

/-- `v ∈ 2T` -/
def inTwoT (v : ℕ) : Prop := 2 ∣ v ∧ IsTotient (v / 2)

/-- the LP variable sets: `inl i` = layer-0 values of class `i` (charged with `k = 1`);
`inr (i, g)` = sources `u` of class `i` whose double has image class `g` (charged on `2u`, `k = 2`). -/
def lpSets {ι γ : Type*} (cls0 : ℕ → ι) (src : ℕ → ι) (img : ℕ → γ) : ι ⊕ (ι × γ) → ℕ → Prop
  | Sum.inl i => fun v => IsTotient v ∧ ¬ inTwoT v ∧ cls0 v = i
  | Sum.inr p => fun u => IsTotient u ∧ src u = p.1 ∧ img u = p.2

noncomputable def lpCoef {ι γ : Type*} (cB cS : ι → ℝ) (cI : γ → ℝ) : ι ⊕ (ι × γ) → ℝ
  | Sum.inl i => cB i
  | Sum.inr p => min (cS p.1) (cI p.2)

def lpK {ι γ : Type*} : ι ⊕ (ι × γ) → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- the rough loss: `1 − ρ(v)`, plus `1 − ρ(v/2)` on `2T` -/
noncomputable def lpRough (S : Set ℕ) (v : ℕ) : ℝ :=
  if inTwoT v then (1 - rho' S v) + (1 - rho' S (v / 2)) else 1 - rho' S v

/-- **`PointwiseLoss` for the doubling-LP variable structure**, from `loss_le_type` and
`loss_double`. The class costs must dominate the true losses. -/
theorem pointwiseLoss_lp {ι γ : Type*} [Fintype ι] [Fintype γ] (S : Set ℕ) (h2 : 2 ∈ S)
    (cls0 src : ℕ → ι) (img : ℕ → γ) (cB cS : ι → ℝ) (cI : γ → ℝ)
    (hcB0 : ∀ i, 0 ≤ cB i) (hcS0 : ∀ i, 0 ≤ cS i) (hcI0 : ∀ g, 0 ≤ cI g)
    (hB : ∀ v, IsTotient v → lossB S (typ S v) ≤ cB (cls0 v))
    (hS : ∀ u, IsTotient u → l2 S (typ S u) ≤ cS (src u))
    (hI : ∀ u, IsTotient u → lossB S (typ S (2 * u)) ≤ cI (img u)) :
    PointwiseLoss (lpSets cls0 src img) (lpCoef cB cS cI) lpK (lpRough S) := by
  have hd0 : ∀ j, 0 ≤ lpCoef cB cS cI j := by
    rintro (i | p)
    · exact hcB0 i
    · exact le_min (hcS0 _) (hcI0 _)
  refine ⟨hd0, by rintro (i | p) <;> simp [lpK], fun v => ?_, fun v hv => ?_⟩
  · unfold lpRough
    obtain ⟨a0, a1⟩ := rho'_bounds S v
    obtain ⟨b0, b1⟩ := rho'_bounds S (v / 2)
    split_ifs <;> constructor <;> linarith
  · have hterm : ∀ j, 0 ≤ lpCoef cB cS cI j *
        (if dil (lpK j) (lpSets cls0 src img j) v then (1 : ℝ) else 0) := fun j =>
      mul_nonneg (hd0 j) (by split_ifs <;> norm_num)
    have hsingle : ∀ j, lpCoef cB cS cI j *
        (if dil (lpK j) (lpSets cls0 src img j) v then (1 : ℝ) else 0) ≤
        ∑ j, lpCoef cB cS cI j *
          (if dil (lpK j) (lpSets cls0 src img j) v then (1 : ℝ) else 0) :=
      fun j => Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j)
    by_cases h2T : inTwoT v
    · obtain ⟨⟨u, rfl⟩, hu⟩ := h2T
      rw [Nat.mul_div_cancel_left u (by norm_num)] at hu
      set j : ι ⊕ (ι × γ) := Sum.inr (src u, img u)
      have hind : dil (lpK j) (lpSets cls0 src img j) (2 * u) := by
        refine ⟨dvd_mul_right 2 u, ?_⟩
        show IsTotient (2 * u / 2) ∧ src (2 * u / 2) = src u ∧ img (2 * u / 2) = img u
        rw [Nat.mul_div_cancel_left u (by norm_num)]
        exact ⟨hu, rfl, rfl⟩
      have h1 := hsingle j
      rw [if_pos hind, mul_one] at h1
      have e1 := loss_double S h2 hu
      have e2 := loss_le_type S hv
      have hr : lpRough S (2 * u) = (1 - rho' S (2 * u)) + (1 - rho' S u) := by
        unfold lpRough
        rw [if_pos ⟨dvd_mul_right 2 u, by rw [Nat.mul_div_cancel_left u (by norm_num)]; exact hu⟩,
          Nat.mul_div_cancel_left u (by norm_num)]
      have hcoef : lpCoef cB cS cI j = min (cS (src u)) (cI (img u)) := rfl
      rw [hr]
      obtain ⟨a0, a1⟩ := rho'_bounds S (2 * u)
      obtain ⟨b0, b1⟩ := rho'_bounds S u
      have hS' := hS u hu
      have hI' := hI u hu
      have e1' : 1 - ((2 * u : ℕ) : ℝ) / ell (2 * u) ≤ cS (src u) + (1 - rho' S u) := by linarith
      have e2' : 1 - ((2 * u : ℕ) : ℝ) / ell (2 * u) ≤ cI (img u) + (1 - rho' S (2 * u)) := by
        linarith
      rcases min_choice (cS (src u)) (cI (img u)) with hm | hm
      · rw [hcoef, hm] at h1; linarith
      · rw [hcoef, hm] at h1; linarith
    · set j : ι ⊕ (ι × γ) := Sum.inl (cls0 v)
      have hind : dil (lpK j) (lpSets cls0 src img j) v := by
        refine ⟨one_dvd v, ?_⟩
        show IsTotient (v / 1) ∧ ¬ inTwoT (v / 1) ∧ cls0 (v / 1) = cls0 v
        rw [Nat.div_one]
        exact ⟨hv, h2T, rfl⟩
      have h1 := hsingle j
      rw [if_pos hind, mul_one] at h1
      have e2 := loss_le_type S hv
      have hr : lpRough S v = 1 - rho' S v := by unfold lpRough; rw [if_neg h2T]
      have hcoef : lpCoef cB cS cI j = cB (cls0 v) := rfl
      rw [hr]
      rw [hcoef] at h1
      linarith [hB v hv]

lemma lpSets_totient {ι γ : Type*} (cls0 src : ℕ → ι) (img : ℕ → γ) :
    ∀ j v, lpSets cls0 src img j v → IsTotient v := by
  rintro (i | p) v h
  · exact h.1
  · exact h.1

/-- **The 1.1992347 bound for the doubling-LP structure**: inputs are the valid rows,
Henriksson's (5), the rough bound, `V′` regular variation, and the certificate numbers. -/
theorem limsup_lt_1_1992347_lp {ιr ι γ : Type*} [Fintype ιr] [Fintype ι] [Fintype γ]
    (S : Set ℕ) (h2 : 2 ∈ S) (cls0 src : ℕ → ι) (img : ℕ → γ) (cB cS : ι → ℝ) (cI : γ → ℝ)
    (hcB0 : ∀ i, 0 ≤ cB i) (hcS0 : ∀ i, 0 ≤ cS i) (hcI0 : ∀ g, 0 ≤ cI g)
    (hB : ∀ v, IsTotient v → lossB S (typ S v) ≤ cB (cls0 v))
    (hS : ∀ u, IsTotient u → l2 S (typ S u) ≤ cS (src u))
    (hI : ∀ u, IsTotient u → lossB S (typ S (2 * u)) ≤ cI (img u))
    (Mat : ιr → ι ⊕ (ι × γ) → ℝ) (bv : ιr → ℝ) (y : ιr → ℝ) (T15 : ℝ)
    (hrows : ∀ i, RowValid (lpSets cls0 src img) (Mat i) (bv i))
    (h5 : Henriksson5) (hrough : RoughBound (lpRough S) T15) (hV' : V'Regular)
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef cB cS cI j / lpK j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_V'reg Mat bv (fun j => lpCoef cB cS cI j / lpK j) y T15
    (lpSets cls0 src img) hrows
    (avgLossBound_of _ (lpSets_totient cls0 src img) _ _ _ T15 h5
      (pointwiseLoss_lp S h2 cls0 src img cB cS cI hcB0 hcS0 hcI0 hB hS hI) hrough)
    hV' hy hATy hdual hT

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.pointwiseLoss_lp
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347_lp
