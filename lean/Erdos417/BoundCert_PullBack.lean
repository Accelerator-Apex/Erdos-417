import Erdos417.BoundCert_Rows

/-!
# Pull-back rows (C-3PO BP6) and min-layer emptiness for the certificate maps (EV-9D9, 25 Dec 2026)

PROVED:
* `pullback_point`: if `v` has type `d`, `a₁ r = m_S(d)` with `gcd(a₁, r) = 1`, then
  `v = φ(a₁) u` for a totient `u` with either (`m_S(typ u) = r` and `φ(a₁)·typ u = d`) or some
  prime `p ∣ a₁` divides `m_S(typ u)`. (BP6, from `pull_back` and split uniqueness.)
* `row_pullback`: the pull-back row `y_d − Σ_{b ∈ B} (w_b/φ(a₁)) x_b ≤ 0`, where `B` = all source
  variables whose type class is the target `d/φ(a₁)` (with `m_S = r`), a type with some `p ∣ a₁`
  dividing its `m_S`, or sigma, and any weights `w ≥ 1` (jcert3 uses `w` = multiplicity).
* `row_minlayer_empty`: if `E_d ⊆ 2^i T` then the source variables `((d, j), c)` with `j < i`
  are empty, so `x ≤ 0` is a valid row for them (jlp7's forced zero bounds `y[s,j] = 0, j < ML_s`).
  The inclusion `E_d ⊆ 2^i T` is supplied by `typ_dil_of_unitary` with `k = 2^i` (jlp7: `2^i ∈ K(d)`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Erdos417.BC

lemma ar_minlayer {d J j i : ℕ} (h : min d J = j) (hd : i ≤ d) (hi : i ≤ J) (hj : j < i) :
    False := by omega

attribute [local instance 2000] Classical.propDecidable

namespace CertTable

variable (C : CertTable)

/-- **Pull-back, pointwise (BP6).** -/
theorem pullback_point {d a₁ r : ℕ} (hm : a₁ * r = mS C.S d) (hcop : Nat.Coprime a₁ r)
    {v : ℕ} (hv : IsTotient v) (ht : typ C.S v = d) :
    ∃ u, IsTotient u ∧ v = a₁.totient * u ∧
      ((mS C.S (typ C.S u) = r ∧ a₁.totient * typ C.S u = d) ∨
        ∃ p, p.Prime ∧ p ∣ a₁ ∧ p ∣ mS C.S (typ C.S u)) := by
  have hn := (ell_spec hv).1.1
  obtain ⟨hab, ha, hb⟩ := split_spec C.S hn
  set b := bPart C.S (ell v)
  have haeq : aPart C.S (ell v) = a₁ * r := by rw [a_eq_mS C.S hv, ht, hm]
  have hell : ell v = a₁ * (r * b) := by rw [← mul_assoc, ← haeq, hab]
  have ha1 : PrimesIn C.S a₁ := primesIn_of_dvd ha (by rw [haeq]; exact dvd_mul_right a₁ r)
  have hr : PrimesIn C.S r := primesIn_of_dvd ha (by rw [haeq]; exact dvd_mul_left r a₁)
  have hcop' : Nat.Coprime a₁ (r * b) :=
    Nat.Coprime.mul_right hcop (coprime_of_primesIn_compl ha1 hb)
  obtain ⟨hvd, hu⟩ := unitary_membership hv hell hcop'
  refine ⟨(r * b).totient, hu, hvd, ?_⟩
  set u := (r * b).totient
  have hnu := (ell_spec hu).1.1
  obtain ⟨hab', ha', hb'⟩ := split_spec C.S hnu
  by_cases hc : Nat.Coprime (ell u) a₁
  · left
    have hpb : ell u = r * b := pull_back hv hell hcop' hc
    have hpos : 0 < r * b := by rw [← hpb]; exact hnu
    have hsplit := Erdos417.MatchingM.split_unique hpos hr hb ha' hb' (by rw [hab', hpb])
    have hau : aPart C.S (ell u) = r := hsplit.1.symm
    have htu : typ C.S u = r.totient := by unfold typ; rw [hau]
    refine ⟨by rw [← a_eq_mS C.S hu, hau], ?_⟩
    rw [htu, ← Nat.totient_mul hcop, ← haeq, ← ht]
    rfl
  · right
    obtain ⟨p, hp, hpu, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    refine ⟨p, hp, hpa, ?_⟩
    rw [← a_eq_mS C.S hu]
    have hpS : p ∈ C.S := ha1 p hp hpa
    rw [← hab'] at hpu
    rcases (Nat.Prime.dvd_mul hp).mp hpu with h | h
    · exact h
    · exact absurd hpS (hb' p hp h)

/-- the pull-back target classes -/
def pbTarget (d r a₁ : ℕ) : C.TC → Prop
  | none => True
  | some s => (mS C.S s.1 = r ∧ a₁.totient * s.1 = d) ∨ ∃ p, p.Prime ∧ p ∣ a₁ ∧ p ∣ mS C.S s.1

lemma tcls_val (d : ℕ) (h : d ∈ C.Ts) : C.tcls d = some ⟨d, h⟩ := by
  unfold tcls; rw [dif_pos h]

/-- **Pull-back rows** over `lpSets` (any weights `w ≥ 1` on the target variables). -/
theorem row_pullback (d₀ : {d // d ∈ C.Ts}) {a₁ r : ℕ} (hm : a₁ * r = mS C.S d₀.1)
    (hcop : Nat.Coprime a₁ r) (hpos : 0 < a₁.totient) (w : C.Kap → ℝ)
    (hw : ∀ b ∈ C.srcF (fun i _ => C.pbTarget d₀.1 r a₁ i.1), 1 ≤ w b) :
    RowValid C.X (fun j => (if j ∈ C.srcF (fun i _ => i.1 = some d₀) then (1 : ℝ) else 0) -
      (if j ∈ C.srcF (fun i _ => C.pbTarget d₀.1 r a₁ i.1) then w j / (a₁.totient : ℝ)
        else 0)) 0 :=
  rowValid_union_upper C.X C.X_tot _ _ w (C.srcF_disj _) hw hpos (by
    intro v h
    obtain ⟨hv, hc⟩ := (C.srcF_union _ v).mp h
    have ht : typ C.S v = d₀.1 := C.tcls_some hc
    obtain ⟨u, hu, hvu, hcase⟩ := C.pullback_point hm hcop hv ht
    refine (dil_iff hpos _ v).mpr ⟨u, (C.srcF_union _ u).mpr ⟨hu, ?_⟩, hvu⟩
    show C.pbTarget d₀.1 r a₁ (C.tcls (typ C.S u))
    by_cases hT : typ C.S u ∈ C.Ts
    · rw [C.tcls_val _ hT]
      exact hcase
    · unfold tcls; rw [dif_neg hT]; trivial)

/-- **Forced zero layers**: if `E_d ⊆ 2^i T`, every source variable of type `d` in a layer
`j < i` is empty, so the row `x ≤ 0` is valid for it. -/
theorem row_minlayer_empty (d₀ : {d // d ∈ C.Ts}) {i : ℕ}
    (hinc : ∀ v, IsTotient v → typ C.S v = d₀.1 → dil (2 ^ i) IsTotient v)
    (hiJ : i ≤ C.J) (j : Fin (C.J + 1)) (hj : j.val < i) (c : C.Gam) :
    RowValid C.X (fun k => if k = Sum.inr ((some d₀, j), c) then (1 : ℝ) else 0) 0 :=
  rowValid_empty C.X _ (fun v ⟨hv, hs, _⟩ => by
    have h1 : C.cls v = some d₀ := (Prod.mk.inj hs).1
    have h2 : C.lay v = j := (Prod.mk.inj hs).2
    have hd := (pow_iff_dep hv i).mp (hinc v hv (C.tcls_some h1))
    have h3 : (C.lay v).val = j.val := congrArg Fin.val h2
    simp only [lay] at h3
    exact ar_minlayer h3 hd hiJ hj)

end CertTable

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.pullback_point
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_pullback
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_minlayer_empty
