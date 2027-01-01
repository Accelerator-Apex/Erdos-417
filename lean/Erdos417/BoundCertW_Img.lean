import Erdos417.BoundTop_Final

/-!
# Data image classes and upper-bound costs (helper EV-9D9, round 3, 25 Dec 2026)

Every listed type is made a TRACKED image (`C.Ts ⊆ C.Is`), and the dual on each tracked image `g`
is tied to a bucket chosen as DATA: `β_{inl g, j} = β_{inr (bk g), j}`. The only place the true
loss of a tracked image enters is the cost `cI (inl g) = lossB g` inside `need`, and
`need` only grows when that cost is raised to `thr (bk g)` (hypothesis `hbk : lossB g ≤ thr (bk g)`).
So the checks can be run with the bucket-only `needB` and the data bucket of each type.
The flow rows are proved for every class map (BoundCert_Rows), so nothing else changes.

Also: `lossB`, `l2` enter `htype` only through upper bounds (`needB` is monotone in `t`; `lossB`
is subtracted), and the pull-back target indicator may be replaced by any larger predicate `PT`
(the pull-back term enters `covT` with a minus sign, `π ≥ 0`, `W ≥ 0` on `PT`).
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Filter Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

/-- bucket-only `need`: the max over buckets of `(min(thr b, t) + β_{b,j'}) / 2` -/
noncomputable def needB (D : NamedDual R) (j' : Fin (C.J + 1)) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b : Fin (C.nb + 1) => (min (C.thr b) t + D.beta (Sum.inr b) j') / 2)

lemma le_needB (D : NamedDual R) (j' : Fin (C.J + 1)) (t : ℝ) (b : Fin (C.nb + 1)) :
    (min (C.thr b) t + D.beta (Sum.inr b) j') / 2 ≤ needB D j' t :=
  Finset.le_sup' (fun b : Fin (C.nb + 1) => (min (C.thr b) t + D.beta (Sum.inr b) j') / 2)
    (Finset.mem_univ b)

/-- `needB` is monotone in `t`. -/
lemma needB_mono (D : NamedDual R) (j' : Fin (C.J + 1)) {t t' : ℝ} (h : t ≤ t') :
    needB D j' t ≤ needB D j' t' := by
  refine Finset.sup'_le _ _ fun b _ => ?_
  have h1 := le_needB D j' t' b
  have h2 : min (C.thr b) t ≤ min (C.thr b) t' := min_le_min le_rfl h
  linarith

/-- **Dominance with a data bucket map.** If each tracked image `g` has a data bucket `bk g` with
`lossB g ≤ thr (bk g)` and its dual equals that bucket's dual, then `need ≤ needB`. -/
lemma need_le_needB (D : NamedDual R) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (hbk : ∀ g, lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (j' : Fin (C.J + 1)) (t : ℝ) : need D j' t ≤ needB D j' t := by
  unfold need
  refine Finset.sup'_le _ _ fun c _ => ?_
  rcases c with g | b
  · have h1 := le_needB D j' t (bk g)
    have h2 : min (C.cI (Sum.inl g)) t ≤ min (C.thr (bk g)) t := min_le_min (hbk g) le_rfl
    rw [hβ]
    linarith
  · exact le_needB D j' t b

/-- `covT` with the pull-back target indicator replaced by a data predicate `PT`. -/
noncomputable def covTP (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (s : C.TC) : ℝ :=
  ∑ q, (if ∃ d ∈ R.capKs q, s = some d then (1 : ℝ) else 0) * D.kap q +
  ∑ q, ((if s = some (R.pbd q) then (1 : ℝ) else 0) -
      if PT q s then W q s / ((R.pba q).totient : ℝ) else 0) * D.pi q

/-- a larger target predicate only lowers the coverage -/
lemma covTP_le (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hpi : ∀ q, 0 ≤ D.pi q)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s) (s : C.TC) : covTP D W PT s ≤ covT D W s := by
  unfold covTP covT
  refine add_le_add le_rfl (Finset.sum_le_sum fun q _ => ?_)
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (hpi q)
  by_cases h1 : C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s
  · rw [if_pos h1, if_pos (hPT q s h1)]
  · rw [if_neg h1]
    by_cases h2 : PT q s
    · rw [if_pos h2]
      exact div_nonneg (hW0 q s h2) (Nat.cast_nonneg _)
    · rw [if_neg h2]

lemma imgOf_some_tracked (d : {d // d ∈ C.Ts}) (h : d.1 ∈ C.Is) :
    C.imgOf (some d) = Sum.inl ⟨d.1, h⟩ := by
  simp only [imgOf, dite_eq_left_iff, h, dif_pos]

/-- **`htype` from data-class, upper-bound checks.** -/
theorem htype_of_data (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hpi : ∀ q, 0 ≤ D.pi q)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s)
    (hIs : ∀ d ∈ C.Ts, d ∈ C.Is) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (hbk : ∀ g, lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (LB L2 : {d // d ∈ C.Ts} → ℝ) (hLB : ∀ d, lossB C.S d.1 ≤ LB d)
    (hL2 : ∀ d, l2 C.S d.1 ≤ L2 d) (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1))
    (h : needB D (jp jj) (L2 d) ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then LB d else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (bk ⟨d.1, hIs d.1 d.2⟩)) jj else 0)) :
    need D (jp jj) (l2 C.S d.1) ≤
        covT D W (some d) + D.lam jj - (if jj = 0 then lossB C.S d.1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0) := by
  have e1 := need_le_needB D bk hbk hβ (jp jj) (l2 C.S d.1)
  have e2 := needB_mono D (jp jj) (hL2 d)
  have e3 := covTP_le D W PT hpi hPT hW0 (some d)
  have e4 : (if jj = 0 then lossB C.S d.1 else 0) ≤ (if jj = 0 then LB d else 0) := by
    split_ifs
    · exact hLB d
    · exact le_rfl
  rw [imgOf_some_tracked d (hIs d.1 d.2), hβ]
  linarith

/-- **`hsigma` from bucket-only checks.** -/
theorem hsigma_of_data (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hpi : ∀ q, 0 ≤ D.pi q)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (hbk : ∀ g, lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j) (jj : Fin (C.J + 1))
    (h : needB D (jp jj) 1 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (Fin.last C.nb)) jj else 0)) :
    need D (jp jj) 1 ≤
        D.sig + covT D W none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0) := by
  have e1 := need_le_needB D bk hbk hβ (jp jj) 1
  have e3 := covTP_le D W PT hpi hPT hW0 none
  show _ ≤ D.sig + covT D W none + D.lam jj - (if jj = 0 then 1 else 0) +
      (if 1 ≤ jj.val then D.beta (Sum.inr (Fin.last C.nb)) jj else 0)
  linarith

/-- **The 1.1992347 bound with data image classes and upper-bound costs.** -/
theorem limsup_lt_1_1992347_data (SF : Finset ℕ) (hS : C.S = ↑SF) (hS65 : C.S = S65)
    (hSF : ∀ p ∈ SF, p.Prime)
    (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) (M : ℕ) {U : ℝ}
    (hU : ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 M),
          (1 : ℝ) / a.totient ≤ U)
    (H : RowHypNoSig R) (D : NamedDual R)
    (W : R.pbI → C.TC → ℝ) (hw : ∀ q s jj c, R.pbw q (Sum.inr ((s, jj), c)) = W q s)
    (PT : R.pbI → C.TC → Prop)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s)
    (ML : {d // d ∈ C.Ts} → ℕ)
    (hml : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)) (c : C.Gam), jj.val < ML d →
      ∃ q, R.mld q = d ∧ R.mlj q = jj ∧ R.mlc q = c)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (hsig0 : 0 ≤ D.sig)
    (hIs : ∀ d ∈ C.Ts, d ∈ C.Is) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (hbk : ∀ g, lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (LB L2 : {d // d ∈ C.Ts} → ℝ) (hLB : ∀ d, lossB C.S d.1 ≤ LB d)
    (hL2 : ∀ d, l2 C.S d.1 ≤ L2 d)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)), ML d ≤ jj.val →
      needB D (jp jj) (L2 d) ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then LB d else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (bk ⟨d.1, hIs d.1 d.2⟩)) jj else 0))
    (hsigma : ∀ jj : Fin (C.J + 1),
      needB D (jp jj) 1 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (Fin.last C.nb)) jj else 0))
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤
      (Erdos417WeakDuality.LP_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_top SF hS hS65 hSF h2 hlast hthr0 M hU H D W hw ML hml hkap hpi hsig0
    (fun d jj hj => htype_of_data D W PT hpi hPT hW0 hIs bk hbk hβ LB L2 hLB hL2 d jj
      (htype d jj hj))
    (fun jj => hsigma_of_data D W PT hpi hPT hW0 bk hbk hβ jj (hsigma jj)) hbase

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.need_le_needB
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.needB_mono
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.covTP_le
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htype_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hsigma_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_data
