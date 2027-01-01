import Erdos417.BoundCertW_Img

/-!
# The bound chain with the final constants as parameters (helper EV-9D9, round 3, 25 Dec 2026)

The chain BoundMiddle → LPWorldProof → LossLinkV2 → PointwiseLossProof → BoundFinal →
BoundCert_Final → BoundCert_Dual → BoundCert_Jcert3 → BoundCert_Joined is restated with
`LP_up`, `T15_up`, `1.1992347` replaced by parameters `LPu`, `Tu`, `Lb` and the single
arithmetic hypothesis `1/(1 − LPu − Tu) < Lb` (with `0 < 1 − LPu − Tu`). Each step reuses the
proved lemmas of the original files.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter

theorem limsup_lt_gen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 LPu Tu Lb : ℝ)
    (hW : LPWorld Mat bv cv T15)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ LPu) (hT : T15 ≤ Tu)
    (hpos : 0 < 1 - LPu - Tu) (hq : 1 / (1 - LPu - Tu) < Lb) :
    ∃ L : ℝ, L < Lb ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L := by
  have hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, 1 - LPu - Tu ≤ R s :=
    fun s hs => min_R_ge_of_LP Mat bv cv y T15 LPu Tu hW ⟨hy, hATy, hdual⟩ hT s hs
  refine ⟨1 / (1 - LPu - Tu) + (Lb - 1 / (1 - LPu - Tu)) / 2, by linarith, ?_⟩
  exact limsup_bound_of_R_lower hpos hR _ (by linarith)

theorem limsup_lt_gen_lp {ιr ι γ : Type*} [Fintype ιr] [Fintype ι] [Fintype γ]
    (S : Set ℕ) (h2 : 2 ∈ S) (cls0 src : ℕ → ι) (img : ℕ → γ) (cB cS : ι → ℝ) (cI : γ → ℝ)
    (hcB0 : ∀ i, 0 ≤ cB i) (hcS0 : ∀ i, 0 ≤ cS i) (hcI0 : ∀ g, 0 ≤ cI g)
    (hB : ∀ v, IsTotient v → lossB S (typ S v) ≤ cB (cls0 v))
    (hS : ∀ u, IsTotient u → l2 S (typ S u) ≤ cS (src u))
    (hI : ∀ u, IsTotient u → lossB S (typ S (2 * u)) ≤ cI (img u))
    (Mat : ιr → ι ⊕ (ι × γ) → ℝ) (bv : ιr → ℝ) (y : ιr → ℝ) (T15 LPu Tu Lb : ℝ)
    (hrows : ∀ i, RowValid (lpSets cls0 src img) (Mat i) (bv i))
    (h5 : Henriksson5) (hrough : RoughBound (lpRough S) T15)
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef cB cS cI j / lpK j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ LPu) (hT : T15 ≤ Tu)
    (hpos : 0 < 1 - LPu - Tu) (hq : 1 / (1 - LPu - Tu) < Lb) :
    ∃ L : ℝ, L < Lb ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_gen Mat bv (fun j => lpCoef cB cS cI j / lpK j) y T15 LPu Tu Lb
    (lpWorld_of_rows Mat bv _ T15 (lpSets cls0 src img) hrows
      (lossLink_of_V'Regular _ _ T15
        (avgLossBound_of _ (lpSets_totient cls0 src img) _ _ _ T15 h5
          (pointwiseLoss_lp S h2 cls0 src img cB cS cI hcB0 hcS0 hcI0 hB hS hI) hrough)
        V'Regular_holds))
    hy hATy hdual hT hpos hq

namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

theorem limsup_lt_gen_cert (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (y : CRow R → ℝ) (T15 LPu Tu Lb : ℝ)
    (h5 : Henriksson5) (hrough : RoughBound (lpRough C.S) T15)
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef C.cB C.cS C.cI j / lpK j ≤ ∑ i, cMat R i j * y i)
    (hdual : ∑ i, cB' R U i * y i ≤ LPu) (hT : T15 ≤ Tu)
    (hpos : 0 < 1 - LPu - Tu) (hq : 1 / (1 - LPu - Tu) < Lb) :
    ∃ L : ℝ, L < Lb ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_gen_lp C.S h2 C.cls0 C.src C.img C.cB C.cS C.cI C.cB_nonneg C.cS_nonneg
    (C.cI_nonneg hthr0) C.hB_cert C.hS_cert (C.hI_cert hlast) (cMat R) (cB' R U) y T15
    LPu Tu Lb (cRows_valid R H) h5 hrough hy hATy hdual hT hpos hq

attribute [local instance 2000] Classical.propDecidable

theorem limsup_lt_gen_table (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (D : NamedDual R) (T15 LPu Tu Lb : ℝ)
    (h5 : Henriksson5) (hrough : RoughBound (lpRough C.S) T15)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (hsig0 : 0 ≤ D.sig)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)) (c : C.Gam),
      (∃ q, R.mld q = d ∧ R.mlj q = jj ∧ R.mlc q = c) ∨
      (min (l2 C.S d.1) (C.cI c) + D.beta c (jp jj)) / 2 ≤
        covOf D (some d) (Sum.inr ((some d, jj), c)) + D.lam jj -
          (if jj = 0 then lossB C.S d.1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0))
    (hsigma : ∀ (jj : Fin (C.J + 1)) (c : C.Gam),
      (min 1 (C.cI c) + D.beta c (jp jj)) / 2 ≤
        D.sig + covOf D none (Sum.inr ((none, jj), c)) + D.lam jj -
          (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0))
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤ LPu)
    (hT : T15 ≤ Tu) (hpos : 0 < 1 - LPu - Tu) (hq : 1 / (1 - LPu - Tu) < Lb) :
    ∃ L : ℝ, L < Lb ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  have hvar : ∀ s jj c, (∃ q, some (R.mld q) = s ∧ R.mlj q = jj ∧ R.mlc q = c) ∨
      min (C.costS s) (C.cI c) / 2 ≤ baseVal D s jj c := by
    rintro (_ | d) jj c
    · right
      have := hsigma jj c
      simp only [baseVal, costB, costS, if_true]
      split_ifs at this ⊢ <;> linarith
    · rcases htype d jj c with ⟨q, h1, h2, h3⟩ | h
      · exact Or.inl ⟨q, by rw [h1], h2, h3⟩
      · right
        simp only [baseVal, costB, costS, reduceCtorEq, if_false, add_zero]
        split_ifs at h ⊢ <;> linarith
  refine limsup_lt_gen_cert h2 hlast hthr0 H (yOf D (muOf D)) T15 LPu Tu Lb h5 hrough
    (yOf_nonneg D hkap hpi hsig0) (hATy_of H.hJ D hvar) ?_ hT hpos hq
  rw [sum_b]; exact hbase

theorem limsup_lt_gen_jcert3 (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (D : NamedDual R) (T15 LPu Tu Lb : ℝ)
    (h5 : Henriksson5) (hrough : RoughBound (lpRough C.S) T15)
    (W : R.pbI → C.TC → ℝ) (hw : ∀ q s jj c, R.pbw q (Sum.inr ((s, jj), c)) = W q s)
    (ML : {d // d ∈ C.Ts} → ℕ)
    (hml : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)) (c : C.Gam), jj.val < ML d →
      ∃ q, R.mld q = d ∧ R.mlj q = jj ∧ R.mlc q = c)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (hsig0 : 0 ≤ D.sig)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)), ML d ≤ jj.val →
      need D (jp jj) (l2 C.S d.1) ≤
        covT D W (some d) + D.lam jj - (if jj = 0 then lossB C.S d.1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0))
    (hsigma : ∀ jj : Fin (C.J + 1),
      need D (jp jj) 1 ≤
        D.sig + covT D W none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0))
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤ LPu)
    (hT : T15 ≤ Tu) (hpos : 0 < 1 - LPu - Tu) (hq : 1 / (1 - LPu - Tu) < Lb) :
    ∃ L : ℝ, L < Lb ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  refine limsup_lt_gen_table h2 hlast hthr0 H D T15 LPu Tu Lb h5 hrough hkap hpi hsig0 ?_ ?_
    hbase hT hpos hq
  · intro d jj c
    by_cases hj : jj.val < ML d
    · exact Or.inl (hml d jj c hj)
    · right
      have h1 := htype d jj (not_lt.mp hj)
      have h3 := le_need D (jp jj) (l2 C.S d.1) c
      rw [covOf_eq D W hw, min_comm]
      linarith
  · intro jj c
    have h1 := hsigma jj
    have h3 := le_need D (jp jj) 1 c
    rw [covOf_eq D W hw, min_comm]
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_gen
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_gen_lp
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_gen_cert
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_gen_table
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_gen_jcert3
