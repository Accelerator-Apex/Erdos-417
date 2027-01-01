import Erdos417.BoundCertW_Img

/-!
# Mixed image classes: genuine images with their own duals (helper EV-9D9, round 4, 26 Dec 2026)

BT-16's certificate keeps 100 GENUINE images `g ∈ G` (own dual `β_{inl g}`, cost `lossI_g`
from the exact `m_S(g)`), and every other tracked image is tied to a data bucket. Round 3's
`htype_of_data` tied ALL images to buckets (`hβ` for every `g`), which BT-16's duals do not
satisfy. `htype_of_dataG` / `hsigma_of_dataG` need the tie only off `G`, and on `G` only
`lossB g ≤ cG g`. The checks are stated class by class (buckets `hb`, genuine images `hg`).
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

/-- `need ≤ X` from class-by-class checks, with genuine images `G` and tied images off `G`. -/
lemma need_le_of_classes (D : NamedDual R) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (G : {d // d ∈ C.Is} → Prop) (cG : {d // d ∈ C.Is} → ℝ)
    (hG : ∀ g, G g → lossB C.S g.1 ≤ cG g)
    (hbk : ∀ g, ¬ G g → lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g, ¬ G g → ∀ j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (j' : Fin (C.J + 1)) {t T X : ℝ} (htT : t ≤ T)
    (hb : ∀ b, (min (C.thr b) T + D.beta (Sum.inr b) j') / 2 ≤ X)
    (hg : ∀ g, G g → (min (cG g) T + D.beta (Sum.inl g) j') / 2 ≤ X) :
    need D j' t ≤ X := by
  unfold need
  refine Finset.sup'_le _ _ fun c _ => ?_
  rcases c with g | b
  · by_cases hgG : G g
    · have h1 : min (C.cI (Sum.inl g)) t ≤ min (cG g) T := min_le_min (hG g hgG) htT
      have := hg g hgG
      linarith
    · have h1 : min (C.cI (Sum.inl g)) t ≤ min (C.thr (bk g)) T := min_le_min (hbk g hgG) htT
      have := hb (bk g)
      rw [hβ g hgG]
      linarith
  · have h1 : min (C.cI (Sum.inr b)) t ≤ min (C.thr b) T := min_le_min le_rfl htT
    have := hb b
    linarith

/-- **`htype` with genuine images.** -/
theorem htype_of_dataG (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hpi : ∀ q, 0 ≤ D.pi q)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s)
    (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (G : {d // d ∈ C.Is} → Prop) (cG : {d // d ∈ C.Is} → ℝ)
    (hG : ∀ g, G g → lossB C.S g.1 ≤ cG g)
    (hbk : ∀ g, ¬ G g → lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g, ¬ G g → ∀ j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (LB L2 : {d // d ∈ C.Ts} → ℝ) (hLB : ∀ d, lossB C.S d.1 ≤ LB d)
    (hL2 : ∀ d, l2 C.S d.1 ≤ L2 d) (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1))
    (hb : ∀ b, (min (C.thr b) (L2 d) + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then LB d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0))
    (hg : ∀ g, G g → (min (cG g) (L2 d) + D.beta (Sum.inl g) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then LB d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) :
    need D (jp jj) (l2 C.S d.1) ≤
        covT D W (some d) + D.lam jj - (if jj = 0 then lossB C.S d.1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0) := by
  have e1 := need_le_of_classes D bk G cG hG hbk hβ (jp jj) (hL2 d) hb hg
  have e3 := covTP_le D W PT hpi hPT hW0 (some d)
  have e4 : (if jj = 0 then lossB C.S d.1 else 0) ≤ (if jj = 0 then LB d else 0) := by
    split_ifs
    · exact hLB d
    · exact le_rfl
  linarith

/-- **`hsigma` with genuine images.** -/
theorem hsigma_of_dataG (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hpi : ∀ q, 0 ≤ D.pi q)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW0 : ∀ q s, PT q s → 0 ≤ W q s)
    (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    (G : {d // d ∈ C.Is} → Prop) (cG : {d // d ∈ C.Is} → ℝ)
    (hG : ∀ g, G g → lossB C.S g.1 ≤ cG g)
    (hbk : ∀ g, ¬ G g → lossB C.S g.1 ≤ C.thr (bk g))
    (hβ : ∀ g, ¬ G g → ∀ j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (jj : Fin (C.J + 1))
    (hb : ∀ b, (min (C.thr b) 1 + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0))
    (hg : ∀ g, G g → (min (cG g) 1 + D.beta (Sum.inl g) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0)) :
    need D (jp jj) 1 ≤
        D.sig + covT D W none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0) := by
  have e1 := need_le_of_classes D bk G cG hG hbk hβ (jp jj) (le_refl (1 : ℝ)) hb hg
  have e3 := covTP_le D W PT hpi hPT hW0 none
  linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.need_le_of_classes
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htype_of_dataG
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hsigma_of_dataG
