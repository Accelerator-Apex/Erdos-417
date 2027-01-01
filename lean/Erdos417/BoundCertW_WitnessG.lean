import Erdos417.BoundCertW_Witness
import Erdos417.BoundCertW_ImgG

/-!
# `limsup V/V' < 6/5` from witness tables with genuine images (helper EV-9D9, round 4, 26 Dec 2026)

As `limsup_lt_6_5_witness`, but the dual tie `hβ` and the data-bucket bound are needed only off a
set `G` of genuine images (BT-16's 100 image types with their own duals); on `G` the cost is the
witness bound `1 - g/aI g` (exact `m_S(g)` in BT-16). `htype`/`hsigma` are class by class.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

namespace CertTable

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

/-- **`limsup V/V' < 6/5` from witness tables, with genuine images `G`.** -/
theorem limsup_lt_6_5_witnessG (SF : Finset ℕ) (hS : C.S = ↑SF) (hS65 : C.S = S65)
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
    (aI : {d // d ∈ C.Is} → ℕ) (hmSI : ∀ g, 0 < mS C.S g.1 ∧ mS C.S g.1 ≤ aI g)
    (G : {d // d ∈ C.Is} → Prop)
    (hbk : ∀ g, ¬ G g → 1 - (g.1 : ℝ) / aI g ≤ C.thr (bk g))
    (hβ : ∀ g, ¬ G g → ∀ j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (a a2 : {d // d ∈ C.Ts} → ℕ) (hmS : ∀ d, 0 < mS C.S d.1 ∧ mS C.S d.1 ≤ a d)
    (hmS2 : ∀ d, 0 < mS C.S (2 * d.1) ∧ mS C.S (2 * d.1) ≤ a2 d)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)), ML d ≤ jj.val →
      (∀ b, (min (C.thr b) (1 - (2 * (d.1 : ℝ)) / a2 d) + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) (1 - (2 * (d.1 : ℝ)) / a2 d) +
          D.beta (Sum.inl g) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)))
    (hsigma : ∀ jj : Fin (C.J + 1),
      (∀ b, (min (C.thr b) 1 + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) 1 + D.beta (Sum.inl g) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0)))
    (LPu : ℝ)
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤ LPu)
    (hLPu : LPu + (Erdos417WeakDuality.T15_up : ℝ) < 1 / 6) :
    ∃ L : ℝ, L < 6 / 5 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  have hT : (3 / 2 : ℝ) * TsumRough C.S ≤ (Erdos417WeakDuality.T15_up : ℝ) := by
    rw [hS65]; exact three_halves_TsumRough_S65_le_T15_up
  have hbkL : ∀ g, ¬ G g → lossB C.S g.1 ≤ C.thr (bk g) :=
    fun g hg => (lossB_le_wit (hmSI g)).trans (hbk g hg)
  have hGL : ∀ g, G g → lossB C.S g.1 ≤ 1 - (g.1 : ℝ) / aI g := fun g _ => lossB_le_wit (hmSI g)
  have hLB : ∀ d : {d // d ∈ C.Ts}, lossB C.S d.1 ≤ 1 - (d.1 : ℝ) / a d :=
    fun d => lossB_le_wit (hmS d)
  have hL2 : ∀ d : {d // d ∈ C.Ts}, l2 C.S d.1 ≤ 1 - (2 * (d.1 : ℝ)) / a2 d :=
    fun d => l2_le_wit (hmS2 d)
  have h6 := six_fifths_of (x := LPu + (Erdos417WeakDuality.T15_up : ℝ)) hLPu
  rw [← sub_sub] at h6
  exact limsup_lt_gen_jcert3 h2 hlast hthr0 (H.toRowHyp (sig_of_U SF hS hSF M hU)) D _ LPu
    (Erdos417WeakDuality.T15_up : ℝ) (6 / 5) henriksson5_holds (roughBound_lpRough C.S) W hw ML
    hml hkap hpi hsig0
    (fun d jj hj => htype_of_dataG D W PT hpi hPT hW0 bk G _ hGL hbkL hβ _ _ hLB hL2 d jj
      (htype d jj hj).1 (htype d jj hj).2)
    (fun jj => hsigma_of_dataG D W PT hpi hPT hW0 bk G _ hGL hbkL hβ jj (hsigma jj).1 (hsigma jj).2) hbase hT h6.1 h6.2

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_6_5_witnessG
