import Erdos417.BoundCert_Joined
import Erdos417.BoundH5_Henriksson
import Erdos417.BoundRB_Main
import Erdos417.BoundRB_T_ExactT15

/-!
# The headline 1.1992347 bound with Henriksson5, RoughBound and T15 discharged (thread A, 25 Dec 2026)

`limsup_lt_1_1992347_joined` (thread A) with
* `henriksson5_holds` (thread B, LOM4),
* `roughBound_lpRough` (thread B, FX7 and R3-S6) at `T15 = (3/2) TsumRough S`,
* `three_halves_TsumRough_S65_le_T15_up` (thread B, ID9) for `S = S65`.
What is left: `RowHypNoSig` (per-type facts on the true `mS`) and the numeric certificate inequalities.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Filter Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

theorem limsup_lt_1_1992347_top (SF : Finset ℕ) (hS : C.S = ↑SF) (hS65 : C.S = S65)
    (hSF : ∀ p ∈ SF, p.Prime)
    (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) (M : ℕ) {U : ℝ}
    (hU : ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 M),
          (1 : ℝ) / a.totient ≤ U)
    (H : RowHypNoSig R) (D : NamedDual R)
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
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤
      (Erdos417WeakDuality.LP_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  have hT : (3 / 2 : ℝ) * TsumRough C.S ≤ (Erdos417WeakDuality.T15_up : ℝ) := by
    rw [hS65]; exact three_halves_TsumRough_S65_le_T15_up
  exact limsup_lt_1_1992347_joined SF hS hSF h2 hlast hthr0 M hU H D _ henriksson5_holds
    (roughBound_lpRough C.S) W hw ML hml hkap hpi hsig0 htype hsigma hbase hT

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_top
