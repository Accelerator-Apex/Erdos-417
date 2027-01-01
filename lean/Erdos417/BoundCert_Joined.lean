import Erdos417.BoundCert_Jcert3
import Erdos417.BoundSig_Final

/-!
# The 1.1992347 bound with the tail row discharged (thread A, Duet, 25 Dec 2026)

`limsup_lt_1_1992347_jcert3` (EV-9D9) takes `H : RowHyp R U`, whose field `sig` is the tail row.
`sig_rowValid_of_ge` (ZED-6-7) proves that row for any `U` at least the Euler-product expression.
Here the two are joined: `RowHypNoSig` is `RowHyp` without `sig`, and the tail row becomes the
single real inequality `hU`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
open Filter Erdos417.BC

namespace CertTable

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

/-- `RowHyp` without the tail row `sig`. -/
structure RowHypNoSig (R : RowData C) : Prop where
  hJ : 1 ≤ C.J
  capk : ∀ q, 0 < R.capK q
  capin : ∀ q, ∀ d ∈ R.capKs q, ∀ v, IsTotient v → typ C.S v = d.1 → dil (R.capK q) IsTotient v
  pbm : ∀ q, R.pba q * R.pbr q = mS C.S (R.pbd q).1
  pbc : ∀ q, Nat.Coprime (R.pba q) (R.pbr q)
  pbpos : ∀ q, 0 < (R.pba q).totient
  pbw : ∀ q, ∀ b ∈ C.srcF (fun i _ => C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) i.1), 1 ≤ R.pbw q b
  mlin : ∀ q, ∀ v, IsTotient v → typ C.S v = (R.mld q).1 → dil (2 ^ R.mli q) IsTotient v
  mliJ : ∀ q, R.mli q ≤ C.J
  mlj : ∀ q, (R.mlj q).val < R.mli q

theorem RowHypNoSig.toRowHyp {U : ℝ} (H : RowHypNoSig R)
    (hsig : RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0) U) :
    RowHyp R U :=
  ⟨H.hJ, H.capk, H.capin, H.pbm, H.pbc, H.pbpos, H.pbw, H.mlin, H.mliJ, H.mlj, hsig⟩

/-- The tail row in the instance form `RowHyp` uses. -/
theorem sig_of_U (SF : Finset ℕ) (hS : C.S = ↑SF) (hSF : ∀ p ∈ SF, p.Prime) (M : ℕ) {U : ℝ}
    (hU : ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 M),
          (1 : ℝ) / a.totient ≤ U) :
    RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0) U := by
  convert sig_rowValid_of_ge C SF hS hSF M U hU using 3


/-- **The 1.1992347 bound in jcert3's check shape, with the tail row proved.** -/
theorem limsup_lt_1_1992347_joined (SF : Finset ℕ) (hS : C.S = ↑SF) (hSF : ∀ p ∈ SF, p.Prime)
    (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) (M : ℕ) {U : ℝ}
    (hU : ∏ p ∈ SF, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) -
        ∑ a ∈ @Finset.filter ℕ (fun a => PrimesIn ↑SF a ∧ a.totient ∈ C.Ts)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 M),
          (1 : ℝ) / a.totient ≤ U)
    (H : RowHypNoSig R) (D : NamedDual R) (T15 : ℝ)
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
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤
      (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_jcert3 h2 hlast hthr0 (H.toRowHyp (sig_of_U SF hS hSF M hU))
    D T15 h5 hrough W hw ML hml hkap hpi hsig0 htype hsigma hbase hT

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.sig_of_U
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_joined
