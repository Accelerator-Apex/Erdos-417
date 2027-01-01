import Erdos417.BoundCertW_ChkSoundG
import Erdos417.RowHdr
import Erdos417.BoundCertW_Hcov

/-!
# Glue: row-check chunks → per-type `htype` of `limsup_lt_6_5_witnessG` (helper EV-9D9, round 7, 26 Dec 2026)

`htype_of_chunk`: for any verified header tree, any passing chunk (`chunkOk … = true`) and any member
`m = L.ms[i]` of a list `L` of the chunk, the type `d = L.h · 2^{m.v}` satisfies both parts of the
`htype` hypothesis of `limsup_lt_6_5_witnessG` with `a := m.a`, `a2 := m.a2`, `ML := ML of its header`,
given the global table facts (`hlam`, `hbeta`, `hthr`, `hbetaI`, `hcostI`, the row dual `hrowβ`) and the
coverage fact `hcov` for this one row. It also gives the bucket threshold `1 - d/a ≤ TN/TD` and the
`ML` side condition.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC Erdos417Chk Erdos417Chk.V2 Erdos417Chk.V3

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

theorem htype_of_chunk (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (G : {d // d ∈ C.Is} → Prop) (aI : {d // d ∈ C.Is} → ℕ)
    {SC OFF nE : ℕ} (hSC : 0 < SC) (nc : ℕ) (hnb : C.nb ≤ nc) (lamZ : ℕ → ℤ) (betaZ : ℕ → ℕ → ℤ)
    (thrZ : ℕ → ℤ) (thE : ℕ → ℤ) (PRE SUF : ℕ → ℕ → ℤ)
    (ι : {d // d ∈ C.Is} → ℕ) (hι : ∀ g, G g → ι g ≤ nc)
    (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (hbeta : ∀ (b : Fin (C.nb + 1)) (jj : Fin (C.J + 1)),
      D.beta (Sum.inr b) jj = (betaZ b.val jj.val : ℝ) / SC)
    (hthr : ∀ b : Fin (C.nb + 1), C.thr b ≤ (thrZ b.val : ℝ) / SC)
    (hbetaI : ∀ g, G g → ∀ jj : Fin (C.J + 1),
      D.beta (Sum.inl g) jj = (betaZ (ι g) jj.val : ℝ) / SC)
    (hcostI : ∀ g, G g → 1 - (g.1 : ℝ) / aI g ≤ (thrZ (ι g) : ℝ) / SC)
    (henv : V2.envOk C.J nc nE betaZ thrZ thE PRE SUF = true)
    {T : HT} {KL : List (ℕ × ℕ)} {CL TT : List (ℕ × ℕ × ℕ)} {Ls : List Lst} {cost : ℕ}
    (hT : T.allOk (hdrOk C.J nE OFF lamZ betaZ PRE SUF) = true)
    (hC : chunkOk SC OFF T KL CL TT Ls cost = true) (L : Lst) (hL : L ∈ Ls) (i : ℕ)
    (hi : i < L.ms.length) (d : {d // d ∈ C.Ts}) (hd : d.1 = L.h * 2 ^ (L.ms[i]).v)
    (hrowβ : ∀ jj : Fin (C.J + 1),
      D.beta (C.imgOf (some d)) jj = (betaZ (T.get (L.ms[i]).g).bk jj.val : ℝ) / SC)
    (hcov : ((((posOf OFF KL L.h (runAt L.ms i) L.ms[i] -
        negOf (chiOf L.h CL) (tOf L.h TT) L.ms[i] : ℕ) : ℤ) - (OFF : ℤ) : ℤ) : ℝ) / SC ≤
        covTP D W PT (some d)) :
    0 < (L.ms[i]).a ∧ 0 < (L.ms[i]).a2 ∧
    (∀ jj : Fin (C.J + 1), (T.get (L.ms[i]).g).ML ≤ jj.val →
      (∀ b, (min (C.thr b) (1 - (2 * (d.1 : ℝ)) / (L.ms[i]).a2) + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / (L.ms[i]).a else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) (1 - (2 * (d.1 : ℝ)) / (L.ms[i]).a2) +
          D.beta (Sum.inl g) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / (L.ms[i]).a else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0))) ∧
    (0 < (T.get (L.ms[i]).g).TD →
      1 - (d.1 : ℝ) / (L.ms[i]).a ≤ ((T.get (L.ms[i]).g).TN : ℝ) / (T.get (L.ms[i]).g).TD) ∧
    ((L.ms[i]).x ≠ 0 ∨ (T.get (L.ms[i]).g).ML = 0 ∨
      (L.h = 1 ∧ (T.get (L.ms[i]).g).ML ≤ (L.ms[i]).v)) := by
  obtain ⟨-, -, hrow, hthrN, hml, -, -⟩ :=
    chunk_mem (SC := SC) (OFF := OFF) (J := C.J) (nE := nE) (lamZ := lamZ) (betaZ := betaZ)
      (PRE := PRE) (SUF := SUF) hT hC L hL i hi
  have hrow' := typeRowOk_of_E (thrZ := thrZ) (thE := thE) (nb := nc) henv hrow
  rw [← hd] at hrow'
  obtain ⟨ha, ha2, hty⟩ := htypeG_of_typeRowOk D W PT G aI hSC nc hnb lamZ betaZ thrZ ι hι hlam
    hbeta hthr hbetaI hcostI d _ _ _ _ _ _ _ hrowβ hcov hrow'
  refine ⟨ha, ha2, hty, fun hTD => ?_, hml⟩
  have hthrR : ((L.ms[i]).a : ℝ) * (T.get (L.ms[i]).g).TD ≤
      ((T.get (L.ms[i]).g).TN : ℝ) * (L.ms[i]).a + (d.1 : ℝ) * (T.get (L.ms[i]).g).TD := by
    rw [hd]; exact_mod_cast hthrN
  have haR : (0 : ℝ) < (L.ms[i]).a := by exact_mod_cast ha
  have hTDR : (0 : ℝ) < (T.get (L.ms[i]).g).TD := by exact_mod_cast hTD
  rw [sub_le_iff_le_add, div_add_div _ _ hTDR.ne' haR.ne', le_div_iff₀ (mul_pos hTDR haR)]
  nlinarith

/-- **all listed types at once**: if every listed type `d` is located at a member of some passing
chunk whose `a`, `a2`, header `ML` are `a d`, `a2 d`, `ML d`, with its row dual and coverage facts, then
the `htype` hypothesis of `limsup_lt_6_5_witnessG` holds (for these `a`, `a2`, `ML`). -/
theorem htype_all (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (G : {d // d ∈ C.Is} → Prop) (aI : {d // d ∈ C.Is} → ℕ)
    {SC OFF nE : ℕ} (hSC : 0 < SC) (nc : ℕ) (hnb : C.nb ≤ nc) (lamZ : ℕ → ℤ) (betaZ : ℕ → ℕ → ℤ)
    (thrZ : ℕ → ℤ) (thE : ℕ → ℤ) (PRE SUF : ℕ → ℕ → ℤ)
    (ι : {d // d ∈ C.Is} → ℕ) (hι : ∀ g, G g → ι g ≤ nc)
    (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (hbeta : ∀ (b : Fin (C.nb + 1)) (jj : Fin (C.J + 1)),
      D.beta (Sum.inr b) jj = (betaZ b.val jj.val : ℝ) / SC)
    (hthr : ∀ b : Fin (C.nb + 1), C.thr b ≤ (thrZ b.val : ℝ) / SC)
    (hbetaI : ∀ g, G g → ∀ jj : Fin (C.J + 1),
      D.beta (Sum.inl g) jj = (betaZ (ι g) jj.val : ℝ) / SC)
    (hcostI : ∀ g, G g → 1 - (g.1 : ℝ) / aI g ≤ (thrZ (ι g) : ℝ) / SC)
    (henv : V2.envOk C.J nc nE betaZ thrZ thE PRE SUF = true)
    {T : HT} {KL : List (ℕ × ℕ)} {CL TT : List (ℕ × ℕ × ℕ)}
    (hT : T.allOk (hdrOk C.J nE OFF lamZ betaZ PRE SUF) = true)
    (a a2 ML : {d // d ∈ C.Ts} → ℕ)
    (hloc : ∀ d : {d // d ∈ C.Ts}, ∃ (Ls : List Lst) (cost : ℕ),
      chunkOk SC OFF T KL CL TT Ls cost = true ∧ ∃ L ∈ Ls, ∃ i, ∃ hi : i < L.ms.length,
        d.1 = L.h * 2 ^ (L.ms[i]).v ∧ (L.ms[i]).a = a d ∧ (L.ms[i]).a2 = a2 d ∧
        (T.get (L.ms[i]).g).ML = ML d ∧
        (∀ jj : Fin (C.J + 1),
          D.beta (C.imgOf (some d)) jj = (betaZ (T.get (L.ms[i]).g).bk jj.val : ℝ) / SC) ∧
        ((((posOf OFF KL L.h (runAt L.ms i) L.ms[i] -
          negOf (chiOf L.h CL) (tOf L.h TT) L.ms[i] : ℕ) : ℤ) - (OFF : ℤ) : ℤ) : ℝ) / SC ≤
          covTP D W PT (some d)) :
    ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)), ML d ≤ jj.val →
      (∀ b, (min (C.thr b) (1 - (2 * (d.1 : ℝ)) / a2 d) + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) (1 - (2 * (d.1 : ℝ)) / a2 d) +
          D.beta (Sum.inl g) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a d else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) := by
  intro d jj hj
  obtain ⟨Ls, cost, hC, L, hL, i, hi, hd, ea, ea2, eML, hrowβ, hcov⟩ := hloc d
  obtain ⟨-, -, hty, -, -⟩ := htype_of_chunk D W PT G aI hSC nc hnb lamZ betaZ thrZ thE PRE SUF ι hι
    hlam hbeta hthr hbetaI hcostI henv hT hC L hL i hi d hd hrowβ hcov
  rw [← ea, ← ea2]
  exact hty jj (eML ▸ hj)

/-- **`hcov` of a P row from its parts** (`m.x = 0`): the chunk coverage is
`keySum + run − (χ sum + pull-back-minus sum)` (shift `OFF` cancels); it is at most `covTP` once the
caps `Q` carry at least `keySum + run`, the plus rows `Qp` are nonnegative-free (any), and the charges of
a cover of the target rows are at most `χ sum + target sum` (all at scale `SC`, as in `hcov_of_int`). -/
theorem hcov_of_chunkP (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (d : {d // d ∈ C.Ts})
    {SC : ℕ} (hSC : 0 < SC)
    (kZ : R.capI → ℤ) (hkZ : ∀ q, (kZ q : ℝ) / SC ≤ D.kap q)
    (pZ : R.pbI → ℤ) (hpZ : ∀ q, (pZ q : ℝ) / SC ≤ D.pi q)
    (cZ : R.pbI → ℤ) (hcZ0 : ∀ q, 0 ≤ cZ q)
    (hcZ : ∀ q, PT q (some d) → W q (some d) / ((R.pba q).totient : ℝ) * D.pi q ≤ (cZ q : ℝ) / SC)
    (Q : Finset R.capI) (hQ : ∀ q ∈ Q, d ∈ R.capKs q)
    (Qp : Finset R.pbI) (hQp : ∀ q ∈ Qp, R.pbd q = d)
    {ι : Type} (Pd : Finset ι) (rowsP : ι → Finset R.pbI) (rowsT : Finset R.pbI)
    (hcover : ∀ q, PT q (some d) → (∃ p ∈ Pd, q ∈ rowsP p) ∨ q ∈ rowsT)
    {OFF : ℕ} {KL : List (ℕ × ℕ)} {CL TT : List (ℕ × ℕ × ℕ)} (L : Lst) (i : ℕ) (hi : i < L.ms.length)
    (hx : (L.ms[i]).x = 0)
    (hpos : ((keySum KL (L.h * 2 ^ (L.ms[i]).v) (L.ms[i]).ks + runAt L.ms i : ℕ) : ℤ) ≤
      ∑ q ∈ Q, kZ q + ∑ q ∈ Qp, pZ q)
    (hchg : ∑ p ∈ Pd, ∑ q ∈ rowsP p, cZ q + ∑ q ∈ rowsT, cZ q ≤
      ((chiSum (L.ms[i]).v (chiOf L.h CL) + tSum (L.ms[i]).v (tOf L.h TT) : ℕ) : ℤ))
    (hle : negOf (chiOf L.h CL) (tOf L.h TT) L.ms[i] ≤ posOf OFF KL L.h (runAt L.ms i) L.ms[i]) :
    ((((posOf OFF KL L.h (runAt L.ms i) L.ms[i] -
        negOf (chiOf L.h CL) (tOf L.h TT) L.ms[i] : ℕ) : ℤ) - (OFF : ℤ) : ℤ) : ℝ) / SC ≤
        covTP D W PT (some d) := by
  refine hcov_of_int D W PT hkap hpi d hSC kZ hkZ pZ hpZ cZ hcZ0 hcZ Q hQ Qp hQp Pd rowsP rowsT
    hcover _ ?_
  simp only [posOf, negOf, hx, ite_true] at hle ⊢
  rw [Nat.cast_sub hle]
  push_cast at hpos hchg ⊢
  linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htype_of_chunk
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htype_all
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hcov_of_chunkP
