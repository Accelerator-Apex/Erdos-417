import Erdos417.BoundCertW_ChkSoundG
import Erdos417.BoundCertW_ChkSig

/-! # Integer sigma-row soundness for `limsup_lt_6_5_witnessG` (helper EV-9D9, round 4, 26 Dec 2026)
Classes `c ≤ nc` as in `htypeG_of_typeRowOk`; `bkN` carries `β(imgOf none)` (the last bucket). -/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

theorem hsigmaG_of_sigmaRowOk (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (G : {d // d ∈ C.Is} → Prop) (aI : {d // d ∈ C.Is} → ℕ)
    {SC : ℕ} (hSC : 0 < SC) (nc : ℕ) (hnb : C.nb ≤ nc) (lamZ : ℕ → ℤ) (betaZ : ℕ → ℕ → ℤ)
    (thrZ : ℕ → ℤ) (ι : {d // d ∈ C.Is} → ℕ) (hι : ∀ g, G g → ι g ≤ nc)
    (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (hbeta : ∀ (b : Fin (C.nb + 1)) (jj : Fin (C.J + 1)),
      D.beta (Sum.inr b) jj = (betaZ b.val jj.val : ℝ) / SC)
    (hthr : ∀ b : Fin (C.nb + 1), C.thr b ≤ (thrZ b.val : ℝ) / SC)
    (hbetaI : ∀ g, G g → ∀ jj : Fin (C.J + 1),
      D.beta (Sum.inl g) jj = (betaZ (ι g) jj.val : ℝ) / SC)
    (hcostI : ∀ g, G g → 1 - (g.1 : ℝ) / aI g ≤ (thrZ (ι g) : ℝ) / SC)
    (sigZ covN : ℤ) (hsig : D.sig = (sigZ : ℝ) / SC)
    (hcov : (covN : ℝ) / SC ≤ covTP D W PT none)
    (hok : Erdos417Chk.sigmaRowOk SC C.J nc lamZ betaZ thrZ sigZ covN = true)
    (hlastZ : ∀ jj : Fin (C.J + 1), D.beta (C.imgOf none) jj = (betaZ nc jj.val : ℝ) / SC) :
    ∀ jj : Fin (C.J + 1),
      (∀ b, (min (C.thr b) 1 + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) 1 + D.beta (Sum.inl g) (jp jj)) / 2 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0)) := by
  simp only [Erdos417Chk.sigmaRowOk, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  intro jj
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have h1S : (1 : ℝ) ≤ ((SC : ℤ) : ℝ) / SC := by push_cast; rw [div_self hS.ne']
  have hR : ((sigZ + covN + lamZ jj.val - (if jj.val = 0 then (SC : ℤ) else 0) +
        (if 1 ≤ jj.val then betaZ nc jj.val else 0) : ℤ) : ℝ) / SC ≤
      D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
        (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0) := by
    rw [hlam jj, hlastZ jj, hsig]
    have hSS : (SC : ℝ) / SC = 1 := div_self hS.ne'
    by_cases h0 : jj.val = 0
    · have hjj0 : jj = 0 := Fin.ext h0
      have h1 : ¬ (1 ≤ jj.val) := by rw [h0]; exact Nat.not_succ_le_zero 0
      rw [if_pos hjj0, if_neg h1, if_pos h0, if_neg h1]
      have e : ((sigZ + covN + lamZ jj.val - (SC : ℤ) + 0 : ℤ) : ℝ) / SC =
          (sigZ : ℝ) / SC + (covN : ℝ) / SC + (lamZ jj.val : ℝ) / SC - (SC : ℝ) / SC := by
        push_cast; ring
      rw [e, hSS]; linarith
    · have hjj0 : jj ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have h1 : 1 ≤ jj.val := Nat.pos_of_ne_zero h0
      rw [if_neg hjj0, if_pos h1, if_neg h0, if_pos h1]
      have e : ((sigZ + covN + lamZ jj.val - 0 + betaZ nc jj.val : ℤ) : ℝ) / SC =
          (sigZ : ℝ) / SC + (covN : ℝ) / SC + (lamZ jj.val : ℝ) / SC + (betaZ nc jj.val : ℝ) / SC := by
        push_cast; ring
      rw [e]; linarith
  have hall : ∀ c, c < nc + 1 → min (thrZ c) (SC : ℤ) + betaZ c (min (jj.val + 1) C.J) ≤
      2 * (sigZ + covN + lamZ jj.val - (if jj.val = 0 then (SC : ℤ) else 0) +
        (if 1 ≤ jj.val then betaZ nc jj.val else 0)) :=
    fun c hc => by convert hok jj.val jj.isLt c hc
  refine ⟨fun b => ?_, fun g hg => ?_⟩
  · have := cls_bound hSC (hthr b) h1S (hbeta b (jp jj))
      (hall b.val (Nat.lt_succ_of_le ((Nat.le_of_lt_succ b.isLt).trans hnb)))
    linarith
  · have := cls_bound hSC (hcostI g hg) h1S (hbetaI g hg (jp jj))
      (hall (ι g) (Nat.lt_succ_of_le (hι g hg)))
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hsigmaG_of_sigmaRowOk
