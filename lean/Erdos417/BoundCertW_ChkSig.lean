import Erdos417.BoundCertW_ChkSound

/-! # Soundness of the integer sigma-row checker (helper EV-9D9, round 4, 26 Dec 2026) -/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

theorem hsigma_of_sigmaRowOk (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    {SC : ℕ} (hSC : 0 < SC) (lamZ : ℕ → ℤ) (betaZ : ℕ → ℕ → ℤ) (thrZ : ℕ → ℤ)
    (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (hbeta : ∀ (b : Fin (C.nb + 1)) (jj : Fin (C.J + 1)),
      D.beta (Sum.inr b) jj = (betaZ b.val jj.val : ℝ) / SC)
    (hthr : ∀ b : Fin (C.nb + 1), C.thr b ≤ (thrZ b.val : ℝ) / SC)
    (sigZ covN : ℤ) (hsig : D.sig = (sigZ : ℝ) / SC)
    (hcov : (covN : ℝ) / SC ≤ covTP D W PT none)
    (hok : Erdos417Chk.sigmaRowOk SC C.J C.nb lamZ betaZ thrZ sigZ covN = true) :
    ∀ jj : Fin (C.J + 1),
      needB D (jp jj) 1 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (Fin.last C.nb)) jj else 0) := by
  simp only [Erdos417Chk.sigmaRowOk, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  intro jj
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  refine Finset.sup'_le _ _ fun b _ => ?_
  have hb := hok jj.val jj.isLt b.val b.isLt
  have hmin : min (C.thr b) 1 ≤ ((min (thrZ b.val) (SC : ℤ) : ℤ) : ℝ) / SC := by
    rw [Int.cast_min, ← min_div_div_right hS.le]
    refine min_le_min (hthr b) (le_of_eq ?_)
    push_cast; exact (div_self hS.ne').symm
  have hbeq : D.beta (Sum.inr b) (jp jj) = (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC :=
    hbeta b (jp jj)
  have hlast : D.beta (Sum.inr (Fin.last C.nb)) jj = (betaZ C.nb jj.val : ℝ) / SC := hbeta _ jj
  rw [hbeq, hlam jj, hlast, hsig]
  have hSS : (SC : ℝ) / SC = 1 := div_self hS.ne'
  by_cases h0 : jj.val = 0
  · have hjj0 : jj = 0 := Fin.ext h0
    have h1 : ¬ (1 ≤ jj.val) := by rw [h0]; exact Nat.not_succ_le_zero 0
    rw [if_pos hjj0, if_neg h1]
    have k2 := two_mul_of_int hSC (show min (thrZ b.val) (SC : ℤ) + betaZ b.val (min (jj.val + 1) C.J)
      ≤ 2 * (sigZ + covN + lamZ jj.val - (SC : ℤ) + 0) by simpa [h0] using hb)
    have e : ((min (thrZ b.val) (SC : ℤ) + betaZ b.val (min (jj.val + 1) C.J) : ℤ) : ℝ) / SC / 2 =
        (((min (thrZ b.val) (SC : ℤ) : ℤ) : ℝ) / SC + (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC) / 2 := by
      push_cast; ring
    have e2 : (((sigZ + covN + lamZ jj.val - (SC : ℤ) + 0 : ℤ)) : ℝ) / SC =
        (sigZ : ℝ) / SC + (covN : ℝ) / SC + (lamZ jj.val : ℝ) / SC - (SC : ℝ) / SC := by
      push_cast; ring
    rw [e, e2, hSS] at k2
    linarith
  · have hjj0 : jj ≠ 0 := fun h => h0 (by rw [h]; rfl)
    have h1 : 1 ≤ jj.val := Nat.pos_of_ne_zero h0
    rw [if_neg hjj0, if_pos h1]
    have k2 := two_mul_of_int hSC (show min (thrZ b.val) (SC : ℤ) + betaZ b.val (min (jj.val + 1) C.J)
      ≤ 2 * (sigZ + covN + lamZ jj.val - 0 + betaZ C.nb jj.val) by simpa [h0, h1] using hb)
    have e : ((min (thrZ b.val) (SC : ℤ) + betaZ b.val (min (jj.val + 1) C.J) : ℤ) : ℝ) / SC / 2 =
        (((min (thrZ b.val) (SC : ℤ) : ℤ) : ℝ) / SC + (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC) / 2 := by
      push_cast; ring
    have e2 : (((sigZ + covN + lamZ jj.val - 0 + betaZ C.nb jj.val : ℤ)) : ℝ) / SC =
        (sigZ : ℝ) / SC + (covN : ℝ) / SC + (lamZ jj.val : ℝ) / SC + (betaZ C.nb jj.val : ℝ) / SC := by
      push_cast; ring
    rw [e, e2] at k2
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hsigma_of_sigmaRowOk
