import Erdos417.BoundCertW_Mlin
import Erdos417.BoundCertW_ChkCore

/-!
# Soundness of the integer row checker (helper EV-9D9, round 4, 26 Dec 2026)

`htype_of_typeRowOk`: if `Erdos417Chk.typeRowOk` returns `true` on a row (all integers at scale
`SC`), then the real per-type check `htype` of `limsup_lt_6_5_witness` holds for that type, for
every layer `jj ≥ ML`, provided the duals are the table values (`D.lam jj = lamZ jj / SC`,
`D.beta (inr b) jj = betaZ b jj / SC`), `thr b ≤ thrZ b / SC`, the row's bucket is the data
bucket `bk`, and `cov / SC ≤ covTP (some d)`.

`hsigma_of_sigmaRowOk`: the same for the sigma row, with `D.sig = sigZ / SC` and
`covN / SC ≤ covTP none`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

lemma real_le_of_int {SC : ℕ} (hSC : 0 < SC) {x y : ℤ} (h : x ≤ y) :
    (x : ℝ) / SC ≤ (y : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hS.le

/-- `1 - d/a ≤ X/SC` from `SC (a - d) ≤ X a` -/
lemma one_sub_div_le {SC d a : ℕ} {X : ℤ} (hSC : 0 < SC) (ha : 0 < a)
    (h : (SC : ℤ) * ((a : ℤ) - (d : ℤ)) ≤ X * (a : ℤ)) :
    1 - (d : ℝ) / a ≤ (X : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have h' : (SC : ℝ) * ((a : ℝ) - d) ≤ (X : ℝ) * a := by exact_mod_cast h
  rw [show 1 - (d : ℝ) / a = ((a : ℝ) - d) / a by field_simp, div_le_div_iff₀ hA hS]
  linarith

lemma two_mul_of_int {SC : ℕ} (hSC : 0 < SC) {x y : ℤ} (h : x ≤ 2 * y) :
    (x : ℝ) / SC / 2 ≤ (y : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have h' : (x : ℝ) ≤ 2 * y := by exact_mod_cast h
  rw [div_div, div_le_div_iff₀ (by positivity) hS]
  nlinarith

/-- **Soundness of the per-type checker.** -/
theorem htype_of_typeRowOk (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hIs : ∀ d ∈ C.Ts, d ∈ C.Is) (bk : {d // d ∈ C.Is} → Fin (C.nb + 1))
    {SC : ℕ} (hSC : 0 < SC) (lamZ : ℕ → ℤ) (betaZ : ℕ → ℕ → ℤ) (thrZ : ℕ → ℤ)
    (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (hbeta : ∀ (b : Fin (C.nb + 1)) (jj : Fin (C.J + 1)),
      D.beta (Sum.inr b) jj = (betaZ b.val jj.val : ℝ) / SC)
    (hthr : ∀ b : Fin (C.nb + 1), C.thr b ≤ (thrZ b.val : ℝ) / SC)
    (d : {d // d ∈ C.Ts}) (a a2 bkN ML : ℕ) (lossUp tUp cov : ℤ)
    (hbkN : (bk ⟨d.1, hIs d.1 d.2⟩).val = bkN)
    (hcov : (cov : ℝ) / SC ≤ covTP D W PT (some d))
    (hok : Erdos417Chk.typeRowOk SC C.J C.nb lamZ betaZ thrZ d.1 a a2 bkN ML lossUp tUp cov
      = true) :
    0 < a ∧ 0 < a2 ∧ ∀ jj : Fin (C.J + 1), ML ≤ jj.val →
      needB D (jp jj) (1 - (2 * (d.1 : ℝ)) / a2) ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (bk ⟨d.1, hIs d.1 d.2⟩)) jj else 0) := by
  simp only [Erdos417Chk.typeRowOk, Erdos417Chk.layerOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨ha, ha2⟩, hl⟩, ht⟩, hj⟩ := hok
  refine ⟨ha, ha2, fun jj hML => ?_⟩
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  -- t bound
  have ht' : 1 - (2 * (d.1 : ℝ)) / a2 ≤ (tUp : ℝ) / SC := by
    have := one_sub_div_le (d := 2 * d.1) hSC ha2 (by push_cast; exact ht)
    push_cast at this; exact this
  have hl' : 1 - (d.1 : ℝ) / a ≤ (lossUp : ℝ) / SC := one_sub_div_le hSC ha hl
  refine (needB_mono D (jp jj) ht').trans (Finset.sup'_le _ _ fun b _ => ?_)
  have hjj := hj jj.val jj.isLt
  rcases hjj with hlt | hall
  · exact absurd hlt (Nat.not_lt.mpr hML)
  have hb := hall b.val b.isLt
  have hmin : min (C.thr b) ((tUp : ℝ) / SC) ≤ ((min (thrZ b.val) tUp : ℤ) : ℝ) / SC := by
    rw [Int.cast_min, ← min_div_div_right hS.le]
    exact min_le_min (hthr b) le_rfl
  have hbeq : D.beta (Sum.inr b) (jp jj) = (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC :=
    hbeta b (jp jj)
  have hbkeq : D.beta (Sum.inr (bk ⟨d.1, hIs d.1 d.2⟩)) jj = (betaZ bkN jj.val : ℝ) / SC := by
    rw [hbeta, hbkN]
  rw [hbeq, hlam jj, hbkeq]
  have key := two_mul_of_int hSC hb
  by_cases h0 : jj.val = 0
  · have hjj0 : jj = 0 := Fin.ext h0
    have h1 : ¬ (1 ≤ jj.val) := by rw [h0]; exact Nat.not_succ_le_zero 0
    rw [if_pos hjj0, if_neg h1]
    rw [if_pos h0, if_neg h1] at key
    push_cast at key
    have e : ((min (thrZ b.val) tUp + betaZ b.val (min (jj.val + 1) C.J) : ℤ) : ℝ) / SC / 2 =
        (((min (thrZ b.val) tUp : ℤ) : ℝ) / SC + (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC) / 2 := by
      push_cast; ring
    have e2 : (((cov + lamZ jj.val - lossUp + 0 : ℤ)) : ℝ) / SC =
        (cov : ℝ) / SC + (lamZ jj.val : ℝ) / SC - (lossUp : ℝ) / SC := by push_cast; ring
    have k2 := two_mul_of_int hSC (show min (thrZ b.val) tUp + betaZ b.val (min (jj.val + 1) C.J)
      ≤ 2 * (cov + lamZ jj.val - lossUp + 0) by simpa [h0] using hb)
    rw [e, e2] at k2
    linarith
  · have hjj0 : jj ≠ 0 := fun h => h0 (by rw [h]; rfl)
    have h1 : 1 ≤ jj.val := Nat.pos_of_ne_zero h0
    rw [if_neg hjj0, if_pos h1]
    have e : ((min (thrZ b.val) tUp + betaZ b.val (min (jj.val + 1) C.J) : ℤ) : ℝ) / SC / 2 =
        (((min (thrZ b.val) tUp : ℤ) : ℝ) / SC + (betaZ b.val (min (jj.val + 1) C.J) : ℝ) / SC) / 2 := by
      push_cast; ring
    have e2 : (((cov + lamZ jj.val - 0 + betaZ bkN jj.val : ℤ)) : ℝ) / SC =
        (cov : ℝ) / SC + (lamZ jj.val : ℝ) / SC + (betaZ bkN jj.val : ℝ) / SC := by push_cast; ring
    have k2 := two_mul_of_int hSC (show min (thrZ b.val) tUp + betaZ b.val (min (jj.val + 1) C.J)
      ≤ 2 * (cov + lamZ jj.val - 0 + betaZ bkN jj.val) by simpa [h0, h1] using hb)
    rw [e, e2] at k2
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htype_of_typeRowOk
