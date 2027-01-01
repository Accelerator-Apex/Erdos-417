import Erdos417.BoundCertW_ChkSound
import Erdos417.BoundCertW_WitnessG

/-!
# Integer checker soundness for the class-by-class `htype` of `limsup_lt_6_5_witnessG`
(helper EV-9D9, round 4, 26 Dec 2026)

Integer classes `c ≤ nc`: buckets are `c = b ≤ nb`, genuine images `g ∈ G` sit at `ι g ≤ nc`
(cost `thrZ (ι g) ≥ SC (1 - g/aI g)`, dual `betaZ (ι g)`). The row's own dual index `bkN` must
carry `β(imgOf (some d))`. Then `typeRowOk SC J nc ... = true` gives both parts of `htype`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

lemma cls_bound {SC : ℕ} (hSC : 0 < SC) {cost T beta : ℝ} {thrZc tUp betaZc Rz : ℤ}
    (hcost : cost ≤ (thrZc : ℝ) / SC) (hT : T ≤ (tUp : ℝ) / SC) (hbeta : beta = (betaZc : ℝ) / SC)
    (hint : min thrZc tUp + betaZc ≤ 2 * Rz) : (min cost T + beta) / 2 ≤ (Rz : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hm : min cost T ≤ ((min thrZc tUp : ℤ) : ℝ) / SC := by
    rw [Int.cast_min, ← min_div_div_right hS.le]; exact min_le_min hcost hT
  have k := two_mul_of_int hSC hint
  have e : ((min thrZc tUp + betaZc : ℤ) : ℝ) / SC / 2 =
      (((min thrZc tUp : ℤ) : ℝ) / SC + (betaZc : ℝ) / SC) / 2 := by push_cast; ring
  rw [e] at k
  rw [hbeta]; linarith

theorem htypeG_of_typeRowOk (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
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
    (d : {d // d ∈ C.Ts}) (a a2 bkN ML : ℕ) (lossUp tUp cov : ℤ)
    (hrowβ : ∀ jj : Fin (C.J + 1), D.beta (C.imgOf (some d)) jj = (betaZ bkN jj.val : ℝ) / SC)
    (hcov : (cov : ℝ) / SC ≤ covTP D W PT (some d))
    (hok : Erdos417Chk.typeRowOk SC C.J nc lamZ betaZ thrZ d.1 a a2 bkN ML lossUp tUp cov = true) :
    0 < a ∧ 0 < a2 ∧ ∀ jj : Fin (C.J + 1), ML ≤ jj.val →
      (∀ b, (min (C.thr b) (1 - (2 * (d.1 : ℝ)) / a2) + D.beta (Sum.inr b) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) ∧
      (∀ g, G g → (min (1 - (g.1 : ℝ) / aI g) (1 - (2 * (d.1 : ℝ)) / a2) +
          D.beta (Sum.inl g) (jp jj)) / 2 ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0)) := by
  simp only [Erdos417Chk.typeRowOk, Erdos417Chk.layerOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨ha, ha2⟩, hl⟩, ht⟩, hj⟩ := hok
  refine ⟨ha, ha2, fun jj hML => ?_⟩
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have ht' : 1 - (2 * (d.1 : ℝ)) / a2 ≤ (tUp : ℝ) / SC := by
    have := one_sub_div_le (d := 2 * d.1) hSC ha2 (by push_cast; exact ht)
    push_cast at this; exact this
  have hl' : 1 - (d.1 : ℝ) / a ≤ (lossUp : ℝ) / SC := one_sub_div_le hSC ha hl
  have hall : ∀ c, c < nc + 1 → min (thrZ c) tUp + betaZ c (min (jj.val + 1) C.J) ≤
      2 * (cov + lamZ jj.val - (if jj.val = 0 then lossUp else 0) +
        (if 1 ≤ jj.val then betaZ bkN jj.val else 0)) := by
    rcases hj jj.val jj.isLt with hlt | h
    · exact absurd hlt (Nat.not_lt.mpr hML)
    · exact fun c hc => by convert h c hc
  -- the real right side dominates the integer one
  have hR : ((cov + lamZ jj.val - (if jj.val = 0 then lossUp else 0) +
        (if 1 ≤ jj.val then betaZ bkN jj.val else 0) : ℤ) : ℝ) / SC ≤
      covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a else 0) +
        (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0) := by
    rw [hlam jj, hrowβ jj]
    by_cases h0 : jj.val = 0
    · have hjj0 : jj = 0 := Fin.ext h0
      have h1 : ¬ (1 ≤ jj.val) := by rw [h0]; exact Nat.not_succ_le_zero 0
      rw [if_pos hjj0, if_neg h1, if_pos h0, if_neg h1]
      have e : ((cov + lamZ jj.val - lossUp + 0 : ℤ) : ℝ) / SC =
          (cov : ℝ) / SC + (lamZ jj.val : ℝ) / SC - (lossUp : ℝ) / SC := by push_cast; ring
      rw [e]; linarith
    · have hjj0 : jj ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have h1 : 1 ≤ jj.val := Nat.pos_of_ne_zero h0
      rw [if_neg hjj0, if_pos h1, if_neg h0, if_pos h1]
      have e : ((cov + lamZ jj.val - 0 + betaZ bkN jj.val : ℤ) : ℝ) / SC =
          (cov : ℝ) / SC + (lamZ jj.val : ℝ) / SC + (betaZ bkN jj.val : ℝ) / SC := by
        push_cast; ring
      rw [e]; linarith
  refine ⟨fun b => ?_, fun g hg => ?_⟩
  · have := cls_bound hSC (hthr b) ht' (hbeta b (jp jj))
      (hall b.val (Nat.lt_succ_of_le ((Nat.le_of_lt_succ b.isLt).trans hnb)))
    linarith
  · have := cls_bound hSC (hcostI g hg) ht' (hbetaI g hg (jp jj))
      (hall (ι g) (Nat.lt_succ_of_le (hι g hg)))
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.cls_bound
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.htypeG_of_typeRowOk
