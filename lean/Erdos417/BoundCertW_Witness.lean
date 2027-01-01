import Erdos417.BoundCertW_Gen

/-!
# `limsup V/V' < 6/5` from witness tables (helper EV-9D9, round 3, 25 Dec 2026)

`limsup_lt_6_5_witness`: the layered-certificate bound where
* every listed type is a tracked image with a DATA bucket `bk g`, checked against a witness
  upper bound `1 − g/aI g ≤ thr (bk g)` (needs only `0 < mS g ≤ aI g`);
* `lossB d` and `l2 d` in the type checks are replaced by `1 − d/a d` and `1 − 2d/a2 d`
  (needs only `0 < mS d ≤ a d`, `0 < mS (2d) ≤ a2 d`);
* the pull-back target indicator is any predicate `PT` containing the true one;
* the final arithmetic is `LPu + T15_up < 1/6` for a free dual objective bound `LPu`.
A witness `n` (`0 < n`, `S`-composed, `φ(n) = d`, `n ≤ a`) gives `0 < mS d ≤ a`
(`mS_pos_le_of_wit`); an exact value `mS d = m`, `0 < m` gives it with `a = m` (`mS_pos_le_of_eq`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Erdos417.BC

lemma mS_pos_le_of_wit {S : Set ℕ} {d n a : ℕ} (hn : 0 < n) (hS : PrimesIn S n)
    (hφ : n.totient = d) (hle : n ≤ a) : 0 < mS S d ∧ mS S d ≤ a := by
  have h := mS_spec ⟨n, hn, hS, hφ⟩
  exact ⟨h.1, (h.2.2.2 n hn hS hφ).trans hle⟩

lemma mS_pos_le_of_eq {S : Set ℕ} {d m : ℕ} (h : mS S d = m) (hm : 0 < m) :
    0 < mS S d ∧ mS S d ≤ m := ⟨h ▸ hm, h.le⟩

/-- `lossB` from a witness upper bound on `mS` -/
lemma lossB_le_wit {S : Set ℕ} {d a : ℕ} (h : 0 < mS S d ∧ mS S d ≤ a) :
    lossB S d ≤ 1 - (d : ℝ) / a := by
  unfold lossB
  have := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d)
    (by exact_mod_cast h.1 : (0 : ℝ) < mS S d) (by exact_mod_cast h.2 : ((mS S d : ℕ) : ℝ) ≤ a)
  linarith

/-- `l2` from a witness upper bound on `mS (2d)` -/
lemma l2_le_wit {S : Set ℕ} {d a : ℕ} (h : 0 < mS S (2 * d) ∧ mS S (2 * d) ≤ a) :
    l2 S d ≤ 1 - (2 * (d : ℝ)) / a := by
  unfold l2
  have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    (by exact_mod_cast h.1 : (0 : ℝ) < mS S (2 * d))
    (by exact_mod_cast h.2 : ((mS S (2 * d) : ℕ) : ℝ) ≤ a)
  linarith

lemma six_fifths_of {x : ℝ} (h : x < 1 / 6) : 0 < 1 - x ∧ 1 / (1 - x) < 6 / 5 := by
  have hp : 0 < 1 - x := by linarith
  refine ⟨hp, ?_⟩
  rw [div_lt_iff₀ hp]
  linarith

namespace CertTable

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

/-- **`limsup V/V' < 6/5` from witness tables.** -/
theorem limsup_lt_6_5_witness (SF : Finset ℕ) (hS : C.S = ↑SF) (hS65 : C.S = S65)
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
    (hbk : ∀ g, 1 - (g.1 : ℝ) / aI g ≤ C.thr (bk g))
    (hβ : ∀ g j, D.beta (Sum.inl g) j = D.beta (Sum.inr (bk g)) j)
    (a a2 : {d // d ∈ C.Ts} → ℕ) (hmS : ∀ d, 0 < mS C.S d.1 ∧ mS C.S d.1 ≤ a d)
    (hmS2 : ∀ d, 0 < mS C.S (2 * d.1) ∧ mS C.S (2 * d.1) ≤ a2 d)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)), ML d ≤ jj.val →
      needB D (jp jj) (1 - (2 * (d.1 : ℝ)) / a2 d) ≤
        covTP D W PT (some d) + D.lam jj - (if jj = 0 then 1 - (d.1 : ℝ) / a d else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (bk ⟨d.1, hIs d.1 d.2⟩)) jj else 0))
    (hsigma : ∀ jj : Fin (C.J + 1),
      needB D (jp jj) 1 ≤
        D.sig + covTP D W PT none + D.lam jj - (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (Sum.inr (Fin.last C.nb)) jj else 0))
    (LPu : ℝ)
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤ LPu)
    (hLPu : LPu + (Erdos417WeakDuality.T15_up : ℝ) < 1 / 6) :
    ∃ L : ℝ, L < 6 / 5 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  have hT : (3 / 2 : ℝ) * TsumRough C.S ≤ (Erdos417WeakDuality.T15_up : ℝ) := by
    rw [hS65]; exact three_halves_TsumRough_S65_le_T15_up
  have hbkL : ∀ g, lossB C.S g.1 ≤ C.thr (bk g) := fun g => (lossB_le_wit (hmSI g)).trans (hbk g)
  have hLB : ∀ d : {d // d ∈ C.Ts}, lossB C.S d.1 ≤ 1 - (d.1 : ℝ) / a d :=
    fun d => lossB_le_wit (hmS d)
  have hL2 : ∀ d : {d // d ∈ C.Ts}, l2 C.S d.1 ≤ 1 - (2 * (d.1 : ℝ)) / a2 d :=
    fun d => l2_le_wit (hmS2 d)
  have h6 := six_fifths_of (x := LPu + (Erdos417WeakDuality.T15_up : ℝ)) hLPu
  rw [← sub_sub] at h6
  exact limsup_lt_gen_jcert3 h2 hlast hthr0 (H.toRowHyp (sig_of_U SF hS hSF M hU)) D _ LPu
    (Erdos417WeakDuality.T15_up : ℝ) (6 / 5) henriksson5_holds (roughBound_lpRough C.S) W hw ML
    hml hkap hpi hsig0
    (fun d jj hj => htype_of_data D W PT hpi hPT hW0 hIs bk hbkL hβ _ _ hLB hL2 d jj
      (htype d jj hj))
    (fun jj => hsigma_of_data D W PT hpi hPT hW0 bk hbkL hβ jj (hsigma jj)) hbase hT h6.1 h6.2

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.mS_pos_le_of_wit
#print axioms OAI.TotientAsymptotic.Erdos417F.mS_pos_le_of_eq
#print axioms OAI.TotientAsymptotic.Erdos417F.lossB_le_wit
#print axioms OAI.TotientAsymptotic.Erdos417F.l2_le_wit
#print axioms OAI.TotientAsymptotic.Erdos417F.six_fifths_of
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_6_5_witness
