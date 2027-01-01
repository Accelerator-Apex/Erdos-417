import Erdos417.BoundCertW_ImgG

/-!
# `hcov`: the integer coverage of a type row is at most `covTP` (helper EV-9D9, round 5, 26 Dec 2026)

`covTP D W PT (some d)` = (caps containing `d`) `∑ κ_q` + (pull-back rows on `d`) `∑ π_q`
− (pull-back rows whose target set `PT` holds at `d`) `∑ W/φ(a₁) π_q`.

* `covTP_ge_parts`: any set `Q` of caps that contain `d` (κ ≥ 0), any set `Qp` of pull-back rows
  with `pbd q = d` (π ≥ 0), and a cover of the target rows by prime buckets `rowsP p` (`p ∈ Pd`) and
  a target bucket `rowsT` with charges `c q ≥ W/φ(a₁) π_q` give a lower bound.
  Nothing need be complete except the cover of the target rows: dropping caps or plus rows only
  lowers the bound.
* `hcov_of_int`: the same at scale `SC` with integer data (what a per-row kernel check computes).
* `PTmix`, `hPT_mix`: a data target predicate (exact for types with a known `m_S`, pessimistic
  `(p - 1) ∣ s` otherwise) that contains `pbTarget`; `PTmix_some`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

lemma covTP_some_eq (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (d : {d // d ∈ C.Ts}) :
    covTP D W PT (some d) =
      ∑ q ∈ Finset.univ.filter (fun q => d ∈ R.capKs q), D.kap q +
      ∑ q ∈ Finset.univ.filter (fun q => R.pbd q = d), D.pi q -
      ∑ q ∈ Finset.univ.filter (fun q => PT q (some d)),
        W q (some d) / ((R.pba q).totient : ℝ) * D.pi q := by
  unfold covTP
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [add_sub_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : d ∈ R.capKs q
    · rw [if_pos ⟨d, h, rfl⟩, if_pos h, one_mul]
    · have h' : ¬ ∃ d' ∈ R.capKs q, (some d : C.TC) = some d' := by
        rintro ⟨d', hd', he⟩; exact h (Option.some_injective _ he ▸ hd')
      rw [if_neg h', if_neg h, zero_mul]
  · congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : R.pbd q = d
      · rw [if_pos (show (some d : C.TC) = some (R.pbd q) by rw [h1]), if_pos h1, one_mul]
      · rw [if_neg (show ¬ (some d : C.TC) = some (R.pbd q) by
          intro he; exact h1 (Option.some_injective _ he).symm), if_neg h1, zero_mul]
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h2 : PT q (some d)
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, zero_mul]

/-- **`covTP` from parts.** -/
theorem covTP_ge_parts (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (d : {d // d ∈ C.Ts})
    (Q : Finset R.capI) (hQ : ∀ q ∈ Q, d ∈ R.capKs q)
    (Qp : Finset R.pbI) (hQp : ∀ q ∈ Qp, R.pbd q = d)
    (c : R.pbI → ℝ) (hc0 : ∀ q, 0 ≤ c q)
    (hc : ∀ q, PT q (some d) → W q (some d) / ((R.pba q).totient : ℝ) * D.pi q ≤ c q)
    {ι : Type} (Pd : Finset ι) (rowsP : ι → Finset R.pbI) (rowsT : Finset R.pbI)
    (hcover : ∀ q, PT q (some d) → (∃ p ∈ Pd, q ∈ rowsP p) ∨ q ∈ rowsT) :
    ∑ q ∈ Q, D.kap q + ∑ q ∈ Qp, D.pi q -
        (∑ p ∈ Pd, ∑ q ∈ rowsP p, c q + ∑ q ∈ rowsT, c q) ≤ covTP D W PT (some d) := by
  rw [covTP_some_eq]
  have h1 : ∑ q ∈ Q, D.kap q ≤ ∑ q ∈ Finset.univ.filter (fun q => d ∈ R.capKs q), D.kap q :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ q hq⟩) (fun q _ _ => hkap q)
  have h2 : ∑ q ∈ Qp, D.pi q ≤ ∑ q ∈ Finset.univ.filter (fun q => R.pbd q = d), D.pi q :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQp q hq⟩) (fun q _ _ => hpi q)
  have h3 : ∑ q ∈ Finset.univ.filter (fun q => PT q (some d)),
        W q (some d) / ((R.pba q).totient : ℝ) * D.pi q ≤
      ∑ q ∈ Finset.univ.filter (fun q => PT q (some d)), c q :=
    Finset.sum_le_sum fun q hq => hc q (Finset.mem_filter.mp hq).2
  have hg0 : ∀ q, 0 ≤ ∑ p ∈ Pd, (if q ∈ rowsP p then c q else 0) +
      (if q ∈ rowsT then c q else 0) := fun q =>
    add_nonneg (Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hc0 q])
      (by split_ifs <;> simp [hc0 q])
  have h4 : ∑ q ∈ Finset.univ.filter (fun q => PT q (some d)), c q ≤
      ∑ q, (∑ p ∈ Pd, (if q ∈ rowsP p then c q else 0) + (if q ∈ rowsT then c q else 0)) := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hg0 q)
    rcases hcover q (Finset.mem_filter.mp hq).2 with ⟨p, hp, hq'⟩ | h
    · have hs : (if q ∈ rowsP p then c q else 0) ≤ ∑ p ∈ Pd, (if q ∈ rowsP p then c q else 0) :=
        Finset.single_le_sum (f := fun p => if q ∈ rowsP p then c q else 0)
          (fun p _ => by split_ifs <;> simp [hc0 q]) hp
      rw [if_pos hq'] at hs
      have : 0 ≤ (if q ∈ rowsT then c q else 0) := by split_ifs <;> simp [hc0 q]
      linarith
    · have : 0 ≤ ∑ p ∈ Pd, (if q ∈ rowsP p then c q else 0) :=
        Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hc0 q]
      rw [if_pos h]; linarith
  have h5 : ∑ q, (∑ p ∈ Pd, (if q ∈ rowsP p then c q else 0) + (if q ∈ rowsT then c q else 0)) =
      ∑ p ∈ Pd, ∑ q ∈ rowsP p, c q + ∑ q ∈ rowsT, c q := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]; congr 1; ext q; simp
    · rw [← Finset.sum_filter]; congr 1; ext q; simp
  linarith

/-- **`hcov` with integer data at scale `SC`.** `kZ q / SC ≤ κ_q`, `pZ q / SC ≤ π_q`,
`W/φ(a₁) π_q ≤ cZ q / SC` on the target rows, `cZ ≥ 0`; `cov` at most the integer combination. -/
theorem hcov_of_int (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (PT : R.pbI → C.TC → Prop)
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
    (cov : ℤ)
    (hint : cov ≤ ∑ q ∈ Q, kZ q + ∑ q ∈ Qp, pZ q -
        (∑ p ∈ Pd, ∑ q ∈ rowsP p, cZ q + ∑ q ∈ rowsT, cZ q)) :
    (cov : ℝ) / SC ≤ covTP D W PT (some d) := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have key := covTP_ge_parts D W PT hkap hpi d Q hQ Qp hQp (fun q => (cZ q : ℝ) / SC)
    (fun q => div_nonneg (by exact_mod_cast hcZ0 q) hS.le) hcZ Pd rowsP rowsT hcover
  have e1 : ∑ q ∈ Q, (kZ q : ℝ) / SC ≤ ∑ q ∈ Q, D.kap q := Finset.sum_le_sum fun q _ => hkZ q
  have e2 : ∑ q ∈ Qp, (pZ q : ℝ) / SC ≤ ∑ q ∈ Qp, D.pi q := Finset.sum_le_sum fun q _ => hpZ q
  have hint' : (cov : ℝ) ≤ ∑ q ∈ Q, (kZ q : ℝ) + ∑ q ∈ Qp, (pZ q : ℝ) -
      (∑ p ∈ Pd, ∑ q ∈ rowsP p, (cZ q : ℝ) + ∑ q ∈ rowsT, (cZ q : ℝ)) := by exact_mod_cast hint
  have e3 : (cov : ℝ) / SC ≤ ∑ q ∈ Q, (kZ q : ℝ) / SC + ∑ q ∈ Qp, (pZ q : ℝ) / SC -
      (∑ p ∈ Pd, ∑ q ∈ rowsP p, (cZ q : ℝ) / SC + ∑ q ∈ rowsT, (cZ q : ℝ) / SC) := by
    simp only [← Finset.sum_div]
    rw [← add_div, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hint' hS.le
  linarith

/-- the charge bound `W/φ(a₁) π ≤ ⌈π_Z/φ(a₁)⌉ / SC` with `W = 1` and `π = πZ / SC` -/
lemma charge_le {SC : ℕ} (hSC : 0 < SC) {piZ : ℤ} {ph : ℕ} (hph : 0 < ph) {cZ : ℤ}
    (h : piZ ≤ cZ * ph) :
    (1 : ℝ) / (ph : ℝ) * ((piZ : ℝ) / SC) ≤ (cZ : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hp : (0 : ℝ) < ph := by exact_mod_cast hph
  have h' : (piZ : ℝ) ≤ (cZ : ℝ) * ph := by exact_mod_cast h
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (mul_pos hp hS) hS]
  nlinarith

lemma totient_mS_of_pos {S : Set ℕ} {s : ℕ} (h : 0 < mS S s) : (mS S s).totient = s := by
  by_cases he : ∃ n, 0 < n ∧ PrimesIn S n ∧ n.totient = s
  · exact (mS_spec he).2.2.1
  · unfold mS at h; simp [he] at h

lemma sub_one_dvd_of_dvd_mS {S : Set ℕ} {s p : ℕ} (h : 0 < mS S s) (hp : p.Prime)
    (hd : p ∣ mS S s) : p - 1 ∣ s := by
  have := Nat.totient_dvd_of_dvd hd
  rwa [Nat.totient_prime hp, totient_mS_of_pos h] at this

/-- the data target predicate: exact on types with a known `m_S` (`Xm s = some m`), pessimistic
`(p - 1) ∣ s` otherwise; `none` is always a target -/
def PTmix (Xm : ℕ → Option ℕ) (q : R.pbI) : C.TC → Prop
  | none => True
  | some s => match Xm s.1 with
    | some m => (m = R.pbr q ∧ (R.pba q).totient * s.1 = (R.pbd q).1) ∨
        ∃ p, p.Prime ∧ p ∣ R.pba q ∧ p ∣ m
    | none => ((R.pba q).totient * s.1 = (R.pbd q).1) ∨
        ∃ p, p.Prime ∧ p ∣ R.pba q ∧ p - 1 ∣ s.1

theorem hPT_mix (Xm : ℕ → Option ℕ) (hX : ∀ s m, Xm s = some m → mS C.S s = m)
    (hpos : ∀ s ∈ C.Ts, 0 < mS C.S s) :
    ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PTmix (R := R) Xm q s := by
  intro q s h
  rcases s with _ | s
  · trivial
  · simp only [pbTarget] at h
    simp only [PTmix]
    cases hm : Xm s.1 with
    | some m =>
      have e := hX s.1 m hm
      rw [e] at h; exact h
    | none =>
      rcases h with ⟨_, h2⟩ | ⟨p, hp, h1, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨p, hp, h1, sub_one_dvd_of_dvd_mS (hpos s.1 s.2) hp h2⟩

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.covTP_ge_parts
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hcov_of_int
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.charge_le
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hPT_mix
