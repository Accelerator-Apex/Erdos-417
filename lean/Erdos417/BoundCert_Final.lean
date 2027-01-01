import Erdos417.BoundCert_PullBack
import Erdos417.BoundFinal

/-!
# The 1.1992347 bound for C-3PO's layered certificate structure (EV-9D9, 25 Dec 2026)

`limsup_lt_1_1992347_cert` is `limsup_lt_1_1992347_lp'` with the loose inputs `hB hS hI hrows`
(arbitrary class maps and an arbitrary row matrix) replaced by:
* the certificate maps of `BoundCert_Maps.lean` (dominance proved: `hB_cert`, `hS_cert`, `hI_cert`);
* an explicit row matrix `cMat` / `cB'` built from the row families of `BoundCert_Rows.lean` and
  `BoundCert_PullBack.lean` (all `RowValid` proved: `cRows_valid`), indexed by `CRow`:
  ties (both signs), image flows (both signs), layer masses (both signs), caps, pull-backs,
  forced-zero layers, empty `inl` variables and the sigma row.
The remaining inputs are: per-cap and per-pull-back number-theoretic data about the TRUE `mS`
(`hcapin`, `hpbm`), the sigma row `hsig` (the `U(D)` bound, analytic), `Henriksson5`,
`RoughBound`, and the dual certificate `y` with `hATy`, `hdual`, `hT`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

lemma ar_top {j J : ℕ} (h1 : j < J + 1) (h2 : ¬ j < J) : j = J := by omega

attribute [local instance 2000] Classical.propDecidable

lemma rowValid_zero {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) :
    RowValid X (fun _ => 0) 0 := fun η hη =>
  ⟨1, one_pos, fun _ _ => Filter.Eventually.of_forall fun _ => by simp; linarith⟩

namespace CertTable

variable (C : CertTable)

/-- data of the cap, pull-back and forced-zero rows -/
structure RowData where
  capI : Type
  [capF : Fintype capI]
  capK : capI → ℕ
  capKs : capI → Finset {d // d ∈ C.Ts}
  pbI : Type
  [pbF : Fintype pbI]
  pbd : pbI → {d // d ∈ C.Ts}
  pba : pbI → ℕ
  pbr : pbI → ℕ
  pbw : pbI → C.Kap → ℝ
  mlI : Type
  [mlF : Fintype mlI]
  mld : mlI → {d // d ∈ C.Ts}
  mli : mlI → ℕ
  mlj : mlI → Fin (C.J + 1)
  mlc : mlI → C.Gam

attribute [instance] RowData.capF RowData.pbF RowData.mlF

variable {C} (R : RowData C)

/-- the row index of the certificate LP -/
abbrev CRow := (C.TC ⊕ C.TC) ⊕ ((C.Gam × Fin (C.J + 1)) ⊕ (C.Gam × Fin (C.J + 1))) ⊕
  (Fin (C.J + 1) ⊕ Fin (C.J + 1)) ⊕ R.capI ⊕ R.pbI ⊕ R.mlI ⊕ (C.TC × Fin (C.J + 1)) ⊕ Unit

noncomputable def layMass (j : Fin (C.J + 1)) : ℝ :=
  if j.val < C.J then 1 / 2 ^ (j.val + 1) else 1 / 2 ^ C.J

/-- the row matrix -/
noncomputable def cMat : CRow R → C.Kap → ℝ
  | Sum.inl (Sum.inl s) => fun j => (if j ∈ ({Sum.inl (s, 0)} : Finset C.Kap) then (1 : ℝ) else 0) -
      (if j ∈ C.srcF (fun i _ => i = (s, 0)) then (fun _ => (1 : ℝ)) j / ((1 : ℕ) : ℝ) else 0)
  | Sum.inl (Sum.inr s) => fun j =>
      (if j ∈ C.srcF (fun i _ => i = (s, 0)) then 1 / ((1 : ℕ) : ℝ) else 0) -
      (if j ∈ ({Sum.inl (s, 0)} : Finset C.Kap) then (1 : ℝ) else 0)
  | Sum.inr (Sum.inl (Sum.inl (g, j'))) =>
      if 1 ≤ j'.val then fun j => (if j ∈ C.srcF (C.flowA g j') then (1 : ℝ) else 0) -
        (if j ∈ C.srcF (C.flowB g j') then (fun _ => (1 : ℝ)) j / ((2 : ℕ) : ℝ) else 0)
      else fun _ => 0
  | Sum.inr (Sum.inl (Sum.inr (g, j'))) => fun j =>
      (if j ∈ C.srcF (C.flowB g j') then 1 / ((2 : ℕ) : ℝ) else 0) -
      (if j ∈ C.srcF (C.flowA g j') then (1 : ℝ) else 0)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl jl))) => fun i =>
      if i ∈ C.srcF (fun i _ => i.2 = jl) then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr jl))) => fun i =>
      if i ∈ C.srcF (fun i _ => i.2 = jl) then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => fun j =>
      if j ∈ C.srcF (fun i _ => ∃ d ∈ R.capKs q, i.1 = some d) then (1 : ℝ) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => fun j =>
      (if j ∈ C.srcF (fun i _ => i.1 = some (R.pbd q)) then (1 : ℝ) else 0) -
      (if j ∈ C.srcF (fun i _ => C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) i.1) then
        R.pbw q j / ((R.pba q).totient : ℝ) else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => fun k =>
      if k = Sum.inr ((some (R.mld q), R.mlj q), R.mlc q) then (1 : ℝ) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, j))))))) =>
      if j ≠ 0 then fun i => if i = Sum.inl (s, j) then (1 : ℝ) else 0 else fun _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) => fun j =>
      if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0

/-- the right-hand sides (`U` for the sigma row) -/
noncomputable def cB' (U : ℝ) : CRow R → ℝ
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl jl))) => layMass jl
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr jl))) => -layMass jl
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => 1 / (R.capK q : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) => U
  | _ => 0

/-- the hypotheses that make every row valid -/
structure RowHyp (U : ℝ) : Prop where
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
  sig : RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => i.1 = none) then (1 : ℝ) else 0) U

lemma layer_rows (jl : Fin (C.J + 1)) :
    RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = jl) then 1 else 0) (layMass jl) ∧
      RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = jl) then -1 else 0) (-layMass jl) := by
  unfold layMass
  by_cases h : jl.val < C.J
  · rw [if_pos h]; exact C.row_layer_lt jl h
  · rw [if_neg h]
    have hl : jl = Fin.last C.J := Fin.ext (ar_top jl.isLt h)
    subst hl
    exact C.row_layer_top

/-- **Every row of the certificate LP is valid.** -/
theorem cRows_valid {U : ℝ} (H : RowHyp R U) : ∀ r, RowValid C.X (cMat R r) (cB' R U r) := by
  rintro ((s | s) | ((⟨g, j'⟩ | ⟨g, j'⟩) | (jl | jl) | q | q | q | ⟨s, j⟩ | _))
  · exact C.row_tie_upper H.hJ s
  · exact C.row_tie_lower H.hJ s
  · show RowValid C.X (if 1 ≤ j'.val then _ else _) 0
    by_cases h : 1 ≤ j'.val
    · rw [if_pos h]; exact C.row_flow_upper g j' h
    · rw [if_neg h]; exact rowValid_zero _
  · exact C.row_flow_lower g j'
  · exact (layer_rows jl).1
  · exact (layer_rows jl).2
  · exact C.row_cap (R.capKs q) (H.capk q) (H.capin q)
  · exact C.row_pullback (R.pbd q) (H.pbm q) (H.pbc q) (H.pbpos q) (R.pbw q) (H.pbw q)
  · exact C.row_minlayer_empty (R.mld q) (H.mlin q) (H.mliJ q) (R.mlj q) (H.mlj q) (R.mlc q)
  · show RowValid C.X (if j ≠ 0 then _ else _) 0
    by_cases h : j ≠ 0
    · rw [if_pos h]; exact C.row_inl_empty s j h
    · rw [if_neg h]; exact rowValid_zero _
  · exact H.sig

/-- **The 1.1992347 bound for the layered certificate.** The maps, the dominance and the
validity of every row are proved; the inputs are the row data hypotheses `H` (number theory on
the true `mS` for caps, pull-backs and forced layers, and the sigma `U(D)` row), the last bucket
threshold `≥ 1`, nonnegative thresholds, `2 ∈ S`, `Henriksson5`, `RoughBound`, and the dual
certificate (`hy`, `hATy`, `hdual`, `hT`). -/
theorem limsup_lt_1_1992347_cert (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (y : CRow R → ℝ) (T15 : ℝ)
    (h5 : Henriksson5) (hrough : RoughBound (lpRough C.S) T15)
    (hy : ∀ i, 0 ≤ y i)
    (hATy : ∀ j, lpCoef C.cB C.cS C.cI j / lpK j ≤ ∑ i, cMat R i j * y i)
    (hdual : ∑ i, cB' R U i * y i ≤ (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L :=
  limsup_lt_1_1992347_lp' C.S h2 C.cls0 C.src C.img C.cB C.cS C.cI C.cB_nonneg C.cS_nonneg
    (C.cI_nonneg hthr0) C.hB_cert C.hS_cert (C.hI_cert hlast) (cMat R) (cB' R U) y T15
    (cRows_valid R H) h5 hrough hy hATy hdual hT

end CertTable

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.cRows_valid
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_cert
