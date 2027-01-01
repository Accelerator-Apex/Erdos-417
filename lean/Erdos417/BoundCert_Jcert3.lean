import Erdos417.BoundCert_Dual

/-!
# jcert3's exact check shape (EV-9D9, round 2, 25 Dec 2026)

`limsup_lt_1_1992347_jcert3` restates `limsup_lt_1_1992347_table` with
* `need_{j'}(t) = max_c (min(cost_c, t) + β_{c,j'}) / 2` (a `Finset.sup'` over all classes),
* a minimum layer `ML d` per listed type (forced zeros below it, checks from it up),
* pull-back multiplicities `W q s` that depend on the type only, and
* `coverage(s) = Σ_{q : s ∈ K_q} κ_q + Pi(s)` per type (`covT`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

attribute [local instance 2000] Classical.propDecidable

namespace CertTable

variable {C : CertTable} {R : RowData C}

instance gamNonempty : Nonempty C.Gam := ⟨Sum.inr 0⟩

/-- jcert3's `need_{j'}(t)` -/
noncomputable def need (D : NamedDual R) (j' : Fin (C.J + 1)) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c : C.Gam => (min (C.cI c) t + D.beta c j') / 2)

lemma le_need (D : NamedDual R) (j' : Fin (C.J + 1)) (t : ℝ) (c : C.Gam) :
    (min (C.cI c) t + D.beta c j') / 2 ≤ need D j' t :=
  Finset.le_sup' (fun c : C.Gam => (min (C.cI c) t + D.beta c j') / 2) (Finset.mem_univ c)

/-- per-type coverage `Σ_{k ∈ K(s)} κ_k + Pi(s)`, with type-only pull-back multiplicities `W` -/
noncomputable def covT (D : NamedDual R) (W : R.pbI → C.TC → ℝ) (s : C.TC) : ℝ :=
  ∑ q, (if ∃ d ∈ R.capKs q, s = some d then (1 : ℝ) else 0) * D.kap q +
  ∑ q, ((if s = some (R.pbd q) then (1 : ℝ) else 0) -
      if C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s then
        W q s / ((R.pba q).totient : ℝ) else 0) * D.pi q

lemma covOf_eq (D : NamedDual R) (W : R.pbI → C.TC → ℝ)
    (hw : ∀ q s jj c, R.pbw q (Sum.inr ((s, jj), c)) = W q s) (s : C.TC) (jj : Fin (C.J + 1))
    (c : C.Gam) : covOf D s (Sum.inr ((s, jj), c)) = covT D W s := by
  simp only [covOf, covT, hw]

/-- **The 1.1992347 bound in jcert3's exact check shape.** Numeric inputs:
* `htype`: for each listed type `d` and layer `jj ≥ ML d`:
  `need_{min(jj+1,J)}(l2_d) ≤ coverage(d) + λ_jj − [jj = 0] lossB_d + [jj ≥ 1] β_{c(d), jj}`;
* `hsigma`: for each layer `jj`:
  `need_{min(jj+1,J)}(1) ≤ σ + Pi(σ) + λ_jj − [jj = 0] + [jj ≥ 1] β_{last bucket, jj}`;
* `hbase`: `Σ_j λ_j ν(layer j) + Σ_q κ_q / k_q + U σ ≤ LP_up` (patches are caps `q`);
* `hT`: `T15 ≤ T15_up`; and `κ, π, σ ≥ 0`.
Structural inputs: `RowHyp`, forced-zero rows for every `(d, jj, c)` with `jj < ML d` (`hml`),
type-only pull-back weights (`hw`), `2 ∈ S`, thresholds, `Henriksson5`, `RoughBound`. -/
theorem limsup_lt_1_1992347_jcert3 (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (D : NamedDual R) (T15 : ℝ)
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
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  refine limsup_lt_1_1992347_table h2 hlast hthr0 H D T15 h5 hrough hkap hpi hsig0 ?_ ?_ hbase hT
  · intro d jj c
    by_cases hj : jj.val < ML d
    · exact Or.inl (hml d jj c hj)
    · right
      have h1 := htype d jj (not_lt.mp hj)
      have h3 := le_need D (jp jj) (l2 C.S d.1) c
      rw [covOf_eq D W hw, min_comm]
      linarith
  · intro jj c
    have h1 := hsigma jj
    have h3 := le_need D (jp jj) 1 c
    rw [covOf_eq D W hw, min_comm]
    linarith

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_jcert3
