import Erdos417.BoundCert_Final

/-!
# Named duals for the layered certificate (EV-9D9, round 2, 25 Dec 2026)

The dual vector `y` of `limsup_lt_1_1992347_cert` is built from jcert3's named duals
(`λ_j` layers, `β_{c,j'}` image/bucket flows, `κ_q` caps, `π_q` pull-backs, `σ` sigma),
with the tie rows set to `costB`, the empty-`inl` rows set to `costB`, and the forced-zero rows
set to whatever the variable needs. `hATy` is reduced to per-(type, layer, class) inequalities.
-/

namespace OAI.TotientAsymptotic.Erdos417F

lemma ar_jp_pos {j J : ℕ} (hJ : 1 ≤ J) : 1 ≤ min (j + 1) J := by omega
lemma ar_jp_lt {j J : ℕ} : min (j + 1) J < J + 1 := by omega

attribute [local instance 2000] Classical.propDecidable

namespace CertTable

variable {C : CertTable}

lemma inr_mem_srcF (P : C.Iota → C.Gam → Prop) (p : C.Iota × C.Gam) :
    (Sum.inr p : C.Kap) ∈ C.srcF P ↔ P p.1 p.2 := by
  simp [srcF]

lemma inl_not_mem_srcF (P : C.Iota → C.Gam → Prop) (i : C.Iota) :
    (Sum.inl i : C.Kap) ∉ C.srcF P := by
  simp [srcF]


lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

variable (R : RowData C)

/-- jcert3's named duals -/
structure NamedDual where
  lam : Fin (C.J + 1) → ℝ
  beta : C.Gam → Fin (C.J + 1) → ℝ
  kap : R.capI → ℝ
  pi : R.pbI → ℝ
  sig : ℝ

variable {R}

/-- the dual vector built from named duals and forced-zero multipliers `mu` -/
noncomputable def yOf (D : NamedDual R) (mu : R.mlI → ℝ) : CRow R → ℝ
  | Sum.inl (Sum.inl s) => C.costB s
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl (Sum.inl (g, j'))) => max (D.beta g j') 0
  | Sum.inr (Sum.inl (Sum.inr (g, j'))) => if 1 ≤ j'.val then max (-D.beta g j') 0 else 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl jl))) => max (D.lam jl) 0
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr jl))) => max (-D.lam jl) 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => D.kap q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => D.pi q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => mu q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, _))))))) => C.costB s
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) => D.sig

/-- the target layer `j' = min(j+1, J)` -/
def jp (jj : Fin (C.J + 1)) : Fin (C.J + 1) := ⟨min (jj.val + 1) C.J, ar_jp_lt⟩

/-- coverage of a variable of type class `s`: caps plus pull-backs (`Pi(s)`) -/
noncomputable def covOf (D : NamedDual R) (s : C.TC) (x : C.Kap) : ℝ :=
  ∑ q, (if ∃ d ∈ R.capKs q, s = some d then (1 : ℝ) else 0) * D.kap q +
  ∑ q, ((if s = some (R.pbd q) then (1 : ℝ) else 0) -
      if C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s then
        R.pbw q x / ((R.pba q).totient : ℝ) else 0) * D.pi q

/-- forced-zero multipliers hitting a variable -/
noncomputable def mlSum (mu : R.mlI → ℝ) (x : C.Kap) : ℝ :=
  ∑ q, (if x = Sum.inr ((some (R.mld q), R.mlj q), R.mlc q) then (1 : ℝ) else 0) * mu q

/-- the named-dual value of a source variable, without forced zeros -/
noncomputable def baseVal (D : NamedDual R) (s : C.TC) (jj : Fin (C.J + 1)) (c : C.Gam) : ℝ :=
  -(if jj = 0 then C.costB s else 0) +
    ((if 1 ≤ jj.val then D.beta (C.imgOf s) jj else 0) - D.beta c (jp jj) / 2) +
    D.lam jj + covOf D s (Sum.inr ((s, jj), c)) + (if s = none then D.sig else 0)

lemma tie_block (s : C.TC) (jj : Fin (C.J + 1)) (c : C.Gam) :
    ∑ x : C.TC, ((if (Sum.inr ((s, jj), c) : C.Kap) = Sum.inl (x, 0) then (1 : ℝ) else 0) -
      if (s, jj) = (x, 0) then 1 / ((1 : ℕ) : ℝ) else 0) * C.costB x =
      -(if jj = 0 then C.costB s else 0) := by
  by_cases h : jj = 0
  · subst h; simp
  · simp [h]

lemma flow_block (hJ : 1 ≤ C.J) (D : NamedDual R) (s : C.TC) (jj : Fin (C.J + 1)) (c : C.Gam) :
    (∑ x : C.Gam × Fin (C.J + 1),
      (if 1 ≤ x.2.val then fun j =>
          (if j ∈ C.srcF (C.flowA x.1 x.2) then (1 : ℝ) else 0) -
            if j ∈ C.srcF (C.flowB x.1 x.2) then 1 / ((2 : ℕ) : ℝ) else 0
        else fun _ => 0) (Sum.inr ((s, jj), c)) * max (D.beta x.1 x.2) 0 +
     ∑ x : C.Gam × Fin (C.J + 1),
      ((if C.flowB x.1 x.2 (s, jj) c then 1 / ((2 : ℕ) : ℝ) else 0) -
          if C.flowA x.1 x.2 (s, jj) c then 1 else 0) *
        if 1 ≤ x.2.val then max (-D.beta x.1 x.2) 0 else 0) =
      (if 1 ≤ jj.val then D.beta (C.imgOf s) jj else 0) - D.beta c (jp jj) / 2 := by
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ x : C.Gam × Fin (C.J + 1),
      (if 1 ≤ x.2.val then fun j =>
          (if j ∈ C.srcF (C.flowA x.1 x.2) then (1 : ℝ) else 0) -
            if j ∈ C.srcF (C.flowB x.1 x.2) then 1 / ((2 : ℕ) : ℝ) else 0
        else fun _ => 0) (Sum.inr ((s, jj), c)) * max (D.beta x.1 x.2) 0 +
      ((if C.flowB x.1 x.2 (s, jj) c then 1 / ((2 : ℕ) : ℝ) else 0) -
          if C.flowA x.1 x.2 (s, jj) c then 1 else 0) *
        (if 1 ≤ x.2.val then max (-D.beta x.1 x.2) 0 else 0) =
      (if (C.imgOf s, jj) = x then (if 1 ≤ jj.val then D.beta (C.imgOf s) jj else 0) else 0) -
      (if (c, jp jj) = x then D.beta c (jp jj) / 2 else 0) := by
    rintro ⟨g, j'⟩
    have hjp : 1 ≤ (jp jj).val := ar_jp_pos hJ
    have hmin : (min (jj.val + 1) C.J = j'.val) ↔ jp jj = j' := (Fin.ext_iff (a := jp jj) (b := j')).symm
    by_cases h1 : 1 ≤ j'.val
    · simp only [h1, if_true, flowA, flowB, inr_mem_srcF, hmin]
      by_cases hA : jj = j' ∧ C.imgOf s = g
      · obtain ⟨rfl, rfl⟩ := hA
        have hm := max_sub_max_neg (D.beta (C.imgOf s) jj)
        by_cases hB : jp jj = jj ∧ c = C.imgOf s
        · obtain ⟨hB1, rfl⟩ := hB
          rw [hB1]; simp [h1]; linarith
        · have hB' : ¬ (c = C.imgOf s ∧ jp jj = jj) := fun ⟨a, b⟩ => hB ⟨b, a⟩
          simp [h1, hB, hB']; linarith
      · have hA' : ¬ (C.imgOf s = g ∧ jj = j') := fun ⟨a, b⟩ => hA ⟨b, a⟩
        by_cases hB : jp jj = j' ∧ c = g
        · obtain ⟨rfl, rfl⟩ := hB
          have hm := max_sub_max_neg (D.beta c (jp jj))
          simp [hA, hA']; linarith
        · have hB' : ¬ (c = g ∧ jp jj = j') := fun ⟨a, b⟩ => hB ⟨b, a⟩
          simp [hA, hA', hB, hB']
    · simp only [h1, if_false, flowA, flowB, hmin]
      have h3 : ¬ ((C.imgOf s, jj) = (g, j') ∧ 1 ≤ jj.val) := fun ⟨e, e3⟩ => by
        rw [Prod.mk.injEq] at e; exact h1 (e.2 ▸ e3)
      have h4 : ¬ ((c, jp jj) = (g, j')) := fun e => by
        rw [Prod.mk.injEq] at e; exact h1 (e.2 ▸ hjp)
      by_cases h5 : (C.imgOf s, jj) = (g, j')
      · rw [if_pos h5, if_neg (fun h => h3 ⟨h5, h⟩), if_neg h4]; simp
      · rw [if_neg h5, if_neg h4]; simp
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq]
  simp

lemma layer_block (D : NamedDual R) (jj : Fin (C.J + 1)) :
    ∑ x : Fin (C.J + 1), (if jj = x then (1 : ℝ) else 0) * max (D.lam x) 0 +
      ∑ x : Fin (C.J + 1), (if jj = x then (-1 : ℝ) else 0) * max (-D.lam x) 0 = D.lam jj := by
  rw [← Finset.sum_add_distrib]
  have : ∀ x : Fin (C.J + 1), (if jj = x then (1 : ℝ) else 0) * max (D.lam x) 0 +
      (if jj = x then (-1 : ℝ) else 0) * max (-D.lam x) 0 = if jj = x then D.lam x else 0 := by
    intro x
    split_ifs
    · have := max_sub_max_neg (D.lam x); linarith
    · ring
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_ite_eq]
  simp

lemma inl_block (s : C.TC) (jj : Fin (C.J + 1)) (c : C.Gam) :
    ∑ x : C.TC × Fin (C.J + 1),
      (if x.2 ≠ 0 then fun i => if i = (Sum.inl (x.1, x.2) : C.Kap) then (1 : ℝ) else 0
        else fun _ => 0) (Sum.inr ((s, jj), c)) * C.costB x.1 = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  split_ifs <;> simp

/-- **the dual sum at a source variable** -/
theorem sum_inr (hJ : 1 ≤ C.J) (D : NamedDual R) (mu : R.mlI → ℝ) (s : C.TC)
    (jj : Fin (C.J + 1)) (c : C.Gam) :
    ∑ r, cMat R r (Sum.inr ((s, jj), c)) * yOf D mu r =
      baseVal D s jj c + mlSum mu (Sum.inr ((s, jj), c)) := by
  simp only [Fintype.sum_sum_type, cMat, yOf, inr_mem_srcF, Finset.mem_singleton]
  rw [tie_block, flow_block hJ, layer_block, inl_block]
  simp only [mul_zero, Finset.sum_const_zero, add_zero, baseVal, covOf, mlSum]
  simp
  ring

lemma inl_tie (s : C.TC) (jj : Fin (C.J + 1)) :
    ∑ x : C.TC, (if (s, jj) = (x, 0) then (1 : ℝ) else 0) * C.costB x +
      ∑ x : C.TC × Fin (C.J + 1),
        (if ¬ x.2 = 0 then if (s, jj) = (x.1, x.2) then (1 : ℝ) else 0 else 0) * C.costB x.1 =
      C.costB s := by
  by_cases h : jj = 0
  · subst h
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (C.TC × Fin (C.J + 1)))) (fun x _ => by
      by_cases h2 : x.2 = 0
      · simp [h2]
      · have : ¬ (s, (0 : Fin (C.J + 1))) = (x.1, x.2) := fun e => h2 (congrArg Prod.snd e).symm
        simp [this])]
    simp
  · rw [Finset.sum_eq_zero (fun x _ => by simp [h])]
    rw [Finset.sum_eq_single (s, jj) (fun x _ hx => by
      by_cases h2 : x.2 = 0
      · simp [h2]
      · have : ¬ (s, jj) = (x.1, x.2) := fun e => hx (by rw [e])
        rw [if_pos h2, if_neg this]; simp) (by simp)]
    simp [h]

/-- **the dual sum at an `inl` variable** -/
theorem sum_inl (D : NamedDual R) (mu : R.mlI → ℝ) (s : C.TC) (jj : Fin (C.J + 1)) :
    ∑ r, cMat R r (Sum.inl (s, jj)) * yOf D mu r = C.costB s := by
  simp only [Fintype.sum_sum_type, cMat, yOf, inl_not_mem_srcF, Finset.mem_singleton, ite_apply,
    if_false, sub_zero, zero_sub, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_self,
    Sum.inl.injEq, Sum.inl_ne_inr, mul_zero, ne_eq]
  exact inl_tie s jj

/-- **the dual objective** -/
theorem sum_b (D : NamedDual R) (mu : R.mlI → ℝ) (U : ℝ) :
    ∑ r, cB' R U r * yOf D mu r =
      ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig := by
  simp only [Fintype.sum_sum_type, cB', yOf]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have : ∀ j : Fin (C.J + 1), layMass j * max (D.lam j) 0 + -layMass j * max (-D.lam j) 0 =
      layMass j * D.lam j := by
    intro j; have := max_sub_max_neg (D.lam j)
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, this]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => this j)]
  simp [div_eq_mul_inv, mul_comm, add_assoc]

/-- the forced-zero multipliers: exactly what the forced variable still needs -/
noncomputable def muOf (D : NamedDual R) (q : R.mlI) : ℝ :=
  max 0 (min (C.costS (some (R.mld q))) (C.cI (R.mlc q)) / 2 -
    baseVal D (some (R.mld q)) (R.mlj q) (R.mlc q))

lemma costB_nonneg (s : C.TC) : 0 ≤ C.costB s := by
  rcases s with _ | d
  · simp [costB]
  · exact lossB_nonneg _ _

lemma yOf_nonneg (D : NamedDual R) (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q)
    (hsig : 0 ≤ D.sig) : ∀ r, 0 ≤ yOf D (muOf D) r := by
  rintro ((s | s) | ((⟨g, j'⟩ | ⟨g, j'⟩) | (jl | jl) | q | q | q | ⟨s, j⟩ | _))
  · exact costB_nonneg s
  · exact le_rfl
  · exact le_max_right _ _
  · show 0 ≤ (if 1 ≤ j'.val then max (-D.beta g j') 0 else 0)
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact hkap q
  · exact hpi q
  · exact le_max_left _ _
  · exact costB_nonneg s
  · exact hsig

/-- **`hATy` from per-variable inequalities** (forced variables need none) -/
theorem hATy_of (hJ : 1 ≤ C.J) (D : NamedDual R)
    (hvar : ∀ s jj c, (∃ q, some (R.mld q) = s ∧ R.mlj q = jj ∧ R.mlc q = c) ∨
      min (C.costS s) (C.cI c) / 2 ≤ baseVal D s jj c) :
    ∀ x, lpCoef C.cB C.cS C.cI x / lpK x ≤ ∑ i, cMat R i x * yOf D (muOf D) i := by
  rintro (⟨s, jj⟩ | ⟨⟨s, jj⟩, c⟩)
  · rw [sum_inl]; simp [lpCoef, lpK, cB]
  · rw [sum_inr hJ]
    show min (C.costS s) (C.cI c) / ((2 : ℕ) : ℝ) ≤ _
    have hmu0 : ∀ q, 0 ≤ (if (Sum.inr ((s, jj), c) : C.Kap) =
        Sum.inr ((some (R.mld q), R.mlj q), R.mlc q) then (1 : ℝ) else 0) * muOf D q := by
      intro q; split_ifs
      · rw [one_mul]; exact le_max_left _ _
      · rw [zero_mul]
    have hml0 : 0 ≤ mlSum (muOf D) (Sum.inr ((s, jj), c)) := Finset.sum_nonneg (fun q _ => hmu0 q)
    push_cast
    rcases hvar s jj c with ⟨q, h1, h2, h3⟩ | h
    · have hle := Finset.single_le_sum (fun q _ => hmu0 q) (Finset.mem_univ q)
      subst h1 h2 h3
      rw [if_pos rfl, one_mul] at hle
      have hm : min (C.costS (some (R.mld q))) (C.cI (R.mlc q)) / 2 -
          baseVal D (some (R.mld q)) (R.mlj q) (R.mlc q) ≤ muOf D q := le_max_right _ _
      unfold mlSum
      linarith
    · linarith

/-- **The 1.1992347 bound from jcert3-shaped table checks.**
Numeric inputs: `htype` (per listed type `d`, layer `jj`, class `c`: either the variable is a
forced zero (an `ml` row of `R`), or `(min(l2_d, cost_c) + β_{c,j'})/2 ≤ coverage + λ_jj
− [jj=0] lossB_d + [jj≥1] β_{c(d),jj}`), `hsigma` (the same for the sigma class, with
`l2 = lossB = 1`), `hbase` (`Σ λ_j ν_j + Σ κ_q / k_q + U σ ≤ LP_up`) and `hT`; plus `κ, π, σ ≥ 0`.
Nothing is asked of `λ`, `β` (free). -/
theorem limsup_lt_1_1992347_table (h2 : 2 ∈ C.S) (hlast : 1 ≤ C.thr (Fin.last C.nb))
    (hthr0 : ∀ b, 0 ≤ C.thr b) {U : ℝ} (H : RowHyp R U) (D : NamedDual R) (T15 : ℝ)
    (h5 : Henriksson5) (hrough : RoughBound (lpRough C.S) T15)
    (hkap : ∀ q, 0 ≤ D.kap q) (hpi : ∀ q, 0 ≤ D.pi q) (hsig0 : 0 ≤ D.sig)
    (htype : ∀ (d : {d // d ∈ C.Ts}) (jj : Fin (C.J + 1)) (c : C.Gam),
      (∃ q, R.mld q = d ∧ R.mlj q = jj ∧ R.mlc q = c) ∨
      (min (l2 C.S d.1) (C.cI c) + D.beta c (jp jj)) / 2 ≤
        covOf D (some d) (Sum.inr ((some d, jj), c)) + D.lam jj -
          (if jj = 0 then lossB C.S d.1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf (some d)) jj else 0))
    (hsigma : ∀ (jj : Fin (C.J + 1)) (c : C.Gam),
      (min 1 (C.cI c) + D.beta c (jp jj)) / 2 ≤
        D.sig + covOf D none (Sum.inr ((none, jj), c)) + D.lam jj -
          (if jj = 0 then 1 else 0) +
          (if 1 ≤ jj.val then D.beta (C.imgOf none) jj else 0))
    (hbase : ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤
      (Erdos417WeakDuality.LP_up : ℝ))
    (hT : T15 ≤ (Erdos417WeakDuality.T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in Filter.atTop, V x / V' x ≤ L := by
  have hvar : ∀ s jj c, (∃ q, some (R.mld q) = s ∧ R.mlj q = jj ∧ R.mlc q = c) ∨
      min (C.costS s) (C.cI c) / 2 ≤ baseVal D s jj c := by
    rintro (_ | d) jj c
    · right
      have := hsigma jj c
      simp only [baseVal, costB, costS, if_true]
      split_ifs at this ⊢ <;> linarith
    · rcases htype d jj c with ⟨q, h1, h2, h3⟩ | h
      · exact Or.inl ⟨q, by rw [h1], h2, h3⟩
      · right
        simp only [baseVal, costB, costS, reduceCtorEq, if_false, add_zero]
        split_ifs at h ⊢ <;> linarith
  refine limsup_lt_1_1992347_cert R h2 hlast hthr0 H (yOf D (muOf D)) T15 h5 hrough
    (yOf_nonneg D hkap hpi hsig0) (hATy_of H.hJ D hvar) ?_ hT
  rw [sum_b]; exact hbase

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.sum_inr
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.sum_inl
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.sum_b
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hATy_of
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.limsup_lt_1_1992347_table
