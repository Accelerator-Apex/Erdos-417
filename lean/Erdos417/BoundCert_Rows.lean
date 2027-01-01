import Erdos417.BoundCert_Maps

/-!
# Row families of C-3PO's layered LP over `lpSets` for the certificate maps (EV-9D9, 25 Dec 2026)

Variables (`κ = ι ⊕ (ι × γ)`, `ι = (type class, layer)`, `γ` = image class):
* `inl (s, 0)` = `z_s = ν(E_s ∖ 2T)` (charged with `k = 1`); `inl (s, j)`, `j ≠ 0`, is empty;
* `inr ((s, j), c)` = `x[s,j,c] = ν(u ∈ E_s ∩ layer j, 2u in class c)` (charged on `2u`, `k = 2`).
The layered LP's `y[s,j]` is `Σ_c x[s,j,c]`.

PROVED (each row is `RowValid` with no numeric input):
* general lemmas `rowValid_union_upper`, `rowValid_union_lower` (finite unions on both sides),
  `rowValid_empty`;
* (a) layer-0 tie `z_s = Σ_c x[s,0,c]` (`row_tie_upper`, `row_tie_lower`);
* (b) image flow `Σ_{s : imgOf s = g} y[s,j'] = ½ Σ_{s, j : min(j+1,J) = j'} x[s,j,g]` for `j' ≥ 1`
  (`row_flow_upper`, `row_flow_lower`) — this is jlp7's `('img', i, jp)` and `('bkt', b, jp)` rows;
* (c) layer masses `Σ_{s,c} x[s,j,c] = 2^{-(j+1)}` (`j < J`) and `2^{-J}` (`j = J`)
  (`row_layer_lt`, `row_layer_top`);
* (d) unitary caps `Σ_{s ∈ Ks} y_s ≤ 1/k` (`row_cap`), with the per-type inclusion supplied by
  `typ_dil_of_unitary` (`a₁ r = m_S(d)` coprime, `φ(a₁) = k 2^i` ⇒ `E_d ⊆ kT`);
* (g) empty variables `inl (s, j)`, `j ≠ 0` (`row_inl_empty`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
/-! arithmetic helpers (kept before the classical instance, so `omega` stays kernel-checkable) -/
lemma ar_min_zero {d J : ℕ} (hJ : 1 ≤ J) : min d J = 0 ↔ ¬ 1 ≤ d := by omega
lemma ar_min_pos {d J j : ℕ} (h : min d J = j) (hj : 1 ≤ j) : 1 ≤ d := by omega
lemma ar_min_lt {d J j : ℕ} (hj : j < J) : min d J = j ↔ d = j := by omega
lemma ar_min_top {d J : ℕ} : min d J = J ↔ J ≤ d := by omega

attribute [local instance 2000] Classical.propDecidable

lemma sum_ite_mem' {κ : Type*} [Fintype κ] (A : Finset κ) (f : κ → ℝ) :
    ∑ j, (if j ∈ A then f j else 0) = ∑ j ∈ A, f j := by
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun j _ hj => by rw [if_neg hj])]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

/-! ## General row lemmas with finite unions on both sides -/

theorem rowValid_union_upper {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (A B : Finset κ) (w : κ → ℝ)
    (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    (hw : ∀ b ∈ B, 1 ≤ w b) {k : ℕ} (hk : 0 < k)
    (hin : ∀ v, (∃ a ∈ A, X a v) → dil k (fun u => ∃ b ∈ B, X b u) v) :
    RowValid X (fun j => (if j ∈ A then (1 : ℝ) else 0) - (if j ∈ B then w j / (k : ℝ) else 0))
      0 := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  have hU : ∀ u, (∃ b ∈ B, X b u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  filter_upwards [nu_dil hU hk hNpos (half_pos hη), eventually_ge_atTop (0 : ℝ)] with x hdil hx
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem', sum_ite_mem',
    ← nu_union_eq X hX hNpos hx A hA]
  have h1 : nu Nw x (fun v => ∃ a ∈ A, X a v) ≤ nu Nw x (dil k (fun u => ∃ b ∈ B, X b u)) :=
    nu_mono hNpos hx (cnt_dil_le_V hk hU) hin
  have h2 := (abs_le.mp hdil).2
  have h3 : nu Nw x (fun u => ∃ b ∈ B, X b u) / k ≤ ∑ j ∈ B, w j / k * nu Nw x (X j) := by
    rw [div_eq_mul_one_div, mul_comm]
    refine (mul_le_mul_of_nonneg_left (nu_union_le X hX hNpos hx B) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    apply mul_le_mul_of_nonneg_right _ (nu_nonneg hNpos x _)
    exact div_le_div_of_nonneg_right (hw j hj) hkR.le
  linarith

theorem rowValid_union_lower {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (A B : Finset κ) {k : ℕ} (hk : 0 < k)
    (hB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    (hin : ∀ v, dil k (fun u => ∃ b ∈ B, X b u) v → ∃ a ∈ A, X a v) :
    RowValid X (fun j => (if j ∈ B then 1 / (k : ℝ) else 0) - (if j ∈ A then (1 : ℝ) else 0))
      0 := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  have hU : ∀ u, (∃ b ∈ B, X b u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  have hUA : ∀ u, (∃ a ∈ A, X a u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  filter_upwards [nu_dil hU hk hNpos (half_pos hη), eventually_ge_atTop (0 : ℝ)] with x hdil hx
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem', sum_ite_mem',
    ← Finset.mul_sum, ← nu_union_eq X hX hNpos hx B hB]
  have h1 : nu Nw x (dil k (fun u => ∃ b ∈ B, X b u)) ≤ nu Nw x (fun v => ∃ a ∈ A, X a v) :=
    nu_mono hNpos hx (cnt_le_V _ hUA) hin
  have h1' := nu_union_le X hX hNpos hx A
  have h2 := (abs_le.mp hdil).1
  have h3 : 1 / (k : ℝ) * nu Nw x (fun u => ∃ b ∈ B, X b u) =
      nu Nw x (fun u => ∃ b ∈ B, X b u) / k := by ring
  linarith

theorem rowValid_empty {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop) (j₀ : κ)
    (h : ∀ v, ¬ X j₀ v) : RowValid X (fun j => if j = j₀ then (1 : ℝ) else 0) 0 := by
  intro η hη
  refine ⟨1, one_pos, fun Nw _ => Eventually.of_forall fun x => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : nu Nw x (X j₀) = 0 := by
    rw [nu_congr Nw x (B := fun _ => False) (fun v => ⟨fun hv => h v hv, False.elim⟩)]
    unfold nu mu cnt
    simp
  rw [this]; linarith

/-! ## The certificate variables -/

namespace CertTable

variable (C : CertTable)

/-- the LP variable index type -/
abbrev Kap := C.Iota ⊕ (C.Iota × C.Gam)

/-- the LP variable sets for the certificate maps -/
abbrev X : C.Kap → ℕ → Prop := lpSets C.cls0 C.src C.img

lemma X_tot : ∀ j v, C.X j v → IsTotient v := lpSets_totient _ _ _

/-- the source variables `inr (i, c)` with `P i c` -/
noncomputable def srcF (P : C.Iota → C.Gam → Prop) : Finset C.Kap :=
  Finset.univ.filter fun j => match j with
    | Sum.inl _ => False
    | Sum.inr p => P p.1 p.2

lemma srcF_mem_X {P : C.Iota → C.Gam → Prop} {j : C.Kap} (hj : j ∈ C.srcF P) {v : ℕ}
    (h : C.X j v) : IsTotient v ∧ P (C.src v) (C.img v) := by
  rcases j with i | p
  · simp [srcF] at hj
  · simp only [srcF, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hv, h1, h2⟩ := h
    exact ⟨hv, by rw [h1, h2]; exact hj⟩

lemma srcF_union (P : C.Iota → C.Gam → Prop) (v : ℕ) :
    (∃ j ∈ C.srcF P, C.X j v) ↔ IsTotient v ∧ P (C.src v) (C.img v) := by
  constructor
  · rintro ⟨j, hj, h⟩; exact C.srcF_mem_X hj h
  · rintro ⟨hv, hP⟩
    refine ⟨Sum.inr (C.src v, C.img v), ?_, hv, rfl, rfl⟩
    simp only [srcF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP

lemma srcF_disj (P : C.Iota → C.Gam → Prop) :
    ∀ i ∈ C.srcF P, ∀ j ∈ C.srcF P, i ≠ j → ∀ v, ¬ (C.X i v ∧ C.X j v) := by
  intro i hi j hj hij v ⟨h1, h2⟩
  rcases i with i | p
  · simp [srcF] at hi
  rcases j with j | q
  · simp [srcF] at hj
  obtain ⟨-, a1, a2⟩ := h1
  obtain ⟨-, b1, b2⟩ := h2
  exact hij (congrArg Sum.inr (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)))

lemma lay_zero_iff (hJ : 1 ≤ C.J) {v : ℕ} (hv : IsTotient v) :
    C.lay v = 0 ↔ ¬ inTwoT v := by
  rw [inTwoT_iff_dep hv, Fin.ext_iff]
  simp only [lay, Fin.val_zero]
  exact ar_min_zero hJ

/-! ### (a) layer-0 tie -/

theorem row_tie_upper (hJ : 1 ≤ C.J) (s : C.TC) :
    RowValid C.X (fun j => (if j ∈ ({Sum.inl (s, 0)} : Finset C.Kap) then (1 : ℝ) else 0) -
      (if j ∈ C.srcF (fun i _ => i = (s, 0)) then (fun _ => (1 : ℝ)) j / ((1 : ℕ) : ℝ) else 0)) 0 :=
  rowValid_union_upper C.X C.X_tot _ _ (fun _ => 1)
    (fun i hi j hj hij => absurd ((Finset.mem_singleton.mp hi).trans
      (Finset.mem_singleton.mp hj).symm) hij)
    (fun _ _ => le_rfl) one_pos (by
      rintro v ⟨a, ha, h⟩
      rw [Finset.mem_singleton.mp ha] at h
      obtain ⟨hv, h2, h3⟩ := h
      refine ⟨one_dvd v, ?_⟩
      rw [Nat.div_one]
      refine (C.srcF_union _ v).mpr ⟨hv, ?_⟩
      have hc : C.cls v = s := (Prod.mk.inj h3).1
      show (C.cls v, C.lay v) = (s, 0)
      rw [hc, (C.lay_zero_iff hJ hv).mpr h2])

theorem row_tie_lower (hJ : 1 ≤ C.J) (s : C.TC) :
    RowValid C.X (fun j => (if j ∈ C.srcF (fun i _ => i = (s, 0)) then 1 / ((1 : ℕ) : ℝ) else 0) -
      (if j ∈ ({Sum.inl (s, 0)} : Finset C.Kap) then (1 : ℝ) else 0)) 0 :=
  rowValid_union_lower C.X C.X_tot _ _ one_pos (C.srcF_disj _) (by
    rintro v ⟨-, h⟩
    rw [Nat.div_one, C.srcF_union] at h
    obtain ⟨hv, hs⟩ := h
    refine ⟨Sum.inl (s, 0), Finset.mem_singleton_self _, hv, ?_, ?_⟩
    · exact (C.lay_zero_iff hJ hv).mp (Prod.mk.inj hs).2
    · show (C.cls v, (0 : Fin (C.J + 1))) = (s, 0)
      rw [(Prod.mk.inj hs).1])

/-! ### (b) image flow -/

/-- sources feeding target layer `j'` with image `g` -/
def flowB (g : C.Gam) (j' : Fin (C.J + 1)) : C.Iota → C.Gam → Prop :=
  fun i c => min (i.2.val + 1) C.J = j'.val ∧ c = g

/-- values in layer `j'` whose own type class has image class `g` -/
def flowA (g : C.Gam) (j' : Fin (C.J + 1)) : C.Iota → C.Gam → Prop :=
  fun i _ => i.2 = j' ∧ C.imgOf i.1 = g

lemma img_eq (u : ℕ) : C.img u = C.imgOf (C.cls (2 * u)) := rfl

theorem row_flow_upper (g : C.Gam) (j' : Fin (C.J + 1)) (hj' : 1 ≤ j'.val) :
    RowValid C.X (fun j => (if j ∈ C.srcF (C.flowA g j') then (1 : ℝ) else 0) -
      (if j ∈ C.srcF (C.flowB g j') then (fun _ => (1 : ℝ)) j / ((2 : ℕ) : ℝ) else 0)) 0 :=
  rowValid_union_upper C.X C.X_tot _ _ (fun _ => 1) (C.srcF_disj _) (fun _ _ => le_rfl)
    two_pos (by
      intro v h
      rw [C.srcF_union] at h
      obtain ⟨hv, hl, hg⟩ := h
      have hdep : 1 ≤ dep v := by
        have : (C.lay v).val = j'.val := congrArg Fin.val hl
        simp only [lay] at this; exact ar_min_pos this hj'
      obtain ⟨⟨u, rfl⟩, hu⟩ := (inTwoT_iff_dep hv).mpr hdep
      rw [Nat.mul_div_cancel_left u two_pos] at hu
      refine ⟨dvd_mul_right 2 u, ?_⟩
      rw [Nat.mul_div_cancel_left u two_pos]
      refine (C.srcF_union _ u).mpr ⟨hu, ?_, hg⟩
      show min ((C.lay u).val + 1) C.J = j'.val
      rw [← C.lay_two_mul hu]
      exact congrArg Fin.val hl)

theorem row_flow_lower (g : C.Gam) (j' : Fin (C.J + 1)) :
    RowValid C.X (fun j => (if j ∈ C.srcF (C.flowB g j') then 1 / ((2 : ℕ) : ℝ) else 0) -
      (if j ∈ C.srcF (C.flowA g j') then (1 : ℝ) else 0)) 0 :=
  rowValid_union_lower C.X C.X_tot _ _ two_pos (C.srcF_disj _) (by
    rintro v ⟨⟨u, rfl⟩, h⟩
    rw [Nat.mul_div_cancel_left u two_pos, C.srcF_union] at h
    obtain ⟨hu, hl, hg⟩ := h
    rw [C.srcF_union]
    refine ⟨two_mul_isTotient hu, Fin.ext ?_, hg⟩
    show (C.lay (2 * u)).val = j'.val
    rw [C.lay_two_mul hu]; exact hl)

/-! ### (c) layer masses -/

theorem row_layer_lt (j : Fin (C.J + 1)) (hj : j.val < C.J) :
    RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = j) then 1 else 0)
        (1 / 2 ^ (j.val + 1)) ∧
      RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = j) then -1 else 0)
        (-(1 / 2 ^ (j.val + 1))) :=
  rowValid_partition C.X C.X_tot _ (C.srcF_disj _) (Y := layer j.val) (fun v => by
    rw [C.srcF_union, layer_iff_dep]
    show IsTotient v ∧ C.lay v = j ↔ _
    rw [Fin.ext_iff]; simp only [lay]
    rw [ar_min_lt hj]) (hasShare_layer j.val)

theorem row_layer_top :
    RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = Fin.last C.J) then 1 else 0)
        (1 / 2 ^ C.J) ∧
      RowValid C.X (fun i => if i ∈ C.srcF (fun i _ => i.2 = Fin.last C.J) then -1 else 0)
        (-(1 / 2 ^ C.J)) :=
  rowValid_partition C.X C.X_tot _ (C.srcF_disj _) (Y := dil (2 ^ C.J) IsTotient) (fun v => by
    rw [C.srcF_union]
    show IsTotient v ∧ C.lay v = Fin.last C.J ↔ _
    rw [Fin.ext_iff]; simp only [lay, Fin.val_last]
    constructor
    · rintro ⟨h1, h2⟩; exact (pow_iff_dep h1 _).mpr (ar_min_top.mp h2)
    · intro h
      have h1 := dil_pow_two_T _ _ h
      exact ⟨h1, ar_min_top.mpr ((pow_iff_dep h1 _).mp h)⟩) (by
    have := hasShare_pow_two C.J
    exact this)

/-! ### (d) unitary caps -/

lemma tcls_some {d : ℕ} {e : {d // d ∈ C.Ts}} (h : C.tcls d = some e) : d = e.1 := by
  unfold tcls at h
  split_ifs at h with hd
  · exact (congrArg Subtype.val (Option.some.inj h))

/-- **Unitary inclusion per type**: if `a₁ r = m_S(d)` coprime and `φ(a₁) = k 2^i`, then every
totient of type `d` lies in `kT`. -/
theorem typ_dil_of_unitary {d a₁ r k i : ℕ} (hm : a₁ * r = mS C.S d) (hcop : Nat.Coprime a₁ r)
    (hk : a₁.totient = k * 2 ^ i) {v : ℕ} (hv : IsTotient v) (ht : typ C.S v = d) :
    dil k IsTotient v := by
  have hn := (ell_spec hv).1.1
  obtain ⟨hab, ha, hb⟩ := split_spec C.S hn
  have haeq : aPart C.S (ell v) = a₁ * r := by rw [a_eq_mS C.S hv, ht, hm]
  have hell : ell v = a₁ * (r * bPart C.S (ell v)) := by
    rw [← mul_assoc, ← haeq, hab]
  have ha1 : Erdos417.BC.PrimesIn C.S a₁ :=
    Erdos417.BC.primesIn_of_dvd ha (by rw [haeq]; exact dvd_mul_right a₁ r)
  have hcop' : Nat.Coprime a₁ (r * bPart C.S (ell v)) :=
    Nat.Coprime.mul_right hcop (Erdos417.BC.coprime_of_primesIn_compl ha1 hb)
  have h1 := unitary_mem_dil hv hell hcop'
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hpos := (ell_spec hv).1.1
      have ha0 : 0 < a₁ := by
        rcases Nat.eq_zero_or_pos a₁ with h | h
        · rw [hell, h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact h
      have := Nat.totient_pos.mpr ha0
      rw [hk, h0, zero_mul] at this; exact absurd this (lt_irrefl 0)
    · exact h0
  obtain ⟨w, hw, hvw⟩ := (dil_iff (Nat.totient_pos.mpr (by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · have hpos := (ell_spec hv).1.1
      rw [hell, h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h)) _ v).mp h1
  refine (dil_iff hk0 _ v).mpr ⟨2 ^ i * w, pow_two_mul_isTotient i hw, ?_⟩
  rw [hvw, hk]; ring

/-- **Cap rows** `Σ_{s ∈ Ks} y_s ≤ 1/k`, given `E_s ⊆ kT` for each `s ∈ Ks`
(supplied per type by `typ_dil_of_unitary`). -/
theorem row_cap (Ks : Finset {d // d ∈ C.Ts}) {k : ℕ} (hk : 0 < k)
    (hin : ∀ d ∈ Ks, ∀ v, IsTotient v → typ C.S v = d.1 → dil k IsTotient v) :
    RowValid C.X (fun j => if j ∈ C.srcF (fun i _ => ∃ d ∈ Ks, i.1 = some d) then (1 : ℝ) else 0)
      (1 / (k : ℝ)) :=
  rowValid_cap C.X C.X_tot _ hk (C.srcF_disj _) (fun j hj v h => by
    obtain ⟨hv, d, hd, hc⟩ := C.srcF_mem_X hj h
    exact hin d hd v hv (C.tcls_some hc))

/-! ### (g) empty variables -/

theorem row_inl_empty (s : C.TC) (j : Fin (C.J + 1)) (hj : j ≠ 0) :
    RowValid C.X (fun i => if i = Sum.inl (s, j) then (1 : ℝ) else 0) 0 :=
  rowValid_empty C.X _ (fun v ⟨_, _, h⟩ => hj (Prod.mk.inj h).2.symm)

end CertTable

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_union_upper
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_union_lower
#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_empty
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_tie_upper
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_tie_lower
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_flow_upper
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_flow_lower
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_layer_lt
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_layer_top
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.typ_dil_of_unitary
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_cap
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.row_inl_empty
