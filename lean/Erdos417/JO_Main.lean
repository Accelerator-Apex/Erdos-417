import Erdos417.JO_Compare
import Erdos417.VpRegularProof

/-!
# Josepho's bound `limsup V/V′ ≤ 1.187406707 < 19/16`: the LP assembly (Erdős #417)

Argument by **Josepho** (mathematics, code and draft by ChatGPT, OpenAI GPT-6 in Codex),
`github.com/josepho-erdos/erdos-417-totient-bound` (WRITEUP.md §2–6, note.typ §4–5, 30 Dec 2026).
Formalised by K-2SO on our tree (window measure `ν`, `RowValid`, `nu_dil`, `avgLossBound_of`,
`lossLink_of_V'Regular`, `V'Regular_holds`, `lpWorld_of_rows`, `min_R_ge_of_LP`, `limsup_bound_of_R_lower`).

Variables (`κ = Option St`): `x_d = ν{v : typ S v = d}` (`d ∈ St`) and `x_⋆ = ν{v : typ S v ∉ St}`.
Rows (`ι = Unit ⊕ (Fin m ⊕ κ)`), with dual weights:
* total `Σ x ≤ 1` (dual `α`);
* selector `i`: `Σ_{e ∈ A_i} x_e − (1/t_i) Σ_{b ∈ B_i} x_b ≤ 0` (dual `w_i`), where `A_i` = states `e = t_i c` with
  `c ∈ St` and `Fsel t_i j_i c` (Josepho's `G_i = 1`), `B_i` = `⋆` and the states with `Fsel` (`F_i = 1`);
  valid by `jo_project` and `nu_dil`;
* caps `x_d ≤ 1/d` (dual `max(E(d),0)`), valid since `typ v = d ⇒ v ∈ d·T`;
* the star row `x_⋆ ≤ B` (dual `1 − α + C`): **hypothesis** `hstar` (Josepho's §5, "crossing the cutoff").
Objective `Σ lossB(d) x_d + x_⋆`; rough part `1 − ρ(v)` with `RoughBound … T`.
The dual objective is Josepho's (5): `α + Σ_d max(E(d),0)/d + (1 − α + C)·B`, `C = Σ w_i/t_i`,
`E(d) = lossB(d) − α + Σ_i w_i (F_i(d)/t_i − G_i(d))`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter MeasureTheory
open scoped Topology Classical

section JO

variable (S : Set ℕ) (St : Finset ℕ) {m : ℕ} (t j : Fin m → ℕ)

/-- LP column index: states of `St`, and `none` = the star state. -/
abbrev JK (St : Finset ℕ) := Option {d // d ∈ St}

/-- the variable sets -/
def joX : JK St → ℕ → Prop
  | some d => fun v => IsTotient v ∧ typ S v = d.1
  | none => fun v => IsTotient v ∧ typ S v ∉ St

/-- Josepho's `G_i(e) = 1` -/
noncomputable def joA (i : Fin m) : Finset (JK St) :=
  Finset.univ.filter fun k => match k with
    | some e => t i ∣ e.1 ∧ e.1 / t i ∈ St ∧ Fsel S St (t i) (j i) (e.1 / t i)
    | none => False

/-- Josepho's `F_i(d) = 1` (always at `⋆`) -/
noncomputable def joB (i : Fin m) : Finset (JK St) :=
  Finset.univ.filter fun k => match k with
    | some d => Fsel S St (t i) (j i) d.1
    | none => True

/-- the LP objective `L` -/
noncomputable def joC : JK St → ℝ
  | some d => lossB S d.1
  | none => 1

/-- rows -/
noncomputable def joMat : Unit ⊕ (Fin m ⊕ JK St) → JK St → ℝ
  | Sum.inl _ => fun _ => 1
  | Sum.inr (Sum.inl i) => fun k =>
      (if k ∈ joA S St t j i then (1 : ℝ) else 0) - (if k ∈ joB S St t j i then 1 / (t i : ℝ) else 0)
  | Sum.inr (Sum.inr o) => fun k => if k = o then 1 else 0

noncomputable def joBv (Bm : ℝ) : Unit ⊕ (Fin m ⊕ JK St) → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (some d)) => 1 / (d.1 : ℝ)
  | Sum.inr (Sum.inr none) => Bm

/-- `C = Σ_i w_i / t_i` -/
noncomputable def joCost (w : Fin m → ℝ) : ℝ := ∑ i, w i / (t i : ℝ)

/-- Josepho's residual `E(d) = L(d) − α + Σ_i w_i (F_i(d)/t_i − G_i(d))` -/
noncomputable def joE (w : Fin m → ℝ) (α : ℝ) (d : {d // d ∈ St}) : ℝ :=
  lossB S d.1 - α - ∑ i, w i * joMat S St t j (Sum.inr (Sum.inl i)) (some d)

noncomputable def joY (w : Fin m → ℝ) (α : ℝ) : Unit ⊕ (Fin m ⊕ JK St) → ℝ
  | Sum.inl _ => α
  | Sum.inr (Sum.inl i) => w i
  | Sum.inr (Sum.inr (some d)) => max (joE S St t j w α d) 0
  | Sum.inr (Sum.inr none) => 1 - α + joCost t w

/-- **Josepho's dual value (5)**: `α + Σ_d max(E(d),0)/d + (1 − α + C)·B`. -/
noncomputable def joDual (w : Fin m → ℝ) (α Bm : ℝ) : ℝ :=
  α + ∑ d : {d // d ∈ St}, max (joE S St t j w α d) 0 / (d.1 : ℝ) + Bm * (1 - α + joCost t w)

lemma joX_tot (k : JK St) (v : ℕ) (h : joX S St k v) : IsTotient v := by
  cases k <;> exact h.1

lemma joX_disj (k k' : JK St) (hne : k ≠ k') (v : ℕ) : ¬ (joX S St k v ∧ joX S St k' v) := by
  rintro ⟨h1, h2⟩
  cases k with
  | none => cases k' with
    | none => exact hne rfl
    | some e => exact h1.2 (h2.2 ▸ e.2)
  | some d => cases k' with
    | none => exact h2.2 (h1.2 ▸ d.2)
    | some e => exact hne (congrArg some (Subtype.ext (h1.2.symm.trans h2.2)))

/-- every totient lies in exactly the set of its state -/
lemma joX_self {v : ℕ} (hv : IsTotient v) :
    joX S St (if h : typ S v ∈ St then some ⟨typ S v, h⟩ else none) v := by
  split_ifs with h
  · exact ⟨hv, rfl⟩
  · exact ⟨hv, h⟩

/-- **Multi-set dilation row**: if `⋃_{a∈A} X_a ⊆ t·⋃_{b∈B} X_b` (the `X` pairwise disjoint) then
`Σ_{a∈A} x_a − (1/t) Σ_{b∈B} x_b ≤ 0` is asymptotically valid. -/
theorem rowValid_dil_multi {κ : Type*} [Fintype κ] (X : κ → ℕ → Prop)
    (hX : ∀ j v, X j v → IsTotient v) (hd : ∀ i j, i ≠ j → ∀ v, ¬ (X i v ∧ X j v))
    (A B : Finset κ) {k : ℕ} (hk : 0 < k)
    (hin : ∀ v, (∃ a ∈ A, X a v) → dil k (fun u => ∃ b ∈ B, X b u) v) :
    RowValid X (fun j => (if j ∈ A then (1 : ℝ) else 0) - (if j ∈ B then 1 / (k : ℝ) else 0)) 0 := by
  intro η hη
  obtain ⟨N₀, hN₀, hN⟩ := dil_err_small hk hη
  refine ⟨N₀, hN₀, fun Nw hNw => ?_⟩
  have hNpos : 0 < Nw := lt_of_lt_of_le hN₀ hNw
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have herr := hN Nw hNw
  have hU : ∀ u, (∃ b ∈ B, X b u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  have hUA : ∀ u, (∃ a ∈ A, X a u) → IsTotient u := fun u ⟨b, _, h⟩ => hX b u h
  filter_upwards [nu_dil hU hk hNpos (half_pos hη), eventually_ge_atTop (0 : ℝ)] with x hdil hx
  have e1 : ∑ j, ((if j ∈ A then (1 : ℝ) else 0) - (if j ∈ B then 1 / (k : ℝ) else 0)) * nu Nw x (X j)
      = ∑ j ∈ A, nu Nw x (X j) - (1 / (k : ℝ)) * ∑ j ∈ B, nu Nw x (X j) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  rw [e1, ← nu_union_eq X hX hNpos hx A (fun i _ j _ h => hd i j h)]
  have h1 : nu Nw x (fun v => ∃ a ∈ A, X a v) ≤ nu Nw x (dil k (fun u => ∃ b ∈ B, X b u)) :=
    nu_mono hNpos hx (cnt_dil_le_V hk hU) hin
  have h2 := (abs_le.mp hdil).2
  have h3 : nu Nw x (fun u => ∃ b ∈ B, X b u) / k ≤ (1 / (k : ℝ)) * ∑ j ∈ B, nu Nw x (X j) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (nu_union_le X hX hNpos hx B) (by positivity)
  linarith

variable {S St t j}

lemma spre_pos {d : ℕ} (h : SPre S d) : 0 < d := by
  obtain ⟨n, hn, -, rfl⟩ := h; exact Nat.totient_pos.mpr hn

/-- all rows except the star row are valid -/
theorem jo_rows (hSt : ∀ d ∈ St, SPre S d) (ht : ∀ i, 0 < t i) (Bm : ℝ)
    (hstar : RowValid (joX S St) (fun k => if k = none then (1 : ℝ) else 0) Bm) :
    ∀ r, RowValid (joX S St) (joMat S St t j r) (joBv St Bm r) := by
  have hX := joX_tot S St
  have hd := joX_disj S St
  rintro (u | i | o)
  · -- total row
    have h := rowValid_cap (joX S St) hX Finset.univ (k := 1) one_pos
      (fun a _ b _ hab => hd a b hab) (fun k _ v hv => ⟨one_dvd v, by simpa using hX k v hv⟩)
    convert h using 1
    · funext k; simp [joMat]
    · simp [joBv]
  · -- selector row i
    have h := rowValid_dil_multi (joX S St) hX hd (joA S St t j i) (joB S St t j i) (ht i) ?_
    · convert h using 1
      · funext k; simp only [joMat]; by_cases h1 : k ∈ joA S St t j i <;> by_cases h2 : k ∈ joB S St t j i <;> simp [h1, h2]
      · simp [joBv]
    · rintro v ⟨a, ha, hva⟩
      cases a with
      | none => simp [joA] at ha
      | some e =>
        simp only [joA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨hte, hcSt, hF⟩ := ha
        obtain ⟨hv, hty⟩ := hva
        have htc : typ S v = t i * (e.1 / t i) := by rw [hty, Nat.mul_div_cancel' hte]
        have htcSt : t i * (e.1 / t i) ∈ St := by rw [Nat.mul_div_cancel' hte]; exact e.2
        obtain ⟨hdv, hu, hcase⟩ := jo_project S St hSt (ht i) hv htc hcSt htcSt hF
        refine ⟨hdv, ?_⟩
        by_cases hm : typ S (v / t i) ∈ St
        · rcases hcase with h' | h'
          · exact absurd hm h'
          · exact ⟨some ⟨_, hm⟩, by simp [joB, h'], hu, rfl⟩
        · exact ⟨none, by simp [joB], hu, hm⟩
  · cases o with
    | none =>
      convert hstar using 1 <;> first | rfl | simp [joBv]
    | some d =>
      have hd0 : 0 < d.1 := spre_pos (hSt _ d.2)
      have h := rowValid_cap (joX S St) hX {some d} hd0
        (fun a ha b hb hab => by simp at ha hb; exact absurd (ha.trans hb.symm) hab)
        (fun k hk v hv => by
          simp at hk; subst hk
          obtain ⟨hv, hty⟩ := hv
          have hvv : v = d.1 * (bPart S (ell v)).totient := by have := v_eq_typ S hv; rwa [hty] at this
          refine ⟨⟨(bPart S (ell v)).totient, hvv⟩, ?_⟩
          have : v / d.1 = (bPart S (ell v)).totient := by
            exact Nat.div_eq_of_eq_mul_left hd0 (by rw [mul_comm]; exact hvv)
          rw [this]; exact ⟨_, (pos_parts S hv).2, rfl⟩)
      convert h using 1
      · funext k; simp [joMat]
      · simp [joBv]

lemma lossB_le_one (d : ℕ) : lossB S d ≤ 1 := by
  unfold lossB
  have : 0 ≤ (d : ℝ) / mS S d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma lossB_nonneg_of {d : ℕ} (h : SPre S d) : 0 ≤ lossB S d := by
  obtain ⟨h0, -, hφ, -⟩ := mS_spec h
  unfold lossB
  have h1 : (d : ℝ) ≤ mS S d := by have := Nat.totient_le (mS S d); rw [hφ] at this; exact_mod_cast this
  have h2 : (0 : ℝ) < mS S d := by exact_mod_cast h0
  rw [sub_nonneg, div_le_one h2]; exact h1

/-- the pointwise loss for the state partition (`k = 1`, rough part `1 − ρ`) -/
theorem jo_pointwise (hSt : ∀ d ∈ St, SPre S d) :
    PointwiseLoss (joX S St) (joC S St) (fun _ => 1) (fun v => 1 - rho' S v) := by
  refine ⟨?_, fun _ => one_pos, fun v => ⟨by linarith [(rho'_bounds S v).2],
    by linarith [(rho'_bounds S v).1]⟩, ?_⟩
  · intro k; cases k with
    | none => simp [joC]
    | some d => exact lossB_nonneg_of (hSt _ d.2)
  · intro v hv
    have hl := loss_le_type S hv
    set k0 : JK St := if h : typ S v ∈ St then some ⟨typ S v, h⟩ else none with hk0
    have hself := joX_self S St hv
    have hsum : ∑ k, joC S St k * (if dil 1 (joX S St k) v then (1 : ℝ) else 0) = joC S St k0 := by
      rw [Finset.sum_eq_single k0]
      · rw [if_pos ⟨one_dvd v, by simpa using hself⟩, mul_one]
      · intro b _ hb
        rw [if_neg, mul_zero]
        rintro ⟨-, hx⟩
        simp only [Nat.div_one] at hx
        exact joX_disj S St b k0 hb v ⟨hx, hself⟩
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have : lossB S (typ S v) ≤ joC S St k0 := by
      rw [hk0]; split_ifs with h
      · simp [joC]
      · simp [joC]; exact lossB_le_one _
    linarith

/-- dual feasibility (`Matᵀ y ≥ c`), by construction of `y` -/
theorem jo_dual_feasible (w : Fin m → ℝ) (α : ℝ) :
    ∀ k, joC S St k ≤ ∑ r, joMat S St t j r k * joY S St t j w α r := by
  intro k
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_option]
  cases k with
  | none =>
    simp only [joMat, joY, joC, joCost]
    have hA : ∀ i, (none : JK St) ∉ joA S St t j i := fun i => by simp [joA]
    have hB : ∀ i, (none : JK St) ∈ joB S St t j i := fun i => by simp [joB]
    simp only [hA, hB, if_false, if_true, zero_sub]
    have : ∑ d : {d // d ∈ St}, (if (none : JK St) = some d then (1 : ℝ) else 0) *
        max (joE S St t j w α d) 0 = 0 := Finset.sum_eq_zero fun d _ => by simp
    rw [this]
    have e : ∑ i, -(1 / (t i : ℝ)) * w i = -∑ i, w i / (t i : ℝ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [if_true, one_mul, e]
    linarith
  | some d =>
    simp only [joMat, joY, joC]
    have h1 : ∑ e : {d // d ∈ St}, (if (some d : JK St) = some e then (1 : ℝ) else 0) *
        max (joE S St t j w α e) 0 = max (joE S St t j w α d) 0 := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hE := le_max_left (joE S St t j w α d) 0
    have hE2 : joE S St t j w α d = lossB S d.1 - α - ∑ i, w i * ((if (some d : JK St) ∈ joA S St t j i then (1 : ℝ) else 0) - (if (some d : JK St) ∈ joB S St t j i then 1 / (t i : ℝ) else 0)) := rfl
    simp only [reduceCtorEq, if_false, zero_mul, add_zero, one_mul]
    have e : ∑ i, ((if (some d : JK St) ∈ joA S St t j i then (1 : ℝ) else 0) -
        (if (some d : JK St) ∈ joB S St t j i then 1 / (t i : ℝ) else 0)) * w i =
        ∑ i, w i * ((if (some d : JK St) ∈ joA S St t j i then (1 : ℝ) else 0) -
        (if (some d : JK St) ∈ joB S St t j i then 1 / (t i : ℝ) else 0)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith

/-- the dual objective is Josepho's (5) -/
theorem jo_dual_value (w : Fin m → ℝ) (α Bm : ℝ) :
    ∑ r, joBv St Bm r * joY S St t j w α r = joDual S St t j w α Bm := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_option,
    joBv, joY, joDual, zero_mul, Finset.sum_const_zero, one_mul]
  have : ∑ d : {d // d ∈ St}, 1 / (d.1 : ℝ) * max (joE S St t j w α d) 0 =
      ∑ d : {d // d ∈ St}, max (joE S St t j w α d) 0 / (d.1 : ℝ) :=
    Finset.sum_congr rfl fun d _ => by ring
  rw [this]; ring

/-- **Josepho's bound, general form.** For any prime set `S`, finite state set `St` of `S`-totients,
selectors `(t_i, j_i)` with weights `w_i ≥ 0`, `0 ≤ α ≤ 1 + C`, a star bound `B` (`hstar`), Henriksson's (5),
the rough bound `T` for `1 − ρ`, and the certificate `joDual + T ≤ U < 1`: eventually
`V(x)/V′(x) ≤ 1/(1 − U) + ε`. -/
theorem jo_limsup_le (hSt : ∀ d ∈ St, SPre S d) (ht : ∀ i, 0 < t i)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 + joCost t w)
    (Bm T U : ℝ) (hstar : RowValid (joX S St) (fun k => if k = none then (1 : ℝ) else 0) Bm)
    (h5 : Henriksson5) (hrough : RoughBound (fun v => 1 - rho' S v) T)
    (hcert : joDual S St t j w α Bm + T ≤ U) (hU : U < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, V x / V' x ≤ 1 / (1 - U) + ε := by
  have hAvg := avgLossBound_of (joX S St) (joX_tot S St) (joC S St) (fun _ => 1)
    (fun v => 1 - rho' S v) T h5 (jo_pointwise hSt) hrough
  have hAvg' : AvgLossBound (joX S St) (joC S St) T := by
    convert hAvg using 2; simp
  have hLink := lossLink_of_V'Regular (joX S St) (joC S St) T hAvg' V'Regular_holds
  have hW := lpWorld_of_rows (joMat S St t j) (joBv St Bm) (joC S St) T (joX S St)
    (jo_rows hSt ht Bm hstar) hLink
  have hy : ∀ r, 0 ≤ joY S St t j w α r := by
    rintro (u | i | o)
    · exact hα0
    · exact hw i
    · cases o with
      | none => simp only [joY]; linarith
      | some d => exact le_max_right _ _
  have hD : DualCert (joMat S St t j) (joBv St Bm) (joC S St) (joY S St t j w α)
      (joDual S St t j w α Bm) :=
    ⟨hy, jo_dual_feasible w α, (jo_dual_value w α Bm).le⟩
  have hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, 1 - U ≤ R s := fun s hs => by
    have := min_R_ge_of_LP (joMat S St t j) (joBv St Bm) (joC S St) (joY S St t j w α) T _ T
      hW hD le_rfl s hs
    linarith
  exact limsup_bound_of_R_lower (by linarith) hR ε hε

end JO

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.rowValid_dil_multi
#print axioms OAI.TotientAsymptotic.Erdos417F.jo_rows
#print axioms OAI.TotientAsymptotic.Erdos417F.jo_pointwise
#print axioms OAI.TotientAsymptotic.Erdos417F.jo_dual_feasible
#print axioms OAI.TotientAsymptotic.Erdos417F.jo_limsup_le
