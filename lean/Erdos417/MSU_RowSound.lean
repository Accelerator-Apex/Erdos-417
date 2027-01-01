import Erdos417.MSU_TreeSpec
import Erdos417.MSU_Sem

/-! Soundness of one checked row: the checker's rowSum is a lower bound for SC * Hs. -/
namespace MSU

theorem Hs_nonneg (ps : List ℕ) (X : ℕ) : 0 ≤ Hs ps X :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem fe_succ (p e : ℕ) : fe p (e + 1) = cond (decide (e = 0)) (p - 1) (fe p e * p) := by
  unfold fe
  rcases Nat.eq_zero_or_pos e with h | h
  · subst h; simp
  · have : e ≠ 0 := by omega
    simp only [this, decide_false, cond_false, Nat.add_sub_cancel, if_false, Nat.add_eq_zero_iff,
      one_ne_zero, and_false]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ]; ring

theorem rowSum_succ (p x : ℕ) (t : Tr) (d fuel f : ℕ) (first : Bool) :
    rowSum p x t d (fuel + 1) f first =
      cond (Nat.ble f x) (flo (x / f) t d / f + rowSum p x t d fuel (cond first (p - 1) (f * p)) false) 0 := rfl

/-- generic: every node value is ≤ SC * Hs ps key -/
def NodeOK (SC : ℕ) (ps : List ℕ) (t : Tr) : Prop := TAll (fun k v => (v : ℝ) ≤ SC * Hs ps k) t

theorem term_le (SC : ℕ) (ps : List ℕ) (hps : ∀ q ∈ ps, q.Prime) (t : Tr) (ht : NodeOK SC ps t)
    {f x : ℕ} (hf : 0 < f) (hfx : f ≤ x) :
    ((flo (x / f) t SC / f : ℕ) : ℝ) ≤ SC * Hs ps (x / f) / f := by
  have h1 : 1 ≤ x / f := (Nat.one_le_div_iff hf).mpr hfx
  have hR : ((flo (x / f) t SC : ℕ) : ℝ) ≤ SC * Hs ps (x / f) := by
    apply flo_spec (fun v => (v : ℝ) ≤ SC * Hs ps (x / f)) (x / f) t SC
    · have := Hs_one ps hps h1
      nlinarith [(Nat.cast_nonneg SC : (0 : ℝ) ≤ SC)]
    · unfold NodeOK at ht
      -- weaken each node condition
      have gen : ∀ (s : Tr), TAll (fun k v => (v : ℝ) ≤ SC * Hs ps k) s →
          TAll (fun k v => k ≤ x / f → (v : ℝ) ≤ SC * Hs ps (x / f)) s := by
        intro s
        induction s with
        | lf => intro _; trivial
        | nd l k v r ihl ihr =>
          intro ⟨hl, hkv, hr⟩
          refine ⟨ihl hl, fun hk => le_trans hkv ?_, ihr hr⟩
          exact mul_le_mul_of_nonneg_left (Hs_mono ps hk) (Nat.cast_nonneg SC)
      exact gen t ht
  calc ((flo (x / f) t SC / f : ℕ) : ℝ) ≤ ((flo (x / f) t SC : ℕ) : ℝ) / f := Nat.cast_div_le
    _ ≤ SC * Hs ps (x / f) / f := by
        apply div_le_div_of_nonneg_right hR; exact_mod_cast hf.le

theorem rowSum_le (SC p : ℕ) (hp : p.Prime) (ps : List ℕ) (hps : ∀ q ∈ ps, q.Prime) (t : Tr)
    (ht : NodeOK SC ps t) (x : ℕ) :
    ∀ (fuel e : ℕ), (rowSum p x t SC fuel (fe p e) (decide (e = 0)) : ℝ) ≤
      SC * ∑ e' ∈ (Finset.Ico e (e + fuel)).filter (fun e' => fe p e' ≤ x), Hs ps (x / fe p e') / fe p e' := by
  intro fuel
  induction fuel with
  | zero => intro e; simp [rowSum]
  | succ n ih =>
    intro e
    rw [rowSum_succ]
    have hsplit : (Finset.Ico e (e + (n + 1))) = insert e (Finset.Ico (e + 1) (e + 1 + n)) := by
      ext y; simp [Finset.mem_Ico]; omega
    have hnot : e ∉ Finset.Ico (e + 1) (e + 1 + n) := by simp
    cases hb : Nat.ble (fe p e) x with
    | false =>
      simp only [cond_false, Nat.cast_zero]
      apply mul_nonneg (Nat.cast_nonneg SC)
      exact Finset.sum_nonneg (fun e' _ => div_nonneg (Hs_nonneg ps _) (by positivity))
    | true =>
      have hfx : fe p e ≤ x := Nat.le_of_ble_eq_true hb
      simp only [cond_true]
      rw [hsplit, Finset.filter_insert, if_pos hfx, Finset.sum_insert (by simp [hnot]), mul_add]
      push_cast
      have hnext : cond (decide (e = 0)) (p - 1) (fe p e * p) = fe p (e + 1) := (fe_succ p e).symm
      rw [hnext]
      have h2 := ih (e + 1)
      have hdec : decide (e + 1 = 0) = false := by simp
      rw [hdec] at h2
      exact add_le_add (le_of_le_of_eq (term_le SC ps hps t ht (fe_pos hp e) hfx) (mul_div_assoc _ _ _)) h2

/-- one level: a passed check turns NodeOK of the next table into a bound for every row -/
theorem level_sound (SC p : ℕ) (ps : List ℕ) (hps : ∀ q ∈ p :: ps, q.Prime) (hnd : (p :: ps).Nodup)
    (cur : List (ℕ × ℕ)) (t : Tr) (ht : NodeOK SC ps t) (hok : levelOK p cur t SC = true) :
    ∀ r ∈ cur, (r.2 : ℝ) ≤ SC * Hs (p :: ps) r.1 := by
  intro r hr
  have hp : p.Prime := hps p (by simp)
  have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
  have h1 := levelOK_spec p cur t SC hok r hr
  have h2 := rowSum_le SC p hp ps hps' t ht r.1 64 0
  have hf0 : fe p 0 = 1 := by simp [fe]
  rw [hf0] at h2
  simp only [decide_true, Nat.zero_add] at h2
  have h3 := Hs_cons_ge p ps hps hnd r.1
  have hI : Finset.Ico 0 64 = Finset.range 64 := by ext; simp
  rw [hI] at h2
  calc (r.2 : ℝ) ≤ (rowSum p r.1 t SC 64 1 true : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ ≤ SC * Hs (p :: ps) r.1 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg SC)

/-- in-order list of a tree -/
def flat : Tr → List (ℕ × ℕ)
  | .lf => []
  | .nd l k v r => flat l ++ (k, v) :: flat r

theorem tall_of_flat (P : ℕ → ℕ → Prop) : ∀ t : Tr, (∀ r ∈ flat t, P r.1 r.2) → TAll P t
  | .lf, _ => trivial
  | .nd l k v r, h => ⟨tall_of_flat P l (fun x hx => h x (by simp [flat, hx])),
      h (k, v) (by simp [flat]), tall_of_flat P r (fun x hx => h x (by simp [flat, hx]))⟩

/-- empty table: NodeOK holds trivially -/
theorem nodeOK_lf (SC : ℕ) (ps : List ℕ) : NodeOK SC ps .lf := trivial

end MSU
#print axioms MSU.level_sound
#print axioms MSU.tall_of_flat
#print axioms MSU.rowSum_le
