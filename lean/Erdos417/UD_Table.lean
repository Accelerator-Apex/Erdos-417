import Erdos417.UD_Defs

/-! # U(D) lower bound: kernel-checkable tables and their soundness (SE-2, 26 Dec 2026)

Tables are lists of encoded entries `c = key * B + val` (`B = 10^32`), sorted by descending key.
`Good ps l` : every entry's value is at most `SC * Tm ps key` (`SC = 10^30`).
`go p xs ptrs` computes, for each query `x ∈ xs`, the lower bound
`Σ_e ⌊hv (x / φ(p^e)) / φ(p^e)⌋` where the `e`-th lookup is a merge-lookup in the `e`-th pointer list.
Soundness (`go_good`) only needs every pointer list to be `Good ps`; the query lists, the pointer
start positions and the data are irrelevant for soundness. -/

namespace OAI.TotientAsymptotic.Erdos417F
namespace UD

noncomputable section

/-- scale `10^30` -/
def SC : ℕ := 1000000000000000000000000000000
/-- encoding base `10^32` -/
def B : ℕ := 100000000000000000000000000000000

/-- closed form of `φ(p^e)` for prime `p`. -/
def fe (p e : ℕ) : ℕ := Bool.rec (Nat.mul (Nat.pow p (Nat.sub e 1)) (Nat.sub p 1)) 1 (Nat.beq e 0)

/-- drop leading entries whose key exceeds `q`. -/
def adv (q : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun c t ih => Bool.rec (c :: t) ih (Nat.blt q (Nat.div c B))) l

/-- value of the head entry if its key is `q`, else `0`. -/
def hv (q : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c _ _ => Bool.rec 0 (Nat.mod c B) (Nat.beq (Nat.div c B) q)) l

/-- one row: sum over exponents `e, e+1, ...` (one pointer per exponent). -/
def proc (p x : ℕ) (ptrs : List (List ℕ)) : ℕ → ℕ × List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ × List (List ℕ)) (fun _ => (0, []))
    (fun ptr rest ih e =>
      let f := fe p e
      Bool.rec (0, ptr :: rest)
        (let q := Nat.div x f
         let ptr' := adv q ptr
         let r := ih (Nat.succ e)
         (Nat.add (Nat.div (hv q ptr') f) r.1, ptr' :: r.2))
        (Nat.ble f x)) ptrs

/-- force `v` before returning `c`. -/
def strictC {α : Sort _} (v : ℕ) (c : α) : α := Bool.rec c c (Nat.beq v v)

def go (p : ℕ) (xs : List ℕ) : List (List ℕ) → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (List ℕ) → List (ℕ × ℕ)) (fun _ => [])
    (fun x _ ih ptrs => let r := proc p x ptrs 0; strictC r.1 ((x, r.1) :: ih r.2)) xs

def keysOf (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun c _ ih => Nat.div c B :: ih) l

/-- every data entry agrees with the aligned computed pair. -/
def chk (data : List ℕ) : List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun _ => true)
    (fun c _ ih o => List.rec (motive := fun _ => Bool) false
      (fun g gs _ => Bool.rec false (ih gs)
        (Bool.rec false (Nat.beq (Nat.mod c B) g.2) (Nat.beq (Nat.div c B) g.1))) o) data

/-- base level check (`ps = []`). -/
def baseChk (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun c _ ih => Bool.rec false ih (Nat.ble (Nat.mod c B) (Bool.rec 0 SC (Nat.ble 1 (Nat.div c B))))) l

def appL (a b : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) b (fun c _ ih => c :: ih) a

end

/-! ## Soundness -/

def Good (ps : List ℕ) (l : List ℕ) : Prop :=
  ∀ c ∈ l, ((c % B : ℕ) : ℝ) ≤ (SC : ℝ) * Tm ps (c / B)

def GoodP (ps : List ℕ) (o : List (ℕ × ℕ)) : Prop :=
  ∀ g ∈ o, (g.2 : ℝ) ≤ (SC : ℝ) * Tm ps g.1

theorem Tm_nonneg : ∀ (ps : List ℕ) (x : ℕ), 0 ≤ Tm ps x
  | [], x => by simp only [Tm]; split <;> norm_num
  | p :: ps, x => by
      simp only [Tm]
      exact Finset.sum_nonneg fun e _ => div_nonneg (Tm_nonneg ps _) (Nat.cast_nonneg _)

theorem Tm_zero : ∀ (ps : List ℕ), Tm ps 0 = 0
  | [] => by simp [Tm]
  | p :: ps => by simp [Tm, Tm_zero ps]

theorem fe_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : fe p e = (p ^ e).totient := by
  rcases e with _ | e
  · change 1 = _; simp
  · rw [Nat.totient_prime_pow_succ hp]
    show Nat.mul (Nat.pow p (Nat.sub (e+1) 1)) (Nat.sub p 1) = _
    simp

theorem fe_ge {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : e ≤ fe p e := by
  rcases e with _ | e
  · exact Nat.zero_le _
  · show e + 1 ≤ Nat.mul (Nat.pow p (Nat.sub (e+1) 1)) (Nat.sub p 1)
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.add_sub_cancel]
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
    have h3 : 1 ≤ p - 1 := by omega
    calc e + 1 ≤ p ^ e := by omega
      _ = p ^ e * 1 := by ring
      _ ≤ p ^ e * (p - 1) := Nat.mul_le_mul_left _ h3

theorem fe_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < fe p e := by
  rcases e with _ | e
  · show 0 < 1; omega
  · have := fe_ge hp (e+1); omega

theorem adv_sub (q : ℕ) : ∀ (l : List ℕ), ∀ c ∈ adv q l, c ∈ l
  | [] => by intro c hc; exact hc
  | d :: t => by
      intro c hc
      change c ∈ (Bool.rec (d :: t) (adv q t) (Nat.blt q (Nat.div d B)) : List ℕ) at hc
      cases h : Nat.blt q (Nat.div d B)
      · rw [h] at hc; exact hc
      · rw [h] at hc; exact List.mem_cons_of_mem _ (adv_sub q t c hc)

theorem good_sub {ps l l' : List ℕ} (h : Good ps l) (hs : ∀ c ∈ l', c ∈ l) : Good ps l' :=
  fun c hc => h c (hs c hc)

theorem hv_le {ps : List ℕ} (q : ℕ) : ∀ (l : List ℕ), Good ps l → (hv q l : ℝ) ≤ (SC : ℝ) * Tm ps q
  | [], _ => by
      show ((0 : ℕ) : ℝ) ≤ _
      simp only [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Tm_nonneg _ _)
  | d :: t, hg => by
      change ((Bool.rec 0 (Nat.mod d B) (Nat.beq (Nat.div d B) q) : ℕ) : ℝ) ≤ _
      cases h : Nat.beq (Nat.div d B) q
      · simp only [Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Tm_nonneg _ _)
      · have hq : d / B = q := Nat.eq_of_beq_eq_true h
        have := hg d (List.mem_cons_self ..)
        rw [hq] at this
        exact this

theorem proc_cons (p x : ℕ) (ptr : List ℕ) (rest : List (List ℕ)) (e : ℕ) :
    proc p x (ptr :: rest) e =
      if fe p e ≤ x then
        (hv (x / fe p e) (adv (x / fe p e) ptr) / fe p e + (proc p x rest (e+1)).1,
          adv (x / fe p e) ptr :: (proc p x rest (e+1)).2)
      else (0, ptr :: rest) := by
  change (Bool.rec _ _ (Nat.ble (fe p e) x) : ℕ × List (List ℕ)) = _
  cases h : Nat.ble (fe p e) x
  · have : ¬ fe p e ≤ x := by
      intro hh; have := Nat.ble_eq_true_of_le hh; rw [h] at this; exact absurd this (by decide)
    simp [this]
  · have : fe p e ≤ x := Nat.le_of_ble_eq_true h
    simp only [this, ite_true]
    rfl

theorem proc_bound {ps : List ℕ} {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ∀ (ptrs : List (List ℕ)) (e : ℕ), (∀ l ∈ ptrs, Good ps l) →
      ((proc p x ptrs e).1 : ℝ) ≤ (SC : ℝ) * ∑ i ∈ Finset.range ptrs.length,
          Tm ps (x / fe p (e + i)) / (fe p (e + i) : ℝ)
        ∧ ∀ l ∈ (proc p x ptrs e).2, Good ps l
  | [], e, _ => by
      refine ⟨?_, ?_⟩
      · show ((0 : ℕ) : ℝ) ≤ _; simp
      · intro l hl; exact absurd hl (by simp [proc])
  | ptr :: rest, e, hg => by
      have hp2 := hp.two_le
      have hrest : ∀ l ∈ rest, Good ps l := fun l hl => hg l (List.mem_cons_of_mem _ hl)
      have hptr : Good ps ptr := hg ptr (List.mem_cons_self ..)
      obtain ⟨ih1, ih2⟩ := proc_bound hp x rest (e+1) hrest
      have hnn : ∀ i, 0 ≤ Tm ps (x / fe p i) / (fe p i : ℝ) :=
        fun i => div_nonneg (Tm_nonneg _ _) (Nat.cast_nonneg _)
      have hsum : ∑ i ∈ Finset.range (ptr :: rest).length, Tm ps (x / fe p (e + i)) / (fe p (e + i) : ℝ)
          = Tm ps (x / fe p e) / (fe p e : ℝ) + ∑ i ∈ Finset.range rest.length,
              Tm ps (x / fe p (e + 1 + i)) / (fe p (e + 1 + i) : ℝ) := by
        rw [List.length_cons, Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro i _; rw [show e + (i + 1) = e + 1 + i by omega]
      rw [proc_cons]
      split_ifs with hf
      · refine ⟨?_, ?_⟩
        · rw [hsum]
          push_cast
          have hfpos : (0 : ℝ) < (fe p e : ℝ) := by exact_mod_cast fe_pos hp2 e
          have h1 : ((hv (x / fe p e) (adv (x / fe p e) ptr) / fe p e : ℕ) : ℝ)
              ≤ (SC : ℝ) * (Tm ps (x / fe p e) / (fe p e : ℝ)) := by
            calc ((hv (x / fe p e) (adv (x / fe p e) ptr) / fe p e : ℕ) : ℝ)
                ≤ (hv (x / fe p e) (adv (x / fe p e) ptr) : ℝ) / (fe p e : ℝ) := Nat.cast_div_le
              _ ≤ ((SC : ℝ) * Tm ps (x / fe p e)) / (fe p e : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hfpos.le
                  exact hv_le _ _ (good_sub hptr (adv_sub _ _))
              _ = _ := by ring
          rw [mul_add]
          exact add_le_add h1 ih1
        · intro l hl
          rcases List.mem_cons.mp hl with h | h
          · rw [h]; exact good_sub hptr (adv_sub _ _)
          · exact ih2 l h
      · refine ⟨?_, ?_⟩
        · show ((0 : ℕ) : ℝ) ≤ _
          simp only [Nat.cast_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hnn _)
        · exact hg

theorem sum_range_le_Tm {ps : List ℕ} {p : ℕ} (hp : p.Prime) (x n : ℕ) :
    ∑ i ∈ Finset.range n, Tm ps (x / fe p i) / (fe p i : ℝ) ≤ Tm (p :: ps) x := by
  have hp2 := hp.two_le
  have hT : Tm (p :: ps) x = ∑ i ∈ Finset.range (x + 1), Tm ps (x / fe p i) / (fe p i : ℝ) := by
    simp only [Tm]
    apply Finset.sum_congr rfl
    intro i _
    rw [fe_eq hp]
  rw [hT]
  have hnn : ∀ i, 0 ≤ Tm ps (x / fe p i) / (fe p i : ℝ) :=
    fun i => div_nonneg (Tm_nonneg _ _) (Nat.cast_nonneg _)
  rcases le_or_gt n (x + 1) with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun i _ _ => hnn i)
  · rw [← Finset.sum_range_add_sum_Ico _ h.le]
    have : ∑ i ∈ Finset.Ico (x + 1) n, Tm ps (x / fe p i) / (fe p i : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      have : x < fe p i := lt_of_lt_of_le (by omega) (fe_ge hp2 i)
      rw [Nat.div_eq_of_lt this, Tm_zero]; simp
    rw [this, add_zero]

theorem go_good {ps : List ℕ} {p : ℕ} (hp : p.Prime) :
    ∀ (xs : List ℕ) (ptrs : List (List ℕ)), (∀ l ∈ ptrs, Good ps l) → GoodP (p :: ps) (go p xs ptrs)
  | [], _, _ => by intro g hg; exact absurd hg (by simp [go])
  | x :: xs, ptrs, hg => by
      change GoodP (p :: ps) (strictC (proc p x ptrs 0).1 ((x, (proc p x ptrs 0).1) :: go p xs (proc p x ptrs 0).2))
      have hs : ∀ {α : Type} (v : ℕ) (c : α), strictC v c = c := by
        intro α v c; unfold strictC; cases Nat.beq v v <;> rfl
      rw [hs]
      obtain ⟨h1, h2⟩ := proc_bound hp x ptrs 0 hg
      intro g hgm
      rcases List.mem_cons.mp hgm with h | h
      · rw [h]
        simp only [zero_add] at h1
        calc ((proc p x ptrs 0).1 : ℝ) ≤ _ := h1
          _ ≤ (SC : ℝ) * Tm (p :: ps) x :=
            mul_le_mul_of_nonneg_left (sum_range_le_Tm hp x _) (Nat.cast_nonneg _)
      · exact go_good hp xs _ h2 g h

theorem chk_good {ps : List ℕ} : ∀ (data : List ℕ) (o : List (ℕ × ℕ)), chk data o = true → GoodP ps o → Good ps data
  | [], _, _, _ => by intro c hc; exact absurd hc (by simp)
  | c :: cs, [], h, _ => by exact absurd h (by simp [chk])
  | c :: cs, g :: gs, h, hg => by
      change (Bool.rec false (chk cs gs)
        (Bool.rec false (Nat.beq (Nat.mod c B) g.2) (Nat.beq (Nat.div c B) g.1)) : Bool) = true at h
      cases h1 : Nat.beq (Nat.div c B) g.1 <;> cases h2 : Nat.beq (Nat.mod c B) g.2 <;> simp only [h1, h2] at h
        <;> (try exact absurd h (by decide))
      have e1 : c / B = g.1 := Nat.eq_of_beq_eq_true h1
      have e2 : c % B = g.2 := Nat.eq_of_beq_eq_true h2
      intro d hd
      rcases List.mem_cons.mp hd with hd | hd
      · rw [hd, e1, e2]; exact hg g (List.mem_cons_self ..)
      · exact chk_good cs gs h (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) d hd

theorem baseChk_good : ∀ (l : List ℕ), baseChk l = true → Good [] l
  | [], _ => by intro c hc; exact absurd hc (by simp)
  | c :: cs, h => by
      change (Bool.rec false (baseChk cs)
        (Nat.ble (Nat.mod c B) (Bool.rec 0 SC (Nat.ble 1 (Nat.div c B)))) : Bool) = true at h
      cases h1 : Nat.ble (Nat.mod c B) (Bool.rec 0 SC (Nat.ble 1 (Nat.div c B))) <;> simp only [h1] at h
        <;> (try exact absurd h (by decide))
      intro d hd
      rcases List.mem_cons.mp hd with hd | hd
      · rw [hd]
        have hle := Nat.le_of_ble_eq_true h1
        simp only [Tm]
        cases h2 : Nat.ble 1 (Nat.div c B)
        · rw [h2] at hle
          have : ¬ 1 ≤ c / B := by
            intro hh; have := Nat.ble_eq_true_of_le hh; rw [show c / B = Nat.div c B from rfl, h2] at this
            exact absurd this (by decide)
          simp only [this, ite_false, mul_zero]
          have h0 : Nat.mod c B ≤ 0 := hle
          have : c % B = 0 := Nat.le_zero.mp h0
          rw [this]; simp
        · rw [h2] at hle
          have : 1 ≤ c / B := Nat.le_of_ble_eq_true h2
          simp only [this, ite_true, mul_one]
          exact_mod_cast hle
      · exact baseChk_good cs h d hd

theorem good_appL {ps : List ℕ} : ∀ (a b : List ℕ), Good ps a → Good ps b → Good ps (appL a b)
  | [], b, _, hb => hb
  | c :: a, b, ha, hb => by
      intro d hd
      change d ∈ c :: appL a b at hd
      rcases List.mem_cons.mp hd with hd | hd
      · exact ha d (hd ▸ List.mem_cons_self ..)
      · exact good_appL a b (fun d hd => ha d (List.mem_cons_of_mem _ hd)) hb d hd

theorem good_appL_left {ps : List ℕ} : ∀ (a b : List ℕ), Good ps (appL a b) → Good ps a
  | [], _, _ => by intro c hc; exact absurd hc (by simp)
  | c :: a, b, h => by
      intro d hd
      have h' : Good ps (c :: appL a b) := h
      rcases List.mem_cons.mp hd with hd | hd
      · exact h' d (hd ▸ List.mem_cons_self ..)
      · exact good_appL_left a b (fun d hd => h' d (List.mem_cons_of_mem _ hd)) d hd

theorem good_appL_right {ps : List ℕ} : ∀ (a b : List ℕ), Good ps (appL a b) → Good ps b
  | [], _, h => h
  | c :: a, b, h => by
      have h' : Good ps (c :: appL a b) := h
      exact good_appL_right a b (fun d hd => h' d (List.mem_cons_of_mem _ hd))

theorem good_nil (ps : List ℕ) : Good ps [] := by intro c hc; exact absurd hc (by simp)

/-- one block check gives `Good` of the block. -/
theorem block_good {ps : List ℕ} {p : ℕ} (hp : p.Prime) (blk : List ℕ) (ptrs : List (List ℕ))
    (hptrs : ∀ l ∈ ptrs, Good ps l) (h : chk blk (go p (keysOf blk) ptrs) = true) : Good (p :: ps) blk :=
  chk_good blk _ h (go_good hp _ ptrs hptrs)

end UD
end OAI.TotientAsymptotic.Erdos417F
