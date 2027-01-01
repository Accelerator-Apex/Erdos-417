import Erdos417.PointwiseLossProof

/-!
# Certificate maps for C-3PO's layered LP (helper EV-9D9, 25 Dec 2026)

For a finite certificate table (listed types `Ts`, tracked image types `Is`, bucket thresholds
`thr : Fin (nb+1) → ℝ` with the last one `≥ 1`, number of layers `J`) we define, with the TRUE
noncomputable `typ`, `mS`, `lossB`, `l2`:

* `tcls d` : `some d` if `d ∈ Ts`, else `none` (the tail class sigma);
* `dep u` : least `j` with `u ∉ 2^{j+1} T`, and `lay u = min (dep u) J : Fin (J+1)`
  (layer `J` = "`J` or more", NOTES BP8);
* `cls0 v = (tcls (typ v), 0)`, `src u = (tcls (typ u), lay u)`,
  `img u = imgOf (tcls (typ (2u)))` (tracked image, else the least bucket whose threshold is
  `≥ lossB`, sigma to the last bucket);
* costs `cB (o, j) = lossB o` / `1`, `cS (o, j) = l2 o` / `1`, `cI = lossB` (tracked) / `thr b`.

PROVED (no numeric input): `hB_cert`, `hS_cert`, `hI_cert` (the three dominance hypotheses of
`limsup_lt_1_1992347_lp'`), nonnegativity of the costs, and the layer facts
`dep_two_mul`, `lay_two_mul`, `layer_iff_dep`, `pow_iff_dep`, `inTwoT_of_dep_pos`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open scoped Classical

/-! ## Cost bounds that hold for every `d` -/

lemma lossB_le_one (S : Set ℕ) (d : ℕ) : lossB S d ≤ 1 := by
  unfold lossB
  have : 0 ≤ (d : ℝ) / mS S d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma l2_le_one (S : Set ℕ) (d : ℕ) : l2 S d ≤ 1 := by
  unfold l2
  have : 0 ≤ (2 * d : ℝ) / mS S (2 * d) := div_nonneg (by positivity) (Nat.cast_nonneg _)
  linarith

lemma ratio_mS_le_one (S : Set ℕ) (d : ℕ) : (d : ℝ) / mS S d ≤ 1 := by
  by_cases h : ∃ n, 0 < n ∧ Erdos417.BC.PrimesIn S n ∧ n.totient = d
  · obtain ⟨hm0, -, hmφ, -⟩ := mS_spec h
    rw [div_le_one (by exact_mod_cast hm0)]
    have := Nat.totient_le (mS S d)
    rw [hmφ] at this
    exact_mod_cast this
  · unfold mS
    rw [dif_neg h]
    simp

lemma lossB_nonneg (S : Set ℕ) (d : ℕ) : 0 ≤ lossB S d := by
  unfold lossB; linarith [ratio_mS_le_one S d]

lemma l2_nonneg (S : Set ℕ) (d : ℕ) : 0 ≤ l2 S d := by
  unfold l2
  have := ratio_mS_le_one S (2 * d)
  push_cast at this
  linarith

/-! ## The certificate table -/

/-- the table parameters of a layered certificate -/
structure CertTable where
  S : Set ℕ
  Ts : Finset ℕ
  Is : Finset ℕ
  nb : ℕ
  thr : Fin (nb + 1) → ℝ
  J : ℕ

namespace CertTable

variable (C : CertTable)

/-- source/type class: a listed type, or `none` = sigma -/
abbrev TC := Option {d // d ∈ C.Ts}
/-- `ι` : (type class, layer) -/
abbrev Iota := C.TC × Fin (C.J + 1)
/-- `γ` : tracked image type, or bucket -/
abbrev Gam := {d // d ∈ C.Is} ⊕ Fin (C.nb + 1)

noncomputable def tcls (d : ℕ) : C.TC := if h : d ∈ C.Ts then some ⟨d, h⟩ else none

/-- least bucket whose threshold is `≥ L` (the last bucket if none) -/
noncomputable def bucket (L : ℝ) : Fin (C.nb + 1) :=
  if h : (Finset.univ.filter fun b => L ≤ C.thr b).Nonempty then
    (Finset.univ.filter fun b => L ≤ C.thr b).min' h
  else Fin.last C.nb

lemma le_thr_bucket {L : ℝ} (h : L ≤ C.thr (Fin.last C.nb)) : L ≤ C.thr (C.bucket L) := by
  have hne : (Finset.univ.filter fun b => L ≤ C.thr b).Nonempty :=
    ⟨Fin.last C.nb, by simp [h]⟩
  unfold bucket
  rw [dif_pos hne]
  have := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at this
  exact this.2

/-- image class of a type class -/
noncomputable def imgOf : C.TC → C.Gam
  | none => Sum.inr (Fin.last C.nb)
  | some d => if h : d.1 ∈ C.Is then Sum.inl ⟨d.1, h⟩ else Sum.inr (C.bucket (lossB C.S d.1))

/-! ### Layers -/

lemma exists_not_pow (u : ℕ) : ∃ j, ¬ dil (2 ^ (j + 1)) IsTotient u := by
  refine ⟨u, fun ⟨hd, ht⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    obtain ⟨n, hn, hφ⟩ := ht
    simp at hφ
    omega
  · have h1 := Nat.le_of_dvd h0 hd
    have h2 : u < 2 ^ (u + 1) := by
      calc u < 2 ^ u := Nat.lt_two_pow_self
        _ ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- `dep u` = least `j` with `u ∉ 2^{j+1} T` -/
noncomputable def dep (u : ℕ) : ℕ := Nat.find (exists_not_pow u)

/-- nesting `2^j T ⊆ 2^i T` for `i ≤ j` -/
lemma dil_pow_mono {i j : ℕ} (hij : i ≤ j) {u : ℕ} (h : dil (2 ^ j) IsTotient u) :
    dil (2 ^ i) IsTotient u := by
  obtain ⟨w, hw, rfl⟩ := (dil_iff (by positivity) _ u).mp h
  refine (dil_iff (by positivity) _ _).mpr ⟨2 ^ (j - i) * w, pow_two_mul_isTotient _ hw, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]

lemma pow_of_le_dep {u : ℕ} (hu : IsTotient u) {i : ℕ} (hi : i ≤ dep u) :
    dil (2 ^ i) IsTotient u := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    refine ⟨one_dvd _, ?_⟩
    simpa using hu
  · have := Nat.find_min (exists_not_pow u) (show i - 1 < dep u by unfold dep at hi ⊢; omega)
    push_neg at this
    rwa [Nat.sub_add_cancel h0] at this

lemma not_pow_dep (u : ℕ) : ¬ dil (2 ^ (dep u + 1)) IsTotient u :=
  Nat.find_spec (exists_not_pow u)

lemma pow_iff_dep {u : ℕ} (hu : IsTotient u) (i : ℕ) :
    dil (2 ^ i) IsTotient u ↔ i ≤ dep u := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact not_pow_dep u (dil_pow_mono (by omega) h)
  · exact pow_of_le_dep hu

lemma layer_iff_dep (j : ℕ) (u : ℕ) : layer j u ↔ IsTotient u ∧ dep u = j := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu : IsTotient u := dil_pow_two_T j u h1
    refine ⟨hu, ?_⟩
    have a := (pow_iff_dep hu j).mp h1
    have b : ¬ (j + 1 ≤ dep u) := fun h => h2 ((pow_iff_dep hu (j + 1)).mpr h)
    omega
  · rintro ⟨hu, rfl⟩
    exact ⟨pow_of_le_dep hu le_rfl, not_pow_dep u⟩

lemma two_mul_dil_succ {u i : ℕ} (h : dil (2 ^ i) IsTotient u) :
    dil (2 ^ (i + 1)) IsTotient (2 * u) := by
  obtain ⟨w, hw, rfl⟩ := (dil_iff (by positivity) _ u).mp h
  exact (dil_iff (by positivity) _ _).mpr ⟨w, hw, by ring⟩

lemma dil_succ_two_mul {u i : ℕ} (h : dil (2 ^ (i + 1)) IsTotient (2 * u)) :
    dil (2 ^ i) IsTotient u := by
  obtain ⟨w, hw, hv⟩ := (dil_iff (by positivity) _ _).mp h
  refine (dil_iff (by positivity) _ _).mpr ⟨w, hw, ?_⟩
  rw [pow_succ] at hv
  have : 2 * u = 2 * (2 ^ i * w) := by rw [hv]; ring
  omega

/-- **Doubling raises the depth by one.** -/
lemma dep_two_mul {u : ℕ} (hu : IsTotient u) : dep (2 * u) = dep u + 1 := by
  have h2u : IsTotient (2 * u) := two_mul_isTotient hu
  have a : dep u + 1 ≤ dep (2 * u) :=
    (pow_iff_dep h2u _).mp (two_mul_dil_succ (pow_of_le_dep hu le_rfl))
  have b : ¬ (dep u + 2 ≤ dep (2 * u)) := fun h =>
    not_pow_dep u (dil_succ_two_mul ((pow_iff_dep h2u _).mpr h))
  omega

/-- layer index in `Fin (J+1)` -/
noncomputable def lay (u : ℕ) : Fin (C.J + 1) := ⟨min (dep u) C.J, by omega⟩

lemma lay_two_mul {u : ℕ} (hu : IsTotient u) :
    (C.lay (2 * u)).val = min ((C.lay u).val + 1) C.J := by
  simp only [lay, dep_two_mul hu]
  omega

lemma inTwoT_iff_dep {v : ℕ} (hv : IsTotient v) : inTwoT v ↔ 1 ≤ dep v := by
  rw [← pow_iff_dep hv 1]
  simp [inTwoT, dil]

/-! ### The maps -/

noncomputable def cls (v : ℕ) : C.TC := C.tcls (typ C.S v)
noncomputable def cls0 (v : ℕ) : C.Iota := (C.cls v, 0)
noncomputable def src (u : ℕ) : C.Iota := (C.cls u, C.lay u)
noncomputable def img (u : ℕ) : C.Gam := C.imgOf (C.cls (2 * u))

noncomputable def costB : C.TC → ℝ
  | none => 1
  | some d => lossB C.S d.1
noncomputable def costS : C.TC → ℝ
  | none => 1
  | some d => l2 C.S d.1

noncomputable def cB (i : C.Iota) : ℝ := C.costB i.1
noncomputable def cS (i : C.Iota) : ℝ := C.costS i.1
noncomputable def cI : C.Gam → ℝ
  | Sum.inl d => lossB C.S d.1
  | Sum.inr b => C.thr b

lemma cB_nonneg (i : C.Iota) : 0 ≤ C.cB i := by
  rcases i with ⟨_ | d, j⟩
  · simp [cB, costB]
  · exact lossB_nonneg _ _

lemma cS_nonneg (i : C.Iota) : 0 ≤ C.cS i := by
  rcases i with ⟨_ | d, j⟩
  · simp [cS, costS]
  · exact l2_nonneg _ _

lemma cI_nonneg (hthr : ∀ b, 0 ≤ C.thr b) (g : C.Gam) : 0 ≤ C.cI g := by
  rcases g with d | b
  · exact lossB_nonneg _ _
  · exact hthr b

lemma tcls_cost_B (d : ℕ) : lossB C.S d ≤ C.costB (C.tcls d) := by
  unfold tcls
  split_ifs with h
  · exact le_rfl
  · exact lossB_le_one _ _

lemma tcls_cost_S (d : ℕ) : l2 C.S d ≤ C.costS (C.tcls d) := by
  unfold tcls
  split_ifs with h
  · exact le_rfl
  · exact l2_le_one _ _

/-- **`hB` for the certificate maps** (no numeric input). -/
theorem hB_cert : ∀ v, IsTotient v → lossB C.S (typ C.S v) ≤ C.cB (C.cls0 v) :=
  fun v _ => C.tcls_cost_B _

/-- **`hS` for the certificate maps** (no numeric input). -/
theorem hS_cert : ∀ u, IsTotient u → l2 C.S (typ C.S u) ≤ C.cS (C.src u) :=
  fun u _ => C.tcls_cost_S _

/-- **`hI` for the certificate maps**, given only that the last threshold is `≥ 1`. -/
theorem hI_cert (hlast : 1 ≤ C.thr (Fin.last C.nb)) :
    ∀ u, IsTotient u → lossB C.S (typ C.S (2 * u)) ≤ C.cI (C.img u) := by
  intro u _
  have h1 := lossB_le_one C.S (typ C.S (2 * u))
  unfold img cls tcls
  split_ifs with h
  · simp only [imgOf]
    split_ifs with h'
    · exact le_rfl
    · exact C.le_thr_bucket (by linarith)
  · simp only [imgOf, cI]; linarith

end CertTable

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hB_cert
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hS_cert
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hI_cert
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.dep_two_mul
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.lay_two_mul
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.layer_iff_dep
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.pow_iff_dep
