import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Lemma S_m (D-O, I6_STATUS sec. 4.1): Lemma S on boxes in `d` dimensions (helper R1-J5, 25 Dec 2026)

Setting: `N`, `H` finite measures on `Fin d → ℝ`, box `B = ∏ (a i, b i]` with every side `b i − a i ≥ δ > 0`.
Hypothesis HL_∪ on half-open sub-boxes with all sides `≥ δ`: `|N(I) − H(I)| ≤ ε H(I)`.
`G` continuous with `‖G s − G t‖ ≤ ∑ i, M i |s i − t i|` on `B` (the coordinate-by-coordinate mean-value
bound of a C¹ function, `M i = ‖∂_i G‖_∞`). Then
`‖∫_B G dN − ∫_B G dH‖ ≤ ε ∫_B ‖G‖ dH + 4(1+ε) δ (∑ i, M i) H(B)`.
Proof: cut side `i` into `n i = ⌊L_i/δ⌋₊` equal half-open pieces of length `l i ∈ [δ, 2δ]`; the product
cells are disjoint and cover `B` (`box_eq_biUnion_cells`, `cells_pairwiseDisjoint`); on each cell use the
top corner as the point `c` (`cell_bound`). No null-hyperplane hypothesis on `H` and no `ε ≤ 1` are needed,
because the pieces are half-open.
-/

namespace Erdos417LemmaSm

open MeasureTheory Set

/-- The `k`-th half-open piece `(a + k l, a + (k+1) l]` of a side. -/
def piece (a l : ℝ) (k : ℕ) : Set ℝ := Ioc (a + k * l) (a + (k + 1) * l)

theorem piece_cover (a l : ℝ) (hl : 0 < l) (n : ℕ) (x : ℝ) (hx : x ∈ Ioc a (a + n * l)) :
    ∃ k : Fin n, x ∈ piece a l k := by
  set r : ℝ := (x - a) / l with hr
  have hxr : x - a = r * l := by rw [hr]; field_simp
  have hr0 : 0 < r := div_pos (by linarith [hx.1]) hl
  have hrn : r ≤ n := by
    rw [hr, div_le_iff₀ hl]; linarith [hx.2]
  have hc1 : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr0).ne'
  have hcn : ⌈r⌉₊ ≤ n := Nat.ceil_le.mpr hrn
  refine ⟨⟨⌈r⌉₊ - 1, by omega⟩, ?_⟩
  have hk : ((⌈r⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈r⌉₊ : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hc1]
  have hlo : ((⌈r⌉₊ - 1 : ℕ) : ℝ) < r := by
    have := Nat.ceil_lt_add_one hr0.le; linarith
  have hhi : r ≤ ((⌈r⌉₊ - 1 : ℕ) : ℝ) + 1 := by rw [hk]; exact Nat.le_ceil r
  simp only [piece, mem_Ioc]
  constructor
  · have := mul_lt_mul_of_pos_right hlo hl; linarith
  · have := mul_le_mul_of_nonneg_right hhi hl.le; linarith

theorem piece_disjoint (a l : ℝ) (hl : 0 < l) {k k' : ℕ} (hne : k ≠ k') :
    Disjoint (piece a l k) (piece a l k') := by
  have key : ∀ {p q : ℕ}, p < q → Disjoint (piece a l p) (piece a l q) := by
    intro p q hpq
    have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    have := mul_le_mul_of_nonneg_right hpq' hl.le
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp only [piece, mem_Ioc] at hx hx'
    linarith [hx.2, hx'.1]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h
  · exact (key h).symm

theorem piece_subset (a l : ℝ) (hl : 0 < l) {n k : ℕ} (hk : k < n) :
    piece a l k ⊆ Ioc a (a + n * l) := by
  intro x hx
  simp only [piece, mem_Ioc] at hx ⊢
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h1 : 0 ≤ (k : ℝ) * l := mul_nonneg (Nat.cast_nonneg k) hl.le
  have h2 := mul_le_mul_of_nonneg_right hk' hl.le
  constructor <;> linarith [hx.1, hx.2]

variable {d : ℕ}

/-- The product cell with multi-index `k`. -/
def cell (a l : Fin d → ℝ) {n : Fin d → ℕ} (k : (i : Fin d) → Fin (n i)) : Set (Fin d → ℝ) :=
  univ.pi fun i => piece (a i) (l i) (k i)

/-- **Combinatorial core 1**: the cells cover the box exactly. -/
theorem box_eq_biUnion_cells (a l : Fin d → ℝ) (hl : ∀ i, 0 < l i) (n : Fin d → ℕ) :
    (univ.pi fun i => Ioc (a i) (a i + n i * l i)) =
      ⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))), cell a l k := by
  ext x
  simp only [mem_univ_pi, mem_iUnion, Finset.mem_univ, exists_prop, true_and, cell]
  constructor
  · intro hx
    choose k hk using fun i => piece_cover (a i) (l i) (hl i) (n i) (x i) (hx i)
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩ i
    exact piece_subset (a i) (l i) (hl i) (k i).isLt (hk i)

/-- **Combinatorial core 2**: distinct cells are disjoint. -/
theorem cells_pairwiseDisjoint (a l : Fin d → ℝ) (hl : ∀ i, 0 < l i) (n : Fin d → ℕ) :
    Set.Pairwise (((Finset.univ : Finset ((i : Fin d) → Fin (n i)))) : Set ((i : Fin d) → Fin (n i)))
      (Function.onFun Disjoint fun k => cell a l k) := by
  intro k _ k' _ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hd := piece_disjoint (a i) (l i) (hl i) (fun h => hi (Fin.ext h))
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  exact Set.disjoint_left.mp hd ((mem_univ_pi.mp hx) i) ((mem_univ_pi.mp hx') i)

theorem cell_measurable (a l : Fin d → ℝ) {n : Fin d → ℕ} (k : (i : Fin d) → Fin (n i)) :
    MeasurableSet (cell a l k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- **Combinatorial core 3**: side lengths. With `n = ⌊L/δ⌋₊` and `l = L/n`: `n ≥ 1`, `n l = L`,
`δ ≤ l ≤ 2δ`. -/
theorem side_step (L δ : ℝ) (hδ : 0 < δ) (hL : δ ≤ L) :
    1 ≤ ⌊L / δ⌋₊ ∧ (⌊L / δ⌋₊ : ℝ) * (L / ⌊L / δ⌋₊) = L ∧
      δ ≤ L / ⌊L / δ⌋₊ ∧ L / ⌊L / δ⌋₊ ≤ 2 * δ := by
  set n : ℕ := ⌊L / δ⌋₊ with hn
  have hq1 : (1 : ℝ) ≤ L / δ := by rw [le_div_iff₀ hδ]; linarith
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hq1)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hnle : (n : ℝ) ≤ L / δ := Nat.floor_le (div_nonneg (by linarith) hδ.le)
  have hlt : L / δ < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at hnle
  rw [div_lt_iff₀ hδ] at hlt
  refine ⟨hn1, by field_simp, ?_, ?_⟩
  · rw [le_div_iff₀ hnpos]; linarith
  · rw [div_le_iff₀ hnpos]; nlinarith

/-- One cell: any measurable `C`, a point `c`, `‖G t − G c‖ ≤ D` on `C`, HL on `C`. -/
theorem cell_bound {X : Type*} [MeasurableSpace X] {N H : Measure X} [IsFiniteMeasure N]
    [IsFiniteMeasure H] (G : X → ℂ) (C : Set X) (hC : MeasurableSet C) (c : X) (ε D : ℝ)
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (iN : IntegrableOn G C N) (iH : IntegrableOn G C H)
    (hLip : ∀ t ∈ C, ‖G t - G c‖ ≤ D)
    (hHL : |N.real C - H.real C| ≤ ε * H.real C) :
    ‖(∫ t in C, G t ∂N) - ∫ t in C, G t ∂H‖ ≤
      ε * ∫ t in C, ‖G t‖ ∂H + 2 * (1 + ε) * D * H.real C := by
  have cN : IntegrableOn (fun _ : X => G c) C N := (integrable_const (G c)).integrableOn
  have cH : IntegrableOn (fun _ : X => G c) C H := (integrable_const (G c)).integrableOn
  have eN : ∫ t in C, G t ∂N = (∫ t in C, (G t - G c) ∂N) + N.real C • G c := by
    rw [integral_sub iN cN, setIntegral_const, sub_add_cancel]
  have eH : ∫ t in C, G t ∂H = (∫ t in C, (G t - G c) ∂H) + H.real C • G c := by
    rw [integral_sub iH cH, setIntegral_const, sub_add_cancel]
  have bN : ‖∫ t in C, (G t - G c) ∂N‖ ≤ D * N.real C :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top N _) hLip
  have bH : ‖∫ t in C, (G t - G c) ∂H‖ ≤ D * H.real C :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top H _) hLip
  have hJ : ‖G c‖ * H.real C ≤ (∫ t in C, ‖G t‖ ∂H) + D * H.real C := by
    have cH' : IntegrableOn (fun _ : X => D) C H := (integrable_const _).integrableOn
    have cH'' : IntegrableOn (fun _ : X => ‖G c‖) C H := (integrable_const _).integrableOn
    have h1 : ∫ t in C, ‖G c‖ ∂H ≤ ∫ t in C, (‖G t‖ + D) ∂H := by
      refine setIntegral_mono_on cH'' (iH.norm.add cH') hC fun t ht => ?_
      have h2 : ‖G c‖ ≤ ‖G t‖ + ‖G t - G c‖ := by
        calc ‖G c‖ = ‖G t - (G t - G c)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖G t‖ + ‖G t - G c‖ := norm_sub_le _ _
      linarith [hLip t ht]
    rw [setIntegral_const, integral_add iH.norm cH', setIntegral_const] at h1
    rw [smul_eq_mul, smul_eq_mul] at h1
    linarith
  have eX : (∫ t in C, G t ∂N) - ∫ t in C, G t ∂H =
      ((N.real C - H.real C : ℝ) : ℂ) * G c +
        ((∫ t in C, (G t - G c) ∂N) - ∫ t in C, (G t - G c) ∂H) := by
    rw [eN, eH, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have nX : ‖(∫ t in C, G t ∂N) - ∫ t in C, G t ∂H‖ ≤
      |N.real C - H.real C| * ‖G c‖ + D * N.real C + D * H.real C := by
    rw [eX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le (∫ t in C, (G t - G c) ∂N) (∫ t in C, (G t - G c) ∂H)]
  have hNle : N.real C ≤ (1 + ε) * H.real C := by
    have := (abs_le.mp hHL).2; linarith
  have hgn := norm_nonneg (G c)
  have k0 : |N.real C - H.real C| * ‖G c‖ ≤ ε * (‖G c‖ * H.real C) := by
    calc |N.real C - H.real C| * ‖G c‖ ≤ (ε * H.real C) * ‖G c‖ :=
          mul_le_mul_of_nonneg_right hHL hgn
      _ = ε * (‖G c‖ * H.real C) := by ring
  have k1 : ε * (‖G c‖ * H.real C) ≤ ε * ((∫ t in C, ‖G t‖ ∂H) + D * H.real C) :=
    mul_le_mul_of_nonneg_left hJ hε
  have k2 : D * N.real C ≤ D * ((1 + ε) * H.real C) := mul_le_mul_of_nonneg_left hNle hD
  nlinarith [nX, k0, k1, k2]

/-- **Lemma S_m** (D-O, I6_STATUS sec. 4.1), boxes in `d` dimensions, with the cell-cutting step. -/
theorem lemmaSm {N H : Measure (Fin d → ℝ)} [IsFiniteMeasure N] [IsFiniteMeasure H]
    (G : (Fin d → ℝ) → ℂ) (hG : Continuous G) (a b : Fin d → ℝ) (ε δ : ℝ) (M : Fin d → ℝ)
    (hδ : 0 < δ) (hL : ∀ i, δ ≤ b i - a i) (hε : 0 ≤ ε) (hM : ∀ i, 0 ≤ M i)
    (hLip : ∀ s ∈ univ.pi (fun i => Ioc (a i) (b i)), ∀ t ∈ univ.pi (fun i => Ioc (a i) (b i)),
      ‖G s - G t‖ ≤ ∑ i, M i * |s i - t i|)
    (hHL : ∀ x y : Fin d → ℝ, (∀ i, a i ≤ x i) → (∀ i, y i ≤ b i) → (∀ i, δ ≤ y i - x i) →
      |N.real (univ.pi fun i => Ioc (x i) (y i)) - H.real (univ.pi fun i => Ioc (x i) (y i))| ≤
        ε * H.real (univ.pi fun i => Ioc (x i) (y i))) :
    ‖(∫ t in univ.pi (fun i => Ioc (a i) (b i)), G t ∂N) -
        ∫ t in univ.pi (fun i => Ioc (a i) (b i)), G t ∂H‖ ≤
      ε * (∫ t in univ.pi (fun i => Ioc (a i) (b i)), ‖G t‖ ∂H) +
        4 * (1 + ε) * δ * (∑ i, M i) * H.real (univ.pi fun i => Ioc (a i) (b i)) := by
  set B : Set (Fin d → ℝ) := univ.pi (fun i => Ioc (a i) (b i)) with hBdef
  set n : Fin d → ℕ := fun i => ⌊(b i - a i) / δ⌋₊ with hn
  set l : Fin d → ℝ := fun i => (b i - a i) / n i with hl
  have hs : ∀ i, 1 ≤ n i ∧ (n i : ℝ) * l i = b i - a i ∧ δ ≤ l i ∧ l i ≤ 2 * δ :=
    fun i => side_step (b i - a i) δ hδ (hL i)
  have hlpos : ∀ i, 0 < l i := fun i => lt_of_lt_of_le hδ (hs i).2.2.1
  have hb : (fun i => a i + n i * l i) = b := by
    funext i; linarith [(hs i).2.1]
  have hB : B = ⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))), cell a l k := by
    rw [hBdef, ← box_eq_biUnion_cells a l hlpos n]
    congr 1; funext i; rw [← hb]
  have hdisj := cells_pairwiseDisjoint a l hlpos n
  have hmeas : ∀ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))), MeasurableSet (cell a l k) :=
    fun k _ => cell_measurable a l k
  have hcellB : ∀ k : (i : Fin d) → Fin (n i), cell a l k ⊆ B := by
    intro k
    rw [hB]
    exact Set.subset_biUnion_of_mem (u := fun k => cell a l k) (Finset.mem_coe.mpr (Finset.mem_univ k))
  have hBIcc : B ⊆ Icc a b := by
    intro x hx
    exact ⟨fun i => ((mem_univ_pi.mp hx) i).1.le, fun i => ((mem_univ_pi.mp hx) i).2⟩
  have iN : IntegrableOn G B N :=
    (hG.continuousOn.integrableOn_compact isCompact_Icc).mono_set hBIcc
  have iH : IntegrableOn G B H :=
    (hG.continuousOn.integrableOn_compact isCompact_Icc).mono_set hBIcc
  have iHn : IntegrableOn (fun t => ‖G t‖) B H := Integrable.norm iH
  have i1 : IntegrableOn (fun _ => (1 : ℝ)) B H := (integrable_const _).integrableOn
  have hHB : H.real B = ∫ t in B, (1 : ℝ) ∂H := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hHC : ∀ k : (i : Fin d) → Fin (n i), H.real (cell a l k) = ∫ t in cell a l k, (1 : ℝ) ∂H := by
    intro k; rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hHB]
  rw [hB] at iN iH iHn i1 ⊢
  rw [integral_biUnion_finset _ hmeas hdisj (fun k _ => iN.mono_set (subset_biUnion_of_mem
      (u := fun k => cell a l k) (Finset.mem_coe.mpr (Finset.mem_univ k)))),
    integral_biUnion_finset _ hmeas hdisj (fun k _ => iH.mono_set (subset_biUnion_of_mem
      (u := fun k => cell a l k) (Finset.mem_coe.mpr (Finset.mem_univ k)))),
    integral_biUnion_finset _ hmeas hdisj (fun k _ => iHn.mono_set (subset_biUnion_of_mem
      (u := fun k => cell a l k) (Finset.mem_coe.mpr (Finset.mem_univ k)))),
    integral_biUnion_finset _ hmeas hdisj (fun k _ => i1.mono_set (subset_biUnion_of_mem
      (u := fun k => cell a l k) (Finset.mem_coe.mpr (Finset.mem_univ k))))]
  rw [← Finset.sum_sub_distrib]
  have hΓ : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM i
  have hpiece : ∀ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))),
      ‖(∫ t in cell a l k, G t ∂N) - ∫ t in cell a l k, G t ∂H‖ ≤
        ε * (∫ t in cell a l k, ‖G t‖ ∂H) +
          4 * (1 + ε) * δ * (∑ i, M i) * ∫ t in cell a l k, (1 : ℝ) ∂H := by
    intro k _
    set c : Fin d → ℝ := fun i => a i + ((k i : ℕ) + 1) * l i with hc
    have hcC : c ∈ cell a l k := by
      refine mem_univ_pi.mpr fun i => ?_
      simp only [piece, mem_Ioc, hc]
      constructor <;> nlinarith [hlpos i]
    have hD : ∀ t ∈ cell a l k, ‖G t - G c‖ ≤ 2 * δ * ∑ i, M i := by
      intro t ht
      have h1 := hLip t (hcellB k ht) c (hcellB k hcC)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hti := (mem_univ_pi.mp ht) i
      simp only [piece, mem_Ioc] at hti
      have hab : |t i - c i| ≤ 2 * δ := by
        rw [abs_le]; simp only [hc]
        constructor <;> nlinarith [(hs i).2.2.2, hti.1, hti.2]
      nlinarith [hM i, abs_nonneg (t i - c i)]
    have hk1 : ∀ i, ((k i : ℕ) : ℝ) + 1 ≤ n i := fun i => by exact_mod_cast (k i).isLt
    have hHLk := hHL (fun i => a i + (k i : ℕ) * l i) (fun i => a i + ((k i : ℕ) + 1) * l i)
      (fun i => by have := mul_nonneg (Nat.cast_nonneg (k i : ℕ)) (hlpos i).le; linarith)
      (fun i => by
        have := mul_le_mul_of_nonneg_right (hk1 i) (hlpos i).le
        linarith [(hs i).2.1])
      (fun i => by nlinarith [(hs i).2.2.1])
    have := cell_bound G (cell a l k) (cell_measurable a l k) c ε (2 * δ * ∑ i, M i) hε
      (by positivity) (iN.mono_set (subset_biUnion_of_mem (u := fun k => cell a l k)
        (Finset.mem_coe.mpr (Finset.mem_univ k))))
      (iH.mono_set (subset_biUnion_of_mem (u := fun k => cell a l k)
        (Finset.mem_coe.mpr (Finset.mem_univ k)))) hD hHLk
    rw [← hHC k]
    calc _ ≤ _ := this
      _ = _ := by ring
  calc ‖∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))),
        ((∫ t in cell a l k, G t ∂N) - ∫ t in cell a l k, G t ∂H)‖
      ≤ ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))),
        ‖(∫ t in cell a l k, G t ∂N) - ∫ t in cell a l k, G t ∂H‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (n i))), (ε * (∫ t in cell a l k, ‖G t‖ ∂H) +
          4 * (1 + ε) * δ * (∑ i, M i) * ∫ t in cell a l k, (1 : ℝ) ∂H) := Finset.sum_le_sum hpiece
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Erdos417LemmaSm

#print axioms Erdos417LemmaSm.box_eq_biUnion_cells
#print axioms Erdos417LemmaSm.cells_pairwiseDisjoint
#print axioms Erdos417LemmaSm.side_step
#print axioms Erdos417LemmaSm.cell_bound
#print axioms Erdos417LemmaSm.lemmaSm

namespace Erdos417LemmaSm

open MeasureTheory Set

variable {d : ℕ}

/-- Coordinate-wise mean-value bound: partial-derivative bounds give the `hLip` hypothesis of `lemmaSm`. -/
theorem lip_of_partials (G : (Fin d → ℝ) → ℂ) (hdiff : Differentiable ℝ G) (M : Fin d → ℝ)
    (hpar : ∀ x i, ‖fderiv ℝ G x (Pi.single i 1)‖ ≤ M i) (s t : Fin d → ℝ) :
    ‖G s - G t‖ ≤ ∑ i, M i * |s i - t i| := by
  have hop : ∀ x (v : Fin d → ℝ), ‖fderiv ℝ G x v‖ ≤ ∑ i, M i * |v i| := by
    intro x v
    have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
      ext j; simp [Pi.single_apply, Finset.sum_apply]
    rw [hv, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have : (∑ k, v k • (Pi.single k (1 : ℝ) : Fin d → ℝ)) i = v i := by
      simp [Pi.single_apply, Finset.sum_apply]
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpar x i) (abs_nonneg _)
  set g : ℝ → ℂ := fun u => G (t + u • (s - t)) with hg
  have hgd : ∀ u, HasDerivAt g (fderiv ℝ G (t + u • (s - t)) (s - t)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => t + u • (s - t)) ((1 : ℝ) • (s - t)) u :=
      ((hasDerivAt_id u).smul_const (s - t)).const_add t
    rw [one_smul] at h1
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt u h1
  have hb : ∀ u ∈ (univ : Set ℝ), ‖deriv g u‖ ≤ ∑ i, M i * |s i - t i| := by
    intro u _
    rw [(hgd u).deriv]
    simpa [Pi.sub_apply] using hop (t + u • (s - t)) (s - t)
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (s := univ)
    (fun u _ => (hgd u).differentiableAt) hb convex_univ (mem_univ 0) (mem_univ 1)
  simpa [hg] using this

/-- **Lemma S_m, C¹ form**: `G` differentiable with `‖∂_i G‖ ≤ M i` everywhere. -/
theorem lemmaSm_C1 {N H : Measure (Fin d → ℝ)} [IsFiniteMeasure N] [IsFiniteMeasure H]
    (G : (Fin d → ℝ) → ℂ) (hdiff : Differentiable ℝ G) (a b : Fin d → ℝ) (ε δ : ℝ) (M : Fin d → ℝ)
    (hδ : 0 < δ) (hL : ∀ i, δ ≤ b i - a i) (hε : 0 ≤ ε) (hM : ∀ i, 0 ≤ M i)
    (hpar : ∀ x i, ‖fderiv ℝ G x (Pi.single i 1)‖ ≤ M i)
    (hHL : ∀ x y : Fin d → ℝ, (∀ i, a i ≤ x i) → (∀ i, y i ≤ b i) → (∀ i, δ ≤ y i - x i) →
      |N.real (univ.pi fun i => Ioc (x i) (y i)) - H.real (univ.pi fun i => Ioc (x i) (y i))| ≤
        ε * H.real (univ.pi fun i => Ioc (x i) (y i))) :
    ‖(∫ t in univ.pi (fun i => Ioc (a i) (b i)), G t ∂N) -
        ∫ t in univ.pi (fun i => Ioc (a i) (b i)), G t ∂H‖ ≤
      ε * (∫ t in univ.pi (fun i => Ioc (a i) (b i)), ‖G t‖ ∂H) +
        4 * (1 + ε) * δ * (∑ i, M i) * H.real (univ.pi fun i => Ioc (a i) (b i)) :=
  lemmaSm G hdiff.continuous a b ε δ M hδ hL hε hM
    (fun s _ t _ => lip_of_partials G hdiff M hpar s t) hHL

end Erdos417LemmaSm

#print axioms Erdos417LemmaSm.lip_of_partials
#print axioms Erdos417LemmaSm.lemmaSm_C1
