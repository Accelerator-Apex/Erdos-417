import Erdos417.Bound
import Erdos417.WeakDuality

/-!
# The middle step of the 1.1992347 bound (agent BD-1, 25 Dec 2026)

C-3PO's bound (BP12, checked in `000_check/BOUND_CHECK2.md`) has three parts:
1. (measure theory, NOT in Lean) for every phase `s` and every `ε > 0` there is an "LP world" `x`:
   a nonnegative vector, feasible for the finite LP `Mat x ≤ b` up to `ε`, with
   `R s ≥ 1 − c·x − 1.5T − ε`. It is built from the scale-averaged measure `ν` at phase `s`
   (masses of the types `E_d`, layers, images), using the pointwise lemmas
   (`doubling_transport`, `unitary_membership`, `pull_back`, `layer_step`, `two_mul_isTotient`),
   the dilation identity (`dilation_share`), Henriksson's `T` bound and Henriksson's (5);
2. (finite check, NOT in Lean) the dual certificate `y` of jcert3 (`y ≥ 0`, `Matᵀ y ≥ c`,
   `b·y ≤ LP_up`), and `1.5T ≤ T15_up`;
3. (Lean) robust weak duality turns 1 and 2 into `min R ≥ 1 − LP_up − T15_up`, and
   `limsup_bound_of_R_lower` + `final_bound` turn that into `limsup V/V′ < 1.1992347`.

This file proves part 3 with parts 1 and 2 as explicit hypotheses (`LPWorld`, `DualCert`,
and the rational bounds `LP_up`, `T15_up` of `WeakDuality.lean`).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Finset Erdos417WeakDuality
open scoped Topology

/-- **Robust weak duality.** If `x ≥ 0` satisfies `Mat x ≤ b + ε` (componentwise) and `y` is dual
feasible (`y ≥ 0`, `Matᵀ y ≥ c`), then `c·x ≤ b·y + ε Σᵢ yᵢ`. -/
theorem weak_duality_approx {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (ε : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, Mat i j * x j ≤ bv i + ε)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i) :
    ∑ j, cv j * x j ≤ ∑ i, bv i * y i + ε * ∑ i, y i := by
  calc ∑ j, cv j * x j ≤ ∑ j, (∑ i, Mat i j * y i) * x j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hATy j) (hx j)
    _ = ∑ i, (∑ j, Mat i j * x j) * y i := by
        simp only [sum_mul]; rw [sum_comm]; congr 1; ext i; congr 1; ext j; ring
    _ ≤ ∑ i, (bv i + ε) * y i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx i) (hy i)
    _ = ∑ i, bv i * y i + ε * ∑ i, y i := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- **The LP-world hypothesis** (part 1, the measure-theoretic content of C-3PO's argument; NOT
proved in Lean): at every phase `s ∈ [0,1)` and for every `ε > 0` there is a nonnegative `x`,
feasible for `Mat x ≤ b` up to `ε`, with `1 − c·x − T15 − ε ≤ R s`. -/
def LPWorld {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (T15 : ℝ) : Prop :=
  ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧
    (∀ i, ∑ j, Mat i j * x j ≤ bv i + ε) ∧ 1 - ∑ j, cv j * x j - T15 - ε ≤ R s

/-- **The dual certificate** (part 2; the finite check done by jcert3 / myck3, NOT in Lean):
`y ≥ 0`, `Matᵀ y ≥ c`, and dual objective `b·y ≤ LPub`. -/
def DualCert {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (LPub : ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ j, cv j ≤ ∑ i, Mat i j * y i) ∧ ∑ i, bv i * y i ≤ LPub

/-- **Middle step, general form.** An LP world at every phase plus a dual certificate give
`R s ≥ 1 − LPub − T15ub` for every phase `s`. -/
theorem min_R_ge_of_LP {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 LPub T15ub : ℝ)
    (hW : LPWorld Mat bv cv T15) (hD : DualCert Mat bv cv y LPub) (hT : T15 ≤ T15ub)
    (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    1 - LPub - T15ub ≤ R s := by
  obtain ⟨hy, hATy, hdual⟩ := hD
  have hY : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h1 : (1 + ∑ i, y i) ≠ 0 := by linarith
  have hε : 0 < δ / (1 + ∑ i, y i) := div_pos hδ (by linarith)
  obtain ⟨x, hx, hAx, hRx⟩ := hW s hs _ hε
  have hwd := weak_duality_approx Mat bv cv x y _ hx hAx hy hATy
  have hεY : δ / (1 + ∑ i, y i) * ∑ i, y i + δ / (1 + ∑ i, y i) = δ := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1]; ring
  linarith

/-- **Middle step with the BP12 numbers**: `min_s R(s) ≥ 1 − 0.1640837067 − 0.0020510987`. -/
theorem min_R_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ)
    (hW : LPWorld Mat bv cv T15) (hD : DualCert Mat bv cv y (LP_up : ℝ))
    (hT : T15 ≤ (T15_up : ℝ)) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, 1 - (LP_up : ℝ) - (T15_up : ℝ) ≤ R s :=
  fun s hs => min_R_ge_of_LP Mat bv cv y T15 _ _ hW hD hT s hs

/-- **`limsup V/V′ < 1.1992347`**, from the LP world (part 1) and the certificate numbers
(part 2: dual feasibility of `y`, `b·y ≤ LP_up = 1640837067/10¹⁰`, `T15 ≤ T15_up = 20510987/10¹⁰`).
Conclusion: there is `L < 1.1992347` with `V(x)/V′(x) ≤ L` for all large `x`. -/
theorem limsup_lt_1_1992347 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Mat : ι → κ → ℝ) (bv : ι → ℝ) (cv : κ → ℝ) (y : ι → ℝ) (T15 : ℝ)
    (hW : LPWorld Mat bv cv T15)
    (hy : ∀ i, 0 ≤ y i) (hATy : ∀ j, cv j ≤ ∑ i, Mat i j * y i)
    (hdual : ∑ i, bv i * y i ≤ (LP_up : ℝ)) (hT : T15 ≤ (T15_up : ℝ)) :
    ∃ L : ℝ, L < 11992347 / 10 ^ 7 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L := by
  have hc0pos : (0 : ℝ) < 1 - (LP_up : ℝ) - (T15_up : ℝ) := by
    unfold LP_up T15_up; push_cast; norm_num
  have hR := min_R_ge Mat bv cv y T15 hW ⟨hy, hATy, hdual⟩ hT
  have hq : 1 / (1 - (LP_up : ℝ) - (T15_up : ℝ)) < 11992347 / 10 ^ 7 :=
    final_bound _ _ le_rfl le_rfl
  refine ⟨1 / (1 - (LP_up : ℝ) - (T15_up : ℝ)) +
      (11992347 / 10 ^ 7 - 1 / (1 - (LP_up : ℝ) - (T15_up : ℝ))) / 2, by linarith, ?_⟩
  exact limsup_bound_of_R_lower hc0pos hR _ (by linarith)

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.weak_duality_approx
#print axioms OAI.TotientAsymptotic.Erdos417F.min_R_ge_of_LP
#print axioms OAI.TotientAsymptotic.Erdos417F.min_R_ge
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_1992347
