import Erdos417.TailLayer

/-!
# Fact M from the HL model formula (agent D-O, 25 Dec 2026)

The HL nominal deletion (`DO_I6/lvl2_z3500/deletion_z.py`, K2SO's `deletion.py`) is
`q(u) = 1 − Σ_m w_m Π_{t ∈ T} (1 − min(1, c_{m,t} / max(e^u + ℓ_{m,t}, 1)))`, where `w_m ≥ 0` are the
probabilities of the small part `m` of `Q − 1` (`Σ w_m = 1`), and `c_{m,t} = S(N_t) ≥ 0`.

* `qHL_antitone` (PROVED): `q` is nonincreasing in `u` (needs only `w ≥ 0`, `c ≥ 0`).
* `qHL_mem` (PROVED): `q(u) ∈ [0,1]` when moreover `Σ w = 1`.
* `factM_HL` (PROVED): on any nondecreasing grid `u_0 ≤ u_1 ≤ …`, with all truncated kernel sums
  `‖Σ_{i ≥ j} K_i‖ ≤ Ŝ₁`, the HL-deleted kernel satisfies `‖Σ_j (1 − q(u_j)) K_j‖ ≤ Ŝ₁`. This discharges the
  hypothesis `hu` of `Erdos417.Tail.tl_k1` on the grid, for the model's own `q`.
-/

namespace Erdos417.Tail

open Finset

variable {ι κ : Type*}

/-- one factor `1 − min(1, c / max(e^u + ℓ, 1))` -/
noncomputable def fac (c l u : ℝ) : ℝ := 1 - min 1 (c / max (Real.exp u + l) 1)

/-- the HL deletion `q(u)` -/
noncomputable def qHL (s : Finset ι) (T : Finset κ) (w : ι → ℝ) (c l : ι → κ → ℝ) (u : ℝ) : ℝ :=
  1 - ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u

theorem fac_nonneg (c l u : ℝ) : 0 ≤ fac c l u := by
  unfold fac; have := min_le_left (1 : ℝ) (c / max (Real.exp u + l) 1); linarith

theorem fac_le_one {c : ℝ} (hc : 0 ≤ c) (l u : ℝ) : fac c l u ≤ 1 := by
  unfold fac
  have h1 : (0 : ℝ) < max (Real.exp u + l) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : 0 ≤ min 1 (c / max (Real.exp u + l) 1) := le_min zero_le_one (div_nonneg hc h1.le)
  linarith

theorem fac_mono {c : ℝ} (hc : 0 ≤ c) (l : ℝ) {u u' : ℝ} (h : u ≤ u') : fac c l u ≤ fac c l u' := by
  unfold fac
  have hd : max (Real.exp u + l) 1 ≤ max (Real.exp u' + l) 1 :=
    max_le_max (by have := Real.exp_le_exp.mpr h; linarith) le_rfl
  have h1 : (0 : ℝ) < max (Real.exp u + l) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : c / max (Real.exp u' + l) 1 ≤ c / max (Real.exp u + l) 1 :=
    div_le_div_of_nonneg_left hc h1 hd
  have := min_le_min (le_refl (1 : ℝ)) hq
  linarith

/-- **Fact M**: `q^HL` is nonincreasing in `u`. -/
theorem qHL_antitone (s : Finset ι) (T : Finset κ) (w : ι → ℝ) (c l : ι → κ → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hc : ∀ m ∈ s, ∀ t ∈ T, 0 ≤ c m t) : Antitone (qHL s T w c l) := by
  intro u u' h
  unfold qHL
  have : ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u ≤
      ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u' := by
    refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hw m hm)
    exact Finset.prod_le_prod₀ (fun t _ => fac_nonneg _ _ _) (fun t ht => fac_mono (hc m hm t ht) _ h)
  linarith

/-- `q^HL ∈ [0,1]` when the weights are a probability vector. -/
theorem qHL_mem (s : Finset ι) (T : Finset κ) (w : ι → ℝ) (c l : ι → κ → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hw1 : ∑ m ∈ s, w m = 1) (hc : ∀ m ∈ s, ∀ t ∈ T, 0 ≤ c m t) (u : ℝ) :
    0 ≤ qHL s T w c l u ∧ qHL s T w c l u ≤ 1 := by
  unfold qHL
  have hP0 : ∀ m ∈ s, 0 ≤ ∏ t ∈ T, fac (c m t) (l m t) u :=
    fun m _ => Finset.prod_nonneg fun t _ => fac_nonneg _ _ _
  have hP1 : ∀ m ∈ s, ∏ t ∈ T, fac (c m t) (l m t) u ≤ 1 :=
    fun m hm => Finset.prod_le_one₀ (fun t _ => fac_nonneg _ _ _) (fun t ht => fac_le_one (hc m hm t ht) _ _)
  have hlo : 0 ≤ ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hw m hm) (hP0 m hm)
  have hhi : ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u ≤ 1 := by
    calc ∑ m ∈ s, w m * ∏ t ∈ T, fac (c m t) (l m t) u ≤ ∑ m ∈ s, w m * 1 :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hP1 m hm) (hw m hm)
      _ = 1 := by simp [hw1]
  constructor <;> linarith

/-- **Fact M ⇒ `‖u‖ ≤ Ŝ₁`** for the model's own `q^HL` on a nondecreasing grid. -/
theorem factM_HL (s : Finset ι) (T : Finset κ) (w : ι → ℝ) (c l : ι → κ → ℝ)
    (hw : ∀ m ∈ s, 0 ≤ w m) (hw1 : ∑ m ∈ s, w m = 1) (hc : ∀ m ∈ s, ∀ t ∈ T, 0 ≤ c m t)
    (n : ℕ) (ug : ℕ → ℝ) (hug : Monotone ug) (K : ℕ → ℂ) (S1 : ℝ) (hS1 : 0 ≤ S1)
    (hT : ∀ j, j ≤ n → ‖∑ i ∈ Ico j n, K i‖ ≤ S1) :
    ‖∑ j ∈ range n, ((1 - qHL s T w c l (ug j) : ℝ) : ℂ) * K j‖ ≤ S1 :=
  factM_discrete n K (fun j => qHL s T w c l (ug j)) S1 hS1
    (fun j _ => (qHL_mem s T w c l hw hw1 hc _).1) (fun j _ => (qHL_mem s T w c l hw hw1 hc _).2)
    (fun j _ => qHL_antitone s T w c l hw hc (hug (Nat.le_succ j))) hT

end Erdos417.Tail

#print axioms Erdos417.Tail.qHL_antitone
#print axioms Erdos417.Tail.qHL_mem
#print axioms Erdos417.Tail.factM_HL
