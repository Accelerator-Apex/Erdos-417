import Erdos417.F0

/-!
# Formal checks for the new upper-bound argument (agent R2-Q5)

1. `limsup_bound_of_R_lower`: a phase-uniform lower bound `R ≥ c > 0` on `[0,1)` gives
   `V x / V' x ≤ 1/c + ε` eventually, for every `ε > 0` (so `limsup V/V′ ≤ 1/c`).
   `limsup_bound_of_A_f0_lower` is the same with `R = A(f₀)/A(1)` (gap (c), `F0.lean`).
2. `doubling_transport`: if `ℓ(v) = a·b` with `gcd(a,b) = 1`, `φ(a'') = 2 φ(a)` and
   `gcd(a'',b) = 1`, then `φ(a''·b) = 2v`, hence `ℓ(2v) ≤ a''·b`.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Topology

local notation "A₁" => A (fun _ => (1 : ℝ))

/-- **Abstract limsup step.** If `R s ≥ c > 0` for every phase `s ∈ [0,1)`, then for every
`ε > 0`, eventually `V(x)/V′(x) ≤ 1/c + ε`. -/
theorem limsup_bound_of_R_lower {c : ℝ} (hc : 0 < c)
    (hR : ∀ s ∈ Set.Ico (0 : ℝ) 1, c ≤ R s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, V x / V' x ≤ 1 / c + ε := by
  set δ : ℝ := min (c / 2) (c ^ 2 * ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδc : δ ≤ c / 2 := min_le_left _ _
  have hδε : δ ≤ c ^ 2 * ε / 2 := min_le_right _ _
  have h := Metric.tendsto_nhds.mp erdos417_unconditional.1 δ hδ0
  filter_upwards [h, theta_mem] with x hx hθ
  rw [Real.dist_eq, sub_zero] at hx
  have hlow : c - δ ≤ V' x / V x := by
    have := (abs_lt.mp hx).1
    have := hR _ hθ
    linarith
  have hcd : 0 < c - δ := by linarith
  have hq : 0 < V' x / V x := lt_of_lt_of_le hcd hlow
  have hinv : V x / V' x = 1 / (V' x / V x) := by
    rw [one_div, inv_div]
  rw [hinv]
  have h1 : 1 / (V' x / V x) ≤ 1 / (c - δ) := one_div_le_one_div_of_le hcd hlow
  have h2 : 1 / (c - δ) ≤ 1 / c + ε := by
    rw [div_add' _ _ _ hc.ne', div_le_div_iff₀ hcd hc]
    have hh : ε * c * δ ≤ ε * c * (c / 2) := mul_le_mul_of_nonneg_left hδc (by positivity)
    nlinarith
  exact h1.trans h2

/-- The same with the paper's ratio `A(f₀;s)/A(1;s)` (via `R_eq_A_f0_div`). -/
theorem limsup_bound_of_A_f0_lower {c : ℝ} (hc : 0 < c)
    (hA : ∀ s ∈ Set.Ico (0 : ℝ) 1, c ≤ A (fk 0) s / A₁ s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, V x / V' x ≤ 1 / c + ε :=
  limsup_bound_of_R_lower hc (fun s hs => (R_eq_A_f0_div s hs).symm ▸ hA s hs) ε hε

end OAI.TotientAsymptotic.Erdos417F

namespace OAI.TotientAsymptotic

/-- **Doubling transport (pointwise).** Let `v` be a totient with least preimage
`ℓ(v) = a·b`, `gcd(a,b) = 1`. If `a''` satisfies `φ(a'') = 2 φ(a)` and `gcd(a'',b) = 1`, then
`φ(a''·b) = 2v`, and therefore `ℓ(2v) ≤ a''·b`. -/
theorem doubling_transport {v a b a'' : ℕ} (hv : IsTotient v) (hell : ell v = a * b)
    (hab : Nat.Coprime a b) (ha'' : a''.totient = 2 * a.totient) (ha''b : Nat.Coprime a'' b) :
    (a'' * b).totient = 2 * v ∧ ell (2 * v) ≤ a'' * b := by
  obtain ⟨⟨hpos, hspec⟩, -⟩ := Erdos417F.ell_spec hv
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [hell, h, zero_mul] at hpos; omega
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [hell, h, mul_zero] at hpos; omega
    · exact h
  have hvab : v = a.totient * b.totient := by
    rw [← hspec, hell, Nat.totient_mul hab]
  have hphi : (a'' * b).totient = 2 * v := by
    rw [Nat.totient_mul ha''b, ha'', hvab]; ring
  refine ⟨hphi, ell_le ?_ hphi⟩
  have ha''0 : 0 < a'' := by
    rcases Nat.eq_zero_or_pos a'' with h | h
    · rw [h, Nat.totient_zero] at ha''
      have := Nat.totient_pos.mpr ha0
      omega
    · exact h
  exact Nat.mul_pos ha''0 hb0

end OAI.TotientAsymptotic

#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_bound_of_R_lower
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_bound_of_A_f0_lower
#print axioms OAI.TotientAsymptotic.doubling_transport
