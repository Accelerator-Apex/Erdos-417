import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Lemma Z, the reduction to finitely many checks (agent Chopper, 24 Dec 2026)

`E(x) = Σ_{p ≤ x} 1/p − ln ln x − B` (any real `B`). Between consecutive primes `p < q` the sum is constant
and `ln ln` is increasing, so on `[p, q)` the error lies between its value at `p` and its right limit
`S(p) − ln ln q − B`. Hence `sup_{[P₀, P₁)} |E|` is the max of these two numbers over consecutive primes,
which is what `z3500_mertens.py` evaluates. The numerical evaluation (and an enclosure of `B`) is NOT here.
-/

namespace Erdos417LemmaZ

open Real

/-- `Σ_{p ≤ x} 1/p` -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p

/-- `E(x) = Σ_{p ≤ x} 1/p − ln ln x − B` -/
noncomputable def E (B x : ℝ) : ℝ := primeRecipSum x - log (log x) - B

theorem primeRecipSum_const {p q : ℕ} (hgap : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) {x : ℝ}
    (hpx : (p : ℝ) ≤ x) (hxq : x < q) : primeRecipSum x = primeRecipSum p := by
  unfold primeRecipSum
  rw [Nat.floor_natCast]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg p) hpx
  have h1 : p ≤ ⌊x⌋₊ := Nat.le_floor hpx
  have h2 : ⌊x⌋₊ < q := (Nat.floor_lt hx0).mpr hxq
  constructor
  · rintro ⟨hm, hpr⟩
    refine ⟨?_, hpr⟩
    by_contra hc
    exact hgap m (by omega) (by omega) hpr
  · rintro ⟨hm, hpr⟩
    exact ⟨by omega, hpr⟩

/-- **Lemma Z reduction.** For consecutive primes `p < q` (no prime strictly between) with `p ≥ 2`,
every `x ∈ [p, q)` has `|E x| ≤ max |E p| |S(p) − ln ln q − B|`. -/
theorem lemmaZ_reduction (B : ℝ) {p q : ℕ} (hp : 2 ≤ p)
    (hgap : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) {x : ℝ} (hpx : (p : ℝ) ≤ x) (hxq : x < q) :
    |E B x| ≤ max |E B p| |primeRecipSum p - log (log q) - B| := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlp : 0 < log (p : ℝ) := log_pos hp1
  have hlx : log (p : ℝ) ≤ log x := log_le_log (by linarith) hpx
  have hlq : log x ≤ log (q : ℝ) := log_le_log (by linarith) hxq.le
  have h1 : log (log (p : ℝ)) ≤ log (log x) := log_le_log hlp hlx
  have h2 : log (log x) ≤ log (log (q : ℝ)) := log_le_log (by linarith) hlq
  unfold E
  rw [primeRecipSum_const hgap hpx hxq]
  rw [abs_le]
  constructor
  · have := neg_abs_le (primeRecipSum p - log (log q) - B)
    have := le_max_right |primeRecipSum p - log (log (p : ℝ)) - B| |primeRecipSum p - log (log q) - B|
    linarith
  · have := le_abs_self (primeRecipSum p - log (log (p : ℝ)) - B)
    have := le_max_left |primeRecipSum p - log (log (p : ℝ)) - B| |primeRecipSum p - log (log q) - B|
    linarith

end Erdos417LemmaZ

#print axioms Erdos417LemmaZ.primeRecipSum_const
#print axioms Erdos417LemmaZ.lemmaZ_reduction
