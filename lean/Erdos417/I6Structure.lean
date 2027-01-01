import Erdos417.Theorem1A

/-!
# I6 as a chain of named pieces; `I6RepA` PROVED from them (agent Chopper, 25 Dec 2026)

Paper form of I6 (DO_I6/I6_STATUS.md §1), for `f ∈ {f₀, 1}`, `k ∈ {0, 1}`:
`c_k(f) = (1+γ_k)[Σ_a A_a f_a Ξ_k(σ_a)(1+δ_{a,k}) − Σ_j ∫ K_{j,k}(f) d(N_j − H_j)] + T_k(f)`.

`I6Data` holds the atom list (`Aw a`, `f a`, `Ξ₀`, `Ξ₁`, f-FREE errors `δ_{a,k}`), the parity terms,
`γ_k`, and the rotation `ω` that makes `κ` real (k = 1 rotated by `arg S₁`, as in 0-0-0's export).
`toTestData` builds Lemma 7**'s quantities from it, as in THEOREM_HL §5:
`w_a = A_a Ξ₀(σ_a)`, `z_a = A_a Ξ₁(σ_a)`, `W = Σ w_a`, `S₁ = Σ z_a = ω κ W`, `ρ̂ = Σ f_a w_a / W`,
`D(ρ) = ω⁻¹ Σ (f_a − ρ) z_a`, `E_k` the δ-sums, and the tails `t_k` = what is left.

**Main point (`i6RepA_of_data`, PROVED):** `I6RepA` holds for `toTestData X` for EVERY `X`
(given only `γ₀ ≠ −1`, `(1+γ₁)ω ≠ 0`, `S₁ = ω κ W`). The representation as an identity carries no
content once the tail is defined as the remainder; `t_k_eq_paper` shows this remainder IS the paper's
`T_k(f₀) − ρ T_k(1)` (divided by `1+γ_k`) whenever the paper's (I6) holds with f-free `δ`.
ALL the content of I6 is therefore in the BOUNDS (StructBoundsV2), above all the tail bound
`‖t_k(ρ)‖ ≤ T_k` = the fixed-cut representation theorem (O2/C5, OPEN). The bounds and the list of open pieces are in `I6Bounds.lean` and `I6Tail.lean`.
Caveat: the δ's are f-FREE by construction (`del0`, `del1` do not depend on `f`); R2-D2 showed this is
load-bearing (Lemma 7**), so it is part of piece DELTA.
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter Set
open scoped Topology

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Atom and parity data of I6. -/
structure I6Data (ι : Type) [Fintype ι] where
  Aw : ι → ℝ
  f : ι → ℝ
  Xi0 : ι → ℝ
  Xi1 : ι → ℂ
  del0 : ι → ℂ
  del1 : ι → ℂ
  γ₀ : ℂ
  γ₁ : ℂ
  ω : ℂ
  κ : ℝ
  /-- parity terms `Σ_j ∫ K_{j,k}(f;·) d(N_j − H_j)` as functions of `ρ` (kernel `K(f₀) − ρ K(1)`) -/
  Par0 : ℝ → ℂ
  Par1 : ℝ → ℂ
  /-- claimed bound constants -/
  e0 : ℝ
  e1 : ℝ
  T0 : ℝ
  T1 : ℝ
  Adv0hat : ℝ
  Adv0one : ℝ
  Advhat : ℝ
  Advone : ℝ

namespace I6Data

variable {ι : Type} [Fintype ι] (X : I6Data ι)

def w (i : ι) : ℝ := X.Aw i * X.Xi0 i
def z (i : ι) : ℂ := (X.Aw i : ℂ) * X.Xi1 i
def W : ℝ := ∑ i, X.w i
def S1 : ℂ := ∑ i, X.z i
noncomputable def ρhat : ℝ := (∑ i, X.f i * X.w i) / X.W
noncomputable def D (ρ : ℝ) : ℂ := X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * X.z i
def E0 (ρ : ℝ) : ℂ := ∑ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * X.del0 i
noncomputable def E1 (ρ : ℝ) : ℂ := X.ω⁻¹ * ∑ i, ((X.f i - ρ : ℝ) : ℂ) * X.z i * X.del1 i
noncomputable def Par1r (ρ : ℝ) : ℂ := X.ω⁻¹ * X.Par1 ρ
/-- Lean's `γ₁` absorbs the rotation. -/
def g1 : ℂ := (1 + X.γ₁) * X.ω - 1
/-- the tails: what is left of the true coefficients -/
noncomputable def t0 (ρ : ℝ) : ℂ :=
  (fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0) / (1 + X.γ₀) -
    (X.W * (X.ρhat - ρ) + X.E0 ρ - X.Par0 ρ)
noncomputable def t1 (ρ : ℝ) : ℂ :=
  (fourierCoeff P0A 1 - ρ * fourierCoeff P1A 1) / (1 + X.g1) - (X.D ρ + X.E1 ρ - X.Par1r ρ)
noncomputable def SA0 : ℝ := ∑ i, |X.w i| * |X.f i - X.ρhat|
def Sw : ℝ := ∑ i, |X.w i|
/-- `e₀**` computed from the data -/
noncomputable def e0s : ℝ := (X.e0 * X.SA0 + X.Adv0hat + X.T0) / (X.W - X.e0 * X.Sw - X.Adv0one)
noncomputable def Str1 : ℝ := X.e1 * ((∑ i, ‖X.z i‖ * |X.f i - X.ρhat|) + X.e0s * ∑ i, ‖X.z i‖)
noncomputable def Str0 : ℝ := |X.κ| * (X.e0 * (X.SA0 + X.e0s * X.Sw))

/-- The `TestData` of Lemma 7** built from the I6 data (`P₀, P₁` unused by Theorem1A). -/
noncomputable def toTestData : TestData where
  P₀ := 0
  P₁ := 0
  W := X.W
  ρhat := X.ρhat
  κ := X.κ
  γ₀ := X.γ₀
  γ₁ := X.g1
  D := X.D
  E₀ := X.E0
  E₁ := X.E1
  Par₀ := X.Par0
  Par₁ := X.Par1r
  t₀ := X.t0
  t₁ := X.t1
  B₀ := X.e0
  SA₀ := X.SA0
  Sw := X.Sw
  Adv₀hat := X.Adv0hat
  Adv₀one := X.Adv0one
  Advhat := X.Advhat
  Advone := X.Advone
  T₀ := X.T0
  T₁ := X.T1
  Str₁ := X.Str1
  Str₀ := X.Str0

/-- `D` is affine with slope `κ W` once `S₁ = ω κ W`. -/
theorem D_affine (hω : X.ω ≠ 0) (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) (ρ : ℝ) :
    X.D ρ = X.D X.ρhat - ((ρ - X.ρhat : ℝ) : ℂ) * ((X.κ * X.W : ℝ) : ℂ) := by
  have key : ∀ r : ℝ, X.D r = X.ω⁻¹ * (∑ i, (X.f i : ℂ) * X.z i) - (r : ℂ) * ((X.κ * X.W : ℝ) : ℂ) := by
    intro r
    have hs : ∑ i, ((X.f i - r : ℝ) : ℂ) * X.z i = (∑ i, (X.f i : ℂ) * X.z i) - (r : ℂ) * X.S1 := by
      unfold S1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    unfold D
    rw [hs, hrot]
    field_simp
  rw [key ρ, key X.ρhat]
  push_cast; ring

/-- **I6RepA, PROVED** for the data-built `TestData`. -/
theorem i6RepA_of_data (hγ0 : X.γ₀ ≠ -1) (hg1 : (1 + X.γ₁) * X.ω ≠ 0)
    (hrot : X.S1 = X.ω * ((X.κ * X.W : ℝ) : ℂ)) : X.toTestData.I6RepA := by
  have hω : X.ω ≠ 0 := right_ne_zero_of_mul hg1
  refine ⟨hγ0, ?_, ?_, ?_, ?_⟩
  · show X.g1 ≠ -1
    unfold g1; intro h; apply hg1; linear_combination h
  · intro ρ
    show (fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0) / (1 + X.γ₀) =
      X.W * (X.ρhat - ρ) + X.E0 ρ - X.Par0 ρ + X.t0 ρ
    unfold t0; ring
  · intro ρ
    show (fourierCoeff P0A 1 - ρ * fourierCoeff P1A 1) / (1 + X.g1) =
      X.D ρ + X.E1 ρ - X.Par1r ρ + X.t1 ρ
    unfold t1; ring
  · intro ρ
    exact X.D_affine hω hrot ρ

/-- Main term at `k = 0`: `Σ (f_a − ρ) w_a = W (ρ̂ − ρ)` (needs `W ≠ 0`). -/
theorem main0_eq (hW : X.W ≠ 0) (ρ : ℝ) : ∑ i, (X.f i - ρ) * X.w i = X.W * (X.ρhat - ρ) := by
  unfold ρhat
  rw [mul_sub, mul_div_cancel₀ _ hW]
  unfold W
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The tail is the paper's tail.** If the paper's (I6) at `k = 0` holds with f-free errors,
i.e. `c₀(f₀) − ρ c₀(1) = (1+γ₀)[Σ (f_a − ρ) w_a (1+δ_{a,0}) − Par₀(ρ)] + Tnum ρ`, then
`t₀ ρ = Tnum ρ / (1+γ₀)`. -/
theorem t0_eq_paper (hγ0 : 1 + X.γ₀ ≠ 0) (hW : X.W ≠ 0) (Tnum : ℝ → ℂ) (ρ : ℝ)
    (hI6 : fourierCoeff P0A 0 - ρ * fourierCoeff P1A 0 =
      (1 + X.γ₀) * ((∑ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * (1 + X.del0 i)) - X.Par0 ρ) + Tnum ρ) :
    X.t0 ρ = Tnum ρ / (1 + X.γ₀) := by
  have hm : ∑ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * (1 + X.del0 i) =
      ((X.W * (X.ρhat - ρ) : ℝ) : ℂ) + X.E0 ρ := by
    have e : ∀ i, (((X.f i - ρ) * X.w i : ℝ) : ℂ) * (1 + X.del0 i) =
        (((X.f i - ρ) * X.w i : ℝ) : ℂ) + (((X.f i - ρ) * X.w i : ℝ) : ℂ) * X.del0 i := fun i => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← X.main0_eq hW ρ, Complex.ofReal_sum]
    rfl
  unfold t0
  rw [hI6, hm]
  push_cast
  field_simp
  ring

end I6Data

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.D_affine
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.i6RepA_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.main0_eq
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.t0_eq_paper
