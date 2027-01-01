import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Field

/-! Definitions copied verbatim from OpenAI's TotientAsymptotic.lean statements
(sources/TA.lean), namespace changed from `OAI.TotientAsymptotic` to `Erdos417`. -/

namespace Erdos417

noncomputable section
open scoped BigOperators Topology
open Filter

def IsTotient (v : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ n.totient = v

def V (x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter IsTotient).card : ℝ)

def ell (v : ℕ) : ℕ := by
  classical
  exact if h : IsTotient v then Nat.find h else 0

def a (j : ℕ) : ℝ := (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1

def RenewalRootSet : Set ℝ :=
  {z | 0 < z ∧ z < 1 ∧ (∑' j : ℕ, a (j+1) * z^(j+1)) = 1}

def rho : ℝ := sInf RenewalRootSet

def lam : ℝ := Real.log (1 / rho)

def gamma : ℝ := (∑' j : ℕ, (j+1 : ℝ) * a (j+1) * rho^(j+1))⁻¹

def g : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ d ∈ Finset.range (n+1), a (d+1) * g (n-d)
termination_by n => n

def B (x : ℝ) : ℝ := Real.log (Real.log x)
def psi (b : ℝ) : ℝ := (Real.log b - Real.log (Real.log b)) / lam

def m (x : ℝ) : ℕ := ⌊psi (B x)⌋₊
def theta (x : ℝ) : ℝ := psi (B x) - m x

def G (x : ℝ) (j : ℕ) : ℝ :=
  (B x)^j / ((Nat.factorial j : ℝ) * ∏ i ∈ Finset.Icc 1 j, g i)

def P (H : ℕ) : ℕ := ⌊Real.log (Real.log (H : ℝ))⌋₊
def alpha (s : ℝ) : ℝ := lam * Real.exp (lam * s)

def largestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

structure TailDatum (H : ℕ) where
  Q : Fin H → ℕ
  cofactor : ℕ

def tailPrime {H : ℕ} (η : TailDatum H) (h : ℕ) : ℕ :=
  if hH : h < H then η.Q ⟨h, hH⟩ else 1

def tailLog {H : ℕ} (η : TailDatum H) (h : ℕ) : ℝ :=
  Real.log (Real.log (tailPrime η h : ℝ))

def IsWitness (H : ℕ) (s : ℝ) (η : TailDatum H) : Prop :=
  (∀ h : Fin H, h.val < P H → η.Q h = 1) ∧
  0 < η.cofactor ∧
  (∀ h ∈ Finset.Ico (P H) H, (tailPrime η h).Prime ∧
    (9 / 10 : ℝ) * alpha s * h * (rho^h)⁻¹ ≤ tailLog η h ∧
    tailLog η h ≤ (11 / 10 : ℝ) * alpha s * h * (rho^h)⁻¹ ∧
    (∑ l ∈ Finset.Ico (P H) h, a (h-l) * tailLog η l) ≤
      (1 + (1 / 10000 : ℝ) * Real.exp (-(h : ℝ) / 40)) * tailLog η h) ∧
  largestPrimeFactor η.cofactor ≤ tailPrime η (P H) ∧
  Real.log (η.cofactor : ℝ) ≤
    Real.exp (2 * alpha s * (P H : ℝ) * (rho^(P H))⁻¹)

def w {H : ℕ} (η : TailDatum H) : ℕ :=
  η.cofactor * ∏ h ∈ Finset.Ico (P H) H, tailPrime η h

def witnesses (H : ℕ) (s : ℝ) (d : ℕ) : Set (TailDatum H) :=
  {η | IsWitness H s η ∧ (w η).totient = d}

def D {H : ℕ} (h : ℕ) (η : TailDatum H) : ℝ :=
  ∑ l ∈ Finset.Ico (P H) H, a (h-l) * tailLog η l

def maxD {H : ℕ} (h : ℕ) (T : Finset (TailDatum H)) : ℝ := by
  classical
  exact if ht : T.Nonempty then T.sup' ht (D h) else 0

def AH (H : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ := by
  classical
  exact rho^(H*(H-1)/2) * (gamma / alpha s)^H *
    ∑ᶠ d : ℕ,
      if IsTotient d then
        f ((ell d : ℝ) / d) / d *
          ∑ᶠ T : Finset (TailDatum H),
            if T.Nonempty ∧ (↑T : Set (TailDatum H)) ⊆ witnesses H s d then
              (-1 : ℝ)^(T.card-1) *
               Real.exp (-(gamma / alpha s) *
                 ∑' n : ℕ, rho^(H+n) * maxD (H+n) T)
            else 0
      else 0

def A (f : ℝ → ℝ) (s : ℝ) : ℝ := limUnder atTop (fun H : ℕ => AH H f s)

def mainTerm (x : ℝ) : ℝ := x / Real.log x * G x (m x) * A (fun _ => 1) (theta x)

def N (k : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
    IsTotient v ∧ (k : ℝ) * x < ell v ∧ (ell v : ℝ) ≤ (k+1 : ℝ) * x).card : ℝ)

def fk (k : ℕ) (r : ℝ) : ℝ := min 1 ((k+1 : ℝ) / r) - min 1 ((k : ℝ) / r)

def normalizedCount (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F x / (x / Real.log x * G x (m x))

def tupleNormalization (x : ℝ) : ℝ := x / Real.log x * G x (m x)


/-- V'(x) = #{φ(m) : 1 ≤ m ≤ x} (as in Formal Conjectures, Erdos417). -/
def V' (x : ℝ) : ℝ := (((Finset.Icc 1 ⌊x⌋₊).image Nat.totient).card : ℝ)

/-- totients in `[1, ⌊x⌋]` -/
def S (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter IsTotient

/-- `M x t = #{v ∈ S x : ℓ(v) ≤ t}` -/
def M (x t : ℝ) : ℝ := by
  classical
  exact (((S x).filter fun v => (ell v : ℝ) ≤ t).card : ℝ)

/-- `Tl x t = #{v ∈ S x : ℓ(v) > t}` -/
def Tl (x t : ℝ) : ℝ := by
  classical
  exact (((S x).filter fun v => t < (ell v : ℝ)).card : ℝ)

lemma mem_S {x : ℝ} {v : ℕ} : v ∈ S x ↔ (1 ≤ v ∧ v ≤ ⌊x⌋₊) ∧ IsTotient v := by
  classical
  unfold S; simp [Finset.mem_filter, Finset.mem_Icc]

lemma ell_spec {v : ℕ} (h : IsTotient v) :
    (0 < ell v ∧ (ell v).totient = v) ∧ ∀ n, 0 < n → n.totient = v → ell v ≤ n := by
  classical
  unfold ell
  rw [dite_eq_left h]
  refine ⟨Nat.find_spec h, fun n hn hv => Nat.find_min' h ⟨hn, hv⟩⟩

lemma V_eq_card (x : ℝ) : V x = ((S x).card : ℝ) := by
  classical
  unfold V S; congr 2

lemma M_add_Tl (x t : ℝ) : M x t + Tl x t = V x := by
  classical
  unfold M Tl
  rw [V_eq_card]
  have := Finset.card_filter_add_card_filter_not (s := S x)
    (fun v => (ell v : ℝ) ≤ t)
  rw [← this]
  push_cast
  congr 3
  ext v; simp [not_le]

lemma V'_eq_M (x : ℝ) : V' x = M x x := by
  classical
  unfold V' M
  congr 2
  ext v
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, mem_S]
  constructor
  · rintro ⟨m, ⟨hm1, hmx⟩, rfl⟩
    have hT : IsTotient m.totient := ⟨m, hm1, rfl⟩
    have hx : (0 : ℝ) ≤ x := by
      have : 0 < ⌊x⌋₊ := lt_of_lt_of_le hm1 hmx
      have := Nat.floor_pos.mp this
      linarith
    refine ⟨⟨⟨Nat.totient_pos.mpr hm1, le_trans (Nat.totient_le m) hmx⟩, hT⟩, ?_⟩
    have h1 := (ell_spec hT).2 m hm1 rfl
    have h2 : ell m.totient ≤ ⌊x⌋₊ := le_trans h1 hmx
    exact (Nat.le_floor_iff hx).mp h2
  · rintro ⟨⟨_, hT⟩, hle⟩
    obtain ⟨⟨hpos, htot⟩, _⟩ := ell_spec hT
    exact ⟨ell v, ⟨hpos, Nat.le_floor hle⟩, htot⟩

lemma N_eq_M (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    N k x = M x ((k + 1 : ℝ) * x) - M x ((k : ℝ) * x) := by
  classical
  have hkx : (k : ℝ) * x ≤ (k + 1 : ℝ) * x := by nlinarith
  have e1 : ((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
        IsTotient v ∧ (k : ℝ) * x < ell v ∧ (ell v : ℝ) ≤ (k + 1 : ℝ) * x) =
      ((S x).filter fun v => (ell v : ℝ) ≤ (k + 1 : ℝ) * x).filter
        (fun v => (k : ℝ) * x < (ell v : ℝ)) := by
    ext v; simp only [Finset.mem_filter, mem_S, Finset.mem_Icc]; tauto
  have e2 : ((S x).filter fun v => (ell v : ℝ) ≤ (k + 1 : ℝ) * x).filter
        (fun v => ¬ ((k : ℝ) * x < (ell v : ℝ))) =
      (S x).filter fun v => (ell v : ℝ) ≤ (k : ℝ) * x := by
    ext v
    simp only [Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, le_trans h3 hkx⟩, h3⟩
  have := Finset.card_filter_add_card_filter_not
    (s := (S x).filter fun v => (ell v : ℝ) ≤ (k + 1 : ℝ) * x)
    (fun v => (k : ℝ) * x < (ell v : ℝ))
  rw [e2] at this
  unfold N M
  rw [eq_sub_iff_add_eq, e1, ← this]
  push_cast
  rfl

/-- telescoping: `Σ_{k=1}^{K} N_k(x) = M(x,(K+1)x) - M(x,x)` -/
lemma sum_N_eq (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range K, N (k + 1) x = M x ((K + 1 : ℝ) * x) - M x x := by
  have h := Finset.sum_range_sub (fun j : ℕ => M x ((j + 1 : ℝ) * x)) K
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N_eq_M (k + 1) hx]
  push_cast
  ring_nf

/-- **Step (1), remainder form.** For every `K`:
`V(x) = V'(x) + Σ_{k=1}^{K} N_k(x) + #{v ≤ x totient : ℓ(v) > (K+1)x}`. -/
theorem V_eq_V'_add_sum_add_tail (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    V x = V' x + ∑ k ∈ Finset.range K, N (k + 1) x + Tl x ((K + 1 : ℝ) * x) := by
  rw [sum_N_eq K hx, V'_eq_M, ← M_add_Tl x ((K + 1 : ℝ) * x)]
  ring

lemma Tl_eq_zero {x t : ℝ} (h : ∀ v ∈ S x, (ell v : ℝ) ≤ t) : Tl x t = 0 := by
  classical
  unfold Tl
  rw [Finset.filter_false_of_mem (fun v hv => not_lt.mpr (h v hv))]
  simp

/-- **Step (1), exact form.** `V'(x) = V(x) − Σ_{k=1}^{K} N_k(x)` for every `K ≥ K₀(x)`,
where `K₀(x) = max{ℓ(v) : v ≤ x totient}`. -/
theorem V'_eq_V_sub_sum {x : ℝ} (hx : 0 ≤ x) (K : ℕ)
    (hK : (S x).sup ell ≤ K) :
    V' x = V x - ∑ k ∈ Finset.range K, N (k + 1) x := by
  have ht : Tl x ((K + 1 : ℝ) * x) = 0 := by
    apply Tl_eq_zero
    intro v hv
    have hx1 : (1 : ℝ) ≤ x := by
      have h1 := (mem_S.mp hv).1
      have : 0 < ⌊x⌋₊ := lt_of_lt_of_le h1.1 h1.2
      exact Nat.floor_pos.mp this
    have hle : ell v ≤ K := le_trans (Finset.le_sup (f := ell) hv) hK
    have : (ell v : ℝ) ≤ K := by exact_mod_cast hle
    nlinarith
  rw [V_eq_V'_add_sum_add_tail K hx, ht]
  ring

/-! ## Hypotheses

The conclusions of OpenAI's stated theorems (`sources/TA.lean`), Lemma 7.3 of the paper
(not among OpenAI's Lean statements), and "every phase occurs". -/

local notation "A₁" => A (fun _ => (1 : ℝ))

/-- conclusion of `totient_asymptotic_formula` (verbatim) -/
def HypTA : Prop :=
    TendstoUniformlyOn (fun H => AH H (fun _ => 1)) (A (fun _ => 1))
      atTop (Set.Ico (0 : ℝ) 1) ∧
    (∃ cMinus cPlus : ℝ, 0 < cMinus ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
      cMinus ≤ A (fun _ => 1) s ∧ A (fun _ => 1) s ≤ cPlus) ∧
    Tendsto (fun x => V x/mainTerm x) atTop (nhds 1) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun x => V (c*x)/V x) atTop (nhds c)

/-- conclusion of `weighted_totient_asymptotic`, for every `k ≥ 1` (verbatim) -/
def HypWTA : Prop := ∀ k : ℕ, 1 ≤ k →
    TendstoUniformlyOn (fun H => AH H (fk k)) (A (fk k)) atTop (Set.Ico (0 : ℝ) 1) ∧
    Tendsto (fun x => normalizedCount (N k) x-A (fk k) (theta x)) atTop (nhds 0) ∧
    ((∃ d : ℕ, IsTotient d ∧ k*d<ell d) →
      ∃ cMinus cPlus : ℝ, 0<cMinus ∧ 0<cPlus ∧
        (∀ s∈Set.Ico (0 : ℝ) 1, cMinus≤A (fk k) s ∧ A (fk k) s≤cPlus) ∧
        Tendsto (fun x => N k x/(tupleNormalization x*A (fk k) (theta x))) atTop (nhds 1) ∧
        ∀ᶠ x : ℝ in atTop, (cMinus/cPlus)*V x≤N k x ∧ N k x≤V x) ∧
    ((¬∃ d : ℕ, IsTotient d ∧ k*d<ell d) →
      (∀ x : ℝ, 0<x → N k x=0) ∧ (∀ s∈Set.Ico (0 : ℝ) 1, A (fk k) s=0))

/-- conclusion of `weighted_totient_one_two` (verbatim) -/
def HypOneTwo : Prop :=
    ∀ k∈({1,2} : Finset ℕ), ∃ c : ℝ, 0<c ∧
      ∀ s∈Set.Ico (0 : ℝ) 1, c≤A (fk k) s

/-- `#{v ≤ x totient : ℓ(v) > C v}` -/
def bigRatio (C x : ℝ) : ℝ := by
  classical
  exact (((Finset.Icc 1 ⌊x⌋₊).filter fun v => IsTotient v ∧ C * (v : ℝ) < (ell v : ℝ)).card : ℝ)

/-- Lemma 7.3 of the paper: for every `ε > 0` there is `C` with
`#{v ≤ x : ℓ(v)/v > C} ≤ ε V(x)` for all large `x`. -/
def HypL73 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, bigRatio C x ≤ ε * V x

/-- every phase occurs at arbitrarily large `x` -/
def HypPhase : Prop := ∀ s ∈ Set.Ico (0 : ℝ) 1, ∃ᶠ x : ℝ in atTop, theta x = s

/-- `S(s) = Σ_{k ≥ 1} A(f_k; s)` -/
def Ssum (s : ℝ) : ℝ := ∑' k : ℕ, A (fk (k + 1)) s

/-- `R(s) = 1 − S(s)/A(1; s)` -/
def R (s : ℝ) : ℝ := 1 - Ssum s / A₁ s

/-! ## Elementary facts -/

lemma M_nonneg (x t : ℝ) : 0 ≤ M x t := by unfold M; positivity
lemma Tl_nonneg (x t : ℝ) : 0 ≤ Tl x t := by unfold Tl; positivity
lemma V_nonneg (x : ℝ) : 0 ≤ V x := by rw [V_eq_card]; positivity
lemma M_le_V (x t : ℝ) : M x t ≤ V x := by
  have := M_add_Tl x t; have := Tl_nonneg x t; linarith

lemma N_le_V (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : N k x ≤ V x := by
  rw [N_eq_M k hx]
  linarith [M_le_V x ((k + 1 : ℝ) * x), M_nonneg x ((k : ℝ) * x)]

lemma sum_Ico_N (K n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.Ico K (K + n), N (k + 1) x ≤ Tl x ((K + 1 : ℝ) * x) := by
  rw [Finset.sum_Ico_eq_sub _ (by omega : K ≤ K + n), sum_N_eq (K + n) hx, sum_N_eq K hx]
  linarith [M_le_V x ((((K + n : ℕ) : ℝ) + 1) * x), M_add_Tl x ((K + 1 : ℝ) * x)]

lemma Tl_le_big {C : ℝ} {K : ℕ} (hCK : C ≤ K + 1) {x : ℝ} (hx : 0 ≤ x) :
    Tl x ((K + 1 : ℝ) * x) ≤ bigRatio C x := by
  classical
  unfold Tl bigRatio
  exact_mod_cast Finset.card_le_card (by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    obtain ⟨hvS, hlt⟩ := hv
    have h := mem_S.mp hvS
    refine ⟨Finset.mem_Icc.mpr h.1, h.2, ?_⟩
    have hvx : (v : ℝ) ≤ x := (Nat.le_floor_iff hx).mp h.1.2
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    calc C * v ≤ (K + 1) * v := mul_le_mul_of_nonneg_right hCK hv0
      _ ≤ (K + 1) * x := mul_le_mul_of_nonneg_left hvx (by positivity)
      _ < ell v := by exact_mod_cast hlt)

lemma lam_nonneg : 0 ≤ lam := by
  unfold lam rho
  rw [one_div, Real.log_inv, neg_nonneg]
  apply Real.log_nonpos (Real.sInf_nonneg (s := RenewalRootSet) fun z hz => le_of_lt hz.1)
  rcases Set.eq_empty_or_nonempty RenewalRootSet with h | ⟨z, hz⟩
  · rw [h, Real.sInf_empty]; norm_num
  · exact le_trans (csInf_le ⟨0, fun y hy => le_of_lt hy.1⟩ hz) (le_of_lt hz.2.1)

/-- the phase lies in `[0,1)` for all large `x` (PROVED, no hypothesis) -/
lemma theta_mem : ∀ᶠ x : ℝ in atTop, theta x ∈ Set.Ico (0 : ℝ) 1 := by
  have hB : Tendsto B atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hB.eventually_gt_atTop 1] with x hx
  have hlb : 0 < Real.log (B x) := Real.log_pos hx
  have h1 : Real.log (Real.log (B x)) ≤ Real.log (B x) := by
    have := Real.log_le_sub_one_of_pos hlb; linarith
  have hpsi : 0 ≤ psi (B x) := div_nonneg (by linarith) lam_nonneg
  unfold theta m
  exact ⟨by linarith [Nat.floor_le hpsi], by linarith [Nat.lt_floor_add_one (psi (B x))]⟩

lemma ratio_tendsto {u v p q : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ᶠ x in atTop, c ≤ q x ∧ q x ≤ C ∧ |p x| ≤ C)
    (hu : Tendsto (fun x => u x - p x) atTop (𝓝 0))
    (hv : Tendsto (fun x => v x - q x) atTop (𝓝 0)) :
    Tendsto (fun x => u x / v x - p x / q x) atTop (𝓝 0) := by
  have hv2 : ∀ᶠ x in atTop, |v x - q x| < c / 2 := by
    have := hv.abs
    simp only [abs_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  apply squeeze_zero_norm'
    (a := fun x => (2 / c) * |u x - p x| + (2 * C / (c * c)) * |v x - q x|)
  · filter_upwards [hb, hv2] with x ⟨hq1, hq2, hp⟩ hvx
    have hvpos : c / 2 ≤ v x := by
      have := (abs_lt.mp hvx).1; linarith
    have hvp : 0 < v x := by linarith
    have hqp : 0 < q x := by linarith
    have hv0 : v x ≠ 0 := ne_of_gt hvp
    have hq0 : q x ≠ 0 := ne_of_gt hqp
    have e : u x / v x - p x / q x =
        (u x - p x) * (1 / v x) + (q x - v x) * (p x / (v x * q x)) := by
      field_simp; ring
    rw [Real.norm_eq_abs, e]
    have hC : 0 ≤ C := le_trans (abs_nonneg _) hp
    have hc2 : 0 < c / 2 := by linarith
    have b1 : |1 / v x| ≤ 2 / c := by
      rw [abs_of_pos (div_pos one_pos hvp)]
      calc 1 / v x ≤ 1 / (c / 2) := one_div_le_one_div_of_le hc2 hvpos
        _ = 2 / c := by field_simp
    have b2 : |p x / (v x * q x)| ≤ 2 * C / (c * c) := by
      rw [abs_div, abs_of_pos (mul_pos hvp hqp)]
      calc |p x| / (v x * q x) ≤ C / (v x * q x) :=
            div_le_div_of_nonneg_right hp (mul_pos hvp hqp).le
        _ ≤ C / (c / 2 * c) :=
            div_le_div_of_nonneg_left hC (mul_pos hc2 hc) (mul_le_mul hvpos hq1 hc.le hvp.le)
        _ = 2 * C / (c * c) := by field_simp
    calc |(u x - p x) * (1 / v x) + (q x - v x) * (p x / (v x * q x))|
        ≤ |(u x - p x) * (1 / v x)| + |(q x - v x) * (p x / (v x * q x))| := abs_add_le _ _
      _ = |u x - p x| * |1 / v x| + |v x - q x| * |p x / (v x * q x)| := by
          rw [abs_mul, abs_mul, abs_sub_comm (q x)]
      _ ≤ |u x - p x| * (2 / c) + |v x - q x| * (2 * C / (c * c)) := by
          gcongr
      _ = _ := by ring
  · have h1 := hu.abs.const_mul (2 / c)
    have h2 := hv.abs.const_mul (2 * C / (c * c))
    simpa using h1.add h2

/-! ## Consequences of the hypotheses -/

section
variable (hTA : HypTA) (hW : HypWTA) (hL : HypL73) (hP : HypPhase)
include hTA

lemma Vtn_tendsto :
    Tendsto (fun x => V x / tupleNormalization x - A₁ (theta x)) atTop (𝓝 0) := by
  obtain ⟨_, ⟨cm, cp, hcm, hb⟩, hV, _⟩ := hTA
  apply squeeze_zero_norm' (a := fun x => |V x / mainTerm x - 1| * cp)
  · filter_upwards [theta_mem] with x hx
    have h := hb _ hx
    have hpos : 0 < A₁ (theta x) := lt_of_lt_of_le hcm h.1
    have e : V x / tupleNormalization x - A₁ (theta x) =
        (V x / mainTerm x - 1) * A₁ (theta x) := by
      have : mainTerm x = tupleNormalization x * A₁ (theta x) := rfl
      rw [this, sub_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hpos)]
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  · have := ((hV.sub_const 1).abs).mul_const cp
    simpa using this

lemma ev_pos : ∀ᶠ x : ℝ in atTop,
    theta x ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < tupleNormalization x ∧ 0 < V x := by
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  have h2 := (Metric.tendsto_nhds.mp (Vtn_tendsto hTA)) cm hcm
  filter_upwards [theta_mem, h2] with x hx hd
  rw [Real.dist_eq, sub_zero] at hd
  have hA := (hb _ hx).1
  have hq : 0 < V x / tupleNormalization x := by
    have := (abs_lt.mp hd).1; linarith
  have htn : 0 < tupleNormalization x := by
    rcases le_or_gt (tupleNormalization x) 0 with h | h
    · have := div_nonpos_of_nonneg_of_nonpos (V_nonneg x) h; linarith
    · exact h
  refine ⟨hx, htn, ?_⟩
  have : V x = V x / tupleNormalization x * tupleNormalization x :=
    (div_mul_cancel₀ _ (ne_of_gt htn)).symm
  rw [this]; exact mul_pos hq htn

omit hTA in
include hW in
lemma a_nonneg (k : ℕ) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ A (fk (k + 1)) s := by
  have h := hW (k + 1) (by omega)
  by_cases hex : ∃ d : ℕ, IsTotient d ∧ (k + 1) * d < ell d
  · obtain ⟨cm, cp, hcm, _, hb, _⟩ := h.2.2.1 hex
    exact le_trans hcm.le (hb s hs).1
  · rw [(h.2.2.2 hex).2 s hs]

include hW hP in
/-- transfer of an inequality `Σ_{k∈F} N_{k+1}(x) ≤ ε V(x)` to the coefficients, using
that every phase occurs -/
lemma transfer (F : Finset ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hev : ∀ᶠ x : ℝ in atTop, ∑ k ∈ F, N (k + 1) x ≤ ε * V x)
    (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∑ k ∈ F, A (fk (k + 1)) s ≤ ε * A₁ s := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  have hsum := tendsto_finsetSum F (fun k _ => (hW (k + 1) (by omega)).2.1)
  simp only [Finset.sum_const_zero] at hsum
  have h1 := (Metric.tendsto_nhds.mp hsum) (δ / 2) (by linarith)
  have h2 := (Metric.tendsto_nhds.mp (Vtn_tendsto hTA)) (δ / 2) (by linarith)
  obtain ⟨x, hθ, hx1, hx2, hpos, hx3⟩ :=
    ((hP s hs).and_eventually (h1.and (h2.and ((ev_pos hTA).and hev)))).exists
  rw [Real.dist_eq, sub_zero] at hx1 hx2
  rw [hθ] at hx1 hx2
  have htn := hpos.2.1
  have e1 : ∑ k ∈ F, (normalizedCount (N (k + 1)) x - A (fk (k + 1)) s) =
      (∑ k ∈ F, N (k + 1) x) / tupleNormalization x - ∑ k ∈ F, A (fk (k + 1)) s := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]; rfl
  rw [e1] at hx1
  have hdiv : (∑ k ∈ F, N (k + 1) x) / tupleNormalization x ≤
      ε * (V x / tupleNormalization x) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hx3 htn.le
  have a1 := (abs_lt.mp hx1).1
  have a2 := (abs_lt.mp hx2).2
  have a3 : ε * (V x / tupleNormalization x) ≤ ε * A₁ s + ε * (δ / 2) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hε0
  have a4 : ε * (δ / 2) ≤ δ / 2 := mul_le_of_le_one_left (by linarith) hε1
  linarith

include hW hP in
lemma a_le (k : ℕ) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) : A (fk (k + 1)) s ≤ A₁ s := by
  have := transfer hTA hW hP {k} zero_le_one le_rfl (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa using N_le_V (k + 1) hx) s hs
  simpa using this

include hW hP in
lemma summable_a (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ => A (fk (k + 1)) s) := by
  refine summable_of_sum_range_le (c := 1 * A₁ s) (fun k => a_nonneg hW k s hs) (fun n => ?_)
  refine transfer hTA hW hP _ zero_le_one le_rfl ?_ s hs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [sum_N_eq n hx, one_mul]
  linarith [M_le_V x ((n + 1 : ℝ) * x), M_nonneg x x]

include hW hP in
/-- uniform tail bound for `S(s)` coming from Lemma 7.3 -/
lemma tail_le {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC : ∀ᶠ x : ℝ in atTop, bigRatio C x ≤ ε * V x) {K : ℕ} (hCK : C ≤ K + 1)
    (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∑' i : ℕ, A (fk (i + K + 1)) s ≤ ε * A₁ s := by
  refine Real.tsum_le_of_sum_range_le (fun i => a_nonneg hW (i + K) s hs) (fun n => ?_)
  have := transfer hTA hW hP (Finset.Ico K (K + n)) hε0.le hε1 (by
    filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x h1 hx
    exact le_trans (le_trans (sum_Ico_N K n hx) (Tl_le_big hCK hx)) h1) s hs
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  calc ∑ i ∈ Finset.range n, A (fk (i + K + 1)) s
      = ∑ i ∈ Finset.range n, A (fk (K + i + 1)) s :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm i K]
    _ ≤ _ := this

include hW hP in
lemma ratio_term (k : ℕ) :
    Tendsto (fun x => N (k + 1) x / V x - A (fk (k + 1)) (theta x) / A₁ (theta x))
      atTop (𝓝 0) := by
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  have hbd : ∀ᶠ x : ℝ in atTop, cm ≤ A₁ (theta x) ∧ A₁ (theta x) ≤ cp ∧
      |A (fk (k + 1)) (theta x)| ≤ cp := by
    filter_upwards [theta_mem] with x hx
    refine ⟨(hb _ hx).1, (hb _ hx).2, ?_⟩
    rw [abs_of_nonneg (a_nonneg hW k _ hx)]
    exact le_trans (a_le hTA hW hP k _ hx) (hb _ hx).2
  have r := ratio_tendsto (u := normalizedCount (N (k + 1)))
    (v := fun x => V x / tupleNormalization x) (p := fun x => A (fk (k + 1)) (theta x))
    (q := fun x => A₁ (theta x)) hcm hbd (hW (k + 1) (by omega)).2.1 (Vtn_tendsto hTA)
  refine r.congr' ?_
  filter_upwards [ev_pos hTA] with x hx
  show N (k + 1) x / tupleNormalization x / (V x / tupleNormalization x) - _ = _
  rw [div_div_div_cancel_right₀ (ne_of_gt hx.2.1)]

include hW hL hP in
/-- **Step (2).** `V'(x)/V(x) − R(θ(x)) → 0`. -/
theorem step2 : Tendsto (fun x => V' x / V x - R (theta x)) atTop (𝓝 0) := by
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε0 : 0 < min (δ / 4) 1 := lt_min (by linarith) one_pos
  have hε1 : min (δ / 4) 1 ≤ 1 := min_le_right _ _
  have hεδ : min (δ / 4) 1 ≤ δ / 4 := min_le_left _ _
  obtain ⟨C, hC⟩ := hL _ hε0
  have hCK : C ≤ (⌈C⌉₊ : ℝ) + 1 := by have := Nat.le_ceil C; linarith
  have hrat := tendsto_finsetSum (Finset.range ⌈C⌉₊) (fun k _ => ratio_term hTA hW hP k)
  simp only [Finset.sum_const_zero] at hrat
  filter_upwards [Metric.tendsto_nhds.mp hrat (δ / 4) (by linarith), ev_pos hTA, hC,
    eventually_ge_atTop (0 : ℝ)] with x h1 hx hCx hx0
  obtain ⟨hθ, _, hV⟩ := hx
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have hdec := V_eq_V'_add_sum_add_tail ⌈C⌉₊ hx0
  have hTl0 := Tl_nonneg x ((⌈C⌉₊ + 1 : ℝ) * x)
  have hTl : Tl x ((⌈C⌉₊ + 1 : ℝ) * x) ≤ min (δ / 4) 1 * V x :=
    le_trans (Tl_le_big hCK hx0) hCx
  have hsplit := (summable_a hTA hW hP _ hθ).sum_add_tsum_nat_add ⌈C⌉₊
  have ht0 : 0 ≤ ∑' i : ℕ, A (fk (i + ⌈C⌉₊ + 1)) (theta x) :=
    tsum_nonneg (fun i => a_nonneg hW _ _ hθ)
  have ht1 := tail_le hTA hW hP hε0 hε1 hC hCK _ hθ
  have hA1 : 0 < A₁ (theta x) := lt_of_lt_of_le hcm (hb _ hθ).1
  have e : V' x / V x - R (theta x) =
      -(∑ k ∈ Finset.range ⌈C⌉₊, (N (k + 1) x / V x - A (fk (k + 1)) (theta x) / A₁ (theta x)))
        - Tl x ((⌈C⌉₊ + 1 : ℝ) * x) / V x
        + (∑' i : ℕ, A (fk (i + ⌈C⌉₊ + 1)) (theta x)) / A₁ (theta x) := by
    unfold R Ssum
    rw [← hsplit]
    have hV' : V' x = V x - ∑ k ∈ Finset.range ⌈C⌉₊, N (k + 1) x
        - Tl x ((⌈C⌉₊ + 1 : ℝ) * x) := by linarith
    rw [hV', Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    field_simp
    ring
  rw [e]
  have b1 : Tl x ((⌈C⌉₊ + 1 : ℝ) * x) / V x ≤ min (δ / 4) 1 := (div_le_iff₀ hV).mpr hTl
  have b2 : (∑' i : ℕ, A (fk (i + ⌈C⌉₊ + 1)) (theta x)) / A₁ (theta x) ≤ min (δ / 4) 1 :=
    (div_le_iff₀ hA1).mpr ht1
  have b3 : 0 ≤ Tl x ((⌈C⌉₊ + 1 : ℝ) * x) / V x := div_nonneg hTl0 hV.le
  have b4 : 0 ≤ (∑' i : ℕ, A (fk (i + ⌈C⌉₊ + 1)) (theta x)) / A₁ (theta x) :=
    div_nonneg ht0 hA1.le
  have a1 := abs_lt.mp h1
  rw [abs_lt]
  constructor <;> linarith

omit hTA in
lemma key_ineq {C C' x : ℝ} (hCC : C ≤ C') (hC'1 : 1 ≤ C') (hx : 0 ≤ x) :
    V (1 / C' * x) ≤ bigRatio C (1 / C' * x) + V' x := by
  classical
  have hC'0 : C' ≠ 0 := by intro h; linarith
  have hcpos : 0 < 1 / C' := one_div_pos.mpr (by linarith)
  have hy0 : 0 ≤ 1 / C' * x := mul_nonneg hcpos.le hx
  have hyx : 1 / C' * x ≤ x := mul_le_of_le_one_left hx ((div_le_one (by linarith)).mpr hC'1)
  rw [V_eq_card, V'_eq_M]
  unfold M bigRatio
  have hsub : S (1 / C' * x) ⊆
      ((Finset.Icc 1 ⌊1 / C' * x⌋₊).filter fun v => IsTotient v ∧ C * (v : ℝ) < (ell v : ℝ)) ∪
      ((S x).filter fun v => (ell v : ℝ) ≤ x) := by
    intro v hv
    have h := mem_S.mp hv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hc : C * (v : ℝ) < ell v
    · left; exact ⟨Finset.mem_Icc.mpr h.1, h.2, hc⟩
    · right
      refine ⟨mem_S.mpr ⟨⟨h.1.1, le_trans h.1.2 (Nat.floor_le_floor hyx)⟩, h.2⟩, ?_⟩
      have hvy : (v : ℝ) ≤ 1 / C' * x := (Nat.le_floor_iff hy0).mp h.1.2
      replace hc := not_lt.mp hc
      calc (ell v : ℝ) ≤ C * v := hc
        _ ≤ C' * v := mul_le_mul_of_nonneg_right hCC (Nat.cast_nonneg v)
        _ ≤ C' * (1 / C' * x) := mul_le_mul_of_nonneg_left hvy (by linarith)
        _ = x := by field_simp
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast this

include hL in
/-- `V'(x)/V(x)` stays bounded below by a positive constant (uses Theorem 2.1's dilation
statement and Lemma 7.3) -/
lemma ev_lower : ∃ r0 : ℝ, 0 < r0 ∧
    ∀ᶠ x : ℝ in atTop, r0 ≤ V' x / V x ∧ V' x / V x ≤ 1 ∧ 0 < V x := by
  obtain ⟨C, hC⟩ := hL (1 / 2) (by norm_num)
  have hC'1 : 1 ≤ max C 1 := le_max_right _ _
  have hc : 0 < 1 / max C 1 := one_div_pos.mpr (by linarith)
  refine ⟨(1 / max C 1) / 4, by positivity, ?_⟩
  have hdil := hTA.2.2.2 (1 / max C 1) hc
  have hd := (tendsto_order.mp hdil).1 ((1 / max C 1) / 2) (by linarith)
  have hlin : Tendsto (fun x : ℝ => 1 / max C 1 * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hC2 := hlin.eventually hC
  filter_upwards [hd, hC2, ev_pos hTA, eventually_ge_atTop (0 : ℝ)] with x h1 h2 h3 hx0
  have hV := h3.2.2
  have key := key_ineq (le_max_left C 1) hC'1 hx0
  have hV'le : V' x ≤ V x := by rw [V'_eq_M]; exact M_le_V x x
  refine ⟨?_, (div_le_one hV).mpr hV'le, hV⟩
  rw [le_div_iff₀ hV]
  have h1' : (1 / max C 1) / 2 * V x < V (1 / max C 1 * x) := by rwa [lt_div_iff₀ hV] at h1
  linarith

include hW hL hP in
lemma R_lower : ∃ r0 : ℝ, 0 < r0 ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, r0 ≤ R s := by
  obtain ⟨r0, hr0, hev⟩ := ev_lower hTA hL
  refine ⟨r0, hr0, fun s hs => le_of_forall_pos_lt_add fun δ hδ => ?_⟩
  have h2 := Metric.tendsto_nhds.mp (step2 hTA hW hL hP) δ hδ
  obtain ⟨x, hθ, hx1, hx2⟩ := ((hP s hs).and_eventually (h2.and hev)).exists
  rw [Real.dist_eq, sub_zero, hθ] at hx1
  have := (abs_lt.mp hx1).2
  linarith [hx2.1]

include hW hL hP in
lemma of_limit {L : ℝ} (hlim : Tendsto (fun x => V x / V' x) atTop (𝓝 L)) :
    1 ≤ L ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = L⁻¹ := by
  obtain ⟨r0, hr0, hev⟩ := ev_lower hTA hL
  have hge : ∀ᶠ x : ℝ in atTop, 1 ≤ V x / V' x := by
    filter_upwards [hev] with x hx
    have hq : 0 < V' x / V x := lt_of_lt_of_le hr0 hx.1
    rw [← inv_div]
    exact one_le_inv₀ hq |>.mpr hx.2.1
  have hL1 : 1 ≤ L := ge_of_tendsto hlim hge
  refine ⟨hL1, fun s hs => ?_⟩
  have hinv : Tendsto (fun x => V' x / V x) atTop (𝓝 L⁻¹) := by
    refine (hlim.inv₀ (by linarith)).congr' ?_
    filter_upwards with x
    rw [inv_div]
  have hR : Tendsto (fun x => R (theta x)) atTop (𝓝 L⁻¹) := by
    have := hinv.sub (step2 hTA hW hL hP)
    simp only [sub_zero, sub_sub_cancel] at this
    exact this
  by_contra hne
  have hδ : 0 < |R s - L⁻¹| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h2 := Metric.tendsto_nhds.mp hR _ hδ
  obtain ⟨x, hθ, hx⟩ := ((hP s hs).and_eventually h2).exists
  rw [Real.dist_eq, hθ] at hx
  exact lt_irrefl _ hx

include hW hL hP in
/-- **Step (3a).** The limit of `V/V'` exists iff `R` is constant on `[0,1)`. -/
theorem step3_iff :
    (∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c := by
  constructor
  · rintro ⟨L, hL'⟩
    exact ⟨L⁻¹, (of_limit hTA hW hL hP hL').2⟩
  · rintro ⟨c, hc⟩
    obtain ⟨r0, hr0, hlow⟩ := R_lower hTA hW hL hP
    have hc0 : 0 < c := by
      have := hlow 0 ⟨le_rfl, one_pos⟩
      rw [hc 0 ⟨le_rfl, one_pos⟩] at this
      linarith
    have hq : Tendsto (fun x => V' x / V x) atTop (𝓝 c) := by
      have := (step2 hTA hW hL hP).add_const c
      simp only [zero_add] at this
      refine this.congr' ?_
      filter_upwards [theta_mem] with x hx
      rw [hc _ hx]; ring
    refine ⟨c⁻¹, (hq.inv₀ (ne_of_gt hc0)).congr' ?_⟩
    filter_upwards with x
    rw [inv_div]

include hW hL hP in
/-- **Step (3b).** If the limit exists it is `> 1` (uses `weighted_totient_one_two`). -/
theorem step3_gt_one (h12 : HypOneTwo) {L : ℝ}
    (hlim : Tendsto (fun x => V x / V' x) atTop (𝓝 L)) : 1 < L := by
  obtain ⟨hL1, hR⟩ := of_limit hTA hW hL hP hlim
  obtain ⟨c1, hc1, hb1⟩ := h12 1 (by simp)
  obtain ⟨cm, cp, hcm, hb⟩ := hTA.2.1
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hS : c1 ≤ Ssum 0 := by
    have := (summable_a hTA hW hP 0 h0).le_tsum 0 (fun j _ => a_nonneg hW j 0 h0)
    exact le_trans (hb1 0 h0) this
  have hA : 0 < A₁ 0 := lt_of_lt_of_le hcm (hb 0 h0).1
  have hR0 : R 0 < 1 := by
    unfold R
    have : 0 < Ssum 0 / A₁ 0 := div_pos (lt_of_lt_of_le hc1 hS) hA
    linarith
  rw [hR 0 h0] at hR0
  rcases eq_or_lt_of_le hL1 with h | h
  · rw [← h, inv_one] at hR0; exact absurd hR0 (lt_irrefl _)
  · exact h

include hW hL hP in
/-- **Main reduction of Erdős #417**, from OpenAI's stated results, Lemma 7.3 and
"every phase occurs". -/
theorem erdos417_reduction (h12 : HypOneTwo) :
    Tendsto (fun x => V' x / V x - R (theta x)) atTop (𝓝 0) ∧
    ((∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) ∧
    ∀ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) → 1 < L :=
  ⟨step2 hTA hW hL hP, step3_iff hTA hW hL hP, fun _ h => step3_gt_one hTA hW hL hP h12 h⟩

end

/-! ## Every phase occurs, assuming only `0 < lam` (i.e. `0 < rho < 1`) -/

lemma psi_B_tendsto (hlam : 0 < lam) : Tendsto (fun x => psi (B x)) atTop atTop := by
  have hB : Tendsto B atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlB : Tendsto (fun x => Real.log (B x)) atTop atTop := Real.tendsto_log_atTop.comp hB
  have hg : Tendsto (fun t : ℝ => t - Real.log t) atTop atTop := by
    have hb := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with t ht h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)] at ht
    have := le_abs_self (Real.log t)
    rw [id]
    linarith
  exact (hg.comp hlB).atTop_div_const hlam

/-- **Every phase occurs** (PROVED from `0 < lam` by the intermediate value theorem). -/
theorem phase_of_lam (hlam : 0 < lam) : HypPhase := by
  intro s hs
  rw [Filter.frequently_atTop]
  intro X0
  have hB : Tendsto B atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (max X0 1)).and (hB.eventually_gt_atTop 1))
  have hX1' := hX1 X1 le_rfl
  set n : ℕ := ⌊psi (B X1)⌋₊ + 1 with hn
  have hlow : psi (B X1) ≤ (n : ℝ) + s := by
    have := Nat.lt_floor_add_one (psi (B X1))
    rw [hn]; push_cast; linarith [hs.1]
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop X1).and ((psi_B_tendsto hlam).eventually_ge_atTop ((n : ℝ) + s)))
  have hX2' := hX2 X2 le_rfl
  have hcont : ContinuousOn (fun x => psi (B x)) (Set.Icc X1 X2) := by
    intro x hx
    have hx1 := hX1 x hx.1
    have hxpos : x ≠ 0 := by
      have := le_trans (le_max_right X0 1) hx1.1; intro h; rw [h] at this; linarith
    have hBx : 1 < B x := hx1.2
    have hlog0 : Real.log x ≠ 0 := by
      intro h; have : B x = 0 := by unfold B; rw [h, Real.log_zero]
      linarith
    have hB0 : Real.log (Real.log x) ≠ 0 := by
      have : B x = Real.log (Real.log x) := rfl; linarith
    have hlB0 : Real.log (Real.log (Real.log x)) ≠ 0 := (Real.log_pos hBx).ne'
    have h3 : ContinuousAt (fun x => Real.log (Real.log (Real.log x))) x :=
      ((continuousAt_id.log hxpos).log hlog0).log hB0
    have h4 := h3.log hlB0
    exact ((h3.sub h4).div_const lam).continuousWithinAt
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hX2'.1 hcont ⟨hlow, hX2'.2⟩
  refine ⟨x, le_trans (le_max_left X0 1) (le_trans hX1'.1 hx.1), ?_⟩
  replace hfx : psi (B x) = (n : ℝ) + s := hfx
  have hfl : ⌊psi (B x)⌋₊ = n := by
    rw [hfx, Nat.floor_eq_iff (by have := hs.1; positivity)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold theta m
  rw [hfl, hfx]; ring

/-- Main reduction with "every phase occurs" replaced by `0 < lam`. -/
theorem erdos417_reduction' (hTA : HypTA) (hW : HypWTA) (hL : HypL73) (hlam : 0 < lam)
    (h12 : HypOneTwo) :
    Tendsto (fun x => V' x / V x - R (theta x)) atTop (𝓝 0) ∧
    ((∃ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L)) ↔
      ∃ c : ℝ, ∀ s ∈ Set.Ico (0 : ℝ) 1, R s = c) ∧
    ∀ L : ℝ, Tendsto (fun x => V x / V' x) atTop (𝓝 L) → 1 < L :=
  erdos417_reduction hTA hW hL (phase_of_lam hlam) h12

end

end Erdos417
