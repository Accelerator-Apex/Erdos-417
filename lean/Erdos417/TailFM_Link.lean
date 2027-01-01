import Erdos417.TailBound
import Erdos417.TailFM_Continuum

/-!
# Fact M (continuum form) wired into the `k = 1` tail bound

`Erdos417.Tail.tl_k1` takes the per-atom bound `hu : ∀ i, ‖u i‖ ≤ S1` as a named hypothesis
("Fact M"). Here `u i` is the cut `k = 1` kernel integral with the HL deletion weight,
`u_i = ∫_{w ≥ c_i} (1 − q_i(u_i(w))) K_i(w) dw`, and `hu` is discharged by
`Erdos417.TailFM.factM_cont_comp` from the truncated-kernel bound
`‖∫_{w ≥ a} K_i(w) dw‖ ≤ Ŝ₁` for every `a ≥ c_i` (this is the definition of `Ŝ₁`, item 4a).
Thread C (Duet), 25 Dec 2026.
-/

namespace Erdos417.TailFMLink

open MeasureTheory

theorem tl_k1_factM {ι : Type*} (a f : ι → ℝ) (K : ι → ℝ → ℂ) (q dep : ι → ℝ → ℝ)
    (c d : ι → ℝ) (e : ι → ℂ) (S1 P1 δ r ρ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ i, IntegrableOn (K i) (Set.Ici (c i)))
    (hdep : ∀ i, MonotoneOn (dep i) (Set.Ici (c i)))
    (hdd : ∀ i, ∀ w ∈ Set.Ici (c i), d i ≤ dep i w)
    (hq : ∀ i, AntitoneOn (q i) (Set.Ici (d i)))
    (hq0 : ∀ i, ∀ w ∈ Set.Ici (c i), 0 ≤ q i (dep i w))
    (hq1 : ∀ i, ∀ w ∈ Set.Ici (c i), q i (dep i w) ≤ 1)
    (hT : ∀ i, ∀ x ∈ Set.Ici (c i), ‖∫ w in Set.Ici x, K i w‖ ≤ S1)
    (he : ∀ i, ‖e i‖ ≤ δ * P1) (hS1 : 0 ≤ S1) (hδP : 0 ≤ δ * P1)
    (hsum : Summable a) (hmass : ∀ s : Finset ι, ∑ i ∈ s, a i ≤ r)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ‖∑' i, ((a i * (f i - ρ) : ℝ) : ℂ) *
        ((∫ w in Set.Ici (c i), ((1 - q i (dep i w) : ℝ) : ℂ) * K i w) - e i)‖
      ≤ r * (S1 + δ * P1) :=
  Erdos417.Tail.tl_k1 a f
    (fun i => ∫ w in Set.Ici (c i), ((1 - q i (dep i w) : ℝ) : ℂ) * K i w) e S1 P1 δ r ρ ha hf
    (fun i => Erdos417.TailFM.factM_cont_comp (K i) (q i) (dep i) (c i) (d i) S1 (hK i)
      (hdep i) (hdd i) (hq i) (hq0 i) (hq1 i) (hT i))
    he hS1 hδP hsum hmass hρ

end Erdos417.TailFMLink

#print axioms Erdos417.TailFMLink.tl_k1_factM
