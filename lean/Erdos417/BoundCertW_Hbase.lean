import Erdos417.BoundCertW_WitnessG

/-!
# `hbase` and the final `LPu + T15_up < 1/6` from integers (helper EV-9D9, round 5, 26 Dec 2026)

`hbase_of_int`: with `λ_j = lamZ j / SC`, a layer total `blZ ≥ ∑ layMass_j lamZ_j`, per-cap
integer costs `κ_q / K_q ≤ costZ q / SC` (`cap_cost_le`: from `κ_q = kZ / SC`, `kZ ≤ costZ · K`,
i.e. `costZ = ⌈kZ / K⌉`), a cap total `∑_q costZ q ≤ capZ` (keys + patches: the per-row pass
accumulates the patch part; `Fintype.sum_sum_type` / `Fintype.sum_sigma` split it by chunk),
`U ≤ UZ / SC`, `σ = sigZ / SC ≥ 0`, `UZ · sigZ ≤ usZ · SC`, the base is at most
`(blZ + capZ + usZ) / SC`.
`lpu_final_bt16`: BT-16's `LP_up` (layers + caps + patches + `U σ`, all rounded up) satisfies
`LP_up / 10^40 + T15_up < 1/6`.
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

open Erdos417.BC

variable {C : CertTable} {R : RowData C}

lemma cap_cost_le {SC : ℕ} (hSC : 0 < SC) {kap : ℝ} {kZ costZ : ℤ} {K : ℕ} (hK : 0 < K)
    (hk : kap = (kZ : ℝ) / SC) (h : kZ ≤ costZ * K) : kap / (K : ℝ) ≤ (costZ : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h' : (kZ : ℝ) ≤ (costZ : ℝ) * K := by exact_mod_cast h
  rw [hk, div_div, div_le_div_iff₀ (mul_pos hS hK') hS]
  nlinarith

theorem hbase_of_int (D : NamedDual R) {SC : ℕ} (hSC : 0 < SC) {U : ℝ}
    (lamZ : ℕ → ℤ) (hlam : ∀ jj : Fin (C.J + 1), D.lam jj = (lamZ jj.val : ℝ) / SC)
    (blZ : ℤ) (hbl : ∑ j : Fin (C.J + 1), layMass j * (lamZ j.val : ℝ) ≤ blZ)
    (costZ : R.capI → ℤ) (hcap : ∀ q, D.kap q / (R.capK q : ℝ) ≤ (costZ q : ℝ) / SC)
    (capZ : ℤ) (hcapZ : ∑ q, costZ q ≤ capZ)
    (UZ sigZ usZ : ℤ) (hU : U ≤ (UZ : ℝ) / SC) (hsig : D.sig = (sigZ : ℝ) / SC) (hsig0 : 0 ≤ sigZ)
    (hus : UZ * sigZ ≤ usZ * SC) :
    ∑ j, layMass j * D.lam j + ∑ q, D.kap q / (R.capK q : ℝ) + U * D.sig ≤
      ((blZ + capZ + usZ : ℤ) : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast hSC
  have e1 : ∑ j, layMass j * D.lam j = (∑ j : Fin (C.J + 1), layMass j * (lamZ j.val : ℝ)) / SC := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hlam j]; ring
  have e1' : ∑ j, layMass j * D.lam j ≤ (blZ : ℝ) / SC := by
    rw [e1]; exact div_le_div_of_nonneg_right hbl hS.le
  have e2 : ∑ q, D.kap q / (R.capK q : ℝ) ≤ (capZ : ℝ) / SC := by
    refine (Finset.sum_le_sum fun q _ => hcap q).trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hS.le
    exact_mod_cast hcapZ
  have hs0 : (0 : ℝ) ≤ D.sig := by rw [hsig]; exact div_nonneg (by exact_mod_cast hsig0) hS.le
  have e3 : U * D.sig ≤ (usZ : ℝ) / SC := by
    have h1 : U * D.sig ≤ (UZ : ℝ) / SC * D.sig := mul_le_mul_of_nonneg_right hU hs0
    have hus' : (UZ : ℝ) * sigZ ≤ (usZ : ℝ) * SC := by exact_mod_cast hus
    have h2 : (UZ : ℝ) / SC * D.sig ≤ (usZ : ℝ) / SC := by
      rw [hsig, div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
      nlinarith
    linarith
  have e4 : ((blZ + capZ + usZ : ℤ) : ℝ) / SC = (blZ : ℝ) / SC + (capZ : ℝ) / SC + (usZ : ℝ) / SC := by
    push_cast; ring
  rw [e4]; linarith

/-- the final arithmetic with BT-16's `LP_up` at `SC = 10^40` (layers 1.626e-1, caps 9.35e-4,
patches 7.63e-4, `U σ` 3.04e-4) and the Lean constant `T15_up` -/
theorem lpu_final_bt16 :
    ((1646146631221654857575058304114769121840 : ℤ) : ℝ) / (10 ^ 40 : ℕ) +
      (Erdos417WeakDuality.T15_up : ℝ) < 1 / 6 := by
  unfold Erdos417WeakDuality.T15_up; push_cast; norm_num

/-- BT-16's four parts add up to its `LP_up` -/
theorem lpu_parts_bt16 :
    (1626122004431250000000000000000000000000 + 9354207572751346449212123988241192645 +
      7633782154503007687602692596719299885 + 3036637063150503438243487529808629310 : ℤ) =
      1646146631221654857575058304114769121840 := by norm_num

/-- BT-16's `U σ` rounding: `U_up · σ ≤ U_sigma_up · SC` -/
theorem us_bt16 :
    (2309301843489856234465878433142330893 : ℤ) * 13149589222002637150007056700947461519646 ≤
      3036637063150503438243487529808629310 * 10 ^ 40 := by norm_num

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.cap_cost_le
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.hbase_of_int
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.lpu_final_bt16
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.lpu_parts_bt16
#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.us_bt16
