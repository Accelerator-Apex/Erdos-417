import Erdos417.TailKS_NumCell
import Erdos417.TailKS_BallXi

/-! Constants λ = lamC, b = bC as balls (bounds copied from TailKS_NumA2, R7-A7). -/

namespace Erdos417.I6Lip.TailKSNum

open Real Erdos417.NumExp

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma lamC_ge : ((6113854845503 : ℝ) / 10000000000000) ≤ lamC := by
  unfold lamC
  have h : ((5425985860984710 : ℝ) / 10 ^ 16) ≤ Real.exp ((-6113854845503 : ℝ) / 10000000000000) := (le_exp_taylor_neg (x := ((-6113854845503 : ℝ) / 10000000000000)) (B := ((2712992930492817 : ℝ) / 5000000000000000)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])).trans' (by norm_num)
  have := (Real.log_le_iff_le_exp (by norm_num)).2 h
  linarith

lemma lamC_le : lamC ≤ ((3056927422753 : ℝ) / 5000000000000) := by
  unfold lamC
  have h : Real.exp ((-3056927422753 : ℝ) / 5000000000000) ≤ ((5425985860984710 : ℝ) / 10 ^ 16) := (exp_le_taylor_neg (x := ((-3056927422753 : ℝ) / 5000000000000)) (A := ((5425985860984007 : ℝ) / 10000000000000000)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])).trans (by norm_num)
  have := (Real.le_log_iff_exp_le (by norm_num)).2 h
  linarith

lemma gamC_pos : 0 < gamC := by unfold gamC; norm_num

lemma logC_le : Real.log (gamC / lamC) ≤ ((-318329916203 : ℝ) / 500000000000) := by
  rw [Real.log_le_iff_le_exp (div_pos gamC_pos lamC_pos)]
  have h1 : gamC / lamC ≤ gamC / ((6113854845503 : ℝ) / 10000000000000) :=
    div_le_div_of_nonneg_left gamC_pos.le (by norm_num) lamC_ge
  have h2 : gamC / ((6113854845503 : ℝ) / 10000000000000) ≤ ((5290566138149377 : ℝ) / 10000000000000000) := by unfold gamC; norm_num
  exact h1.trans (h2.trans (le_exp_taylor_neg (x := ((-318329916203 : ℝ) / 500000000000)) (B := ((5290566138149377 : ℝ) / 10000000000000000)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])))

lemma logC_ge : ((-636659832409 : ℝ) / 1000000000000) ≤ Real.log (gamC / lamC) := by
  rw [Real.le_log_iff_exp_le (div_pos gamC_pos lamC_pos)]
  have h1 : gamC / ((3056927422753 : ℝ) / 5000000000000) ≤ gamC / lamC :=
    div_le_div_of_nonneg_left gamC_pos.le lamC_pos lamC_le
  have h2 : ((5290566138133507 : ℝ) / 10000000000000000) ≤ gamC / ((3056927422753 : ℝ) / 5000000000000) := by unfold gamC; norm_num
  exact (exp_le_taylor_neg (x := ((-636659832409 : ℝ) / 1000000000000)) (A := ((5290566138133507 : ℝ) / 10000000000000000)) (by norm_num) (by norm_num) 16 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])).trans (h2.trans h1)

lemma bC_ge : ((-6619341802677 : ℝ) / 20000000000000) ≤ bC := by unfold bC; linarith [logC_ge, lamC_ge]
lemma bC_le : bC ≤ ((-3309670901307 : ℝ) / 10000000000000) := by unfold bC; linarith [logC_le, lamC_le]

end Erdos417.I6Lip.TailKSNum

namespace Erdos417.Ball
open Erdos417.I6Lip.TailKSNum

def lamB : CB := ofIv 6113854845503 6113854845506 (10 ^ 13)
def bB : CB := ofIv (-6619341802677) (-6619341802614) (2 * 10 ^ 13)
def pi2B : CB := ofIv 628318530717958647692 628318530717958647694 (10 ^ 20)
def cstQ (sn : Int) (sd : Nat) (tn : Int) (td : Nat) : Cst := ⟨lamB, bB, pi2B, ofIv sn sn sd, ofIv tn tn td⟩

lemma mem_lamB : Mem (lamC : ℂ) lamB := by
  apply mem_ofIv _ _ _ (by norm_num)
  · have := lamC_ge; push_cast; linarith
  · have := lamC_le; push_cast; linarith

lemma mem_bB : Mem (bC : ℂ) bB := by
  apply mem_ofIv _ _ _ (by norm_num)
  · have := bC_ge; push_cast; linarith
  · have := bC_le; push_cast; linarith

lemma mem_pi2B : Mem ((2 * Real.pi : ℝ) : ℂ) pi2B := by
  apply mem_ofIv _ _ _ (by norm_num)
  · have := Real.pi_gt_d20; push_cast; linarith
  · have := Real.pi_lt_d20; push_cast; linarith

lemma lamC_le_one : lamC ≤ 1 := by have := lamC_le; linarith

lemma cstQ_ok (sn : Int) (sd : Nat) (hsd : 0 < sd) (tn : Int) (td : Nat) (htd : 0 < td) :
    CstOK (cstQ sn sd tn td) bC lamC ((sn : ℝ) / sd) ((tn : ℝ) / td) :=
  ⟨mem_lamB, mem_bB, mem_pi2B, mem_ofIv _ _ _ hsd le_rfl le_rfl, mem_ofIv _ _ _ htd le_rfl le_rfl,
    lamC_pos, lamC_le_one⟩

/-- the line `t = −23/10` is admissible: `λ·|t| < π/2` -/
lemma tau23_ok : lamC * |((-23 : ℤ) : ℝ) / (10 : ℕ)| < Real.pi / 2 := by
  have := lamC_le; have := Real.pi_gt_d20
  rw [show |((-23 : ℤ) : ℝ) / (10 : ℕ)| = 23 / 10 by norm_num]; nlinarith

end Erdos417.Ball
