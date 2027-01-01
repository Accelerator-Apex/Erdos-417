import Erdos417.MS_Main
/-! Kernel-checked values of `mS` for the 65-prime set (ZED-6-7, 25 Dec 2026). No native_decide. -/
namespace Erdos417.MSK
open OAI.TotientAsymptotic.Erdos417F

theorem S65_prime : ∀ p ∈ S65, p.Prime := by
  intro p hp
  simp only [S65, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (subst h; norm_num)

theorem S65_nodup : S65.Nodup := by decide +kernel

theorem mS_1e6 : mS {q | q ∈ S65} 1000000 = 1253125 :=
  mS_eq_of_mSB S65_prime S65_nodup (by decide +kernel) (by decide)

theorem mS_6e12 : mS {q | q ∈ S65} 6000000000000 = 7541845703125 :=
  mS_eq_of_mSB S65_prime S65_nodup (by decide +kernel) (by decide)

end Erdos417.MSK

#print axioms Erdos417.MSK.mSB_spec
#print axioms Erdos417.MSK.mS_eq_of_mSB
#print axioms Erdos417.MSK.mSB_eq_mS
#print axioms Erdos417.MSK.mS_1e6
#print axioms Erdos417.MSK.mS_6e12
