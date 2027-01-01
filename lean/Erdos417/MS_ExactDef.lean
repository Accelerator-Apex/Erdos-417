import Erdos417.MS_FunB
/-! Bool checker for exact `mS` rows, core Lean only (ZED-6-7, 25 Dec 2026). -/
namespace Erdos417.MSK

def exOK (ps : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (d, m) :: t => Nat.beq (mSB ps d (m + 1)) m && !(Nat.beq m 0) && exOK ps t

end Erdos417.MSK
