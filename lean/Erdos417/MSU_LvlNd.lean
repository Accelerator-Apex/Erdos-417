import Erdos417.MSU_LvlDef
theorem levelOKT_nd (p : Nat) (l r t : Tr) (k v d : Nat) :
    levelOKT p (Tr.nd l k v r) t d =
      ((levelOKT p l t d && Nat.ble v (rowSum p k t d 64 1 true)) && levelOKT p r t d) := rfl
#print axioms levelOKT_nd
