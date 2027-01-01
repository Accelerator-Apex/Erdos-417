import Erdos417.MSU_Mk
msu_tree MSU_TT "1 10 2 20 3 30"
example : MSU_TT = Tr.nd (Tr.nd Tr.lf 1 10 Tr.lf) 2 20 (Tr.nd Tr.lf 3 30 Tr.lf) := rfl


