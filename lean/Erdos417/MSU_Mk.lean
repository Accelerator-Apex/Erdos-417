import Lean
import Erdos417.MSU_LvlDef
/-! Meta helper: `msu_tree N "k1 v1 k2 v2 ..."` adds `def N : Tr` (balanced tree literal, keys in the given
order) by building the `Expr` directly. The definition is checked by the kernel like any other; nothing
here is trusted beyond the kernel. -/
open Lean Elab Command

partial def msuMkTr (a : Array Nat) (lo hi : Nat) : Expr :=
  if lo ≥ hi then mkConst ``Tr.lf else
  let m := (lo + hi) / 2
  mkApp4 (mkConst ``Tr.nd) (msuMkTr a lo m) (mkRawNatLit a[2*m]!) (mkRawNatLit a[2*m+1]!) (msuMkTr a (m+1) hi)

elab "msu_tree " id:ident s:str : command => do
  let toks := (s.getString.splitOn " ").filter (· ≠ "")
  let a : Array Nat := toks.toArray.map String.toNat!
  let e := msuMkTr a 0 (a.size / 2)
  liftCoreM <| addDecl (Declaration.defnDecl
    { name := id.getId, levelParams := [], type := mkConst ``Tr, value := e,
      hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe })
