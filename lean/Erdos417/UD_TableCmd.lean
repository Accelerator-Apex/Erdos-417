import Erdos417.UD_Table

/-! `ud_data` command (SE-2): defines table chunks `<pre>C<j> : List ℕ` (raw literals, `ch` entries each)
and suffixes `<pre>T<j> := appL <pre>C<j> <pre>T<j+1>`, `<pre>T<n> := []`, directly as kernel-checked
definitions. It only builds definitions; every value is checked by the kernel when added. -/

open Lean Elab Command

namespace OAI.TotientAsymptotic.Erdos417F.UD

syntax (name := udData) "ud_data " ident num str : command

@[command_elab udData] def elabUdData : CommandElab := fun stx => do
  let pre := stx[1].getId.toString
  let ch := stx[2].isNatLit?.get!
  let s := stx[3].isStrLit?.get!
  let nums : Array Nat := ((s.splitOn " ").filter (· ≠ "")).toArray.map String.toNat!
  let ns ← getCurrNamespace
  let natTy := mkConst ``Nat
  let listTy := mkApp (mkConst ``List [levelZero]) natTy
  let nilE := mkApp (mkConst ``List.nil [levelZero]) natTy
  let nch := (nums.size + ch - 1) / ch
  let addD (nm : Name) (v : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl (Declaration.defnDecl
      { name := nm, levelParams := [], type := listTy, value := v,
        hints := ReducibilityHints.regular 1, safety := DefinitionSafety.safe })
  for j in [0:nch] do
    let seg := (nums.extract (j*ch) ((j+1)*ch))
    let v := seg.foldr (fun n acc => mkApp3 (mkConst ``List.cons [levelZero]) natTy (mkRawNatLit n) acc) nilE
    addD (ns ++ Name.mkSimple s!"{pre}C{j}") v
  addD (ns ++ Name.mkSimple s!"{pre}T{nch}") nilE
  for jj in [0:nch] do
    let j := nch - 1 - jj
    addD (ns ++ Name.mkSimple s!"{pre}T{j}")
      (mkApp2 (mkConst ``OAI.TotientAsymptotic.Erdos417F.UD.appL)
        (mkConst (ns ++ Name.mkSimple s!"{pre}C{j}")) (mkConst (ns ++ Name.mkSimple s!"{pre}T{j+1}")))

end OAI.TotientAsymptotic.Erdos417F.UD
