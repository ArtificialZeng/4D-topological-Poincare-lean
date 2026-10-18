import Poincare4D.FiniteIntervalCollapse
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let names : Array Name := #[`Poincare4D.FinitePinchedNullity.collapse, `Poincare4D.FinitePinchedNullity.collapse._f, `Poincare4D.FinitePinchedNullity.collapse._unsafe_rec]
  for n in names do
    let ci := env.find? n |>.get!
    let i := env.getModuleIdxFor? n |>.get!
    let ax ← collectAxioms n
    liftIO <| IO.println ("META\t" ++ (Json.mkObj [
      ("name",toJson n.toString),("owner",toJson env.header.moduleNames[i.toNat]!.toString),
      ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
      ("implemented_by",toJson ((Lean.Compiler.getImplementedBy? env n).map Name.toString)),
      ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
      ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
