import HandleImageConstancy
import HandleSourceReparametrization
private def eraseBoundBinderNames (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .app f a => .app (eraseBoundBinderNames f) (eraseBoundBinderNames a)
  | .lam _ ty body bi => .lam .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames body) bi
  | .forallE _ ty body bi => .forallE .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames body) bi
  | .letE _ ty val body nd => .letE .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames val) (eraseBoundBinderNames body) nd
  | .mdata md body => .mdata md (eraseBoundBinderNames body)
  | .proj str idx body => .proj str idx (eraseBoundBinderNames body)
  | _ => e
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`EdwardsKirbyFiniteGluing.instCompactSpaceElemClosedDisk_handleSourceReparametrization]
  for (n, ci) in env.constants.toList do
    if targets.contains n then
      let i := env.getModuleIdxFor? n |>.get!
      let ax ← collectAxioms n
      liftIO <| IO.println ("META\t" ++ (Json.mkObj [
        ("name",toJson n.toString),("owner",toJson env.header.moduleNames[i.toNat]!.toString),
        ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
        ("alpha_type_expr",toJson (reprStr (eraseBoundBinderNames ci.type))),
        ("alpha_value_expr",toJson (reprStr ((ci.value? true).map eraseBoundBinderNames))),
        ("level_params",toJson (ci.levelParams.map Name.toString)),
        ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
