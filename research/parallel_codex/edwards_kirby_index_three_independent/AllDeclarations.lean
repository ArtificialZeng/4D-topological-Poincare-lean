import ThreeSideDoubling
import RelativeThreeSideTorus
import IndexThreeModel
import IndexThreeConjugatedFamily
import IndexThreeTorusFamily
import IndexThreeBoundedLift
import IndexThreeSupportedFamily
import OriginalIndexThreeDeformation
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`ThreeSideDoubling, `RelativeThreeSideTorus, `IndexThreeModel, `IndexThreeConjugatedFamily, `IndexThreeTorusFamily, `IndexThreeBoundedLift, `IndexThreeSupportedFamily, `OriginalIndexThreeDeformation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if modules.contains m then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println ("DECL\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("private",toJson (isPrivateName n)),("internal",toJson n.isInternalDetail),
          ("axioms",toJson (ax.toList.map Name.toString))]).compress)
