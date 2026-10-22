import PatchCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedPatchTarget, `PatchCutoff, `PatchDifferential,
    `PatchEmbedding, `PatchIncidence, `PatchGeometry, `PatchCP1, `AuditClosedCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditClosedCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditClosedCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditClosedCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  let some (.thmInfo info) := env.find? `Poincare4D.ClosedBoundaryTwistPatch.exact_geometry_consumer | throwError "Missing consumer"
  unless info.value.getUsedConstants.contains `Poincare4D.ClosedBoundaryTwistPatch.completePatchGeometryTarget_holds do throwError "Missing raw producer"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "CLOSED_PATCH_CP1_ALL_OWNED_STD3_SAFETY_PASS"
