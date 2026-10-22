import ThreeSideFrameCore
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000

/-! Administrative gate only: literal raw types, every owned private/generated
constant, transitive standard-three axioms, and executable-safety exclusions. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ThreeSideFrameTarget, `ThreeSideFrameCore]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let mn := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `ThreeSideFrameAudit
    if mn == `ThreeSideFrameAudit then
      throwError "Audit introduced declaration {n}"
    if owned.contains mn then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      total := total + 1
      counts := counts.insert mn ((counts.find? mn).getD 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{mn}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for mn in owned do
    let n := (counts.find? mn).getD 0
    if n == 0 then throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftTermElabM do
    for p in #[`Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget_holds,
        `Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget_expanded] do
      let ty ← Lean.Meta.inferType (mkConst p)
      unless ← Lean.Meta.isDefEq ty
          (mkConst `Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget) do
        throwError "Frozen target mismatch {p}"
  liftTermElabM do
    let ty ← Lean.Meta.inferType (mkConst `Poincare4D.ActualThreeSideFrameExtension.retractionTarget_holds)
    unless ← Lean.Meta.isDefEq ty (mkConst `Poincare4D.ActualThreeSideFrameExtension.retractionTarget) do
      throwError "Frozen retraction target mismatch"
  liftIO <| IO.println "EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS"
  liftIO <| IO.println "UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "AUDIT_ZERO_DECLARATIONS"
#print axioms Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget_holds
#print axioms Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget_expanded

#print axioms Poincare4D.ActualThreeSideFrameExtension.retractionTarget_holds
