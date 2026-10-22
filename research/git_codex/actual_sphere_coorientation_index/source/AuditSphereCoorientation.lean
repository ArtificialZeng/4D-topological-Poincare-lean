import SphereCoorientationConsumer
import Lean

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SphereCoorientationTarget, `SpherePositiveChange,
    `NativeSphereCoorientation, `ActualSphereCoorientation, `SphereCoorientationConsumer]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count + 1
        counts := counts.insert m (counts.getD m 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftTermElabM do
    for (target, result) in #[
        (`Poincare4D.ActualSphereCoorientationIndex.spherePositiveChangeTarget,
          `Poincare4D.ActualSphereCoorientationIndex.spherePositiveChangeTarget_holds),
        (`Poincare4D.ActualSphereCoorientationIndex.nativeArcCoorientationTarget,
          `Poincare4D.ActualSphereCoorientationIndex.nativeArcCoorientationTarget_holds),
        (`Poincare4D.ActualSphereCoorientationIndex.actualSphereCoorientationTarget,
          `Poincare4D.ActualSphereCoorientationIndex.actualSphereCoorientationTarget_holds)] do
      let goal ← getConstInfo target
      let proof ← getConstInfo result
      let expected ← forallTelescope goal.type fun xs _ =>
        mkForallFVars xs (mkAppN (mkConst goal.name (goal.levelParams.map Level.param)) xs)
      unless ← isDefEq proof.type expected do
        throwError "Final theorem does not have the exact frozen raw target and parameters: {target}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SPHERE_COORIENTATION_THREE_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS"
