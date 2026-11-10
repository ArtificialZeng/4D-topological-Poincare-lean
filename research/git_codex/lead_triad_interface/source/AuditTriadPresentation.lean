import TriadPresentation
import Lean

/-! Exact frozen type, safe owned constants, and transitive standard-three
axioms only. Includes private, generated and equation declarations. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let ci ← getConstInfo `Poincare4D.CompactTriadInterface.triadSphereProjectionTarget_holds
    let target ← getConstInfo `Poincare4D.CompactTriadInterface.triadSphereProjectionTarget
    unless ci.levelParams.length == target.levelParams.length do
      throwError "Frozen target universe mismatch"
    unless ← Meta.isDefEq ci.type
        (mkConst target.name (ci.levelParams.map Level.param)) do
      throwError "Projection does not have the frozen type"
  liftIO <| IO.println "EXACT_FROZEN_TYPE\tPASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactTriadGeometry, `TriadPresentationTarget, `TriadPresentation]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains moduleName || moduleName == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive axioms: {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy declaration: {n}"
      if ci.isAxiom then throwError "Owned axiom: {n}"
      total := total + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No audited constants in {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  for n in #[`Poincare4D.CompactTriadInterface.incidence,
      `Poincare4D.CompactTriadInterface.RevisedSphereRecord.boundary,
      `Poincare4D.CompactTriadInterface.RevisedSphereRecord.handleToRelativeHomology] do
    if (env.getProjectionFnInfo? n).isSome then
      throwError "Derived map became an independently supplied structure field: {n}"
    match env.find? n with
    | some (.defnInfo _) => liftIO <| IO.println s!"DERIVED_MAP\t{n}\tDEFINITION"
    | _ => throwError "Expected derived definition, not an independent record projection: {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "DESIGN_ONLY; NO_RELATIVE_PRESENTATION_PRODUCER; ORIGINAL_THEOREM_INCOMPLETE"

#print Poincare4D.CompactTriadInterface.triadSphereProjectionTarget
#print Poincare4D.CompactTriadInterface.RevisedSphereRecord.boundary
#print Poincare4D.CompactTriadInterface.incidence
#print axioms Poincare4D.CompactTriadInterface.triadSphereProjectionTarget_holds
#print axioms Poincare4D.CompactTriadInterface.relativeClassLift_unique
