import OriginalPortRayRaw
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`OriginalPortRay, `OriginalPortRayBoundary, `OriginalPortRayEnds,
    `OriginalPortRayAvoidance, `OriginalPortRayPositive, `OriginalPortRayAllPorts,
    `OriginalPortRayNegative, `OriginalPortRayRaw, `AuditOriginalPortRays]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditOriginalPortRays
    if required.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 && m != `AuditOriginalPortRays then
      throwError "Empty owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ORIGINAL_LOCAL_PORT_RAYS_STD3_SAFETY_RAW_PASS; GLOBAL_ALL_HEIGHT_MC_OPEN"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Poincare4D.ActualOriginalPortRay.originalPortRayLocalTarget_holds
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe producer dependency: {n}"
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown producer dependency: {n}"
  let required : Array Name := #[
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay,
    `Poincare4D.ExplicitFiniteGeneratorTubes.tube,
    `Poincare4D.ActualStageSpineRelativeCollapse.widePositiveChart,
    `Poincare4D.ActualStageSpineRelativeCollapse.widePositiveChart_restrict,
    `Poincare4D.ActualMultiportCoreNDR.allPortSpine,
    `Poincare4D.ActualMultiportCoreNDR.wideCharts_disjoint,
    `Poincare4D.PortPositiveRetimingProof.retiming,
    `Poincare4D.ActualPortRaySquare.homeomorph,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRealization_negative_surjective]
  for r in required do
    unless seen.contains r do throwError "Original supplier not consumed: {r}"
    liftIO <| IO.println s!"USES\t{r}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}"
