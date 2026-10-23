import GlobalPortRelative
import GlobalPortNegativeRaw
import GlobalPortRayRaw
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let required : Array Name := #[`GlobalPortRayTarget, `GlobalPortRayRaw, `GlobalPortRayAnnulus,
    `GlobalPortRayGlue, `GlobalPortRayGeometry, `GlobalPortRayPositive,
    `GlobalPortCylinderTarget, `GlobalPortCylinderRaw, `GlobalPortCylinder, `GlobalPortRelativeTarget, `GlobalPortRelative,
    `GlobalPortNegativeTarget, `GlobalPortNegativeRaw, `GlobalPortNegative, `AuditGlobalPortRelative]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditGlobalPortRelative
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
    if counts.getD m 0 == 0 && m != `AuditGlobalPortRelative then
      throwError "Empty owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println "ORIGINAL_RELATIVE_GLOBAL_PORT_CYLINDER_STD3_SAFETY_RAW_PASS; GLOBAL_ALL_HEIGHT_MC_OPEN"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`Poincare4D.ActualGlobalPortRay.globalPortRayTarget_holds,
    `Poincare4D.ActualGlobalPortRay.blockCylinderHomeomorphismTarget_holds,
    `Poincare4D.ActualGlobalPortRay.relativeBlockCylinderTarget_holds]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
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
    `Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.globalProjection,
    `Poincare4D.ActualGlobalPortRay.globalRealization,
    `Poincare4D.ActualOriginalPortRay.portRay,
    `Poincare4D.ActualMultiportCoreNDR.allPortSpine,
    `Poincare4D.ActualMultiportAnnularProof.annulusHomeomorph,
    `Poincare4D.ActualExteriorPortRaysProof.exterior_collision,
    `Poincare4D.ActualExteriorPortRaysProof.cover_off_spine,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.PortPositiveRetimingProof.retiming,
    `Poincare4D.ActualPortRaySquare.homeomorph,
    `Set.liftCover,
    `Poincare4D.ActualGlobalPortNegativeProof.globalRealization_negative,
    `Poincare4D.ActualGlobalPortNegativeProof.globalProjection_edge]
  for r in required do
    unless seen.contains r do throwError "Original supplier not consumed: {r}"
    liftIO <| IO.println s!"USES\t{r}"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}"

namespace Poincare4D.ActualGlobalPortRay
example : globalPortRayTarget := exactRaw globalPortRayTarget_holds
example : blockCylinderHomeomorphismTarget := exactCylinderRaw blockCylinderHomeomorphismTarget_holds
example : relativeBlockCylinderTarget := relativeBlockCylinderRaw relativeBlockCylinderTarget_holds
#print axioms relativeBlockCylinderTarget_holds
#print axioms globalPortRayTarget_holds
#print axioms blockCylinderHomeomorphismTarget_holds
end Poincare4D.ActualGlobalPortRay
