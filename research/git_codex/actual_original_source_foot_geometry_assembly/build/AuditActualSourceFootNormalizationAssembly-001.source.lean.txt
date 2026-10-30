import ActualSourceFootNormalizationAssembly
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualSourceFootNormalizationGate
theorem exact_conditional_supplier :
    ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget →
      ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget :=
  ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalization_of_planar
end Poincare4D.ActualSourceFootNormalizationGate
#print axioms Poincare4D.ActualSourceFootNormalizationGate.exact_conditional_supplier

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SourceFootGeometryCore,`PlanarDiskRestrictionCore,
    `SourceFootOutsideCore,`ActualSourceFootNormalizationAssembly,
    `AuditActualSourceFootNormalizationAssembly]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditActualSourceFootNormalizationAssembly
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalization_of_planar
  let target := `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  match ci.type with
  | .forallE _ domain body _ =>
    unless domain == mkConst `Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget &&
        body == mkConst target do throwError "Conditional actual source-foot raw changed"
  | _ => throwError "Expected exactly one planar hypothesis"
  liftIO <| IO.println s!"EXACT_RAW {producer} {target} CONDITIONAL true"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.targetClosedFoot_inside,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.targetClosedFeet_disjoint,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualClosedFoot_inside,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualClosedFeet_disjoint,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_unitClosedBall_iff,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_closedBall_image,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_openBall_image,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_openBall_iff,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFootDiskHomeomorph,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFootNormalizationOfGlobalMap,
    `Poincare4D.ActualPlumbingCutPresentation.source_interior_radius,
    `Poincare4D.ActualPlumbingCutPresentation.actual_source_disjoint,
    `Poincare4D.ActualPlumbingCutPresentation.CutRadius.positive,
    `Poincare4D.ActualPlumbingCutPresentation.CutRadius.lt_delta,
    `Poincare4D.FiniteKinkPorts.norm_center_le,
    `Poincare4D.FiniteKinkPorts.center_separation,
    `Poincare4D.FiniteKinkPorts.outerRadius_pos,
    `Poincare4D.FiniteKinkPorts.outerRadius,
    `Poincare4D.FiniteKinkPorts.center,
    `Poincare4D.GlobalSelfPlumbing.portRadius,
    `Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_interior,
    `Fintype.ofEquiv,`Equiv.prodCongr] do
    unless seen.contains n do throwError "Missing actual geometry supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "STATUS CONDITIONAL_ACTUAL_SOURCE_FOOT_GEOMETRY_ONLY; PLANAR_MOTION_NOT_SUPPLIED_HERE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
