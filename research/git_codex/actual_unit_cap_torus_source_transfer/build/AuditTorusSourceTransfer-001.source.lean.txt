import TorusSourceTransferMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapTorusSourceTransferGate
theorem checked_geometry : ActualUnitCapTorusSourceTransfer.unitTorusSourceGeometryTarget :=
  ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_geometry
end Poincare4D.ActualUnitCapTorusSourceTransferGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`TorusSourceTransferTarget,`TorusSourceGeometry,
    `TorusSourceImage,`TorusSourceTransferMain,`AuditTorusSourceTransfer]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditTorusSourceTransfer
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_geometry,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_image]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceGeometryTarget,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceImageTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_geometry_literal,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.actual_unit_cap_torus_source_image_literal]
  for i in [:literals.size] do
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw body"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded raw literal"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[
    `Poincare4D.ActualUnitCapTorusSourceTransferGate.checked_geometry]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitCapTorusSourceTransfer.reading_zero_iff,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.sources_eq_model,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.physical_rectangle_injective,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.physical_sources_injOn,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceGeometryTarget_holds,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.sourceModelEquiv,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.sourceImageEquiv,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.modelImageEquiv,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.sourceModelEquiv_value,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.modelImageEquiv_value,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.finite_sets_iff_of_equiv,
    `Poincare4D.ActualUnitCapTorusSourceTransfer.unitTorusSourceImageTarget_holds,
    `Poincare4D.ActualUnitCapGenuineTorusCount.torusReading,
    `Poincare4D.ActualUnitCapGenuineTorusCount.modelTorusHits,
    `Poincare4D.ActualUnitCapGenuineTorusCount.physicalTorusSources,
    `Poincare4D.ActualUnitCapGenuineTorusCount.physicalTorusImages,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.actual_unit_cap_curved_torus_incidence,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapCurvedTorusIncidenceTarget_holds,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.chart_torus_iff,
    `Poincare4D.ActualUnitCapCurvedTorusIncidence.normal_circle_norm_one_iff,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.rectangle_formula,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.patch_embedding,
    `Poincare4D.ActualUnitPolarTwistPatch.physicalPatch,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource,
    `Set.equivOfEq,
    `Equiv.Set.imageOfInjOn,
    `Nat.card_congr]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[`Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget,
      `Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusPhysicalCountTarget] do
    if seen.contains n then throwError "Unexpected count-success raw in source transfer closure {n}"
  liftIO <| IO.println "NO_MODEL_OR_PHYSICAL_COUNT_SUCCESS_RAW_IN_ACTUAL_CLOSURE"
  liftIO <| IO.println "ACTUAL_ALL_UNIT_BETA_SAME_L_PHYSICAL_MODEL_SOURCE_IDENTITY_RECTANGLE_POINT_INJECTION_IMAGE_EQUIVALENCES_FINITE_IFF_CARD_TRANSFER_NO_NUMERICAL_COUNT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
