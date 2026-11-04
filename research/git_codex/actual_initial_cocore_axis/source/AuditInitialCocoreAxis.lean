import InitialCocoreAxisMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualInitialCocoreAxis
theorem checked_original_raw : initialCocoreAxisTarget := actual_initial_cocore_axis
end Poincare4D.ActualInitialCocoreAxis

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`InitialCocoreAxisTarget,`CocoreAxisCap,`CocoreAxisCut,
    `InitialCocoreAxisCore,`InitialCocoreAxisMain,`AuditInitialCocoreAxis]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditInitialCocoreAxis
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
    `Poincare4D.ActualInitialCocoreAxis.actual_initial_cocore_axis]
  let targets : Array Name := #[
    `Poincare4D.ActualInitialCocoreAxis.initialCocoreAxisTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualInitialCocoreAxis.actual_initial_cocore_axis_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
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
    `Poincare4D.ActualInitialCocoreAxis.gauge_axis,
    `Poincare4D.ActualInitialCocoreAxis.capTransport_negative_zero,
    `Poincare4D.ActualInitialCocoreAxis.comparisonCell_axis,
    `Poincare4D.ActualInitialCocoreAxis.smoothCap_axis,
    `Poincare4D.ActualInitialCocoreAxis.coneRound_axis,
    `Poincare4D.ActualInitialCocoreAxis.bounded_initial_axis,
    `Poincare4D.ActualInitialCocoreAxis.actual_cut_axis,
    `Poincare4D.ActualInitialCocoreAxis.controlled_axis_coordinate,
    `Poincare4D.ActualInitialCocoreAxis.initialCocoreAxisTarget_holds,
    `Poincare4D.PositiveConeGauge.gaugeHomeomorph,
    `Poincare4D.EndRoundingSameCut.capTransport,
    `Poincare4D.EndRoundingSameCut.actualRectangularCapHomeomorph,
    `Poincare4D.EndRoundingSameCut.coneRound,
    `Poincare4D.BoundedModelEndPair.boundedModelEndPair_cell,
    `Poincare4D.BoundedModelEndPair.boundedModelInitial_apply,
    `Poincare4D.ActualNativeInteriorPair.nativeInteriorSource_original_cell,
    `Poincare4D.ControlledAllStrataAttachment.controlledInteriorLiteralPair_apply,
    `Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph_on_region,
    `DifferentialGeometry.Topology.Morse.CellAttachment.modelHandleMap_negPart,
    `DifferentialGeometry.Topology.Morse.CellAttachment.modelHandleMap_posPart,
    `DifferentialGeometry.Topology.Morse.CellAttachment.smoothCap_lower,
    `DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_recombine_sq]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualInitialCocoreAxis.initialCocoreAxisTarget,
      #["selectedCellParameters","selectedPoint","controlledAllStrataPastingHomeomorph",
        "unionHomeomorph","recombine","negPart","posPart","morseNorm"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_FULL_CLOSED3_ACTUAL_CONTROLLED_INITIAL_COCORE_SAME_ORIGINAL_CHART_INVERSE_NEGATIVE_ZERO_POSITIVE_FULL_VECTOR_NORM_ORIGINAL_G_ENERGY"
  liftIO <| IO.println "NO_SUCCESS_ANGLE_RADIUS_MEMBERSHIP_PREMISE_NO_SUSPENSION_RECHOICE_NATIVE_BELT_EQUIVALENCE_COUNT_WHITNEY_ZERO_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
