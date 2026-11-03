import OriginalTwoCoreRelativeReadMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTwoCoreReadGate
theorem checked_raw : Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeReadIsoTarget := Poincare4D.ActualOriginalTwoCoreRelativeRead.actual_source_core_relative_read
end Poincare4D.ActualOriginalTwoCoreReadGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`TwoCoreRelativeReadTarget,`SourceCoreReadGeometry,`ClosedDiskRadial,`SourceReadLocalizer,`TargetReadLocalizer,`LocalReadIsomorphism,`TwoCoreRelativeReadCore,`OriginalTwoCoreRelativeReadMain,`AuditOriginalTwoCoreRelativeRead]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalTwoCoreRelativeRead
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalTwoCoreRelativeRead.actual_source_core_relative_read,`Poincare4D.ActualOriginalTwoCoreRelativeRead.actual_original_source_core_relative_read]
  let targets : Array Name := #[`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeReadIsoTarget,`Poincare4D.ActualOriginalTwoCoreRelativeRead.originalSourceCoreRelativeReadIsoTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalTwoCoreRelativeRead.actual_source_core_relative_read_literal,`Poincare4D.ActualOriginalTwoCoreRelativeRead.actual_original_source_core_relative_read_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeRead_bijective,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceRead_localization_square,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceLocalization_bijective,`Poincare4D.ActualOriginalTwoCoreRelativeRead.targetLocalization_bijective,`Poincare4D.ActualOriginalTwoCoreRelativeRead.localSourceRead_bijective,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_comp_interior,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_finite_fibre,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_interior,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_infty_iff,`Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskBoundaryHomotopyEquiv,`Poincare4D.ActualOriginalTwoCoreRelativeRead.puncturedClosedDiskRadialHomotopy,`Poincare4D.ActualOriginalTwoCoreRelativeRead.radialInterpolation_radius,`Poincare4D.ActualOriginalTwoCoreRelativeRead.targetSphereHomeomorph,`Poincare4D.ActualOriginalTwoCoreRelativeRead.targetPunctured_contractible,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceDiskContractible,`DifferentialGeometry.Topology.integralRelativeConnecting_natural,`DifferentialGeometry.Topology.integralRelativeConnectingEquivOfContractible,`DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv,`DifferentialGeometry.Topology.integralAbsoluteToRelativeIsoOfContractible,`DifferentialGeometry.Topology.integralAbsoluteToRelative_natural,`DifferentialGeometry.Topology.integralLocalHomologyNeighborhoodIso,`DifferentialGeometry.Topology.integralLocalHomologyHomeomorphIso,`DifferentialGeometry.Topology.integralRelativeHomologyMap_comp,`DifferentialGeometry.Topology.spherePuncture_contractible,`Poincare4D.ProperMorseHandleAttachment.closedHandle_lower_iff,`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse,`Poincare4D.ActualOriginalNormalTubeCollapse.normalDiskOnePointSphere]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for (n,needed) in #[
    (`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeRead, #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead]),
    (`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead, #[`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreIntoCarrier]),
    (`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceLocalization, #[`DifferentialGeometry.Topology.integralRelativeHomologyMap]),
    (`Poincare4D.ActualOriginalTwoCoreRelativeRead.targetLocalization, #[`DifferentialGeometry.Topology.integralRelativeHomologyMap])
  ] do
    let some (.defnInfo di) := env.find? n | throwError "Missing original actual pair definition {n}"
    let mut used : Std.HashSet Name := {}
    let mut aux := #[di.value]
    while !aux.isEmpty do
      let e := aux.back!
      aux := aux.pop
      for k in e.getUsedConstants do
        unless used.contains k do
          used := used.insert k
          if k.toString.startsWith (n.toString ++ ".") then
            match env.find? k with
            | some (.thmInfo ti) => aux := aux.push ti.value
            | some (.defnInfo vi) => aux := aux.push vi.value
            | _ => pure ()
    for k in needed do
      unless used.contains k do throwError "Missing genuine source/pair-map ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_TRUE_INTEGRAL_PAIR_MAP_OF_SAME_PHYSICAL_SOURCE_CORE_NOT_ASSIGNED_GENERATOR_OR_BASIS_OR_SUCCESSFUL_HOMOLOGY_INPUT"
  liftIO <| IO.println "ACTUAL_SAME_SOURCE_TWO_CORE_INTEGRAL_RELATIVE_READ_ISOMORPHISM_VIA_CLOSED_DISK_RADIAL_AND_ACTUAL_LOCAL_EXCISION_NOT_CARRIER_BASIS_OR_GLOBAL_CELL_COEFFICIENT_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
