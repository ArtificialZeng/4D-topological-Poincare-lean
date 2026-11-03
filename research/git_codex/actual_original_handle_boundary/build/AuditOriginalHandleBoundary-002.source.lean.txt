import OriginalHandleBoundaryMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalHandleBoundaryGate
theorem checked_raw : Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClassTarget := Poincare4D.ActualOriginalHandleBoundary.actual_source_disk_generator
end Poincare4D.ActualOriginalHandleBoundaryGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`HandleBoundaryTarget,`SourceDiskClass,`OriginalCoreBoundaryDiagram,`OriginalHandleBoundaryCore,`OriginalHandleBoundaryMain,`AuditOriginalHandleBoundary]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalHandleBoundary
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalHandleBoundary.actual_source_disk_generator,`Poincare4D.ActualOriginalHandleBoundary.actual_original_handle_boundary]
  let targets : Array Name := #[`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClassTarget,`Poincare4D.ActualOriginalHandleBoundary.originalHandleBoundaryTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalHandleBoundary.actual_source_disk_generator_literal,`Poincare4D.ActualOriginalHandleBoundary.actual_original_handle_boundary_literal]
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
  let defs : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass,
      #[`DifferentialGeometry.Topology.integralRelativeConnectingEquivOfContractible,
        `Poincare4D.ActualOriginalHandleBoundary.coreBoundaryClass]),
    (`Poincare4D.ActualOriginalHandleBoundary.coreBoundaryClass,
      #[`DifferentialGeometry.Topology.integralSingularHomologyMap,
        `Poincare4D.ActualOriginalHandleBoundary.coreBoundarySphere,
        `Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass]),
    (`Poincare4D.ActualOriginalHandleBoundary.actualTripleBoundary,
      #[`DifferentialGeometry.Topology.integralRelativeConnecting,
        `DifferentialGeometry.Topology.integralAbsoluteToRelative,
        `Poincare4D.ActualOriginalHandleBoundary.lowerSubspaceHomeomorph]),
    (`Poincare4D.ActualOriginalHandleBoundary.actualCoreClass,
      #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,
        `Poincare4D.ActualOriginalHandleBoundary.actualCore])]
  for (n,expected) in defs do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual pair/core definition {n}"
    let mut used : Std.HashSet Name := {}
    let mut aux := ci.value.getUsedConstants
    while !aux.isEmpty do
      let k := aux.back!
      aux := aux.pop
      unless used.contains k do
        used := used.insert k
        if k.toString.startsWith (n.toString ++ ".") then
          if let some c := env.find? k then
            let vals : Array Expr := match c with
              | .thmInfo a => #[a.value]
              | .defnInfo a => #[a.value]
              | .opaqueInfo a => #[a.value]
              | _ => #[]
            for a in vals do aux := aux ++ a.getUsedConstants
    for k in expected do
      unless used.contains k do throwError "Missing real original pair ingredient {n}: {k}"
    for k in used.toArray do
      if k.toString.endsWith ".tubeIncidenceDegree" || k.toString.endsWith ".actualTubeSourceIndex" ||
          k.toString.endsWith ".actualCoorientedArcIndex" || k.toString.endsWith ".outwardNormalIndex" then
        throwError "Assigned desired intersection count in original boundary definition {n}: {k}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_SINGULAR_PAIR_CONNECTING_MAP_AND_ORIGINAL_CORE_NOT_ASSIGNED_INTERSECTION_COUNT_OR_ZERO"
  let required : Array Name := #[`Poincare4D.ActualOriginalHandleBoundary.coreBoundarySphere,`Poincare4D.ActualOriginalHandleBoundary.coreBoundaryClass,`Poincare4D.ActualOriginalHandleBoundary.actualCore,`Poincare4D.ActualOriginalHandleBoundary.actualAttaching,`Poincare4D.ActualOriginalHandleBoundary.lowerSubspaceHomeomorph,`Poincare4D.ActualOriginalHandleBoundary.actualCoreClass,`Poincare4D.ActualOriginalHandleBoundary.actualTripleBoundary,`Poincare4D.ActualOriginalHandleBoundary.coreDiskContractible,`Poincare4D.ActualOriginalHandleBoundary.coreBoundaryClass_primitive,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_primitive,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClassTarget_holds,`Poincare4D.ActualOriginalHandleBoundary.corePairBoundary,`Poincare4D.ActualOriginalHandleBoundary.corePairBoundary_sphere,`Poincare4D.ActualOriginalHandleBoundary.actualCore_boundary_naturality,`Poincare4D.ActualOriginalHandleBoundary.actual_original_core_boundary,`Poincare4D.ActualOriginalHandleBoundary.originalHandleBoundaryTarget_holds,`Poincare4D.ProperMorseHandleAttachment.handleCore,`Poincare4D.ProperMorseHandleAttachment.handleCore_value,`Poincare4D.ProperMorseHandleAttachment.handleAttaching,`Poincare4D.ProperMorseHandleAttachment.handleAttaching_value,`Poincare4D.ProperMorseHandleAttachment.handleAttaching_core_boundary,`Poincare4D.ProperMorseHandleAttachment.isClosedEmbedding_handleCore,`Poincare4D.ProperMorseHandleAttachment.isClosedEmbedding_handleAttaching,`Poincare4D.ActualSphereHomologyOutwardComparison.integral_canonical_sphere_primitive,`DifferentialGeometry.Topology.integralRelativeConnectingEquivOfContractible,`DifferentialGeometry.Topology.integralRelativeConnecting_natural,`DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv]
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
  liftIO <| IO.println "ACTUAL_INTERNAL_PRIMITIVE_SOURCE_DISK_GENERATOR_AND_SAME_ORIGINAL_THREE_HANDLE_TRIPLE_CONNECTING_BOUNDARY_EQUALS_ACTUAL_ATTACHING_SPHERE_CLASS_NOT_CELL_COEFFICIENT_NORMALIZATION_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
