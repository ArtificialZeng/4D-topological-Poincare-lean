import B2SOriginalUpperModelRegularValue
import Lean

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} (C : NativePair S)

#check (@exists_originalUpperModelTube P _ _ _ _ U Z D S C :
  ∀ X : OneCrossing C, Nonempty (OriginalUpperModelTube X))
#check (@exists_originalUpperModelTube_regular P _ _ _ U Z D S C _ :
  ∀ X : OneCrossing C, ∃ T : OriginalUpperModelTube X, S.f C.p < T.cq ∧
    ∀ x : W U, S.f x = T.cq → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel S.f x)
#check OriginalUpperModelTube.cut_regular
#check exists_originalUpperModelSection
#check upperModelTubeChart
#check isOpen_upperModelDomain
#check isOpen_upperModelTarget
#check contMDiffOn_upperModelLift
#check contMDiffOn_upperModelInverse
#check upperModelProjection_height
#check upperModelLift_height
#check upperModelLift_flow
#check upperModelLift_flow_of_regularSection
#check upperModelLift_mfderiv
#check upperModelLift_eq_chart_on_core
#check upperExtendedModelChart_field
#check upperNativeChart_index
#check modelLift
#check OriginalUpperModelTube.chart_forward
#check OriginalUpperModelTube.orbit
#check OriginalUpperModelTube.extension_field

#print upperNativeChart
#print upperModelDomain
#print upperModelPatch
#print upperModelLift
#print upperModelInverse
#print upperModelSectionCoord
#print upperModelHeight
#check OriginalUpperModelTube.core_compatibility

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let relative := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let strip := `DifferentialGeometry.Topology.GradientLikeStrip
  let model := `DifferentialGeometry.Topology.ModelField
  let originalBindings := #[
    (ns ++ `NativePair, `B2SData),
    (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `originalMorseChart_interior, `B2SOriginalMorseChart),
    (relative ++ `regularFlowDomain, `NativeRegularFlowDomain),
    (relative ++ `π, `NativeRegularFlowDomain),
    (relative ++ `f_π, `NativeRegularFlowDomain),
    (relative ++ `contMDiff_π, `NativeRegularFlowDomain),
    (relative ++ `π_flow, `NativeRegularFlowDomain),
    (relative ++ `f_flow_eq_sub_of_mem_regularFlowDomain, `NativeRegularFlowDomain),
    (relative ++ `flow_mem_regularFlowDomain, `NativeRegularFlowDomain),
    (relative ++ `integral, `NativeRelativeGradientFlow),
    (relative ++ `add, `NativeRelativeGradientFlow),
    (relative ++ `f_flow_eq_sub, `NativeGradientFlowLaws),
    (relative ++ `f_flow_eq_sub_of_avoid_uIcc', `NativeGradientRegularTransport),
    (relative ++ `hasDerivAt_symm_flow_of_pullback, `NativeFlowChartCalculus),
    (strip ++ `model, `DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike),
    (model ++ `modelField, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField),
    (ns ++ `UpperModel.modelLift, `B2SUpperModelLift)]
  for (name, owner) in originalBindings do
    let some idx := env.getModuleIdxFor? name | throwError "Missing original declaration {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == owner do throwError "Wrong owner for {name}: expected {owner}, got {actual}"
  for (name, deps) in #[
      (ns ++ `upperNativeChart, #[strip ++ `chart, ns ++ `NativePair.strip, ns ++ `NativePair.q]),
      (ns ++ `upperModelLift, #[relative ++ `π, ns ++ `UpperModel.modelLift]),
      (ns ++ `isOpen_upperModelDomain, #[relative ++ `isOpen_regularFlowDomain,
        relative ++ `continuous_π]),
      (ns ++ `exists_originalUpperModelSection, #[ns ++ `OneCrossing.orbit, ns ++ `OneCrossing.lower_limit,
        ns ++ `OneCrossing.upper_limit, relative ++ `flow_mem_regularFlowDomain]),
      (ns ++ `upperModelLift_flow, #[relative ++ `f_flow_eq_sub_of_avoid_uIcc', relative ++ `add]),
      (ns ++ `upperModelLift_flow_of_regularSection, #[relative ++ `π_flow]),
      (ns ++ `upperModelLift_mfderiv, #[relative ++ `integral, ns ++ `UpperModel.hasDerivAt_modelLift]),
      (ns ++ `upperModelLift_eq_chart_on_core, #[relative ++ `f_flow_eq_sub_of_mem_regularFlowDomain,
        relative ++ `hasDerivAt_symm_flow_of_pullback, strip ++ `model]),
      (ns ++ `upperModelTubeChart, #[ns ++ `upperModelLift, ns ++ `upperModelInverse,
        relative ++ `f_π, relative ++ `hasDerivAt_f_flow]),
      (ns ++ `exists_originalUpperModelTube, #[ns ++ `exists_originalUpperModelSection,
        ns ++ `upperNativeChart_index, ns ++ `upperModelTubeChart, ns ++ `upperModelLift_mfderiv,
        ns ++ `upperExtendedModelChart_field, ns ++ `upperModelLift_eq_chart_on_core]),
      (ns ++ `OriginalUpperModelTube.cut_regular, #[ns ++ `OneCrossing.critical_exact]),
      (ns ++ `exists_originalUpperModelTube_regular, #[ns ++ `exists_originalUpperModelTube,
        ns ++ `OriginalUpperModelTube.cut_regular])] do
    let some ci := env.find? name | throwError "Missing declaration {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof {name}"
    let home := env.getModuleIdxFor? name
    let mut pending := value.getUsedConstants
    let mut used : Std.HashSet Name := {}
    while !pending.isEmpty do
      let dep := pending.back!
      pending := pending.pop
      unless used.contains dep do
        used := used.insert dep
        if env.getModuleIdxFor? dep == home then
          if let some localValue := (env.find? dep).bind (·.value? (allowOpaque := true)) then
            pending := pending ++ localValue.getUsedConstants
    for dep in deps do
      unless used.contains dep do throwError "Missing proof dependency {dep} in {name}"
  let ownedModules := #[`B2SUpperModelLift,`B2SOriginalUpperModelLift,`B2SOriginalUpperModelSection,
    `B2SOriginalUpperModelGlue,`B2SOriginalUpperModelCoordinates,`B2SOriginalUpperModelSupplier,
    `B2SOriginalUpperModelRegularValue]
  let mut owned : Array Name := #[]
  for m in ownedModules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"UPPER_OWNED {m} {names.size}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Forbidden owned declaration {name}"
  let allow := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Missing transitive declaration {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {name}"
      if (`DifferentialGeometry.Topology.TransverseCancellingPair).isPrefixOf name ||
          (`DifferentialGeometry.Topology.IndexZeroCancellingPair).isPrefixOf name then
        throwError "Boundaryless pair dependency {name}"
      if ci.isAxiom then
        unless allow.contains name do throwError "Forbidden transitive axiom {name}"
        axioms := axioms.insert name
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless allow.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  unless !env.header.moduleNames.contains
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift do
    throwError "Reference crossing module unexpectedly loaded"
  logInfo "UPPER_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"UPPER_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
