import B2SOriginalStablePlaqueAdmissions
import Lean

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X)

#check (lowerNative_negPart_zero_of_tendsto C :
  ∀ {z : W U}, z ∈ lowerNativeModelBall C →
    Tendsto (fun t => C.flow.flow t z) atTop (𝓝 C.p) →
    negPart (lowerChart C).hk ((lowerChart C).χ.symm z) = 0)

#check (upperNative_posPart_zero_of_tendsto C :
  ∀ {z : W U}, z ∈ upperNativeModelBall C →
    Tendsto (fun t => C.flow.flow t z) atBot (𝓝 C.q) →
    posPart (upperNativeChart C).hk ((upperNativeChart C).χ.symm z) = 0)

#check (upperChart_flow_stays_back_of_height C :
  ∀ {z : W U} {t : ℝ}, z ∈ upperNativeModelBall C →
    (∀ s ∈ Icc t 0, S.f (C.flow.flow s z) ≤ S.f C.q) →
    ∀ s ∈ Icc t 0, C.flow.flow s z ∈ upperNativeModelBall C)

#check (lowerTube_negPart_zero_of_tendsto L :
  ∀ {x : W U}, x ∈ lowerModelDomain C L.sectionData.cp L.sectionData.ρ →
    C.flow.π L.sectionData.cp x ∈ lowerNativeModelBall C →
    Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p) →
    negPart (lowerChart C).hk (lowerExtendedModelChart C L.sectionData.cp x) = 0)

#check (upperTube_posPart_zero_of_tendsto H :
  ∀ {x : W U}, x ∈ upperModelDomain C H.cq H.ρ →
    C.flow.π H.cq x ∈ upperNativeModelBall C →
    Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q) →
    posPart (upperNativeChart C).hk (upperExtendedModelChart C H.cq x) = 0)

#check (lowerPlaque_negative_fderiv_zero_of_mem L :
  X.gamma 0 ∈ lowerModelDomain C L.sectionData.cp L.sectionData.ρ →
  fderiv ℝ (fun w => negPart (lowerChart C).hk (lowerExtendedModelChart C L.sectionData.cp (X.v w)))
    0 = 0)

#check (upperPlaque_positive_fderiv_zero_of_mem H :
  X.gamma 0 ∈ upperModelDomain C H.cq H.ρ →
  fderiv ℝ (fun w => posPart (upperNativeChart C).hk (upperExtendedModelChart C H.cq (X.u w)))
    0 = 0)

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalLowerStableAxis, `B2SOriginalUpperStableAxis,
    `B2SOriginalStablePlaqueReads, `B2SOriginalStablePlaqueAdmissions]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`B2SOriginalLowerModelOverlap, ``lowerChart_flowODE),
      (`B2SOriginalLowerModelOverlap, ``lowerChart_flow_stays),
      (`B2SOriginalLowerModelTube, ``lowerExtendedModelChart_on_tube),
      (`B2SOriginalLowerModelLift, ``lowerModelLift),
      (`B2SOriginalUpperModelGlue, ``upperExtendedModelChart_on_tube),
      (`B2SOriginalUpperModelLift, ``upperModelLift),
      (`B2SOriginalUpperModelSupplier, ``OriginalUpperModelTube.orbit),
      (`B2SStatements, ``OneCrossing.v_limit),
      (`B2SStatements, ``OneCrossing.u_limit),
      (`B2SCollarCrossingOrbit, ``crossing_height_strictAnti),
      (`NativeGradientFlowLaws, ``RelativeGradientFlow.f_flow_antitone)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_STABLE_AXES_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
