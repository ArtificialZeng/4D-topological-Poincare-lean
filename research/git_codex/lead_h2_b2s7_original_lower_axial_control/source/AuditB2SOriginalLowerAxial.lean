import B2SOriginalLowerAxialDirection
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
  {X : OneCrossing C} (B : OriginalLowerModelTube X)

local notation "cp" => B.sectionData.cp
local notation "rho" => B.sectionData.ρ
local notation "L" => lowerExtendedModelChart C cp
local notation "ld" => lowerChart C
local notation "E" => lowerDirection X B.tail.T

#check (lowerTubeArc_rate B :
  ∀ {x : W U}, x ∈ lowerExtendedModelDomain C cp rho →
    dfV fiveModel (lowerTubeArc B) C.strip.V x =
      -(ModelField.theta (ld).r₀ (L x) * lowerTubeArc B x))

#check (lowerTubeArc_native_rate B :
  ∀ {x : W U}, x ∈ lowerExtendedModelDomain C cp rho →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerTubeArc B) x) (toNativeField C.strip.V x) =
      -(ModelField.theta (ld).r₀ (L x) * lowerTubeArc B x))

#check (lowerTube_projection_eq_cut_iff B :
  ∀ {x : W U}, x ∈ lowerModelDomain C cp rho →
    (C.flow.π cp x = X.gamma B.sectionData.τ ↔ x ∈ range X.gamma))

#check (lowerTube_coord_on_crossing B :
  ∀ {x : W U}, x ∈ lowerModelDomain C cp rho → x ∈ range X.gamma →
    L x = recombine (ld).hk 0 (Real.sqrt (2 * (S.f x - S.f C.p)) • E))

#check (lowerTube_axial_iff_crossing B :
  ∀ {x : W U}, x ∈ lowerModelDomain C cp rho →
    ((negPart (ld).hk (L x) = 0 ∧ lowerPerp X B.tail.T (L x) = 0 ∧ 0 ≤ lowerTubeArc B x) ↔
      x ∈ range X.gamma))

#check (lowerTube_crossing_values B :
  ∀ {x : W U}, x ∈ lowerModelDomain C cp rho → x ∈ range X.gamma → ∀ (η : ℝ),
    lowerTubeArc B x = Real.sqrt (2 * (S.f x - S.f C.p)) ∧
      lowerTubePotential X B.sectionData B.tail η x = 0 ∧
      dfV fiveModel (lowerTubeArc B) C.strip.V x < 0)

#check (lowerTube_potential_rate_zero_iff_crossing B :
  ∀ {x : W U}, x ∈ lowerModelDomain C cp rho → 0 ≤ lowerTubeArc B x → ∀ {η : ℝ}, 0 < η →
    (dfV fiveModel (lowerTubePotential X B.sectionData B.tail η) C.strip.V x = 0 ↔
      x ∈ range X.gamma))

#check (lowerTube_potential_add_arc_axis B :
  ∀ {x : W U}, x ∈ lowerExtendedModelDomain C cp rho → ∀ (η μ : ℝ),
    ∀ {w : TangentSpace fiveModel x},
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) L x w = recombine (ld).hk 0 E →
        mfderiv fiveModel 𝓘(ℝ,ℝ)
          (fun z => lowerTubePotential X B.sectionData B.tail η z + μ * lowerTubeArc B z) x w = μ)

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalLowerAxialRate, `B2SOriginalLowerAxialLocus, `B2SOriginalLowerAxialDirection]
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
      (`B2SOriginalLowerModelTube, ``OriginalLowerModelTube.extension_field),
      (`B2SOriginalLowerModelTube, ``OriginalLowerModelTube.potential_rate),
      (`B2SOriginalLowerModelTube, ``OriginalLowerModelTube.anchor_ray),
      (`B2SOriginalLowerModelTube, ``lowerExtendedModelChart_on_tube),
      (`B2SOriginalLowerModelCoordinates, ``lowerModelTubeChart),
      (`B2SOriginalLowerModelCoordinates, ``lowerModelInverse),
      (`B2SOriginalLowerModelLift, ``lowerModelLift),
      (`B2SLowerModelLift, ``LowerModel.modelLift),
      (`B2SCollarCrossingOrbit, ``crossing_height_strictAnti),
      (`B2SLowerPotential, ``lowerArc_model_deriv),
      (`B2SLowerPotential, ``lowerQuad_contDiff)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_LOWER_AXIAL_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
