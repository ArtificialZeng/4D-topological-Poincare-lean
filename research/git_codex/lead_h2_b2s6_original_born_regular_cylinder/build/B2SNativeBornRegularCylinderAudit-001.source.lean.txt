import B2SNativeBornRegularCylinderEmbedding
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

#check @exists_native_born_regular_cylinder
#check @exists_nativeBornTubeFlow_in
#check @bornFlowCylinder_to_old_slice
#print axioms exists_native_born_regular_cylinder
#print axioms NativeBornRegularCylinder.native_equation
#print axioms NativeBornRegularCylinder.open_smoothEmbedding
#print axioms bornFlowCylinder_to_old_slice

/-- Read the actual supported flow directly on the original circle and original born height. -/
example (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (hb : B.f (e (axis B.localBirth.r))-ε ∈ Ioo a b)
    (hreg : ∀ x ∈ Z.carrier, B.f x = B.f (e (axis B.localBirth.r))-ε →
      ¬ IsCriticalPointAt nativeModel B.f x) :
    ∃ C : NativeBornRegularCylinder F ε,
      0 < C.δ ∧ tsupport C.flow.field ⊆ F.K ∧
      Manifold.IsSmoothEmbedding (ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 1)) nativeModel ∞
        (fun q : bornCylinderOpenDomain C.δ =>
          C.flow.flow (bornAttachingCircle F ε q.val.2) q.val.1) ∧
      (∀ z : Circle, C.flow.flow (bornAttachingCircle F ε z) 0 = bornAttachingCircle F ε z) ∧
      (∀ t ∈ Ioo (-C.δ) C.δ, ∀ z : Circle,
        C.flow.flow (bornAttachingCircle F ε z) t = F.low.χ
          (recombine F.low.hk (√(2*(ε+t)) • bornNegativeCoordinates F.low.k F.low_index z.val) 0)) ∧
      ∀ t ∈ Ioo (-C.δ) C.δ, ∀ z : Circle,
        B.f (C.flow.flow (bornAttachingCircle F ε z) t) =
          (B.f (e (axis B.localBirth.r))-ε)-t := by
  obtain ⟨C⟩ := exists_native_born_regular_cylinder F hε hr hb hreg
  refine ⟨C, C.δ_pos, C.flow_support, ?_, fun z => C.flow.zero _, ?_, ?_⟩
  · have he : (fun q : bornCylinderOpenDomain C.δ =>
        C.flow.flow (bornAttachingCircle F ε q.val.2) q.val.1) =
        (fun q : bornCylinderOpenDomain C.δ => bornCylinder F ε q.val) :=
      funext fun q => C.flow_eq q.val.1 q.property.1 q.val.2
    rw [he]
    exact C.open_smoothEmbedding
  · intro t ht z
    rw [C.flow_eq t ht z]
    exact congrArg F.low.χ (bornAttachingCoordinates_apply F (ε+t) z.val)
  · intro t ht z
    rw [C.flow_eq t ht z]
    exact C.height (t,z) ⟨Ioo_subset_Icc_self ht,mem_univ _⟩

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let nrs := `Poincare4D.NativeRelativeCriticalSwap
  let core := `B2SNativeBornCylinderCore
  let flow := `B2SNativeBornRegularFlow
  let final := `B2SNativeBornRegularCylinder
  let embedding := `B2SNativeBornRegularCylinderEmbedding
  let complete := `Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family
  let smooth := `Poincare4D.RegularLevelSmoothTransport.exists_smooth_native_complete_family
  let circle := ns ++ `bornAttachingCircle
  let heightDerivative := ns ++ `bornAttachingCircle_heightParameter_derivative
  let terminal := ns ++ `exists_native_born_regular_cylinder
  let normalized := ns ++ `exists_nativeBornTubeFlow_in
  let compare := ns ++ `NativeBornTubeFlow.eq_core
  let uniq := `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
  let criterionModule := `DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
  let criterion := `DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior_GSF
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `BoundaryData, `B2SData), (ns ++ `MorseState, `B2SData),
    (ns ++ `Circle, `B2SLocalStatements), (ns ++ `NativeBirthHeight, `B2SNativeBirthHeight),
    (ns ++ `NativeBirthField, `B2SNativeBirthField),
    (circle, `B2SNativeBornAttachingCircle), (heightDerivative, `B2SNativeBornAttachingCircle),
    (complete, `CappedNativeCompleteness), (smooth, `NativeSmoothRegularFlow),
    (nrs ++ `integralCurve_five_of_native, `NativeGradientFlowModel),
    (uniq, `Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique),
    (criterion, criterionModule),
    (ns ++ `bornCylinder, core), (normalized, flow), (compare, flow), (terminal, final)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  let path ← liftIO (findOLean criterionModule)
  let root ← liftIO IO.currentDir
  unless path == root / "objects/imports/DifferentialGeometry/Topology/Manifold/ImmersionCriterionInteriorTarget.olean" do
    throwError "Incorrect interior immersion criterion provider {path}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (ns ++ `bornCylinder_integral, #[heightDerivative, ns ++ `bornAttachingCircle_descent]),
      (ns ++ `bornUnitField_germ_off, #[ns ++ `NativeBirthHeight.germ_off, ns ++ `NativeBirthField.eq_off]),
      (ns ++ `exists_bornCylinder_window, #[ns ++ `NativeBirthHeight.critical_exact, ns ++ `MorseState.critical]),
      (normalized, #[complete, smooth, nrs ++ `integralCurve_five_of_native]),
      (compare, #[uniq, ns ++ `bornCylinder_integral]),
      (ns ++ `NativeBornRegularCylinder.open_smoothEmbedding, #[criterion, ns ++ `NativeBornRegularCylinder.rank]),
      (terminal, #[ns ++ `exists_bornCylinder_core, normalized, compare]),
      (ns ++ `bornFlowCylinder_to_old_slice, #[ns ++ `NativeBornTubeFlow.level_of_stays, ns ++ `NativeBirthHeight.germ_off])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    unless deps.all ci.value.getUsedConstants.contains do
      throwError "Missing direct proof dependency {name}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"
  let mut owned := #[]
  for mod in #[core,flow,final,embedding,criterionModule] do
    let some i := env.getModuleIdx? mod | throwError "Missing owned module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    unless !names.isEmpty do throwError "Empty owned module {mod}"
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if ownerOf name != some mod || ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
    owned := owned ++ names
    logInfo m!"OWNED_PASS {mod} count={names.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      let some ci := env.find? name | throwError "Missing closure constant {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then overrides := overrides.push name
      if ci.isAxiom then
        unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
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
      for dependency in structural do
        unless visited.contains dependency do pending := pending.push dependency
      for expression in values.push ci.type do
        for dependency in expression.getUsedConstants do
          unless visited.contains dependency do pending := pending.push dependency
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"BORN_REGULAR_CYLINDER_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
