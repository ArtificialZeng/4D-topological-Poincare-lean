import B2SNativeBornAttachingCircle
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

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

#check @exists_native_born_attaching_circle
#check @bornAttachingCircle_heightParameter_derivative
#print axioms exists_native_born_attaching_circle
#print axioms bornAttachingCircle_heightParameter_derivative
#print axioms bornAttachingCircle_levelEmbedding

/-- Read the exact negative-plane formula with the original sphere parameter and height. -/
example (F : NativeBirthField B O) (η : ℝ) (hη : 0 < η) :
    ∃ (ε : ℝ) (γ : Circle → W U),
      0 < ε ∧ ε < η ∧ √(2 * ε) < F.low.r₀ ∧
      B.f (e (axis B.localBirth.r)) - ε ∈ Ioo a b ∧
      (∀ x ∈ Z.carrier, B.f x = B.f (e (axis B.localBirth.r)) - ε →
        ¬ IsCriticalPointAt nativeModel B.f x) ∧
      (∀ z, γ z = F.low.χ (recombine F.low.hk
        (√(2 * ε) • bornNegativeCoordinates F.low.k F.low_index z.val) 0)) ∧
      ContMDiff (𝓡 1) nativeModel ∞ γ ∧ IsEmbedding γ ∧
      (∀ z, Injective (mfderiv (𝓡 1) nativeModel γ z)) ∧
      range γ = F.low.χ '' F.low.leftModelSphere ε ∧
      range γ ⊆ F.K ∧ IsCompact F.K ∧ F.K ⊆ interior Z.carrier \ closure D.N ∧
      (∀ z, B.f (γ z) = B.f (e (axis B.localBirth.r)) - ε ∧
        ¬ IsCriticalPointAt nativeModel B.f (γ z) ∧
        dfV fiveModel B.f F.V (γ z) =
          -(ModelField.theta F.low.r₀ (F.low.χ.symm (γ z)) * (2 * ε))) := by
  obtain ⟨ε, hε, hηε, hr, hband, hregular, hs, he, hi, himage, hK, hcompact, hclear, hgeometry⟩ :=
    exists_native_born_attaching_circle F η hη
  refine ⟨ε, bornAttachingCircle F ε, hε, hηε, hr, hband, hregular, ?_, hs, he, hi,
    himage, hK, hcompact, hclear, fun z => ?_⟩
  · intro z
    exact congrArg F.low.χ (bornAttachingCoordinates_apply F ε z.val)
  · obtain ⟨hlevel, hpointRegular, hdescent⟩ := hgeometry z
    rw [bornAttachingCircle_chart_inverse F hε hr]
    exact ⟨hlevel, hpointRegular, hdescent⟩

/-- Read the actual field in the exact inverse chart on the whole modeled negative plane. -/
example (F : NativeBirthField B O) {y : E5} (hy : ‖y‖ < F.low.r₀)
    (hneg : posPart F.low.hk y = 0) :
    mfderiv fiveModel 𝓘(ℝ,E5) F.low.χ.symm (F.low.χ y) (F.V (F.low.χ y)) =
      ModelField.theta F.low.r₀ y • y :=
  bornNegativePlane_model_descent F hy hneg

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let chart := `DifferentialGeometry.Topology.MorseNormalChart
  let moduleName := `B2SNativeBornAttachingCircle
  let model := `DifferentialGeometry.Topology.ModelField
  let sphere := chart ++ `sphereParam_mem_leftModelSphere
  let level := chart ++ `f_chart_of_mem_leftModelSphere
  let rank := `injective_mvfderiv_subtypeVal_sphere
  let descent := ns ++ `bornNegativePlane_model_descent
  let differential := ns ++ `bornAttachingCircle_heightParameter_derivative
  let consumer := ns ++ `exists_native_born_attaching_circle
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `BoundaryData, `B2SData), (ns ++ `MorseState, `B2SData),
    (ns ++ `Circle, `B2SLocalStatements), (ns ++ `NativeBirthHeight, `B2SNativeBirthHeight),
    (ns ++ `NativeBirthField, `B2SNativeBirthField),
    (ns ++ `NativeBirthField.low_model, `B2SNativeBirthField),
    (sphere, `DifferentialGeometry.Topology.Morse.Rearrangement.Transversality),
    (level, `DifferentialGeometry.Topology.Morse.Strip.StripFlow),
    (model ++ `modelField, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField),
    (rank, `Mathlib.Geometry.Manifold.Instances.Sphere),
    (descent, moduleName), (differential, moduleName), (consumer, moduleName)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do
      throwError "Incorrect declaration origin {name} expected {mod}, got {ownerOf name}"
  logInfo m!"ORIGINAL_OWNERS_PASS count={transfers.size}"
  for (name, deps) in #[
      (ns ++ `bornAttachingCoordinates_mem, #[sphere]),
      (ns ++ `bornAttachingCircle_level, #[level]),
      (ns ++ `bornAttachingCircle_support, #[ns ++ `NativeBirthField.low_in]),
      (ns ++ `bornAttachingCircle_rank, #[rank, ns ++ `bornAttachingCircle_chart_inverse]),
      (descent, #[ns ++ `NativeBirthField.low_model, model ++ `posPart_modelDesc]),
      (ns ++ `bornAttachingCircle_descent, #[chart ++ `df_push_chart_nf,
        model ++ `fderiv_nf_modelField]),
      (differential, #[descent, chart ++ `push_apply_chart]),
      (ns ++ `exists_bornAttachingCircle_radius, #[ns ++ `NativeBirthHeight.critical_exact,
        ns ++ `MorseState.critical]),
      (consumer, #[ns ++ `exists_bornAttachingCircle_radius, ns ++ `range_bornAttachingCircle,
        ns ++ `bornAttachingCircle_rank, ns ++ `bornAttachingCircle_regular,
        ns ++ `bornAttachingCircle_descent])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    unless deps.all ci.value.getUsedConstants.contains do
      throwError "Missing direct proof dependency {name}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"
  let some i := env.getModuleIdx? moduleName | throwError "Missing owned module {moduleName}"
  let owned := env.header.moduleData[i.toNat]!.constNames
  unless !owned.isEmpty do throwError "Empty owned module {moduleName}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ownerOf name != some moduleName || ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned declaration {name}"
  logInfo m!"OWNED_PASS {moduleName} count={owned.size}"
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
  logInfo m!"BORN_ATTACHING_CIRCLE_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
