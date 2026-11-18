import B2SNativeBirthState
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

#check @exists_native_birth_field_in
#check @exists_native_birth_state
#check @exists_native_birth_field_at_regular_point
#check @exists_native_birth_state_at_clear_point
#print axioms exists_native_birth_field
#print axioms exists_native_birth_state
#print axioms exists_native_birth_field_at_regular_point
#print axioms exists_native_birth_state_at_clear_point

/-- The two exact born points carry the frozen chart normalizations for
the new field on the chosen height and original chunk. -/
example (B : NativeBirthHeight S e a h₀ b) :
    ∃ (V : (x : W U) → TangentSpace fiveModel x)
      (dp : MorseNormalChart fiveModel B.f (e (axis B.localBirth.r)))
      (dq : MorseNormalChart fiveModel B.f (e (axis (-B.localBirth.r)))),
      ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,E5)) ∞
        (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U))) ∧
      (∀ x ∈ Z.carrier, ¬ IsCriticalPointAt nativeModel B.f x → dfV fiveModel B.f V x < 0) ∧
      dp.k = 2 ∧ dq.k = 3 ∧
      (∀ y, ‖y‖ < dp.r₀ →
        mfderiv fiveModel 𝓘(ℝ,E5) dp.χ.symm (dp.χ y) (V (dp.χ y)) =
          ModelField.modelField dp.k dp.r₀ y) ∧
      (∀ y, ‖y‖ < dq.r₀ →
        mfderiv fiveModel 𝓘(ℝ,E5) dq.χ.symm (dq.χ y) (V (dq.χ y)) =
          ModelField.modelField dq.k dq.r₀ y) := by
  obtain ⟨F⟩ := exists_native_birth_field B
  exact ⟨F.V, F.low, F.high, F.smooth, F.negative, F.low_index, F.high_index,
    F.low_model, F.high_model⟩

/-- The arbitrary-witness construction fixes the old height and field
germs at every old critical point. -/
example (B : NativeBirthHeight S e a h₀ b) :
    ∃ F : NativeBirthField B (e '' ball (0 : E5) B.δ),
      ∀ x ∈ Crit S, (B.f =ᶠ[𝓝 x] S.f) ∧
        ((fun y => (⟨y,F.V y⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
          (fun y => (⟨y,S.V y⟩ : TangentBundle fiveModel (W U)))) := by
  obtain ⟨F⟩ := exists_native_birth_field B
  refine ⟨F, fun x hx => ?_⟩
  have hK : x ∉ F.K := fun h => Set.disjoint_left.mp B.ball_regular (F.support_in h) hx
  exact ⟨B.germ_off x (fun h => hK (F.contains_height_support h)), F.germ_off x hK⟩

/-- The frozen state and transition consume the selected birth height. -/
example (B : NativeBirthHeight S e a h₀ b)
    (hclear : Disjoint (e '' B.localBirth.K) (oldMorseChartRegions S)) :
    ∃ T : MorseState D, T.f = B.f ∧ Changes S T ∧
      Crit T = Crit S ∪ {e (axis B.localBirth.r), e (axis (-B.localBirth.r))} := by
  obtain ⟨_, T, hheight, _, hchange⟩ := exists_native_birth_state B hclear
  refine ⟨T, hheight, hchange, ?_⟩
  change {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x} = _
  rw [hheight, B.critical_exact]

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let normalize := ns ++ `exists_birth_normal_chart
  let field := ns ++ `exists_native_birth_field_in
  let state := ns ++ `exists_native_birth_state
  let selected := ns ++ `exists_native_birth_field_at_regular_point
  let clear := ns ++ `exists_native_birth_state_at_clear_point
  let upstream := ns ++ `exists_native_birth_at_regular_point
  let chart := `Poincare4D.ProperMorseHandleCharts.exists_morse_chart_in
  let adapt := `Poincare4D.NativeRelativeCriticalSwap.exists_normal_chart_of_handle_chart
  let cutoff := `exists_contMDiffMap_zero_one_of_isClosed
  let ownerOf := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let transfers := #[
    (ns ++ `BoundaryData, `B2SData), (ns ++ `MorseState, `B2SData), (ns ++ `Changes, `B2SData),
    (ns ++ `NativeBirthHeight, `B2SNativeBirthHeight),
    (upstream, `B2SNativeBirthAtRegularPoint),
    (chart, `MorseHandleCharts), (adapt, `NativeNormalCharts),
    (cutoff, `Mathlib.Geometry.Manifold.PartitionOfUnity),
    (field, `B2SNativeBirthField), (state, `B2SNativeBirthState),
    (selected, `B2SNativeBirthState), (clear, `B2SNativeBirthState)]
  for (name, mod) in transfers do
    unless ownerOf name == some mod do throwError "Incorrect declaration origin {name} expected {mod}"
  for (name, deps) in #[
      (normalize, #[chart, adapt]),
      (field, #[normalize, ns ++ `birthNegativeGradient_descends, cutoff,
        ns ++ `nativeBirthChart_critical_data,
        `DifferentialGeometry.Topology.MorseNormalChart.pullback_push_modelY]),
      (state, #[field, ns ++ `isCompact_oldMorseChartRegions, ns ++ `MorseState.mk]),
      (selected, #[upstream, ns ++ `exists_native_birth_field]),
      (clear, #[ns ++ `exists_native_regular_height_chart, ns ++ `exists_native_birth_height, state])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    unless deps.all ci.value.getUsedConstants.contains do
      throwError "Missing direct proof dependency {name}"
    logInfo m!"DIRECT_USE_PASS {name} {deps}"

  let modules := #[`B2SBirthLocalField, `B2SNativeBirthField, `B2SNativeBirthState]
  let mut owned := #[]
  for mod in modules do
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
  logInfo m!"NATIVE_BIRTH_STATE_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
