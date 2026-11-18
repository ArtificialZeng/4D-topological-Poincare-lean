import B2SNativeBirthAtRegularPoint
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
variable {Z : RelTriad U} {D : BoundaryData Z}

#check @exists_native_birth_height
#check @exists_native_birth_at_regular_point
#print axioms exists_native_birth_height
#print axioms exists_native_birth_at_regular_point

/-- The height-level application on the original chunk with the frozen data. -/
example (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p) (hp : p ∈ interior Z.carrier \ closure D.N)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞)
      (r : ℝ) (f : W U → ℝ) (K : Set (W U)),
      e 0 = p ∧ 0 < r ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧ EqOn f D.base D.N ∧
      InteriorSupport Z D K ∧ (∀ x ∉ K, f =ᶠ[𝓝 x] S.f) ∧
      (∀ x ∈ Z.carrier, f x ∈ Icc 0 1) ∧ f ⁻¹' Icc a b = S.f ⁻¹' Icc a b ∧
      {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel f x} =
        Crit S ∪ {e (axis r), e (axis (-r))} ∧
      (∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
        IsNondegenerateCriticalPointAt nativeModel f x) ∧
      morseIndex nativeModel f (e (axis r)) = 2 ∧
      morseIndex nativeModel f (e (axis (-r))) = 3 ∧
      (∀ x ∈ Crit S, morseIndex nativeModel f x = Index S x) := by
  obtain ⟨e, hcenter, ⟨B⟩⟩ := exists_native_birth_at_regular_point S p hint hp hreg ha hab hb
  exact ⟨e, B.localBirth.r, B.f, e '' B.localBirth.K, hcenter, B.localBirth.positive,
    B.smooth, B.fixed, B.support, B.germ_off, B.range, B.band_preimage,
    B.critical_exact, B.nondegenerate, B.low_index, B.high_index, B.old_index⟩

end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let target := ns ++ `exists_native_birth_height
  let consumer := ns ++ `exists_native_birth_at_regular_point
  let transport := ns ++ `nativeBirthChart_critical_data
  let chart := ns ++ `exists_native_regular_height_chart
  let literal := ns ++ `literal_b2s4
  let submersion := `DifferentialGeometry.Manifold.RegularLevel.exists_interior_submersion_coordinates
  let hessian := `DifferentialGeometry.Morse.fderiv_fderiv_comp_at_critical
  let criticalGerm := `DifferentialGeometry.Topology.MonotoneShift.isCriticalPointAt_congr_nhds
  let indexGerm := `DifferentialGeometry.Topology.MonotoneShift.morseIndex_congr_nhds
  let origin := fun n => (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let owners := #[
    (ns ++ `BoundaryData, `B2SData), (ns ++ `MorseState, `B2SData), (ns ++ `Crit, `B2SData),
    (ns ++ `Index, `B2SData), (ns ++ `B2S4, `B2SLocalStatements),
    (ns ++ `LocalBirth, `B2SLocalStatements), (literal, `B2SLiteralLocalBirth),
    (submersion, `DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts),
    (hessian, `DifferentialGeometry.Topology.Morse.HessianNaturality),
    (criticalGerm, `DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift),
    (indexGerm, `DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift),
    (transport, `NativeBirthChart), (target, `B2SNativeBirthHeight),
    (ns ++ `NativeBirthHeight, `B2SNativeBirthHeight), (chart, `B2SNativeBirthAtRegularPoint),
    (consumer, `B2SNativeBirthAtRegularPoint)]
  for (name, owner) in owners do
    unless origin name == some owner do throwError "Wrong source for {name}, expected {owner}"
  let some (.thmInfo birth) := env.find? literal | throwError "Missing original literal birth"
  unless birth.type == mkConst (ns ++ `B2S4) do throwError "Changed literal B2S4"

  for (name, dependencies) in #[
      (transport, #[hessian]),
      (target, #[literal, transport, criticalGerm, indexGerm]),
      (chart, #[submersion]), (consumer, #[chart, target])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    unless dependencies.all ci.value.getUsedConstants.contains do
      throwError "Missing direct proof dependency {name}"
    logInfo m!"DIRECT_USE_PASS {name} {dependencies}"

  let modules := #[`NativeBirthChart, `B2SNativeBirthHeight, `B2SNativeBirthAtRegularPoint]
  let mut owned := #[]
  for mod in modules do
    let some i := env.getModuleIdx? mod | throwError "Missing owned module {mod}"
    let names := env.header.moduleData[i.toNat]!.constNames
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if origin name != some mod || ci.isAxiom || ci.isUnsafe || ci.isPartial ||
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
  logInfo m!"NATIVE_BIRTH_CLOSURE_PASS owned={owned.size} constants={visited.size} axioms={axioms.toList}"
