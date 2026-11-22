import B2SOriginalDualBoundary
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton ProperMorseHandleCharts
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} (D : BoundaryData Z)

#check (literal_b2s8_reverse D : B2S8Reverse D)

example : B2S8Reverse D = (∃ (Z' : RelTriad U) (D' : BoundaryData Z'),
    Z'.carrier = Z.carrier ∧ Z'.lower = Z.upper ∧ Z'.upper = Z.lower ∧
    Z'.side = Z.side ∧ D'.N = D.N ∧ D'.base = fun x => 1 - D.base x) := rfl

example (a : Z.edge) :
    (upperEdgeHomeomorph Z a).val = (Z.side_chart.symm (a, 1)).val := rfl

example (b : (Z.side ∩ Z.upper : Set (W U))) :
    (upperEdgeHomeomorph Z).symm b = (Z.side_chart ⟨b.val, b.property.1⟩).1 := rfl

example (x : Z.side) :
    (reversedTriad Z).side_chart x =
      (upperEdgeHomeomorph Z (Z.side_chart x).1, unitInterval.symm (Z.side_chart x).2) := rfl

example (x : W U) : (reversedBoundaryData D).Vref x = -D.Vref x := rfl

example :
    inc (reversedTriad Z).lower (reversedTriad Z).carrier (reversedTriad Z).lower_in =
      inc Z.upper Z.carrier Z.upper_in := rfl

example :
    inc (reversedTriad Z).upper (reversedTriad Z).carrier (reversedTriad Z).upper_in =
      inc Z.lower Z.carrier Z.lower_in := rfl

example (h : Pi1Data Z) (x : Z.carrier) :
    ∃ y : Z.upper, Nonempty (Path x ⟨y.val,Z.upper_in y.property⟩) :=
  (pi1Data_reversedTriad h).lower_meets x

example (h : Pi1Data (reversedTriad Z)) : Pi1Data Z :=
  (pi1Data_reversedTriad_iff Z).mp h

example (K : Set (W U)) :
    InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ↔ InteriorSupport Z D K :=
  interiorSupport_reversedBoundaryData_iff D K

#print axioms literal_b2s8_reverse
#print axioms pi1Data_reversedTriad_iff

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let triad := `Poincare4D.Section10Skeleton.RelTriad
  let boundary := ns ++ `BoundaryData
  let data := ns ++ `Pi1Data
  let edge := ns ++ `upperEdgeHomeomorph
  let chart := ns ++ `reversedSideChart
  let dual := ns ++ `reversedTriad
  let collar := ns ++ `reversedBoundaryData
  let terminal := ns ++ `literal_b2s8_reverse
  let derivative := mkPrivateNameCore `B2SOriginalDualBoundary (ns ++ `mfderiv_one_sub)
  let velocity := mkPrivateNameCore `B2SOriginalDualBoundary (ns ++ `reversed_curve_velocity)
  let five := `Poincare4D.ProperMorseHandleCharts.fiveModel
  let native := `Poincare4D.NativeComparisonTransport.nativeModel
  let bindings := #[(ns ++ `B2S8Reverse, `B2SStatements),
    (triad, `Section10Geometry), (triad ++ `side_chart, `Section10Geometry),
    (`Poincare4D.Section10Skeleton.Pi1Iso, `Section10Geometry),
    (boundary, `B2SData), (data, `B2SData), (five, `MorseHandleCharts),
    (native, `CappedComparisonLocalFields), (terminal, `B2SOriginalDualBoundary)]
  for (name, moduleName) in bindings do
    let some idx := env.getModuleIdxFor? name | throwError "Missing exact declaration {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong owner for {name}, expected {moduleName}, got {env.header.moduleNames[idx.toNat]!}"
  for (name, dependencies) in #[
      (edge, #[triad ++ `side_chart,triad ++ `side_upper]),
      (chart, #[edge,`unitInterval.symmHomeomorph]),
      (dual, #[chart,`unitInterval.symm_eq_zero,`unitInterval.symm_eq_one]),
      (collar, #[dual,derivative,velocity,`ContMDiff.neg_section,boundary ++ `side_tangent]),
      (velocity, #[`mfderiv_comp]),
      (terminal, #[dual,collar]),
      (ns ++ `pi1Data_reversedTriad, #[data ++ `upper,data ++ `upper_meets])] do
    let some ci := env.find? name | throwError "Missing declaration {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof term {name}"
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
    for dep in dependencies do
      unless used.contains dep do throwError "Missing proof dependency {dep} in {name}"
  let mut owned : Array Name := #[]
  for m in #[`B2SOriginalDualTriad,`B2SOriginalDualBoundary] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"B2S8_REVERSE_OWNED {m} {names.size}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isPartial || ci.isUnsafe ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Forbidden owned declaration {name}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Missing transitive declaration {name}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden transitive safety flag {name}"
      if ci.isAxiom then
        unless allowed.contains name do throwError "Forbidden transitive axiom {name}"
        axioms := axioms.insert name
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  if seen.contains (ns ++ `B2S8Eliminate) then throwError "Unexpected elimination dependency"
  logInfo "B2S8_REVERSE_EXACT_TYPE_AND_BINDINGS_PASS"
  logInfo m!"B2S8_REVERSE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
