import B2SOriginalMorseReversal
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} (S T : MorseState D)

#check reversedMorseState
#check reflectedMorseNormalChart_model
#check hessian_reversedMorseState
#check crit_reversedMorseState
#check index_reversedMorseState
#check ordered_reversedMorseState_iff
#check changeWitness_reversedMorseState_iff
#check jointSupportWitness_reversedMorseState_iff
#check changes_reversedMorseState_iff

example : (reversedMorseState S).f = fun x => 1 - S.f x := rfl
example (x : W U) : (reversedMorseState S).V x = -S.V x := rfl

example (x : W U) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) (reversedMorseState S).f x =
      -mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x :=
  mfderiv_reflectedHeight nativeModel (S.smooth.mdifferentiableAt (by simp))

example (x : W U) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (reversedMorseState S).f x =
      -mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x :=
  mfderiv_reflectedHeight fiveModel
    ((fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr
      S.smooth).mdifferentiableAt (by simp))

example (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel S.f x)
    (hc' : IsCriticalPointAt nativeModel (reversedMorseState S).f x) :
    let d := S.chart x hx hc
    let d' := (reversedMorseState S).chart x hx hc'
    d'.k = 5 - d.k ∧ d'.R = d.R ∧ d'.R' = d.R' ∧ d'.r₀ = d.r₀ ∧
      (∀ y, d'.χ y = d.χ (reversedCoordinates d.k y)) ∧
      (∀ z, d'.χ.symm z = (reversedCoordinates d.k).symm (d.χ.symm z)) :=
  ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

example (x : W U) (hx : x ∈ Z.carrier)
    (hc' : IsCriticalPointAt nativeModel (reversedMorseState S).f x)
    (y : Fin 5 → ℝ) (hy : ‖y‖ < ((reversedMorseState S).chart x hx hc').r₀) :
    let d' := (reversedMorseState S).chart x hx hc'
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d'.χ.symm (d'.χ y) (-S.V (d'.χ y)) =
      ModelField.modelField d'.k d'.r₀ y :=
  (reversedMorseState S).model x hx hc' y hy

example : Changes (reversedMorseState S) (reversedMorseState T) ↔ Changes S T :=
  changes_reversedMorseState_iff S T

#print axioms reversedMorseState
#print axioms reflectedMorseNormalChart_model
#print axioms ordered_reversedMorseState_iff
#print axioms changes_reversedMorseState_iff

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let state := ns ++ `reversedMorseState
  let data := ns ++ `MorseState
  let collar := ns ++ `reversedBoundaryData
  let chart := ns ++ `reflectedMorseNormalChart
  let model := ns ++ `reflectedMorseNormalChart_model
  let normForm := ns ++ `morseNormalForm_reversedCoordinates
  let vector := ns ++ `modelField_reversedCoordinates
  let index := ns ++ `morseIndex_reflectedHeight
  let hessian := ns ++ `hessianAt_reflectedHeight
  let signature := `Poincare4D.ActualMorseIndexReversal.morseIndex_neg_add_finrank
  let rawField := `DifferentialGeometry.Topology.ModelField.modelField
  let rawChart := `DifferentialGeometry.Topology.MorseNormalChart
  let rawHessian := `DifferentialGeometry.Topology.NegDual.hessianAt_neg
  let rawTransport := `DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
  let bindings := #[
    (data,`B2SData), (data ++ `model,`B2SData), (ns ++ `Changes,`B2SData),
    (ns ++ `Ordered,`B2SData), (collar,`B2SOriginalDualBoundary),
    (ns ++ `reversedTriad,`B2SOriginalDualTriad),
    (`Poincare4D.ProperMorseHandleCharts.fiveModel,`MorseHandleCharts),
    (`Poincare4D.NativeComparisonTransport.nativeModel,`CappedComparisonLocalFields),
    (rawChart,`DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike),
    (rawField,`DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField),
    (rawHessian,`DifferentialGeometry.Topology.Morse.Rearrangement.NegDual),
    (rawTransport,`DifferentialGeometry.Topology.Morse.ModelTransport),
    (signature,`FiniteDimensionalIndexReversal), (state,`B2SOriginalMorseReversal)]
  for (name, m) in bindings do
    let some idx := env.getModuleIdxFor? name | throwError "Missing original declaration {name}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong owner for {name}, expected {m}, got {env.header.moduleNames[idx.toNat]!}"
  let chartIndex := mkPrivateNameCore `B2SOriginalMorseReversal (ns ++ `reflectedChart_index)
  for (name, dependencies) in #[
      (state, #[chart,model,data ++ `model,chartIndex,ns ++ `reflectedState_jointSupport]),
      (chartIndex, #[ns ++ `originalMorseChart_interior,index,rawTransport]),
      (chart, #[normForm,ns ++ `reversedCoordinates]),
      (model, #[`mfderiv_comp,vector]),
      (vector, #[rawField,ns ++ `morseNorm_reversedCoordinates]),
      (index, #[signature,hessian]),
      (hessian, #[rawHessian])] do
    let some ci := env.find? name | throwError "Missing proof {name}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing term {name}"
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
  for m in #[`B2SOriginalMorseBlocks,`B2SOriginalMorseScalars,`B2SOriginalMorseChart,
      `B2SOriginalMorseReversal] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing owned module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {m}"
    owned := owned ++ names
    logInfo m!"B2S8_MORSE_REVERSE_OWNED {m} {names.size}"
  for name in owned do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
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
  for name in #[ns ++ `B2S8Eliminate, ns ++ `B2S7, ns ++ `B2S3, ns ++ `B2S6] do
    if seen.contains name then throwError "Unexpected low-pipeline dependency {name}"
  logInfo "B2S8_MORSE_REVERSE_EXACT_TYPES_AND_BINDINGS_PASS"
  logInfo m!"B2S8_MORSE_REVERSE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
