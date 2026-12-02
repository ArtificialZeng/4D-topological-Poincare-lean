import B2SLowerPotentialConsumer
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) (tail : OriginalLowerTail X) (η : ℝ)
  (y : Fin 5 → ℝ) (hy : morseNorm 5 y < C.strip.rm C.p (lower_mem C))

#check (originalLowerPotential_holds X : OriginalLowerPotential X)
#check (exists_originalLowerTail X : Nonempty (OriginalLowerTail X))
#check (lowerChart_index C : (C.strip.chart C.p (lower_mem C)).k = Index S C.p)
#check (lowerQuad_model_deriv X tail.T η y :
  fderiv ℝ (lowerQuad X tail.T η) y
    (ModelField.modelField (C.strip.chart C.p (lower_mem C)).k
      (C.strip.chart C.p (lower_mem C)).r₀ y) =
    ModelField.theta (C.strip.chart C.p (lower_mem C)).r₀ y *
      (2 * ‖negPart (C.strip.chart C.p (lower_mem C)).hk y‖ ^ 2 +
        2 * η * ‖lowerPerp X tail.T y‖ ^ 2))
#check (lowerQuad_chart_deriv X tail.T η hy).2
#check (lowerTail_height X tail : ∀ {t : ℝ}, tail.T ≤ t →
  S.f (X.gamma t) = S.f C.p + (lowerRadius X tail.T t) ^ 2 / 2 ∧
    S.f (X.gamma t) ∈ Ioo C.a C.b)

example (h₁ : Index S C.p = 1) : (C.strip.chart C.p (lower_mem C)).k = 1 :=
  (lowerChart_index C).trans h₁

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SLowerPotentialTarget, `B2SLowerTail, `B2SLowerPotential, `B2SLowerPotentialConsumer] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap
  let flow := nat ++ `RelativeGradientFlow
  let chartODE := flow ++ `hasDerivAt_symm_flow
  let mf := `DifferentialGeometry.Topology.ModelField
  let model := `DifferentialGeometry.Topology.GradientLikeStrip.model
  let mfmod := `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `Index, `B2SData),
    (ns ++ `OneCrossing, `B2SStatements), (ns ++ `OneCrossing.lower_limit, `B2SStatements),
    (ns ++ `OneCrossing.orbit, `B2SStatements),
    (ns ++ `crossing_gamma_eq_flow, `B2SCollarCrossingOrbit),
    (ns ++ `crossing_gamma_ne_endpoints, `B2SCollarCrossingOrbit),
    (ns ++ `original_closedOrbit_strictBand, `B2SCrossingNoReturn),
    (chartODE, `NativeModelFlowConfinement),
    (flow ++ `hasDerivAt_symm_flow_of_pullback, `NativeFlowChartCalculus),
    (nat ++ `toNativeField, `NativeFieldModelTransport),
    (`Poincare4D.NativeFlow.integralCurve_eq, `NativeFlowUniqueness),
    (model, `DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike),
    (mf ++ `theta, mfmod), (mf ++ `normSq_negPart_monotoneOn, mfmod),
    (mf ++ `hasDerivAt_posPart_curve, mfmod),
    (mf ++ `posPart_modelField, mfmod), (mf ++ `negPart_modelField, mfmod)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `lowerTail_modelODE, #[chartODE, ns ++ `crossing_gamma_eq_flow]),
    (ns ++ `lowerQuad_model_deriv, #[mf ++ `negPart_modelField, mf ++ `posPart_modelField]),
    (ns ++ `lowerQuad_chart_deriv, #[model, `mfderiv_comp, ns ++ `lowerQuad_model_deriv]),
    (ns ++ `originalLowerPotential_holds, #[ns ++ `exists_originalLowerTail,
      ns ++ `lowerQuad_chart_deriv, ns ++ `lowerQuad_rate_pos])]
  for (n, deps) in direct do
    let some (.thmInfo ci) := env.find? n | throwError "Missing exact theorem {n}"
    for dep in deps do
      unless ci.value.getUsedConstants.contains dep do throwError "{n} does not directly use {dep}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless seen.contains `intervalIntegral.integral_hasDerivAt_right do
    throwError "Missing actual clock derivative"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_LOWER_POTENTIAL_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
