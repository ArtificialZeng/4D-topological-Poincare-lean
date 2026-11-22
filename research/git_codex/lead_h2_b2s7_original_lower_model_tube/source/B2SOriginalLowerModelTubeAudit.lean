import B2SOriginalLowerModelTube
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) (B : OriginalLowerModelTube X)
  (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)

#check (exists_originalLowerModelTube X : Nonempty (OriginalLowerModelTube X))
#check (exists_originalLowerModelTube_safe X hclear : ∃ T : OriginalLowerModelTube X,
  dfV fiveModel S.f C.strip.V (X.gamma T.sectionData.τ) = -1 ∧
    OriginalCrossingEscape X ∧ OriginalCrossingNoReturn X (interior Z.carrier \ closure D.N))
#check (B.overlap : EqOn (lowerModelLift C B.sectionData.cp)
  (C.strip.chart C.p (lower_mem C)).χ.symm
  (((C.strip.chart C.p (lower_mem C)).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)}) ∩
    lowerModelDomain C B.sectionData.cp B.sectionData.ρ))
#check (B.anchor_ray : lowerCoordinates X B.sectionData.τ =
  recombine (C.strip.chart C.p (lower_mem C)).hk 0 (B.sectionData.r • lowerDirection X B.tail.T))
variable {x : W U} (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ)
  {η : ℝ} (hη : 0 < η)
  (hn : negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp x) ≠ 0 ∨
    lowerPerp X B.tail.T (lowerExtendedModelChart C B.sectionData.cp x) ≠ 0)

#check (B.native_field X hx :
  mfderiv nativeModel 𝓘(ℝ,Fin 5 → ℝ) (lowerExtendedModelChart C B.sectionData.cp) x
    (toNativeField C.strip.V x) =
    ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerExtendedModelChart C B.sectionData.cp x))
#check (B.potential_strict X hx hη hn :
  0 < dfV fiveModel (lowerTubePotential X B.sectionData B.tail η) C.strip.V x)

example {η : ℝ} : EqOn (lowerTubePotential X B.sectionData B.tail η)
    (lowerQuad X B.tail.T η ∘ (lowerChart C).χ.symm) (lowerNativeModelBall C) := by
  intro z hz
  simp only [lowerTubePotential, Function.comp_apply, lowerExtendedModelChart, ite_eq_left hz]

example (h₁ : Index S C.p = 1) : (C.strip.chart C.p (lower_mem C)).k = 1 :=
  B.index.trans h₁

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SLowerModelLift, `B2SOriginalLowerModelLift, `B2SOriginalLowerModelCoordinates,
      `B2SOriginalLowerModelOverlap, `B2SOriginalLowerModelSection, `B2SOriginalLowerModelTube] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let mf := `DifferentialGeometry.Topology.ModelField
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OneCrossing.orbit, `B2SStatements),
    (ns ++ `lowerChart, `B2SLowerPotentialTarget),
    (ns ++ `lowerDirection, `B2SLowerPotentialTarget),
    (ns ++ `exists_originalLowerTail, `B2SLowerTail),
    (ns ++ `lowerQuad_model_deriv, `B2SLowerPotential),
    (ns ++ `lowerChart_index, `B2SLowerPotentialConsumer),
    (ns ++ `originalCrossingEscape_holds, `B2SCrossingEscape),
    (ns ++ `original_noReturn_safeRoom, `B2SCrossingEscapeConsumer),
    (ns ++ `crossing_height_strictAnti, `B2SCollarCrossingOrbit),
    (nat ++ `regularFlowDomain, `NativeRegularFlowDomain),
    (nat ++ `π, `NativeRegularFlowDomain),
    (nat ++ `f_flow_eq_sub_of_mem_regularFlowDomain, `NativeRegularFlowDomain),
    (nat ++ `hasDerivAt_symm_flow, `NativeModelFlowConfinement),
    (mf ++ `theta, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `lowerChart_flowODE, #[nat ++ `hasDerivAt_symm_flow]),
    (ns ++ `lowerModelLift_eq_chart, #[ns ++ `lowerChart_flow_stays, ns ++ `lowerChart_flow_scaling,
      nat ++ `f_flow_eq_sub_of_mem_regularFlowDomain]),
    (ns ++ `lowerSection_on_tail_ray, #[ns ++ `lowerChart_flow_stays, ns ++ `lowerChart_flow_scaling,
      ns ++ `OriginalLowerTail.negative_zero]),
    (ns ++ `lowerTubePotential_rate, #[ns ++ `lowerQuad_model_deriv, ns ++ `lowerExtendedModelChart_field]),
    (ns ++ `exists_originalLowerModelTube, #[ns ++ `exists_originalLowerModelSection,
      ns ++ `exists_originalLowerTail, ns ++ `lowerModelTubeChart, ns ++ `lowerModelLift_eq_chart]),
    (ns ++ `exists_originalLowerModelTube_safe, #[ns ++ `exists_originalLowerModelTube,
      ns ++ `originalCrossingEscape_holds, ns ++ `original_noReturn_safeRoom])]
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
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_LOWER_MODEL_TUBE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
