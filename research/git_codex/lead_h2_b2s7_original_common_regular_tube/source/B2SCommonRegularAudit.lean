import B2SCommonRegularBlend
import B2SCommonRegularField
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

variable (X : OneCrossing C)
  (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)

#check (exists_originalCommonRegularTube X hclear : Nonempty (OriginalCommonRegularTube X))
#check (exists_originalCommonRegularBand X hclear :
  ∃ B : OriginalCommonRegularTube X, Nonempty (OriginalCommonBlendCutoffs B))

variable (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X)
  (B : OriginalCommonRegularTube X) (A : OriginalCommonBlendCutoffs B)

#check (originalCommonCut_order L H : H.τ < L.sectionData.τ ∧ L.sectionData.cp < H.cq)
#check (originalMiddle_time_gap L H : L.sectionData.τ - H.τ = H.cq - L.sectionData.cp)
#check (B.stays : ∀ y ∈ closure B.V, ∀ s ∈ Icc B.cp B.cq,
  commonRegularMove C B.cp s y ∈
    ((interior Z.carrier \ closure D.N) ∩ S.f ⁻¹' Ioo C.a C.b) \ C.strip.closedSmallBalls)
#check (B.productChart : B.domain ≃ₜ {z : ℝ × W U // z.1 ∈ Ioo B.cp B.cq ∧ z.2 ∈ B.sectionP})
#check (B.closedTube_compact_safe : IsCompact B.closedTube ∧ B.closedTube ⊆
  ((interior Z.carrier \ closure D.N) ∩ S.f ⁻¹' Ioo C.a C.b) \ C.strip.closedSmallBalls)
#check (B.domain_in_closedTube : B.domain ⊆ B.closedTube)
#check (B.sectionTransition : B.sectionP ≃ₜ B.sectionQ)
#check (B.projection_smooth :
  ContMDiff fiveModel fiveModel ∞ (C.flow.π B.cp) ∧ ContMDiff fiveModel fiveModel ∞ (C.flow.π B.cq))
#check (A.weights_support :
  (HasCompactSupport A.weightP ∧ tsupport A.weightP ⊆ B.domain) ∧
    (HasCompactSupport A.weightQ ∧ tsupport A.weightQ ⊆ B.domain))

variable {x : W U} (hx : x ∈ B.domain)
#check (B.project_commutes hx :
  C.flow.π B.cq x = C.flow.flow (B.cp - B.cq) (C.flow.π B.cp x) ∧
    C.flow.π B.cp x = C.flow.flow (B.cq - B.cp) (C.flow.π B.cq x))
#check (B.phase_derivatives hx :
  dfV fiveModel ((morseNormalForm (lowerChart C).hk (S.f C.p)) ∘ lowerExtendedModelChart C B.cp)
    C.strip.V x = -1 ∧
    dfV fiveModel ((morseNormalForm (upperNativeChart C).hk (S.f C.q)) ∘ upperExtendedModelChart C B.cq)
      C.strip.V x = -1)
#check (B.both_reads_field hx :
  mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (lowerExtendedModelChart C B.cp) x (C.strip.V x) =
    ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerExtendedModelChart C B.cp x) ∧
  mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (upperExtendedModelChart C B.cq) x (C.strip.V x) =
    ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperExtendedModelChart C B.cq x))

variable (hxO : x ∈ A.O) {g h : W U → ℝ}
  (hg : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g x)
  (hh : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) h x)
#check (A.blend_rate hxO hg hh :
  dfV fiveModel (A.blend g h) C.strip.V x =
    (1 - commonHeightWeight A.lo A.hi (S.f x)) * dfV fiveModel g C.strip.V x +
      commonHeightWeight A.lo A.hi (S.f x) * dfV fiveModel h C.strip.V x +
        deriv (commonHeightWeight A.lo A.hi) (S.f x) * (g x - h x))

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SCommonRegularTarget, `B2SCommonRegularOrbit, `B2SCommonRegularTube,
      `B2SCommonRegularRead, `B2SCommonRegularCutoff, `B2SCommonRegularBlend,
      `B2SCommonRegularField] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let mf := `DifferentialGeometry.Topology.ModelField
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OneCrossing.orbit, `B2SStatements),
    (ns ++ `exists_originalLowerModelTube, `B2SOriginalLowerModelTube),
    (ns ++ `exists_originalUpperModelTube, `B2SOriginalUpperModelSupplier),
    (ns ++ `lowerExtendedModelChart, `B2SOriginalLowerModelTube),
    (ns ++ `upperExtendedModelChart, `B2SOriginalUpperModelGlue),
    (ns ++ `lowerChart_flow_stays, `B2SOriginalLowerModelOverlap),
    (ns ++ `crossing_height_strictAnti, `B2SCollarCrossingOrbit),
    (ns ++ `original_closedOrbit_strictBand, `B2SCrossingNoReturn),
    (ns ++ `originalCancellationRoom, `B2SSweptClearanceTarget),
    (ns ++ `originalFlow_joint_continuous, `B2SSweptClearance),
    (nat ++ `regularFlowDomain, `NativeRegularFlowDomain),
    (nat ++ `π, `NativeRegularFlowDomain),
    (nat ++ `contMDiff_π, `NativeRegularFlowDomain),
    (nat ++ `hasDerivAt_symm_flow, `NativeModelFlowConfinement),
    (mf ++ `theta, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `originalCommonCut_order, #[ns ++ `lowerChart_flow_stays, ns ++ `crossing_height_strictAnti]),
    (ns ++ `originalMiddle_center, #[ns ++ `originalMiddle_time_gap, ns ++ `originalMiddle_avoids,
      ns ++ `original_closedOrbit_strictBand]),
    (ns ++ `exists_originalCommonRegularTube, #[ns ++ `exists_originalLowerModelTube,
      ns ++ `exists_originalUpperModelTube, ns ++ `originalCommonRegularTube_of_cuts]),
    (ns ++ `OriginalCommonRegularTube.projection_smooth, #[nat ++ `contMDiff_π]),
    (ns ++ `OriginalCommonRegularTube.phase_derivatives, #[ns ++ `OriginalCommonRegularTube.both_reads_height,
      ns ++ `OriginalCommonRegularTube.unit_rate]),
    (ns ++ `OriginalCommonRegularTube.both_reads_field, #[ns ++ `OriginalLowerModelTube.extension_field,
      ns ++ `OriginalUpperModelTube.extension_field, ns ++ `OriginalCommonRegularTube.upper_read_above_radius]),
    (ns ++ `OriginalCommonBlendCutoffs.blend_rate, #[ns ++ `OriginalCommonRegularTube.unit_rate]),
    (ns ++ `exists_originalCommonRegularBand, #[ns ++ `exists_originalCommonRegularTube,
      ns ++ `exists_originalCommonBlendCutoffs])]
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
  logInfo m!"B2S_COMMON_REGULAR_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
