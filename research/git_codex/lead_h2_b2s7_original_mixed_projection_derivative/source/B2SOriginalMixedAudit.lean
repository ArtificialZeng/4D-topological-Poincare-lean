import B2SOriginalMixedSpan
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

variable (X : OneCrossing C) (B : OriginalCommonRegularTube X)
  {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)

#check (X.transverse :
  LinearMap.range (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel X.u 0).toLinearMap ⊔
    LinearMap.range (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel X.v 0).toLinearMap =
      LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma 0)).toLinearMap)

#check (B.mixed_kernel_eq hx hγ :
  (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).toLinearMap.ker ⊓ (mixedDifferential B x).toLinearMap.ker =
    (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).toLinearMap.ker ⊓ (transportedMixedDifferential B x).toLinearMap.ker)

variable (v : TangentSpace fiveModel x) (hv : mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v = 0)

#check (B.mixed_deriv_on_oldHeightKernel hx hγ v hv :
  mixedDifferential B x v =
    (Real.sqrt ((B.cp - S.f C.p) / (S.f x - S.f C.p)) •
      mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerSectionMixedRead C) (C.flow.π B.cp x)
        (mfderiv fiveModel fiveModel (C.flow.flow (S.f x - B.cp)) x v),
    Real.sqrt ((S.f C.q - B.cq) / (S.f C.q - S.f x)) •
      mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperSectionMixedRead C) (C.flow.π B.cq x)
        (mfderiv fiveModel fiveModel (C.flow.flow (S.f x - B.cq)) x v)))
#check (B.mixed_blocks_surj_on_oldHeightKernel hx hγ :
  (∀ a : LowerMixed C, ∃ v ∈ oldHeightKernel S x, (mixedDifferential B x v).1 = a) ∧
    (∀ b : UpperMixed C, ∃ v ∈ oldHeightKernel S x, (mixedDifferential B x v).2 = b))
#check (B.oldHeightKernel_finrank hx : Module.finrank ℝ (oldHeightKernel S x) = 4)
#check B.mixed_injective_of_transported_kernel_span
#check qHeightCoordinate_eq_lowerArc

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SOriginalMixedTarget, `B2SOriginalMixedLift, `B2SOriginalMixedFlow,
      `B2SOriginalMixedChain, `B2SOriginalMixedRank, `B2SOriginalMixedSpan] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let mf := `DifferentialGeometry.Topology.ModelField
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OneCrossing.transverse, `B2SStatements),
    (ns ++ `OriginalCommonRegularTube, `B2SCommonRegularTarget),
    (ns ++ `OriginalCommonRegularTube.projection_smooth, `B2SCommonRegularRead),
    (ns ++ `OriginalCommonRegularTube.unit_rate, `B2SCommonRegularRead),
    (ns ++ `LowerModel.modelLift, `B2SLowerModelLift),
    (ns ++ `UpperModel.modelLift, `B2SUpperModelLift),
    (ns ++ `lowerExtendedModelChart_on_tube, `B2SOriginalLowerModelTube),
    (ns ++ `upperExtendedModelChart_on_tube, `B2SOriginalUpperModelGlue),
    (ns ++ `lowerTube_coord_on_crossing, `B2SOriginalLowerAxialLocus),
    (ns ++ `upperOrbit_posPart_zero, `B2SProfileUpperRay),
    (ns ++ `upperTube_coord_on_crossing, `B2SProfileUpperPotential),
    (ns ++ `qHeightCoordinate_eq_lowerArc, `B2SProfileCalibration),
    (nat ++ `π, `NativeRegularFlowDomain),
    (nat ++ `smooth, `NativeRelativeGradientFlow),
    (mf ++ `hasFDerivAt_nf, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `originalProjection_deriv_on_heightKernel, #[nat ++ `smooth]),
    (ns ++ `OriginalCommonRegularTube.mixed_deriv_on_orbit, #[
      ns ++ `hasFDerivAt_lowerLift_neg, ns ++ `hasFDerivAt_upperLift_pos,
      ns ++ `OriginalCommonRegularTube.projection_smooth, ns ++ `upperOrbit_posPart_zero,
      ns ++ `lowerTube_projection_eq_cut_iff]),
    (ns ++ `OriginalCommonRegularTube.mixed_deriv_on_oldHeightKernel, #[
      ns ++ `OriginalCommonRegularTube.mixed_deriv_on_orbit, ns ++ `originalProjection_deriv_on_heightKernel]),
    (ns ++ `OriginalCommonRegularTube.mixed_kernel_eq, #[ns ++ `OriginalCommonRegularTube.mixed_deriv_on_oldHeightKernel]),
    (ns ++ `OriginalCommonRegularTube.mixed_blocks_surj_on_oldHeightKernel, #[
      ns ++ `OriginalLowerModelTube.inverse_smooth, ns ++ `OriginalUpperModelTube.inverse_smooth]),
    (ns ++ `OriginalCommonRegularTube.mixed_injective_of_kernel_span, #[
      ns ++ `OriginalCommonRegularTube.mixed_blocks_surj_on_oldHeightKernel,
      ns ++ `OriginalCommonRegularTube.oldHeightKernel_finrank])]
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
  -- Exact interface and calibration are checked independently of the proved chain.
  let checkedOnly := #[ns ++ `OneCrossing.transverse, ns ++ `qHeightCoordinate_eq_lowerArc]
  for (n, _) in pinned do
    unless checkedOnly.contains n || seen.contains n do
      throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_ORIGINAL_MIXED_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
