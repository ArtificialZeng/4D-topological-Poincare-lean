import B2SCentralLyapunov
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) (B : OriginalCommonRegularTube X)
  (A : OriginalCommonBlendCutoffs B) (R : OriginalCommonCalibratedPatch A)
  (L : OriginalCentralLyapunovPatch R)
  (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)

#check (exists_originalCentralLyapunovPatch R : Nonempty (OriginalCentralLyapunovPatch R))
#check (exists_originalCentralLyapunovBand X hclear :
  ∃ (B : OriginalCommonRegularTube X) (A : OriginalCommonBlendCutoffs B)
    (R : OriginalCommonCalibratedPatch A), Nonempty (OriginalCentralLyapunovPatch R))

#check (L.open_room : IsOpen L.room)
#check (L.room_eq_swept : L.room =
    (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
      (Ioo L.l L.r ×ˢ commonRegularSection C B.cp L.V))
#check (L.switch_center_in_room :
    (fun s => commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)) '' Icc A.lo A.hi ⊆ L.room)

variable {x : W U} (hx : x ∈ L.room) {η : ℝ} (hη : η ∈ Ioc 0 L.η₀)

#check (L.unit_height_rate hx : dfV fiveModel S.f C.strip.V x = -1)
#check (L.axial_rate hx :
    dfV fiveModel (A.blend B.pAxial B.qCalibrated) C.strip.V x =
      A.weightP x * dfV fiveModel B.pAxial C.strip.V x +
      A.weightQ x * dfV fiveModel B.qCalibrated C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pAxial x - B.qCalibrated x))
#check (L.quadratic_rate hx η :
    dfV fiveModel (A.blend (B.pQuadratic η) (B.qQuadratic η)) C.strip.V x =
      A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pQuadratic η x - B.qQuadratic η x))
#check (L.axial_contraction x hx :
  dfV fiveModel A.centralAxial C.strip.V x ≤ -L.axialMargin)
#check (L.quadratic_gap η hη x hx :
  B.qQuadratic η x ≤ B.pQuadratic η x -
    (‖lowerMixedRead B x‖ ^ 2 + ‖upperMixedRead B x‖ ^ 2) / 2)
#check (L.rate_signs hx hη :
    dfV fiveModel A.centralAxial C.strip.V x < 0 ∧
    (0 < dfV fiveModel (A.centralQuadratic η) C.strip.V x ↔ x ∉ range X.gamma) ∧
    (dfV fiveModel (A.centralQuadratic η) C.strip.V x = 0 ↔ x ∈ range X.gamma))

example : HasCompactSupport A.centralAxial ∧ HasCompactSupport (A.centralQuadratic η) ∧
    tsupport A.centralAxial ∪ tsupport (A.centralQuadratic η) ⊆ tsupport A.χ :=
  ⟨(A.blend_reuses_support B.pAxial B.qCalibrated).1,
    (A.blend_reuses_support (B.pQuadratic η) (B.qQuadratic η)).1,
    union_subset (A.blend_support_le_cutoff B.pAxial B.qCalibrated)
      (A.blend_support_le_cutoff (B.pQuadratic η) (B.qQuadratic η))⟩

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SCentralLyapunovTarget, `B2SCentralLyapunovRates, `B2SCentralLyapunovRoom,
      `B2SCentralLyapunov] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OriginalCommonRegularTube, `B2SCommonRegularTarget),
    (ns ++ `OriginalCommonRegularTube.unit_rate, `B2SCommonRegularRead),
    (ns ++ `OriginalCommonRegularTube.actual_mixed_kernel_span_at_height, `B2SOriginalMixedActualSpan),
    (ns ++ `OriginalCommonRegularTube.mixed_deriv_on_oldHeightKernel, `B2SOriginalMixedChain),
    (ns ++ `exists_uniform_common_potential_gap, `B2SHeightMixedQuadratic),
    (ns ++ `exists_uniform_flow_patch, `B2SHeightMixedUniform),
    (ns ++ `OriginalCommonBlendCutoffs.blend_rate, `B2SCommonRegularBlend),
    (ns ++ `OriginalCommonBlendCutoffs.switch_deriv_nonneg, `B2SCommonRegularBlend),
    (ns ++ `OriginalCommonCalibratedPatch.quadratic_blend_rate, `B2SCommonCalibratedRates),
    (ns ++ `OriginalCommonCalibratedPatch.weighted_quadratic_sum_pos_iff, `B2SCommonCalibratedRates),
    (ns ++ `OriginalCommonCalibratedPatch.quadratic_blend_zero_on_crossing, `B2SCommonCalibratedRates),
    (ns ++ `OriginalCommonCalibratedPatch.axial_blend_neg_on_crossing, `B2SCommonCalibratedRates),
    (ns ++ `OriginalCommonCalibratedPatch.shorter_center_in_room, `B2SCommonCalibratedRoom),
    (ns ++ `OriginalCommonCalibratedPatch.room_eq_swept, `B2SCommonCalibratedRoom),
    (ns ++ `qHeightProfile_spec, `B2SOriginalUpperProfile)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `OriginalCommonRegularTube.actual_transportedKernelSpan, #[
      ns ++ `OriginalCommonRegularTube.actual_mixed_kernel_span_at_height,
      ns ++ `OriginalCommonRegularTube.mixed_deriv_on_oldHeightKernel,
      ns ++ `OriginalCommonRegularTube.mixed_scales_pos]),
    (ns ++ `exists_originalCentralLyapunovPatch, #[ns ++ `exists_uniform_common_potential_gap,
      ns ++ `OriginalCommonRegularTube.actual_transportedKernelSpan, ns ++ `exists_uniform_flow_patch]),
    (ns ++ `OriginalCommonCalibratedPatch.centralAxial_rate, #[ns ++ `OriginalCommonBlendCutoffs.blend_rate]),
    (ns ++ `OriginalCommonCalibratedPatch.centralAxial_rate_continuous, #[
      ns ++ `OriginalCommonCalibratedPatch.centralAxial_rate, ns ++ `qHeightProfile_spec]),
    (ns ++ `OriginalCommonCalibratedPatch.centralQuadratic_rate_lower_bound, #[
      ns ++ `OriginalCommonCalibratedPatch.quadratic_blend_rate,
      ns ++ `OriginalCommonBlendCutoffs.switch_deriv_nonneg]),
    (ns ++ `OriginalCentralLyapunovPatch.rate_signs, #[
      ns ++ `OriginalCentralLyapunovPatch.axial_contraction,
      ns ++ `OriginalCommonCalibratedPatch.quadratic_blend_zero_on_crossing]),
    (ns ++ `exists_originalCentralLyapunovBand, #[
      ns ++ `exists_originalCommonCalibratedBand, ns ++ `exists_originalCentralLyapunovPatch])]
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
  logInfo m!"B2S_CENTRAL_LYAPUNOV_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
