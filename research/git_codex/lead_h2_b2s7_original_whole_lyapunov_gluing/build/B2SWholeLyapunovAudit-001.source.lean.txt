import B2SWholeLyapunov
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

open WholeLyapunov

variable {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}
  (L : OriginalCentralLyapunovPatch R)
  (hΓ : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)

#check (exists_originalWholeLyapunov L hΓ : Nonempty (OriginalWholeLyapunov X))

variable (J : OriginalLowerLyapunovPiece L) (Q : OriginalUpperLyapunovPiece B L)
  (E : OriginalUpperSupportedProfiles Q) (η : ℝ) {r : ℝ} (hr : 0 < r)

#check (lower_overlap_meets_orbit J hr : commonCenter B J.m ∈ J.room ∩ middle L r)
#check (J.central_blend_eq B.pAxial B.qCalibrated : EqOn J.axial A.centralAxial L.room)
#check (J.central_blend_eq (B.pQuadratic η) (B.qQuadratic η) :
  EqOn (J.quadratic η) (A.centralQuadratic η) L.room)
#check (upper_overlap_meets_orbit J Q E hr : commonCenter B Q.start ∈ left J Q r ∩ right E)
#check (agrees_on_upper_overlap J Q E η :
  EqOn J.axial E.axial (E.O ∩ Q.overlap) ∧
    EqOn (J.quadratic η) (E.quadratic η) (E.O ∩ Q.overlap))

variable (G : OriginalWholeLyapunov X) {O : Set (W U)} (hO : IsOpen O)
  (hsub : closure (range X.gamma) ⊆ O)

#check (G.covers : closure (range X.gamma) ⊆ interior G.K)
#check (G.safe : G.K ⊆ interior Z.carrier \ closure D.N)
#check (G.physical : ∀ x ∈ G.K, nativeModel.IsInteriorPoint x)
#check (G.supplier O hO hsub :
  ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧
    HasCompactSupport F ∧ tsupport F ⊆ interior Z.carrier \ closure D.N ∧
    originalLyapunovBad C G.K F ⊆ O ∧
    ∀ x ∈ originalLyapunovBad C G.K F, mfderiv fiveModel 𝓘(ℝ,ℝ) F x ≠ 0)

#check G.rate_outside
#check G.modified_flow_passage

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SWholeLyapunovTarget, `B2SWholeLyapunovRooms, `B2SWholeLyapunovMiddle,
    `B2SWholeLyapunovGlue, `B2SWholeLyapunov] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `crossing_closure_physical_interior, `B2SSweptClearance),
    (ns ++ `OriginalLowerLyapunovPiece.exists_originalLowerLyapunovCoverage, `B2SLowerCentralAscent),
    (ns ++ `OriginalLowerLyapunovPiece.central_blend_eq, `B2SLowerLyapunovPiece),
    (ns ++ `OriginalLowerLyapunovPiece.central_ascent_on_switch, `B2SLowerCentralAscent),
    (ns ++ `OriginalCommonCalibratedPatch.common_oldLevel_ascent, `B2SOriginalCommonHeightAscent),
    (ns ++ `OriginalCentralLyapunovPatch.rate_signs, `B2SCentralLyapunov),
    (ns ++ `exists_originalUpperSupportedLyapunovPiece, `B2SUpperLyapunovSupport),
    (ns ++ `OriginalUpperSupportedProfiles.equality_on_old_pure_q_overlap, `B2SUpperLyapunovSupport),
    (ns ++ `OriginalUpperSupportedProfiles.mixed_profile_noncritical, `B2SUpperLyapunovSupport),
    (ns ++ `originalLyapunovBad, `B2SOriginalSupportedAscentField),
    (ns ++ `original_rate_continuousOn, `B2SOriginalLocalAscent),
    (ns ++ `exists_original_modified_flow_passage, `B2SOriginalModifiedFlowCapture),
    ((Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ ns ++ `exists_commonSpatialCutoff,
      `B2SCommonRegularCutoff)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `WholeLyapunov.agrees_on_upper_overlap, #[
      ns ++ `OriginalLowerLyapunovPiece.central_blend_eq,
      ns ++ `OriginalUpperSupportedProfiles.equality_on_old_pure_q_overlap]),
    (ns ++ `WholeLyapunov.exists_gluedProfiles, #[
      ns ++ `OriginalLowerLyapunovPiece.exists_originalLowerLyapunovCoverage,
      ns ++ `exists_originalUpperSupportedLyapunovPiece,
      ns ++ `OriginalLowerLyapunovPiece.central_ascent_on_switch,
      ns ++ `crossing_closure_physical_interior]),
    (ns ++ `WholeLyapunov.GluedProfiles.choose_supported, #[
      ns ++ `WholeLyapunov.uniform_positive_sum, ns ++ `WholeLyapunov.sum_rate]),
    (ns ++ `exists_originalWholeLyapunov, #[ns ++ `WholeLyapunov.exists_gluedProfiles]),
    (ns ++ `OriginalWholeLyapunov.modified_flow_passage, #[
      ns ++ `exists_original_modified_flow_passage, ns ++ `OriginalWholeLyapunov.exact_supplier])]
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
  logInfo m!"B2S_WHOLE_LYAPUNOV_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
