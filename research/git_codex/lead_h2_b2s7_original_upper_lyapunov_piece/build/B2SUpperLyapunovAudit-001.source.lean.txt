import B2SUpperLyapunovSupport
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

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

#check (exists_originalUpperSupportedLyapunovPiece L hclear :
  ∃ Q : OriginalUpperLyapunovPiece B L, Nonempty (OriginalUpperSupportedProfiles Q))

variable (Q : OriginalUpperLyapunovPiece B L) (E : OriginalUpperSupportedProfiles Q)
  (x : W U) (hx : x ∈ E.O) (η : ℝ) (hη : 0 < η) (μ : ℝ) (hμ : 0 < μ)
  (idx : Index S C.q = 2)

#check (upper_negative_rank_two (C := C) idx : (upperNativeChart C).k = 2)
#check (upperEndSection_compact B Q.compact_V : IsCompact (upperEndSection B Q.V))
#check (Q.upper_section_anchor : X.gamma B.upper.τ ∈ upperEndSection B Q.V)
#check (Q.upper_section_height_and_transport :
  ∀ {y : W U}, y ∈ upperEndSection B Q.V → ∀ {s : ℝ}, s ∈ Icc Q.lower Q.upper →
    let v := commonRegularMove C B.cq s y
    S.f y = B.cq ∧ S.f v = s ∧ C.flow.π B.cq v = y ∧
      v ∈ upperModelDomain C B.cq B.upper.ρ ∧
      B.qRead v = UpperModel.modelLift (upperNativeChart C).hk (S.f C.q) s
        ((upperNativeChart C).χ.symm y))
#check (Q.sweep_good :
  upperEndSweep B Q.lower Q.upper Q.V ⊆ upperLyapunovRoom B A ∩
    {y | qProfileCutoff B.upper < B.qAxial y})
#check (Q.joins : ∃ s ∈ Ioo Q.start Q.upper,
  commonCenter B s ∈ Q.cap ∩ interior (upperEndSweep B Q.lower Q.upper Q.V))
#check (Q.covers_from_switch :
  closure (range X.gamma) ∩ S.f ⁻¹' Ici A.hi ⊆ L.room ∪ interior Q.carrier)
#check (Q.cover : closure (range X.gamma) ∩ S.f ⁻¹' Ici Q.start ⊆ interior Q.carrier)
#check (Q.carrier_clearance : Q.carrier ⊆ interior Z.carrier \ closure D.N)
#check (Q.cap_read_eq_old : EqOn B.qRead (upperNativeChart C).χ.symm (closure Q.cap))
#check (Q.endpoint_mem : C.q ∈ Q.cap)
#check (upper_room_physical_interior B (E.room hx) : nativeModel.IsInteriorPoint x)
#check (E.equality_on_old_pure_q_overlap η :
  EqOn E.axial A.centralAxial (E.O ∩ Q.overlap) ∧
    EqOn (E.quadratic η) (A.centralQuadratic η) (E.O ∩ Q.overlap))
#check (E.overlap_contains_start : commonCenter B Q.start ∈ E.O ∩ Q.overlap)
#check (E.support_safe η :
  HasCompactSupport E.axial ∧ HasCompactSupport (E.quadratic η) ∧
    tsupport E.axial ∪ tsupport (E.quadratic η) ⊆ interior Z.carrier \ closure D.N)
#check (E.zero_on_protected_collar η :
  EqOn E.axial 0 (closure D.N) ∧ EqOn (E.quadratic η) 0 (closure D.N))
#check (E.smooth η :
  ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ E.axial ∧ ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (E.quadratic η))
#check (upperLyapunov_rates B (E.room hx) η :
  let d := upperNativeChart C
  dfV fiveModel (B.qQuadratic η) C.strip.V x =
    ModelField.theta d.r₀ (B.qRead x) *
      (2 * η * ‖qPerp d.hk (upperSectionDirection B.upper) (B.qRead x)‖ ^ 2 +
        2 * ‖posPart d.hk (B.qRead x)‖ ^ 2) ∧
  dfV fiveModel B.qCalibrated C.strip.V x =
    ModelField.theta d.r₀ (B.qRead x) *
      (deriv (qHeightProfile B.upper) (B.qAxial x) * B.qAxial x))
#check (E.plateau_rates hx η :
  dfV fiveModel E.axial C.strip.V x = dfV fiveModel B.qCalibrated C.strip.V x ∧
    dfV fiveModel (E.quadratic η) C.strip.V x = dfV fiveModel (B.qQuadratic η) C.strip.V x)
#check (E.rate_signs hx hη :
  0 ≤ dfV fiveModel (E.quadratic η) C.strip.V x ∧
  (x ∉ closure (range X.gamma) →
    0 < dfV fiveModel (E.quadratic η) C.strip.V x ∨
      (dfV fiveModel (E.quadratic η) C.strip.V x = 0 ∧
        0 < dfV fiveModel E.axial C.strip.V x)) ∧
  (x ∈ closure (range X.gamma) →
    dfV fiveModel (E.quadratic η) C.strip.V x = 0 ∧
      (x ≠ C.q → dfV fiveModel E.axial C.strip.V x < 0)))
#check (E.endpoint_rates η :
  dfV fiveModel (E.quadratic η) C.strip.V C.q = 0 ∧
    dfV fiveModel E.axial C.strip.V C.q = 0)
#check (E.mixed_profile_noncritical hx η hμ :
  mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => E.quadratic η y + μ * E.axial y) x ≠ 0)
#check (upperProfile_mfderiv_ne_zero B (E.room hx) η hμ :
  mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential B.upper η μ) x ≠ 0)
#check (centralAxial_ne_upper_at_endpoint B (A := A) :
  A.centralAxial C.q ≠ B.qCalibrated C.q)

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SUpperLyapunovTarget, `B2SUpperLyapunovCore, `B2SUpperLyapunovGeometry,
      `B2SUpperLyapunovRates, `B2SUpperLyapunovDirection,
      `B2SUpperLyapunovPiece, `B2SUpperLyapunovSupport] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OriginalCommonRegularTube, `B2SCommonRegularTarget),
    (ns ++ `OriginalCentralLyapunovPatch.room_eq_swept, `B2SCentralLyapunov),
    (ns ++ `exists_uniform_flow_patch, `B2SHeightMixedUniform),
    (ns ++ `crossing_closure_range, `B2SCollarCrossingOrbit),
    (ns ++ `upperOrbitCoord_radial, `B2SProfileUpperRay),
    (ns ++ `upperTube_coord_on_crossing, `B2SProfileUpperPotential),
    (ns ++ `upperTube_axial_iff_crossing, `B2SProfileUpperPotential),
    (ns ++ `upperTransversePotential_field, `B2SProfileUpperPotential),
    (ns ++ `qHeightCoordinate_field, `B2SOriginalUpperProfile),
    (ns ++ `qProfilePotential_direction_le, `B2SOriginalUpperProfile),
    (ns ++ `upperExtendedModelChart_on_tube, `B2SOriginalUpperModelGlue),
    (ns ++ `OriginalUpperModelTube.inverse_smooth, `B2SOriginalUpperModelSupplier),
    (ns ++ `OriginalCommonBlendCutoffs.switch_one, `B2SCommonRegularBlend),
    (ns ++ `OriginalCommonCalibratedPatch.weights_exact, `B2SCommonCalibratedRates)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `upperNative_tail_ray, #[
      ns ++ `upperOrbitCoord_radial, ns ++ `upperTube_coord_on_crossing]),
    (ns ++ `exists_originalUpperLyapunovPiece, #[
      ns ++ `exists_uniform_flow_patch, ns ++ `crossing_closure_compact]),
    (ns ++ `upperLyapunov_rates, #[
      ns ++ `upperTransversePotential_field, ns ++ `qHeightCoordinate_field]),
    (ns ++ `upperRead_derivative_surj, #[
      ns ++ `OriginalUpperModelTube.inverse_smooth, ns ++ `upper_core_read]),
    (ns ++ `upperProfile_noncritical, #[
      ns ++ `upperRead_derivative_surj, ns ++ `qProfilePotential_direction_le]),
    (ns ++ `OriginalUpperLyapunovPiece.overlap_eq_pure_q, #[
      ns ++ `OriginalCommonBlendCutoffs.switch_one,
      ns ++ `OriginalCommonCalibratedPatch.weights_exact]),
    (ns ++ `OriginalUpperSupportedProfiles.rate_signs, #[
      ns ++ `OriginalUpperSupportedProfiles.plateau_rates, ns ++ `upperLyapunov_signs]),
    (ns ++ `exists_originalUpperSupportedLyapunovPiece, #[
      ns ++ `exists_originalUpperLyapunovPiece, ns ++ `exists_originalUpperSupportedProfiles])]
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
  logInfo m!"B2S_UPPER_LYAPUNOV_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
