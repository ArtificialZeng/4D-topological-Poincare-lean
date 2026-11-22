import B2SSweptCalibrationConsumer
import Lean

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeCancelTimeCalculus
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} (X : OneCrossing C)
  {hp : C.p ∈ ({C.p,C.q} : Finset (W U))} {hq : C.q ∈ ({C.p,C.q} : Finset (W U))}
  (k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq)
  {c : SourceData fiveModel S.f C.a C.b} (tr : Transit c)

#check (crossing_flow_image_closure X :
  ∀ t : ℝ, C.flow.flow t '' closure (range X.gamma) = closure (range X.gamma))
#check (crossing_flow_fixed_endpoints C :
  ∀ t : ℝ, C.flow.flow t C.p = C.p ∧ C.flow.flow t C.q = C.q)
#check (originalSweptRoom_iff_clearance X :
  ∀ {L : ℝ}, 0 ≤ L →
    (Nonempty (OriginalSweptRoom X L) ↔ closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N))
#check (exists_original_compact_swept_support X :
  ∀ {L : ℝ}, 0 ≤ L → closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N →
    ∃ O K : Set (W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ IsCompact (closure O) ∧
      K = (fun z : ℝ × W U => C.flow.flow z.1 z.2) '' (Icc (-L) L ×ˢ closure O) ∧
      IsCompact K ∧ K ⊆ interior Z.carrier \ closure D.N ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x))
#check (pairRemoval_endpoints_clear (C := C) :
  PairRemoval C → Disjoint ({C.p,C.q} : Set (W U)) (closure D.N))

variable (R : OriginalSweptRoom X (C.b - C.a))
  (hfield : tr.cancellationField = k.field) (hB : NativeCancelInteriorBadSet.badSet k ⊆ R.O)

#check (sweptCalibration_of_badSet_subset k tr hfield R hB :
  ∃ K : Set (W U),
    K = originalSweep C (C.b - C.a) (NativeCancelInteriorBadSet.badSet k) ∧
    K ⊆ originalSweep C (C.b - C.a) (closure R.O) ∧
    InteriorSupport Z D K ∧ K ⊆ interior Z.carrier \ closure D.N ∧
    (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧
    EqOn (NativeRelativeCancelTransit.calibrated tr) S.f Kᶜ ∧
    (∀ x ∉ K, k.field x = C.strip.V x) ∧
    ∃ O : Set (W U), IsOpen O ∧ closure D.N ⊆ O ∧
      ∀ x ∈ O, NativeRelativeCancelTransit.calibrated tr =ᶠ[𝓝 x] S.f)

#check @canonical_sweptCalibration
#check @changes_of_originalSweptCalibration

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SSweptClearanceTarget, `B2SSweptClearance, `B2SSweptCalibration,
      `B2SSweptCalibrationConsumer] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap
  let bad := nat ++ `NativeCancelInteriorBadSet
  let chosen := nat ++ `NativeCancelChosenTransit.nativeChosenTransitTarget_holds
  let nativeRead := `Poincare4D.NativeAvoidingTransit.calibrated_eq_of_finite_avoidance
  let pos := `Poincare4D.NativeCancelDynamicsTools.integralCurve_eq_on_Icc_of_agree
  let neg := `Poincare4D.NativeCancelDynamicsTools.integralCurve_eq_on_Icc_neg_of_agree
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `no_pairRemoval_of_closure, `B2SFixedCollar),
    (ns ++ `crossing_closure_compact, `B2SCollarCrossingOrbit),
    (ns ++ `crossing_closure_range, `B2SCollarCrossingOrbit),
    (bad ++ `badSet, `NativeCancelInteriorBadSet),
    (bad ++ `isCompact_badSet, `NativeCancelInteriorBadSet),
    (bad ++ `dfV_eq_neg_one_of_notMem_badSet, `NativeCancelInteriorBadSet),
    (pos, `NativeCancelDynamicsTools), (neg, `NativeCancelDynamicsTools),
    (nativeRead, `NativeAvoidingTransit), (chosen, `NativeCancelChosenTransit)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `exists_originalSweptRoom, #[`generalized_tube_lemma,
      ns ++ `crossing_flow_image_closure, ns ++ `crossing_closure_compact]),
    (ns ++ `cancellationFlow_eq_original_off_sweep, #[pos, neg]),
    (ns ++ `sweptCalibration_of_badSet_subset, #[nativeRead,
      bad ++ `isCompact_badSet, bad ++ `dfV_eq_neg_one_of_notMem_badSet]),
    (ns ++ `canonical_sweptCalibration, #[chosen, ns ++ `sweptCalibration_of_badSet_subset])]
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
    logInfo m!"{n}: {axioms}"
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
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_SWEPT_CLEARANCE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
