import H3OriginalPairedUpperOrientation
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn
open Poincare4D.ActualFramingCoordinateNaturality
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualNativeWhitneyUpperGaugeBlock
open Poincare4D.ActualNativeChartGlobalSignBridge
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient OrientedCharts)
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalNativeLens

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Expected official Lean 4.35.0"
  let main := ``original_pasted_upper_seam_opposite_of_r2_coverage
  let center := ``original_corner_endpoint_gauge
  let transition := ``original_corner_endpoint_level_transition
  let ambient := ``original_r2_calibration_gauge_at_hits
  let source := ``original_arc_source_sign_at_endpoints
  let localCalibration := ``original_hit_corner_r2_calibration
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (main, `H3OriginalPairedUpperOrientation),
      (source, `H3OriginalPairedUpperOrientation),
      (center, `H3EndpointCornerGauge),
      (transition, `H3EndpointCornerGauge),
      (``original_upper_complex_swap_det, `H3EndpointCornerGauge),
      (localCalibration, `H3OriginalR2EndpointCalibration),
      (``original_endpoint_gauges_common_factor, `H3OriginalR2EndpointCalibration),
      (ambient, `H3OriginalR2EndpointCalibration),
      (``original_r2_pullback_positive_transition, `H3R2GaugeTransport),
      (``original_r2_pullback_gauge_transport, `H3R2GaugeTransport),
      (``original_source_r2_sign_transport, `H3R2SourceSignTransport),
      (``source_transition_sign_product, `H3R2SourceSignTransport),
      (``original_upper_pair_opposite_signs_of_endpoint_gauges, `H3UpperChartGauge),
      (``original_pasted_upper_seam_sign, `H3OriginalUpperSeamSign),
      (``CornerChart.chart_eq, `H3CornerChartRaw),
      (``CornerChart.inverse_derivative, `H3CornerChartRaw),
      (``ActualCorner.oriented_determinant, `H3ActualCornerOrientation),
      (``actual_complex_chart_gauge_product, `NativeWhitneyUpperGaugeBlockAlgebra),
      (``OrientedCharts.positive_transition, `R34IntersectionDefs),
      (``actual_gauge_locallyConstant, `NativeChartGlobalSignBridgeGauge)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let found := env.header.moduleNames[ix.toNat]!
    unless found == module do throwError "Wrong owner for {n}: expected {module}, got {found}"
    logInfo m!"SUPPLIER_PASS {module} {n}"
  for (n, dependencies) in #[
      (main, #[source, ``original_endpoint_gauges_common_factor, ``original_pasted_upper_seam_sign,
        ``original_upper_pair_opposite_signs_of_endpoint_gauges]),
      (source, #[``original_source_r2_sign_transport, ``ChartArc.param]),
      (center, #[transition, ``original_upper_complex_swap_det, ``actual_complex_chart_gauge_product]),
      (transition, #[``CornerChart.chart_eq, ``CornerChart.inverse_derivative]),
      (localCalibration, #[center, ``ActualCorner.oriented_determinant, ``original_hit_ambient_gauge_product]),
      (ambient, #[``original_r2_pullback_gauge_transport, ``ChartArc.finish, ``ChartArc.start]),
      (``original_r2_pullback_positive_transition, #[``OrientedCharts.positive_transition])] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    for dep in dependencies do
      unless info.value.getUsedConstants.contains dep do throwError "{n} does not use {dep}"
    logInfo m!"DIRECT_USES_PASS {n}"

  liftTermElabM do
    let stx ← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
      {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
      {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
      {C : BPairCertificate B first second χd χa ud vd ua va}
      {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}
      {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
      {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
      (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
      (hH : FourPatchCollar Q Tubes H)
      (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
      (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra)
      (A₀ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C false G₀.chart)
      (A₁ : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C true G₁.chart)
      (oX : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
        DifferentialGeometry.ManifoldOrientation JFour (T.N i 7) 4)
      (hCover : OriginalAscendingR2Coverage C M)
      (hDescCover : OriginalSourceR2Coverage C.descending (O.D k).source)
      (hAscCover : OriginalSourceR2Coverage C.ascending (O.A j).source)
      (hLabels : B.signs = O.signed),
      ∃ (S : Plane → T.N i 7) (ν : ℝ → ℂ),
        (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
         PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true Q.η) ∧
        OriginalUpperSeamRead N₀ Q.rooms Tubes Q.left H ν ∧
        OriginalUpperSeamRead N₁ Q.rooms Tubes Q.right H ν ∧
        ∀ t₀ ∈ originalPureCornerOverlap false Q.η, ∀ t₁ ∈ originalPureCornerOverlap true Q.η,
          endpointRealSign (originalUpperSeamCoefficient N₀ Q.rooms Tubes Q.left H ν t₀) =
            -endpointRealSign (originalUpperSeamCoefficient N₁ Q.rooms Tubes Q.right H ν t₁))
    let expected ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    let actual ← inferType (← mkConstWithFreshMVarLevels main)
    unless !expected.hasMVar && (← isDefEq actual expected) do throwError "Exact type mismatch at {main}"
    logInfo m!"EXACT_TYPE_PASS {main}"

  let mut roots : Array Name := #[]
  for module in #[`H3EndpointCornerGauge, `H3R2GaugeTransport, `H3OriginalR2EndpointCalibration,
      `H3R2SourceSignTransport, `H3OriginalPairedUpperOrientation] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n,impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms original_corner_endpoint_gauge
#print axioms original_hit_corner_r2_calibration
#print axioms original_pasted_upper_seam_opposite_of_r2_coverage

end Poincare4D.H3.OriginalNativeLens
