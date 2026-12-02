import H3UpperChartGauge
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace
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

namespace Poincare4D.H3.OriginalNativeLens

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Expected official Lean 4.35.0"
  let main := ``original_pasted_upper_seam_sign
  let axis := ``original_ascending_axis_sign
  let gauge := ``original_upper_transition_chart_gauges
  let pair := ``original_upper_pair_opposite_signs_of_endpoint_gauges
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (main, `H3OriginalUpperSeamSign),
      (``OriginalUpperSeamRead, `H3OriginalUpperSeamSign),
      (``original_upper_signed_local_determinant, `H3OriginalUpperSeamSign),
      (axis, `H3ActualAscendingAxis),
      (``sourceMap_derivative_from_ascending_axis, `H3ActualAscendingAxis),
      (``native_corner_column_original_real_direction, `H3UpperCornerColumn),
      (``original_upper_strip_normal, `H3UpperStripJet),
      (gauge, `H3UpperChartGauge),
      (pair, `H3UpperChartGauge),
      (``lower_source_transition_positive, `H3LowerSourceTransition),
      (``lower_pure_overlap_parameters, `H3LowerCornerColumn),
      (``originalNativeCornerColumn, `NativeWhitneyOriginalCornerColumnTarget),
      (``normalized_imag_eq_det_div, `RealLinearNormalForm),
      (``original_pasted_collar_tangent_quotient, `H3OriginalCollarTangentQuotient),
      (``sheet_tube_actual_derivative, `H3CollarTangentCoordinates),
      (``FourPatchCollar, `H3NativeFourPatch),
      (``upper_gauge_block_det, `NativeWhitneyUpperGaugeBlockAlgebra),
      (``actual_complex_chart_gauge_product, `NativeWhitneyUpperGaugeBlockAlgebra),
      (``actual_gauge_locallyConstant, `NativeChartGlobalSignBridgeGauge),
      (``original_pair_opposite_labels, `H3ActualCornerOrientation)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let found := env.header.moduleNames[ix.toNat]!
    unless found == module do throwError "Wrong owner for {n}: expected {module}, got {found}"
    logInfo m!"SUPPLIER_PASS {module} {n}"
  for (n, dependencies) in #[
      (main, #[``original_pasted_collar_tangent_quotient, ``OriginalPairEdgeJetRead.left_germ,
        ``OriginalPairEdgeJetRead.right_germ]),
      (axis, #[``lower_source_transition_positive, ``sourceMap_derivative_from_ascending_axis]),
      (``original_upper_signed_local_determinant, #[``upper_gauge_block_det, ``normalized_imag_eq_det_div]),
      (gauge, #[``actual_complex_chart_gauge_product]),
      (pair, #[``original_upper_seam_gauge_at_corner, ``original_upper_tube_common_gauge,
        ``original_pair_opposite_labels])] do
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
      {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
      {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
      (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7),
      FourPatchCollar Q Tubes H →
      ascCurve C '' trim 0 ⊆ Metric.ball (0 : ℂ) Q.rooms.ra →
      (letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra) →
      ∃ (S : Plane → T.N i 7) (ν : ℝ → ℂ),
        (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
         PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true Q.η) ∧
        OriginalUpperSeamRead N₀ Q.rooms Tubes Q.left H ν ∧
        OriginalUpperSeamRead N₁ Q.rooms Tubes Q.right H ν)
    let expected ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    let actual ← inferType (← mkConstWithFreshMVarLevels main)
    unless !expected.hasMVar && (← isDefEq actual expected) do throwError "Exact type mismatch at {main}"
    logInfo m!"EXACT_TYPE_PASS {main}"

  let mut roots : Array Name := #[]
  for module in #[`H3ActualAscendingAxis, `H3UpperCornerColumn, `H3UpperStripJet, `H3OriginalUpperSeamSign, `H3UpperChartGauge] do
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

#print axioms original_ascending_axis_sign
#print axioms original_upper_strip_normal
#print axioms original_pasted_upper_seam_sign
#print axioms original_upper_pair_opposite_signs_of_endpoint_gauges

end Poincare4D.H3.OriginalNativeLens
