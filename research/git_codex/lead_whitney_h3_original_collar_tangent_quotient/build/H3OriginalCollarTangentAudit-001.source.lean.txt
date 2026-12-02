import H3OriginalCollarTangentQuotient
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel lens)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open Poincare4D.ActualNativeWhitneyEdgeNormalColumns (nativeWhitneyEdgeNormalColumnsTarget_holds)

namespace Poincare4D.H3.OriginalNativeLens

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Expected official Lean 4.35.0"
  let main := ``original_pasted_collar_tangent_quotient
  let transfer := ``original_protected_collar_edge_derivatives
  let edge := ``physical_edge_quotient_read
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (main, `H3OriginalCollarTangentQuotient),
      (transfer, `H3OriginalCollarTangentQuotient),
      (edge, `H3CollarEdgeQuotient),
      (``PhysicalEdgeQuotientRead, `H3CollarEdgeQuotient),
      (``pasted_edge_germ, `H3CollarTangentCoordinates),
      (``sheet_tube_actual_derivative, `H3CollarTangentCoordinates),
      (``edge_change_read, `H3CollarTangentCoordinates),
      (``upper_chart_derivative, `H3NativeUpperChart),
      (``ascending_tube_disk_read, `H3NativeUpperEdge),
      (``FourPatchCollar, `H3NativeFourPatch),
      (``nativeWhitneyEdgeNormalColumnsTarget_holds, `NativeWhitneyEdgeNormalColumnsCore),
      (``nativeWhitneyLensSeamCoordinatesTarget_holds, `NativeWhitneyLensSeamCoordinatesCore),
      (``OriginalPairEdgeJetRead.target_and_sheet, `NativeWhitneyOriginalPairCollarJetsTarget),
      (``SheetTube.literal_sheet_smooth, `H3MiddleTubeReadouts),
      (``TubePair.d_read, `H3OriginalMiddleTubes),
      (``reverse_deriv, `H3OriginalMiddleEdges)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let found := env.header.moduleNames[ix.toNat]!
    unless found == module do throwError "Wrong owner for {n}: expected {module}, got {found}"
    logInfo m!"SUPPLIER_PASS {module} {n}"
  for (n, dependencies) in #[
      (main, #[edge, ``ascending_tube_disk_read, ``TubePair.d_read, ``reverse_deriv]),
      (edge, #[``pasted_edge_germ, ``sheet_tube_actual_derivative,
        ``nativeWhitneyEdgeNormalColumnsTarget_holds, ``edge_change_read, ``actual_quarter_turn_det]),
      (``sheet_tube_actual_derivative, #[``SheetTube.literal_sheet_smooth,
        ``DiskExtension.agrees_near_disk, ``SheetTube.kernel]),
      (``edge_change_deriv, #[``upper_chart_derivative])] do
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
      letI := (T.Nsmooth i 7).charts
      letI := (T.Nsmooth i 7).manifold
      let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) false Q.left.data.chart
      let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) true Q.right.data.chart
      ∃ (w : ℝ) (L A : Plane → T.N i 7) (νL νA : ℝ → ℂ),
        0 < w ∧ w ≤ Q.η/8 ∧
        EqOn H (L ∘ seamEdgeChart false) (nativeEdgePatch false Q.η w) ∧
        EqOn H (A ∘ seamEdgeChart true) (nativeEdgePatch true Q.η w) ∧
        OriginalPairEdgeJetRead Tubes.descending.chart (range (descSheet B k)) false H₀ H₁ L
          (descCurve C) νL Q.η w ∧
        OriginalPairEdgeJetRead Tubes.ascending.chart
          (sheetRead (B.a j) χa '' Metric.closedBall 0 Q.rooms.ra) true H₀ H₁ A (ascCurve C) νA Q.η w ∧
        PhysicalEdgeQuotientRead (B.d k) χd (descCurve C) νL Tubes.descending.chart H L false Q.η ∧
        PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) νA Tubes.ascending.chart H A true Q.η ∧
        ∀ t : ℝ, fderiv ℝ (ascCurve C) t 1 = -fderiv ℝ C.ascending.curve (1-t) 1)
    let expected ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    let actual ← inferType (← mkConstWithFreshMVarLevels main)
    unless !expected.hasMVar && (← isDefEq actual expected) do throwError "Exact type mismatch at {main}"
    logInfo m!"EXACT_TYPE_PASS {main}"

  let mut roots : Array Name := #[]
  for module in #[`H3CollarTangentCoordinates, `H3CollarEdgeQuotient, `H3OriginalCollarTangentQuotient] do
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

#print axioms sheet_tube_actual_derivative
#print axioms physical_edge_quotient_read
#print axioms original_pasted_collar_tangent_quotient
#print axioms original_protected_collar_edge_derivatives

end Poincare4D.H3.OriginalNativeLens
