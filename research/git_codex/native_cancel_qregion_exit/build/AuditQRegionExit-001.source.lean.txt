import NativeQRegionExit
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  if env.header.moduleNames.contains `NativeQChartFlowODE then
    throwError "Forbidden failed DS196 main module was imported"
  if env.header.moduleNames.contains `NativeQRegionGeometry then
    throwError "Failed/nonexistent DS199 main module was imported"
  let some tidx := env.getModuleIdxFor?
    `Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets.nativeQChartFlowODETarget
    | throwError "Missing ORIGINAL target declaration"
  unless env.header.moduleNames[tidx.toNat]! == `NativeQChartFlowODETarget do
    throwError "Original target module was replaced"
  let some ridx := env.getModuleIdxFor?
    `Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets.qAxialRate
    | throwError "Missing original qAxialRate"
  unless env.header.moduleNames[ridx.toNat]! == `NativeQChartFlowODETarget do
    throwError "Original actual qAxialRate was replaced"
  let some qidx := env.getModuleIdxFor?
    `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets.qRegion
    | throwError "Missing exact DS199 actual qRegion definition"
  unless env.header.moduleNames[qidx.toNat]! == `NativeQRegionGeometryTarget do
    throwError "Actual qRegion was replaced"
  let some sidx := env.getModuleIdxFor?
    `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExitTargets.nativeQRegionExitTarget
    | throwError "Missing frozen final raw qRegion exit target"
  unless env.header.moduleNames[sidx.toNat]! == `NativeQRegionExitTarget do
    throwError "Final raw qRegion exit target was replaced"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQRegionExitTarget, `NativeQRegionExitCore, `NativeQRegionExit]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut hasProof := false
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExit.nativeQRegionExitTarget_proof then
          hasProof := true
  unless hasProof do throwError "Missing actual final raw qRegion exit proof"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "NATIVE_QREGION_EXIT_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets

theorem exact_original_raw_qRegion_exit [T2Space P] :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
      ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt,
        ∃ t : ℝ, 0≤t ∧ Φ t x∉NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt :=
  NativeQRegionExit.nativeQRegionExitTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExitCore.nativeQRegionExitTarget_of_geometry
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExit.nativeQRegionExitTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit.exact_original_raw_qRegion_exit
#check @Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit.exact_original_raw_qRegion_exit
#print Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit.exact_original_raw_qRegion_exit
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.QRegionExitAudit.exact_original_raw_qRegion_exit
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw qRegion exit consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw qRegion exit consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "NATIVE_QREGION_EXIT_EXACT_RAW_NO_HGEO_CONSUMER_PASS"
