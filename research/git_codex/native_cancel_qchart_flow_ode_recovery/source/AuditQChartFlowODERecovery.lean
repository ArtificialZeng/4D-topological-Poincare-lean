import NativeQChartFlowODERecovery
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  if env.header.moduleNames.contains `NativeQChartFlowODE then
    throwError "Forbidden failed DS196 main module was imported"
  let some tidx := env.getModuleIdxFor?
    `Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets.nativeQChartFlowODETarget
    | throwError "Missing ORIGINAL target declaration"
  unless env.header.moduleNames[tidx.toNat]! == `NativeQChartFlowODETarget do
    throwError "Original target module was replaced"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQChartFlowODERecovery]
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
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds then
          hasProof := true
  unless hasProof do throwError "Missing original DS196 all-three target proof"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "NATIVE_QCHART_FLOW_ODE_RECOVERY_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QChartFlowODERecoveryAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets NativeTransverseFieldTargets
open NativeQPositiveCoefficientTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open NativeQChartFlowODETargets
variable [T2Space P]

theorem exact_original_raw_three_rates :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (hlt : g p+2*ε < g q) (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t => Φ t z) k.field) →
      ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
        Φ s x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y^2 < 3*ε} →
        let y := fun t => (D.chart q hq).χ.symm (Φ t x)
        HasDerivAt y (qCancellationModel k (y s)) s ∧
        HasDerivAt (fun t => ‖posPart (D.chart q hq).hk (y t)‖^2)
          (2*qPositiveRate k (y s)*‖posPart (D.chart q hq).hk (y s)‖^2) s ∧
        HasDerivAt (fun t => CancelModel.uq (D.chart q hq).hk k.middle.hkq (y t))
          (qAxialRate k (y s)) s :=
  NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
end Poincare4D.NativeRelativeCriticalSwap.QChartFlowODERecoveryAudit

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery.canonical_qChartZ
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery.posPart_velocity
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery.uq_velocity
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.QChartFlowODERecoveryAudit.exact_original_raw_three_rates
#check @Poincare4D.NativeRelativeCriticalSwap.QChartFlowODERecoveryAudit.exact_original_raw_three_rates
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.QChartFlowODERecoveryAudit.exact_original_raw_three_rates
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact ORIGINAL raw three-rate consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact target consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "NATIVE_QCHART_FLOW_ODE_RECOVERY_EXACT_ORIGINAL_RAW_CONSUMER_PASS"
