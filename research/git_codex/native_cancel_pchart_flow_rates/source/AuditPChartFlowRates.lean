import NativePChartFlowRates
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativePChartFlowRatesTarget, `NativePChartFlowRates]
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
        if n == `Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates.pChartFlowRatesTarget_holds then
          hasProof := true
  unless hasProof do throwError "Missing actual same-field p-chart rates theorem"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "NATIVE_PCHART_FLOW_RATES_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.PChartFlowRatesAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_same_field_pchart_rates :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalCancelConsts.CanonicalFullCancelConsts D F hp hq ε)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := NativeCancelOutsideTargets.canonicalFieldParameters D F hp hq hg hε hchart hlt C
    (∀z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
      Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} →
      let y : ℝ→Fin 5→ℝ := fun t=>(D.chart p hp).χ.symm (Φ t x)
      HasDerivAt y (PChartFlowRates.actualPVelocity k (y s)) s ∧
      HasDerivAt (fun t=>morseNorm 5 (y t)^2-CancelModel.axial k.e₁ (y t)*morseNorm 5 (y t))
        (2*CancelModel.dot (y s) (PChartFlowRates.actualPVelocity k (y s))-
          CancelModel.axial k.e₁ (PChartFlowRates.actualPVelocity k (y s))*morseNorm 5 (y s)-
          CancelModel.axial k.e₁ (y s)*CancelModel.dot (y s) (PChartFlowRates.actualPVelocity k (y s))/
            morseNorm 5 (y s)) s :=
  PChartFlowRates.pChartFlowRatesTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PChartFlowRatesAudit

#print axioms Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates.coordinate_rate
#print axioms Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates.radialDefect_rate_at_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates.pChartFlowRatesTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.PChartFlowRatesAudit.exact_raw_same_field_pchart_rates
#check @Poincare4D.NativeRelativeCriticalSwap.PChartFlowRatesAudit.exact_raw_same_field_pchart_rates
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.PChartFlowRatesAudit.exact_raw_same_field_pchart_rates
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw same-field p-chart rates consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact target consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "NATIVE_PCHART_FLOW_RATES_EXACT_RAW_CONSUMER_PASS"
