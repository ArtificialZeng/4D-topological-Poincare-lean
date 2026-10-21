import NativeMiddleNewFlowEscape
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeMiddleNewFlowEscapeTarget, `FlowCompactLyapunov, `NativeMiddleNewFlowDerivatives, `NativeMiddleNewFlowEscape]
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
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscape.nativeMiddleNewFlowEscapeTarget_proof then
          hasProof := true
  unless hasProof do throwError "Missing actual same-S middle finite-exit producer"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "NATIVE_MIDDLE_NEWFLOW_ESCAPE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_same_field_middle_exit :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt ⟨C,K⟩
    let M := k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁
    ∃Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀x, IsMIntegralCurve (fun t => Φ t x) k.field) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P) => Φ z.1 z.2) ∧
      ∀x∈M, ∃t : ℝ, 0≤t ∧ Φ t x∉M :=
  NativeMiddleNewFlowEscape.nativeMiddleNewFlowEscapeTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeAudit

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscape.nativeMiddleNewFlowEscapeTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeAudit.exact_raw_same_field_middle_exit
#check @Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeAudit.exact_raw_same_field_middle_exit
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowEscapeAudit.exact_raw_same_field_middle_exit
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw same-field middle-exit consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact target consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "NATIVE_MIDDLE_NEWFLOW_ESCAPE_EXACT_RAW_CONSUMER_PASS"
