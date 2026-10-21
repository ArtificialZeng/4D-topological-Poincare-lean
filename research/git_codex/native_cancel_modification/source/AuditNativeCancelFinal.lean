import NativeCancelFromBottom
import NativeReachBottomAssembly
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelFinalAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeCancelModificationTargets
/-- Literal raw consumer: the only extra input is the named raw bottom-reach Prop. -/
theorem exact_raw_single_bottom_consumer [T2Space P]
    (HB : nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
        ∀ x, g' x∈Ioo a b → ¬ IsCriticalPointAt fiveModel g' x :=
  NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom HB
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelFinalAudit
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelReachTop.nativeReachTopTarget_of_bottom
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelFinalAudit.exact_raw_single_bottom_consumer
#print Poincare4D.NativeRelativeCriticalSwap.NativeCancelFinalAudit.exact_raw_single_bottom_consumer

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeCancelTopTools,`NativeCancelReachTop,
    `NativeCancelFromBottom,`NativeReachBottomLeaves,`NativeReachBottomAssembly]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "Empty owned module {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  let exactName := `Poincare4D.NativeRelativeCriticalSwap.NativeCancelFinalAudit.exact_raw_single_bottom_consumer
  let some ci := env.find? exactName | throwError "Missing exact raw consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env exactName).isSome then
    throwError "Invalid raw consumer"
  let axs ←collectAxioms exactName
  unless axs.all allowed.contains do throwError "Invalid raw consumer axioms {axs}"
  liftIO <| IO.println s!"ALL_NEW_TOP_DAG_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_SINGLE_BOTTOM_CONSUMER_PASS"
