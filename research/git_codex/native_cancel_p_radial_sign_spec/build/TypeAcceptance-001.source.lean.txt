import NativePRadialSignTarget
import Lean

/-! Type acceptance only: exact literal statement equality, NOT a proof of
nativePRadialSignTarget. The actual p-coordinate/radial derivative suppliers
are checked by name without rebuilding or replacing them. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PRadialSignTargets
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

example [T2Space P] : nativePRadialSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) =
(  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∃ ρs : ℝ, C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
      (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
      ∀ y : Fin 5→ℝ,
        (morseNorm 5 y≤ρs ∨
          (ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
            K.τ^2/4≤CancelModel.axialDefect C.e₁ y)) →
        PAngularControlTargets.pReversalWeight k y≤1/10 ∧
        NativePChartRadialDefect.radialDefectRate C.e₁ y
          (PChartFlowRates.actualPVelocity k y)≤0 ∧
        (NativePChartRadialDefect.radialDefectRate C.e₁ y
          (PChartFlowRates.actualPVelocity k y)=0 →
          NativePChartRadialDefect.radialDefect C.e₁ y=0)) := rfl

#check @PAngularControl.nativePAngularControlTarget_holds
#check @PChartFlowRates.coordinate_rate
#check @PChartFlowRates.radialDefect_rate
#check @NativePChartRadialDefect.radialDefectRate_zero
end Poincare4D.NativeRelativeCriticalSwap.PRadialSignTargets

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativePRadialSignTarget then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard target dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden target declaration {n}"
        count := count+1
  if count == 0 then throwError "Empty target module"
  liftIO <| IO.println s!"TARGET_DECLARATIONS_STD3_SAFETY\t{count}"
  liftIO <| IO.println "EXACT_TYPE_ACCEPTED_MAIN_RADIAL_SIGN_PROOF_OPEN"
