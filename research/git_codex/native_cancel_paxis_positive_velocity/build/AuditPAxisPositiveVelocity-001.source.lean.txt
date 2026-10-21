import NativePAxisPositiveVelocity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativePAxisPositiveVelocityTarget,`NativePAxisPositiveVelocity]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut total := 0
  for moduleName in owned do
    let mut count := 0
    for (n,ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == moduleName then
          let axs ← collectAxioms n
          unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Forbidden owned declaration {n}"
          count := count+1
          liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    if count == 0 then throwError "Empty owned module {moduleName}"
    total := total+count
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "PAXIS_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocityExamples
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The literal original frozen target, not a weakened special case. -/
theorem exact_target_example :
    NativePAxisPositiveVelocityTargets.nativePAxisPositiveVelocityTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  PAxisPositiveVelocity.nativePAxisPositiveVelocityTarget_holds

/-- The true original-model origin is retained. No nonzero or zero-Z premise. -/
theorem origin_velocity_positive
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (G : NativeGood C K hg hε hchart hlt) :
    0<CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity
      (GoodCancelConsts.parameters C K hg hε hchart hlt) 0) := by
  apply PAxisPositiveVelocity.nativePAxisPositiveVelocityTarget_holds
    D F hg hp hq hε hchart hlt C K G 0
  · rw [morseNorm_zero]
    exact (Real.sqrt_nonneg (2*C.data.γ)).trans C.data.base_bounds.2
  · simp [NativePChartRadialDefect.radialDefect,morseNorm_zero,CancelModel.axial_zero]
end Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocityExamples
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocityExamples.exact_target_example,
    `Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocityExamples.origin_velocity_positive] do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad exact example {n}: {axs}"
    let some ci := env.find? n | throwError "Missing exact example {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden exact example {n}"
    liftIO <| IO.println s!"EXAMPLE_STD3_SAFETY\t{n}\t{axs}"
  liftIO <| IO.println "PAXIS_EXACT_TARGET_AND_ORIGIN_EXAMPLES_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity.axis_of_radialDefect_zero
#check @Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity.axial_velocity_positive_of_axis
#print axioms Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity.nativePAxisPositiveVelocityTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocityExamples.origin_velocity_positive
#print Poincare4D.NativeRelativeCriticalSwap.NativePAxisPositiveVelocityTargets.nativePAxisPositiveVelocityTarget
