import NativePAnnulusMiddleEntryFinal
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativePAnnulusMiddleEntryTarget,
    `NativePAnnulusMiddleEntryHelpers,`NativePAnnulusMiddleEntryCore,`NativePAnnulusMiddleEntryFinal]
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
  liftIO <| IO.println "PANNULUS_MIDDLE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryExamples
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets NativePBallMiddleNextTargets PAnnulusMiddleEntryTargets PAnnulusMiddleEntry
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The exact imported original raw terminal, not the conditional Core or
just the outer-face checkpoint. -/
theorem exact_original_middle_target_example :
    nativePAxialAnnulusReachMiddleTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePAxialAnnulusReachMiddleTarget_holds

/-- The separate no-H outer-sphere entry and whole prior annulus stay. -/
theorem exact_unconditional_outer_face_example :
    nativePAnnulusOuterFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePAnnulusOuterFaceTarget_holds

/-- Actual chart point consumer: same C/K/G/Phi and supplied legitimate rhoS,
with only the original literal coordinate-annulus membership conditions. -/
theorem actual_chart_annulus_to_middle_example
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (G : NativeGood C K hg hε hchart hlt)
    (ρs : ℝ) (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (hcut : ∀ z : Fin 5→ℝ, morseNorm 5 z≤ρs → 9/10≤CancelModel.ψp C.data.ρA C.data.ρB z)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (parameters C K hg hε hchart hlt).field)
    (y : Fin 5→ℝ) (hyA : ρs≤morseNorm 5 y) (hyB : morseNorm 5 y≤C.data.ρB)
    (hydefect : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    let k := parameters C K hg hε hchart hlt
    ∃ t : ℝ, 0≤t ∧
      Φ t ((D.chart p hp).χ y)∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∧
      g (Φ t ((D.chart p hp).χ y))=k.middle.lo₂ ∧
      ∀ s∈Icc 0 t,Φ s ((D.chart p hp).χ y)∈pAxialAnnulus C K ρs := by
  exact nativePAxialAnnulusReachMiddleTarget_holds D F hg hp hq hε hchart hlt C K G
    ρs hAs hsB hcut Φ hΦ _ ⟨y,⟨hyA,hyB,hydefect⟩,rfl⟩
end Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryExamples
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryExamples.exact_original_middle_target_example,
    `Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryExamples.exact_unconditional_outer_face_example,
    `Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryExamples.actual_chart_annulus_to_middle_example] do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad exact example {n}: {axs}"
    let some ci := env.find? n | throwError "Missing exact example {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden exact example {n}"
    liftIO <| IO.println s!"EXAMPLE_STD3_SAFETY\t{n}\t{axs}"
  liftIO <| IO.println "PANNULUS_MIDDLE_EXACT_ORIGINAL_RAW_AND_ACTUAL_CHART_CONSUMERS_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry.nativePAxialAnnulusReachMiddleTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry.nativePAxialAnnulusReachMiddleTarget_holds
#print Poincare4D.NativeRelativeCriticalSwap.NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget
#print axioms Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry.nativePAnnulusOuterFaceTarget_holds
