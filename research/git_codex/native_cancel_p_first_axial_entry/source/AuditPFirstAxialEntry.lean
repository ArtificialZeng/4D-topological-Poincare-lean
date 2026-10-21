import NativePFirstAxialEntry
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativePFirstAxialEntryTarget,`NativePFirstAxialEntryHelpers,`NativePFirstAxialEntry]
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
  liftIO <| IO.println "PFIRSTENTRY_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntryExamples
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePInnerAngularExitTargets NativePFirstAxialEntryTargets PFirstAxialEntry
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The exact original raw arbitrary-same-field-flow target, with no H. -/
theorem exact_target_example :
    nativePFirstAxialEntryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePFirstAxialEntryTarget_holds

/-- Actual origin finite entry and whole preceding closed-ball stay, preserving the SAME selected radius's cutoff
and angular controls. No nonzero, positive rate or exit premise is introduced. -/
theorem same_radius_origin_entry_and_stay_example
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
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z, IsMIntegralCurve (fun t=>Φ t z)
      (GoodCancelConsts.parameters C K hg hε hchart hlt).field) :
    ∃ ρs : ℝ, C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
      (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
      (∀ y∈pInnerAngularCoordinates C K ρs,
        PAngularControlTargets.pReversalWeight
          (GoodCancelConsts.parameters C K hg hε hchart hlt) y≤1/10) ∧
      ∃ t : ℝ, 0≤t ∧ Φ t ((D.chart p hp).χ 0)∈pAxialAnnulus C K ρs ∧
        ∀ s∈Icc 0 t, Φ s ((D.chart p hp).χ 0)∈pClosedBall C := by
  obtain ⟨ρs,hAs,hsB,hcut,hweight,hexit⟩ := nativePFirstAxialEntryTarget_holds
    D F hg hp hq hε hchart hlt C K G Φ hΦ
  refine ⟨ρs,hAs,hsB,hcut,hweight,hexit _ ?_⟩
  refine ⟨0,Or.inl ?_,rfl⟩
  rw [morseNorm_zero]
  linarith [(D.chart p hp).hr₀,C.data.left]
end Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntryExamples
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntryExamples.exact_target_example,
    `Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntryExamples.same_radius_origin_entry_and_stay_example] do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad exact example {n}: {axs}"
    let some ci := env.find? n | throwError "Missing exact example {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden exact example {n}"
    liftIO <| IO.println s!"EXAMPLE_STD3_SAFETY\t{n}\t{axs}"
  liftIO <| IO.println "PFIRSTENTRY_EXACT_RAW_TARGET_AND_SAME_RADIUS_ORIGIN_ENTRY_STAY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
#print Poincare4D.NativeRelativeCriticalSwap.NativePFirstAxialEntryTargets.nativePFirstAxialEntryTarget

set_option pp.fullNames true in
open DifferentialGeometry.Topology in
#check @Icc_subset_of_isClosed_of_step

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  if let some idx := env.getModuleIdxFor? `DifferentialGeometry.Topology.Icc_subset_of_isClosed_of_step then
    liftIO <| IO.println s!"EXISTING_CLOSED_STEP_MODULE\t{env.header.moduleNames[idx.toNat]!}"
