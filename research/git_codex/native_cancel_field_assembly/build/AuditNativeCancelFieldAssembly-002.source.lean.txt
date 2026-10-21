import NativeCancelFieldAssembly
import Lean

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssemblyAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)} {D : GradientLikeStrip fiveModel g a b {p,q}}
  {F : RelativeGradientFlow D} {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
variable (k : NativeCancelFieldAssembly.Parameters D F hp hq)
-- The exact same field is the literal canonical pushes plus actual middle.
example : k.field = (fun x => D.V x+
    (D.chart p hp).push (CancelModel.pPerturbationField k.mprime k.middle.δ k.τ k.ρA k.ρB k.e₁) x+
    (D.chart q hq).push (CancelModel.qPerturbationField (D.chart q hq).hk k.middle.hkq
      k.middle.δ k.τ k.middle.σ k.mprime k.uA k.uB) x+k.middle.localizedMiddle x) := rfl
-- Smoothness and support require no compact slab.
example : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
    (fun x => (⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
  k.contMDiff_field
example : Function.support (fun x => k.field x-D.V x) ⊆ k.carrier := k.support_modification_subset
example : Function.support k.field ⊆ tsupport D.V ∪ k.carrier := k.support_field_subset
example (hslab : IsCompact (g ⁻¹' Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2))) :
    IsCompact (tsupport k.field) := k.isCompact_tsupport_field hslab
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssemblyAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelFieldAssembly]
  let moduleNames := env.header.moduleNames
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count==0 then throwError "Empty owned declaration audit"
  liftIO <| IO.println s!"ALL_OWNED_COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.mk
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.contMDiff_field
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.isCompact_tsupport_field
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_p
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_q
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_p_of_sq_lt
#check @Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_q_of_sq_lt
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_p
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.Parameters.pullback_field_q
