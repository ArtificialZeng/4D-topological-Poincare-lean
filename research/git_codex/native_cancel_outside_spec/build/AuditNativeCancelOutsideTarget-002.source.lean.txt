import NativeCancelOutsideTarget
import Lean

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeCancelOutsideTargets CanonicalCancelConsts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε)

example : (canonicalFieldParameters D F hp hq hg hε hchart hlt C).middle =
    C.middleParameters hg hε hchart hlt := rfl
example : let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    k.field = (fun x => D.V x+
      (D.chart p hp).push (CancelModel.pPerturbationField k.mprime C.consts.δ C.consts.τ k.ρA k.ρB C.cone.e₁) x+
      (D.chart q hq).push (CancelModel.qPerturbationField (D.chart q hq).hk C.cone.data.hkq
        C.consts.δ C.consts.τ C.cone.σ k.mprime k.uA k.uB) x+
      (C.middleParameters hg hε hchart hlt).localizedMiddle x) := rfl
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelOutsideTarget]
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
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  if count==0 then throwError "Empty owned declaration audit"
  liftIO <| IO.println s!"ALL_OWNED_COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets.nativeCancelOutsideTarget
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets.canonicalFieldParameters
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets.nativeCancelOutsideTarget
