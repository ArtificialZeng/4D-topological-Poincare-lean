import NativeCancelMiddleTube
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTubeAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelMiddleTube
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

example {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (hk : (D.chart q hq).k=1)
    {A B lo hi L H c₂ δ' ν σ : ℝ} (hν : 0<ν) (hc₂ : c₂=g q-ν)
    (hσ : σ=1 ∨ σ=-1) (_hδ : 0<δ') (_hLH : L≤H)
    (hlo : lo<L) (hhi : H<hi) (hrad : 2*δ'^2+2*ν<D.rm q hq^2)
    (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂)
    (hslab : IsCompact (g ⁻¹' Icc A B)) (hAL : A≤L) (hHB : H≤B) :
    IsCompact (closedFlowTube F hq hk L H c₂ δ' ν σ) ∧
    closedFlowTube F hq hk L H c₂ δ' ν σ ⊆ orientedTube F hq hk lo hi c₂ σ ∧
    (∀ x∈closedFlowTube F hq hk L H c₂ δ' ν σ, nativeModel.IsInteriorPoint x) ∧
    Disjoint (closedFlowTube F hq hk L H c₂ δ' ν σ)
      (range (bottom (U:Set P)) ∪ range (top (U:Set P))) := by
  exact ⟨isCompact_closedFlowTube F hq hg hk hslab hAL hHB hrad,
    closedFlowTube_subset_orientedTube F hq hg hk hν hc₂ hσ hlo hhi hrad hreg,
    fun _ hx => closedFlowTube_interior F hq hk hlo hhi hrad hx,
    closedFlowTube_disjoint_ends F hq hk hlo hhi hrad⟩
end Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTubeAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelMiddleTube]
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
#check @Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube.isCompact_closedFlowTube
#check @Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube.closedFlowTube_subset_orientedTube
#check @Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube.closedFlowTube_interior
#check @Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube.closedFlowTube_disjoint_ends
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelMiddleTube.closedFlowTube_subset_orientedTube
