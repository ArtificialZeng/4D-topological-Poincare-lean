import NativeCancellationBufferEntry
import Lean

/-! Exact raw-input consumer check for the separate level-transition theorem.
The derivative/cone target is intentionally not imported or assumed. -/
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntryAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

example {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) :
    let γ := ((D.chart p hp).r₀^2/2+ε)/2
    let ν := ((D.chart q hq).r₀^2/2+ε)/2
    let c₁ := g p+γ
    let c₂ := g q-ν
    let η := min (γ-(D.chart p hp).r₀^2/2) (ν-(D.chart q hq).r₀^2/2)/2
    0<ν ∧ 0<γ ∧
    (c₁-η<c₁ ∧ c₁<c₂ ∧ c₂<c₂+η) ∧ c₁∈Ioo a b ∧ c₂∈Ioo a b ∧
    (g ⁻¹' Ioo (c₁-η) (c₂+η) ⊆ F.regularFlowDomain c₂) ∧
    (D.chart p hp).k=0 ∧ (D.chart q hq).k=1 ∧
    ∃ u₀ y₀ : Fin 5→ℝ,
      morseNorm 5 u₀<D.rm q hq ∧ posPart (D.chart q hq).hk u₀=0 ∧
      morseNorm 5 u₀^2=2*ν ∧ morseNorm 5 y₀<D.rm p hp ∧
      morseNorm 5 y₀^2=2*γ ∧
      F.flow (c₂-c₁) ((D.chart q hq).χ u₀)=(D.chart p hp).χ y₀ := by
  obtain ⟨_, hγ, hν, hcuts, hc₁, hc₂, hdom, hkp, hk, i, y₀,
    hu, huv, husq, hy, hysq, heq, _⟩ :=
    CancellationBufferEntry.exists_native_buffer_level_entry D F hg hp hq hε hgood hchart hlt
  exact ⟨hν, hγ, hcuts, hc₁, hc₂, hdom, hkp, hk,
    NativeBridgeArmGeometry.armPt (D.chart q hq) hk _ i, y₀,
    hu, huv, husq, hy, hysq, heq⟩
end Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntryAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancellationBufferEntry]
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
#check @Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntry.exists_native_buffer_level_entry
#print axioms Poincare4D.NativeRelativeCriticalSwap.CancellationBufferEntry.exists_native_buffer_level_entry
