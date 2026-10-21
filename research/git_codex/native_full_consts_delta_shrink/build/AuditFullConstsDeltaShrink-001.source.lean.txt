import NativeFullConstsDeltaShrink
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeFullConstsDeltaShrink]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[idx.toNat]! then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard transitive axioms: {n}: {axs}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count==0 then throwError "No owned declarations audited"
  liftIO <| IO.println s!"MODULE\tNativeFullConstsDeltaShrink\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "FULL_CONSTS_DELTA_SHRINK_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrinkAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFullCancelConstsTargets CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Independent exact raw constructor check: only the original SAME B and
K plus a positive smaller δ are inputs. No new cone is assumed. -/
theorem exactRawDeltaShrinkConstruction
    {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
    {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
    (B : AxisData D F hp hq) (σ ε : ℝ) (K : NativeFullCancelConsts B σ ε)
    (δnew : ℝ) (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) :
    ∃ Knew : NativeFullCancelConsts B σ ε,
      Knew.δ=δnew ∧ Knew.δ'=K.δ' ∧ Knew.τ=K.τ :=
  ⟨FullConstsDeltaShrink.shrink K δnew hδnew hδnew_le,rfl,rfl,rfl⟩

end Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrinkAudit
#check @Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrink.shrink
#check @Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrink.exists_shrink
#print axioms Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrink.exists_shrink
#print axioms Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrinkAudit.exactRawDeltaShrinkConstruction

open Lean Elab Command in
run_cmd do
  let n := `Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrinkAudit.exactRawDeltaShrinkConstruction
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw shrink constructor"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw shrink constructor"
  let axs ← collectAxioms n
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axs.all allowed.contains do throwError "Nonstandard exact raw shrink axioms: {axs}"
  liftIO <| IO.println "FULL_CONSTS_DELTA_SHRINK_EXACT_RAW_CONSTRUCTION_PASS"
