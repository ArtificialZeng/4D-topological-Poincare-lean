import RelativeMarkedFaceTarget
import SingleCrossingTrace

/-!
# CL-ACTUAL-RELATIVE-MARKED-TRACE: CP3 (source-side confinement)

Proves `cutCellDomeTarget` of `RelativeMarkedFaceTarget` (frozen at `8db01e054`). The actual cut cell is
`closedHandle (F.interior.D p) ∘ interiorParameters`, so it lies in the old closed handle (`cellMap_mem_old`), and
hence in the SAME-chart dome (`closedHandle_subset_dome`, `89b3833f0`). The two named open types of that target are
deliberately NOT proved here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.RelativeMarkedTrace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ProperCobordism NativeComparisonTransport SingleCrossingThickOverlap
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- **CP3 (source-side confinement).** -/
theorem cutCellDomeTarget_holds :
    cutCellDomeTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro F c ε T p q
  have hold : T.cellMap (.inl p) q ∈ range (closedHandle (F.interior.D p.val)) := T.cellMap_mem_old (.inl p) q
  exact ⟨closedHandle_subset_dome (F.interior.D p.val) hold, hold⟩

end Poincare4D.RelativeMarkedTrace

#print axioms Poincare4D.RelativeMarkedTrace.cutCellDomeTarget_holds
