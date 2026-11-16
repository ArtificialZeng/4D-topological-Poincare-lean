import H1I2CoreTransfer
import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Attempt 3: isolate endpoint-incidence graph invariants after core transfer. -/
theorem componentTransferLeaf_holds : ComponentTransferLeaf U := by
  intro n X N hX j A S hdisj hreal hgraph O Res
  have hends : ∀ i, range (A i).path ∩ X = {(A i).source, (A i).target} :=
    fun i => request_inter_eq_endpoints hX (A i)
  have hcoreEnds : ∀ i, (S i).core '' attachArc (S i).placement (S i).k =
      {(A i).source, (A i).target} := fun i => (hreal i).2.2.2
  have hclosedCore : IsClosed (X ∪ ⋃ i, (S i).disk) :=
    hX.union (compact_coresR2 S).isClosed
  have hnoncompact : Inv1 (X ∪ ⋃ i, (S i).disk) := by
    have hold := ((invUpTo_two_iff n (networkGraph X A)).mp hgraph).1
    exact?
  have hcomponents : Inv2 (X ∪ ⋃ i, (S i).disk) := by
    have hold := ((invUpTo_two_iff n (networkGraph X A)).mp hgraph).2
    exact?
  exact invUpTo_two_core_to_tail n S O Res
    ((invUpTo_two_iff n _).mpr ⟨hnoncompact, hcomponents⟩)
end Poincare4D.H1.Handle.H1I2
