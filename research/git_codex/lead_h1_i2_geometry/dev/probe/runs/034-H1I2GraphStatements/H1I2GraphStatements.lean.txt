import H1I2Statements

/-! Frozen I2 substatements. Definitions only; no assertion of leaf existence. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The remaining topological subproblem: replace disjoint path images by
same-endpoint, same-placement smooth core disks without changing the I2 invariants. -/
def GraphReplacementLeaf (U : Opens P) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (j : ℕ) (A : Fin j → ArcRequest X) (S : Fin j → HandleSiteR2 X N .attach),
      Pairwise (fun i i' => Disjoint (A i).support (A i').support) →
      (∀ i, Realizes (A i) (S i)) → InvUpTo 2 n (networkGraph X A) →
      InvUpTo 2 n (X ∪ ⋃ i, (S i).disk)
end Poincare4D.H1.Handle.H1I2
