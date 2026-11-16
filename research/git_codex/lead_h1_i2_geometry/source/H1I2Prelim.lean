import H1I2Statements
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

theorem request_range_compact {X : Set (W U)} (A : ArcRequest X) :
    IsCompact (range A.path) := isCompact_range A.path.continuous

theorem request_inter_eq_endpoints {X : Set (W U)} (hX : IsClosed X) (A : ArcRequest X) :
    range A.path ∩ X = {A.source, A.target} := by
  ext w
  constructor
  · rintro ⟨⟨t, rfl⟩, hmem⟩
    by_cases ht0 : t = 0
    · simp [ht0, A.path.source]
    by_cases ht1 : t = 1
    · simp [ht1, A.path.target]
    exact False.elim (A.outside t ht0 ht1 hmem)
  · intro hw
    rcases hw with hw | hw
    · subst w
      exact ⟨⟨0, A.path.source⟩, hX.frontier_subset A.source_frontier⟩
    · have hw' : w = A.target := by simpa using hw
      subst w
      exact ⟨⟨1, A.path.target⟩, hX.frontier_subset A.target_frontier⟩

theorem invUpTo_two_iff (n : ℕ) (X : Set (W U)) :
    InvUpTo 2 n X ↔ Inv1 X ∧ Inv2 X := by simp [InvUpTo]

theorem networkGraph_closed {X : Set (W U)} (hX : IsClosed X) {j : ℕ}
    (A : Fin j → ArcRequest X) : IsClosed (networkGraph X A) := by
  exact hX.union (isClosed_iUnion_of_finite (fun i => (request_range_compact (A i)).isClosed))

theorem request_source_height {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) : N.ρ A.source = N.c := by
  have h := A.source_frontier
  rw [neat_frontier_eq N] at h
  exact h

theorem request_target_height {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) : N.ρ A.target = N.c := by
  have h := A.target_frontier
  rw [neat_frontier_eq N] at h
  exact h

/-- The off-level endpoint hypothesis of the available transversality supplier
is incompatible with the endpoints required here. -/
theorem no_offlevel_source {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) : ¬ N.ρ A.source ≠ N.c := by
  exact not_not.mpr (request_source_height N A)
end Poincare4D.H1.Handle.H1I2
