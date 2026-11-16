import H1I2NetRouting
import H1I2NetSupports
import H1I2NetFrontier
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

/-- Relative finite path general position, including cutting at the neat
frontier. It normalizes a GIVEN finite path family; it does not select branches
and has no Inv1, I2, end-injectivity, depth-margin or realization hypothesis. -/
def DisjointPaths (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (ι : Type) [Finite ι] (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i)),
      (∀ i, p i ∈ X ∧ q i ∈ X) →
      (∀ i t, γ i t ∈ B ∩ sideSet U (s i)) →
      ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i k => Disjoint (range (A i).path) (range (A k).path)) ∧
        (∀ i, range (A i).path ⊆ B) ∧
        ∀ i, JoinedIn (networkGraph X A ∩ sideSet U (s i)) (p i) (q i)

/-- Support separation is derived AFTER path-image separation. -/
theorem requests_disjoint_supports {X : Set (W U)} {j : ℕ} (A : Fin j → ArcRequest X)
    (B : Set (W U)) (hB : IsOpen B)
    (hd : Pairwise (fun i k => Disjoint (range (A i).path) (range (A k).path)))
    (hAB : ∀ i, range (A i).path ⊆ B) :
    ∃ A' : Fin j → ArcRequest X, networkGraph X A' = networkGraph X A ∧
      Pairwise (fun i k => Disjoint (A' i).support (A' k).support) ∧
      ∀ i, (A' i).support ⊆ B := by
  obtain ⟨O,hO,hAO,hOB,hdisj⟩ := disjoint_compact_open_supports
    (fun i => range (A i).path) (fun i => request_range_compact (A i)) hd B hB hAB
  let A' : Fin j → ArcRequest X := fun i => { A i with
    support := O i, open_support := hO i, in_support := hAO i }
  exact ⟨A',rfl,hdisj,hOB⟩
end Poincare4D.H1.Handle.H1I2
