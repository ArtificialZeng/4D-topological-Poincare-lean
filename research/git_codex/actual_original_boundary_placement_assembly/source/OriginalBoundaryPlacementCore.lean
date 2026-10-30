import OriginalBoundaryPlacementTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundaryPlacementAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement ActualSupportedSourceCoreControl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X] in
/-- The actual cap circle belongs to the literal original core, hence to its
SAME already selected SDR union. No realization-cut domain is guessed. -/
theorem capCircle_subset_of_core (cap g : ℂ → X) {C : Set ℂ} {O : Set X}
    (hCore : originalCore cap g disk C ⊆ O) : cap '' sphere (0:ℂ) 1 ⊆ O := by
  rintro q ⟨z,hz,rfl⟩
  apply hCore
  change cap z ∈ cap '' disk ∪ g '' C
  exact Or.inl ⟨z,sphere_subset_closedBall hz,rfl⟩

/-- All openness/containment premises are projections of the original SDR in
the original application. The caller's SAME S and SAME isolation R are inputs. -/
theorem placementFromCore (hPlace : markedBoundaryPlacementTarget)
    (cap g : ℂ → X) {C : Set ℂ} {O : Set X}
    (hOpen : IsOpen O) (hCore : originalCore cap g disk C ⊆ O)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) :
    Nonempty (PlacedMarkedBoundary cap g C c β a S R O) :=
  hPlace X cap g C c β a S R O hOpen (capCircle_subset_of_core cap g hCore)

end Poincare4D.ActualOriginalBoundaryPlacementAssembly
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.capCircle_subset_of_core
#print axioms Poincare4D.ActualOriginalBoundaryPlacementAssembly.placementFromCore
