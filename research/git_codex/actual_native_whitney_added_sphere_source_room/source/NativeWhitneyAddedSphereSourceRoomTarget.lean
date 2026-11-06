import NativeWhitneyMarkedSphereChartTarget
import NativeWhitneyTwistSphereReadRetainedTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyMarkedSphereChart (markedSphereComplexChart)
open ActualImmersionSelfPairs (tangentTransport)

/-- The actual inverse sphere chart, centered at the literal original source. -/
def addedSphereSourceParam (s : CellBoundary 3) (z : ℂ) : CellBoundary 3 :=
  let e := markedSphereComplexChart s
  e.symm (e s + z)

def addedSphereBranch {X : Type} (S : CellBoundary 3 → X) (s : CellBoundary 3) : ℂ → X :=
  S ∘ addedSphereSourceParam s

/-- No artificial sphere branch: the genuine chart inverse gives a globally
smooth complex branch, with the original tangent plane and a physical room
excluding the image of the entire original source remainder. -/
structure AddedSphereSourceRoom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (s : CellBoundary 3) (q : X) (hSq : S s = q)
    (r : ℝ) (V : Set X) where
  chart_target : (markedSphereComplexChart s).target = univ
  source_center : addedSphereSourceParam s 0 = s
  source_smooth : ContMDiff IPlane SphereModel ∞ (addedSphereSourceParam s)
  source_in_chart : ∀ z, addedSphereSourceParam s z ∈ (markedSphereComplexChart s).source
  source_chart_read : ∀ z,
    markedSphereComplexChart s (addedSphereSourceParam s z) = markedSphereComplexChart s s + z
  source_injective : Injective (addedSphereSourceParam s)
  open_foot : IsOpen (addedSphereSourceParam s '' ball (0 : ℂ) r)
  closed_foot : IsCompact (addedSphereSourceParam s '' closedBall (0 : ℂ) r)
  branch_smooth : ContMDiff IPlane JFour ∞ (addedSphereBranch S s)
  branch_center : addedSphereBranch S s 0 = q
  branch_rank : Injective (mfderiv IPlane JFour (addedSphereBranch S s) 0)
  branch_range : ((tangentTransport branch_center).toContinuousLinearMap.comp
      (mfderiv IPlane JFour (addedSphereBranch S s) 0)).range =
    ((tangentTransport hSq).toContinuousLinearMap.comp (mfderiv SphereModel JFour S s)).range
  room : Set X
  room_open : IsOpen room
  room_center : q ∈ room
  room_subset : room ⊆ V
  room_remainder : Disjoint room (S '' (addedSphereSourceParam s '' ball (0 : ℂ) r)ᶜ)
  room_source_exhaustive : ∀ p, S p ∈ room → ∃ z ∈ ball (0 : ℂ) r, addedSphereSourceParam s z = p

def nativeWhitneyAddedSphereSourceRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (s : CellBoundary 3) (q : X) (hSq : S s = q)
    (r : ℝ) (V : Set X),
    ContMDiff SphereModel JFour ∞ S → Injective (mfderiv SphereModel JFour S s) →
    (∀ p, S p = q → p = s) → 0 < r → IsOpen V → q ∈ V →
    Nonempty (AddedSphereSourceRoom S s q hSq r V)

end Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
#print axioms Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom.nativeWhitneyAddedSphereSourceRoomTarget
