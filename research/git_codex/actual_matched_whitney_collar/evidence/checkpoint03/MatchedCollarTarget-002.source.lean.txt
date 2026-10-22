import TubeMapInterpolation
import CornerEdgeRibbons
import WholeCollarInsertion

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality WholeWhitneyCollar
open SmoothSignedWhitneyBoundaries CleanSphereArcs ActualWhitneyCircle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Raw SAME original C4 networks and tubes; all joined maps, corner germs,
rank and collar data are outputs. This does not strengthen the old generic
target for an arbitrary weaker SmoothCleanArcPair. -/
def actualMatchedCollarTarget : Prop :=
  ∀ {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d),
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∀ (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b),
      A.arcs.leftExtension=L.network.extension i →
      A.arcs.rightExtension=R.network.extension j →
      Nonempty (WholeCollar O T Q S a b A)

/-- Complete original continuous filling with exact old source comparison
and equality to the newly PRODUCED collar on an actual OPEN neighborhood
of the COMPLETE frozen lens frontier. No supplied successful collar. -/
def actualMatchedFillingTarget : Prop :=
  ∀ {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d),
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∀ (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b),
      A.arcs.leftExtension=L.network.extension i →
      A.arcs.rightExtension=R.network.extension j →
      ∀ D : C(ClosedDisk,X),
      (∀ z : Circle,D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
      ∃ (C : WholeCollar O T Q S a b A) (E : Lens≃ₜClosedDisk),
        BoundaryComparison E ∧ ∃ F : C(Lens,X),
          (∀ t : unitInterval,F (lensDiam t)=A.arcs.leftExtension t) ∧
          (∀ t : unitInterval,F (lensUpper t)=A.arcs.rightExtension t) ∧
          ∃ N : Set WholeWhitneyCollar.Plane,IsOpen N ∧ frontier lens⊆N ∧ N⊆C.neighborhood ∧
            ∀ z : Lens,z.val∈N → F z=C.map z.val

end Poincare4D.ActualMatchedWhitneyCollar
