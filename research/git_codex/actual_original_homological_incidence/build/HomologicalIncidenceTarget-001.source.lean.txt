import OriginalBandParallelMain
import DifferentialGeometry.Topology.LocalDegree.SphereDegree
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Group.Int.Units

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalHomologicalIncidence
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualOriginalNormalTubeCollapse ActualOriginalParallelCollapseHomotopy
open ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {s : ℝ}
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual reduced-singular-H2 coefficient of the SAME geometric collapse map.
No native determinant, labelled sign, local sum or desired integer occurs in this definition. -/
def tubeIncidenceDegree (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) : ℤ :=
  euclideanSphereDegree (collapsedSphereMap Q S e f)

/-- True intrinsic degree and actual geometric consequences. It neither assumes
nor asserts the original normalized incidence vanishes, and contains no local-sign formula. -/
def homologicalIncidenceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    (∀ f : C(CleanSphereArcs.SphereTwo,X),
      reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (collapsedSphereMap Q S e f)) 2 (euclideanSphereTopGenerator 2)=
        tubeIncidenceDegree Q S e f • euclideanSphereTopGenerator 2 ∧
      (∀ b : NormalBall s,Disjoint (range f) (range (sliceMap Q S b)) →
        tubeIncidenceDegree Q S e f=0) ∧
      (tubeIncidenceDegree Q S e f≠0 →
        ∀ b : NormalBall s,∃ z,f z∈range (sliceMap Q S b))) ∧
    (∀ e' : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo,
      ∃ u : ℤ,(u=1 ∨ u = -1) ∧
        (∀ f : C(CleanSphereArcs.SphereTwo,X),
          tubeIncidenceDegree Q S e' f=u*tubeIncidenceDegree Q S e f) ∧
        ∀ f : C(CleanSphereArcs.SphereTwo,X),
          tubeIncidenceDegree Q S e' f=0 ↔ tubeIncidenceDegree Q S e f=0) ∧
    ∀ (r : ℝ) (O : Opens X)
      (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
      (v₀ v₁ : NormalBall r),
      tubeIncidenceDegree Q S e (nativeTubeSphere O T v₀)=
        tubeIncidenceDegree Q S e (nativeTubeSphere O T v₁)

end Poincare4D.ActualOriginalHomologicalIncidence
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.homologicalIncidenceTarget
