import HomologicalIncidenceMain
import SphereCanonicalTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeIntegralDegree
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart ActualWhitneyMeetingEndpointSignComparison
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence
open ActualSphereHomologyOutwardComparison ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual ordinary integral H2 action on the SAME canonical class transported
through reduced/ordinary and coefficient isomorphisms. No degree/scalar/zero
outcome or new generator is an input. -/
def canonicalIntegralSphereDegreeTarget : Prop :=
  ∀h : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo),
    integralSingularHomologyMap 2 h integralCanonicalSphereClass=
      euclideanSphereDegree h • integralCanonicalSphereClass ∧
    (integralSingularHomologyMap 2 h integralCanonicalSphereClass=0 ↔
      euclideanSphereDegree h=0)

/-- The actual SAME whole normal collapse after SAME f, followed by a genuine
caller-supplied target homeomorphism. Its value is not defined from degree. -/
def tubeReadToTarget
    {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    [TopologicalSpace Y] {s : ℝ}
    (Q : Opens X) (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eY : OnePoint (NormalBall s)≃ₜY)
    (f : C(CleanSphereArcs.SphereTwo,X)) : C(CleanSphereArcs.SphereTwo,Y) :=
  ⟨eY ∘ collapsedSheetMap Q d f,eY.continuous.comp (collapsedSheetMap Q d f).continuous⟩

/-- Genuine native reduced-degree/ordinary-class dictionary, including an
ARBITRARY real target homeomorphism and true zero equivalence. Neither an
injectivity certificate nor desired vanishing/degree/basis/role is assumed. -/
def nativeTubeIntegralDegreeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s)≃ₜCleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)),
    integralSingularHomologyMap 2 (collapsedSphereMap Q d e f) integralCanonicalSphereClass=
      tubeIncidenceDegree Q d e f • integralCanonicalSphereClass ∧
    ∀ (Y : Type) [TopologicalSpace Y] (eY : OnePoint (NormalBall s)≃ₜY),
      (integralSingularHomologyMap 2 (tubeReadToTarget Q d eY f) integralCanonicalSphereClass=0 ↔
        tubeIncidenceDegree Q d e f=0)

#print axioms canonicalIntegralSphereDegreeTarget
#print axioms tubeReadToTarget
#print axioms nativeTubeIntegralDegreeTarget
end Poincare4D.ActualNativeTubeIntegralDegree
