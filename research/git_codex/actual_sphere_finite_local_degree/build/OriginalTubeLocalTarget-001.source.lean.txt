import SphereFiniteLocalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualWhitneyMeetingEndpointSignComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {s : ℝ}
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (e : OnePoint (NormalBall s) ≃ₜ Sphere) (f : C(Sphere,X)) (b : NormalBall s)

/-- Exact complete source-fibre equivalence; it does not reselect any point or source parameter. -/
def tubeSphereFibreEquiv :
    sphereFibre (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s))) ≃
      {z | f z∈range (sliceMap Q S b)} :=
  Set.equivOfEq (collapsedSphereMap_fibre Q S e f b)

theorem tubeSphereFibreFinite (hf : {z | f z∈range (sliceMap Q S b)}.Finite) :
    (sphereFibre (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s)))).Finite := by
  simpa only [sphereFibre,collapsedSphereMap_fibre] using hf

/-- The actual canonical local homology index at the SAME original sphere source point. -/
def actualTubeSourceIndex (hf : {z | f z∈range (sliceMap Q S b)}.Finite)
    (p : {z | f z∈range (sliceMap Q S b)}) : ℤ :=
  actualSphereLocalIndex (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s)))
    (tubeSphereFibreFinite Q S e f b hf) ((tubeSphereFibreEquiv Q S e f b).symm p)

/-- Real original-tube application. Actual complete source-finiteness is explicit;
no successful local index, sign formula or degree/vanishing is input. -/
def originalTubeFiniteLocalDegreeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ Sphere) (f : C(Sphere,X)) (b : NormalBall s)
    (hf : {z | f z∈range (sliceMap Q S b)}.Finite),
    (∀ p : {z | f z∈range (sliceMap Q S b)},
      ((tubeSphereFibreEquiv Q S e f b).symm p).val=p.val) ∧
    tubeIncidenceDegree Q S e f=
      ∑ᶠ p : {z | f z∈range (sliceMap Q S b)},actualTubeSourceIndex Q S e f b hf p

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.originalTubeFiniteLocalDegreeTarget
