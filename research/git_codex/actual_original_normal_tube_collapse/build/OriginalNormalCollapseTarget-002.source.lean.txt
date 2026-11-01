import MetricGlobalMain
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Literal collapse along an open product chart; no continuity certificate is an input. -/
def openProductCollapse {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    (Q : Opens X) (e : Y×K ≃ₜ Q) (x : X) : OnePoint Y :=
  if hx : x∈Q then ((e.symm ⟨x,hx⟩).1 : OnePoint Y) else OnePoint.infty

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ}

/-- One global original map fixed BEFORE all normal values b. -/
def normalTubeCollapse (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) : X → OnePoint (NormalBall s) :=
  openProductCollapse Q S.toHomeomorph

/-- Actual finite-chart normal coordinate read. Only its germ ON Q is smooth;
no continuity at infinity or global OnePoint manifold structure is asserted. -/
def normalCollapseRead (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (x : X) : E2 :=
  (normalTubeCollapse Q S x).elim b.val Subtype.val

/-- Actual original geometric incidence map, before degree/signed-count comparison.
No vanishing, successful extension, frame or global collapse is supplied as input. -/
def originalNormalTubeCollapseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q),
    Continuous (normalTubeCollapse Q S) ∧
    (∀ w : NormalSphereProduct s,normalTubeCollapse Q S (S w).val=(w.1 : OnePoint (NormalBall s))) ∧
    (∀ x : X,normalTubeCollapse Q S x=OnePoint.infty ↔ x∉Q) ∧
    ∀ b : NormalBall s,
      (normalTubeCollapse Q S ⁻¹' {(b : OnePoint (NormalBall s))}=range (normalSlice Q S b)) ∧
      (∀ (x : X),x∈Q →
        normalCollapseRead Q S b =ᶠ[𝓝 x] ambientNormal Q S ∧
        ContMDiffAt JFour 𝓘(ℝ,E2) ∞ (normalCollapseRead Q S b) x ∧
        mfderiv JFour 𝓘(ℝ,E2) (normalCollapseRead Q S b) x=
          mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) x) ∧
      ∃ e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo,
        ∀ f : C(CleanSphereArcs.SphereTwo,X),
        ∃ (F : C(CleanSphereArcs.SphereTwo,OnePoint (NormalBall s)))
          (G : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo)),
          (∀ z,F z=normalTubeCollapse Q S (f z)) ∧
          (∀ z,G z=e (F z)) ∧
          G ⁻¹' {e (b : OnePoint (NormalBall s))}=
            {z | f z∈range (sliceMap Q S b)} ∧
          range f ∩ range (sliceMap Q S b)=
            f '' (G ⁻¹' {e (b : OnePoint (NormalBall s))})

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.originalNormalTubeCollapseTarget
