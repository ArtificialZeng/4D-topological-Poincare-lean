import HomologicalIncidenceMain
import MetricGlobalMain
import ActualIntersectionSignAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeTubeRoleSymmetry
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The FULL first source hit set for the two actual normal-sphere tubes. -/
def nativeHits {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) : Set CleanSphereArcs.SphereTwo :=
  {z | sliceMap O T a z∈range (sliceMap Q S b)}

/-- Genuine role exchange of every physical meeting, before any local/global
orientation or signed degree dictionary. It does not assert the global raw. -/
def nativeHitExchangeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s),
    ∃E : nativeHits O T Q S a b ≃ nativeHits Q S O T b a,
      (∀z,sliceMap Q S b (E z).val=sliceMap O T a z.val) ∧
      (∀z,sliceMap O T a (E.symm z).val=sliceMap Q S b z.val) ∧
      (Finite (nativeHits O T Q S a b) ↔ Finite (nativeHits Q S O T b a)) ∧
      ∀w : nativeHits O T Q S a b → ℤ,
        (∑ᶠ z : nativeHits O T Q S a b,w z)=
          ∑ᶠ z : nativeHits Q S O T b a,w (E.symm z)

/-- Exact global frontier: ONE genuine unit for role reversal before ALL
normal choices. Actual orientability is explicit; zero/unit/count success is
never an input. This target remains UNPROVED until an actual supplier exists. -/
def nativeTubeRoleSymmetryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (_hr : 0<r) (_hs : 0<s)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eS : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃u : ℤ,(u=1 ∨ u= -1) ∧ ∀a : NormalBall r,∀b : NormalBall s,
      tubeIncidenceDegree Q S eS (sliceMap O T a)=
        u*tubeIncidenceDegree O T eT (sliceMap Q S b)

#print axioms nativeHits
#print axioms nativeHitExchangeTarget
#print axioms nativeTubeRoleSymmetryTarget
end Poincare4D.ActualNativeTubeRoleSymmetry
