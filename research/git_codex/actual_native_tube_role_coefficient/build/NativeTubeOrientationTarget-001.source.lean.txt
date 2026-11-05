import NativeTubeRoleThomTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation ActualSphereHomologyOutwardComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

/-- The actual computed tube correction. All four factors retain their real
native normal/source/ambient charts; no factor is fixed by a favourable choice. -/
def nativeTubeOutwardCorrection {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {s : ℝ} (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) : ℤ :=
  nativeOrientationCorrection oX (normalSlice Q S b v) *
    integerSign (normalBallMatrix b).det * integerSign (tubeAmbientMatrix Q S b v).det *
    outwardChartSign (sourceSphere v) (sourceSphere v)
      (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere v))

/-- Precise remaining orientation constancy leaf. It concerns the actual
computed correction on the whole connected tube, not only two chosen endpoints.
The ambient orientation and actual tube are the only inputs. -/
def nativeTubeOutwardOrientationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (s : ℝ) (_hs : 0 < s) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q),
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ∀ (b : NormalBall s) (v : CellBoundary 3), nativeTubeOutwardCorrection oX Q S b v = δ

#print axioms nativeTubeOutwardCorrection
#print axioms nativeTubeOutwardOrientationTarget
end Poincare4D.ActualNativeTubeRoleCoefficient
