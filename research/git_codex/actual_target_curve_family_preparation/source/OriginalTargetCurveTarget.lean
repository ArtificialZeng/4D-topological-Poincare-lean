import TargetCurveFamilyTarget
import ProtectedMixedRegion
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualTargetCurveFamilyPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Original protected generic disk, same collar/F/N. Only its original frontier
avoids the fixed target curves; the replacement's WHOLE disk avoids them. -/
def originalProtectedTargetCurveAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S₂ a b)
    (C₀ : WholeCollar O T Q S₂ a b A) (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk C₀ F N) (κ : Type) [Fintype κ] (γ : κ → ℝ → X),
    (∀ i, ContMDiff (𝓘(ℝ,ℝ)) JFour ∞ (γ i)) →
    (∀ i z, z∈planeCoordinates⁻¹'frontier lens →
      ∀ t∈Icc (0:ℝ) 1, B.beta z≠γ i t) →
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk C₀ F N),
      IsOpen V ∧ (planeCoordinates⁻¹'frontier lens)⊆V ∧
      V⊆planeCoordinates⁻¹'interior B.K ∧
      V⊆planeCoordinates⁻¹'interior Bnew.K ∧ EqOn Bnew.beta B.beta V ∧
      RelativeReplacement B.beta Bnew.beta ((planeCoordinates⁻¹'interior lens)\closure V) ∧
      ∀ i z, z∈planeCoordinates⁻¹'lens → ∀ t∈Icc (0:ℝ) 1, Bnew.beta z≠γ i t

end Poincare4D.ActualTargetCurveFamilyPreparation
