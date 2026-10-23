import TargetCurveFamilyMain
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

theorem actual_target_curve_family_preparation :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (γ : κ → ℝ → X) (d : ℂ → X),
    (∀ i, ContMDiff (𝓘(ℝ,ℝ)) JFour ∞ (γ i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S → IsOpen U →
    IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i z, z∈C → ∀ t∈Icc (0:ℝ) 1, d z=γ i t → z∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i z, z∈C → ∀ t∈Icc (0:ℝ) 1, β z≠γ i t :=
  targetCurveFamilyPreparationTarget_holds

theorem actual_whole_source_target_curve_preparation :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (γ : κ → ℝ → X) (d : ℂ → X),
    (∀ i, ContMDiff (𝓘(ℝ,ℝ)) JFour ∞ (γ i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S U A : Set ℂ), IsCompact S → IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i z, z∈S → z∉U → ∀ t∈Icc (0:ℝ) 1, d z≠γ i t) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i z, z∈S → ∀ t∈Icc (0:ℝ) 1, β z≠γ i t :=
  wholeSourceTargetCurvePreparationTarget_holds

theorem actual_original_protected_target_curve_avoidance :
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
      ∀ i z, z∈planeCoordinates⁻¹'lens → ∀ t∈Icc (0:ℝ) 1, Bnew.beta z≠γ i t :=
  originalProtectedTargetCurveAvoidanceTarget_holds

end Poincare4D.ActualTargetCurveFamilyPreparation
