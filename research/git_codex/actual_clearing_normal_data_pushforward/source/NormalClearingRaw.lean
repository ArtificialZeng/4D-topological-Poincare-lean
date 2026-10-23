import OriginalNormalClearingMain
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import NativeRoundPositionMain
import NativeCompactDiskWorkingCore
import ClearingPushforwardTarget
import SingleDiskClearingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearingNormalDataPushforward
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalSingleDiskClearing
open CoreNormalImmersionAtlas.DifferentialNormalComplement


/-- Literal frozen target, preserving the same moved map in every output. -/
theorem actual_double_data_pushforward :
∀ (N Y X : Type*) [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X]
    (e : Y → X), IsOpenEmbedding e → ∀ (f : C(N,Y)) (g : C(N,X)),
    (∀ x, g x = e (f x)) → ∀ y : Y,
    DoubleDifferentialData f y → DoubleDifferentialData g (e y) := doubleDataPushforwardTarget_holds

/-- Literal frozen target, preserving the same moved map in every output. -/
theorem actual_regular_data_pushforward :
∀ (N Y X : Type*) [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace X]
    (e : Y → X), IsOpenEmbedding e → ∀ (f : C(N,Y)) (g : C(N,X)),
    (∀ x, g x = e (f x)) → ∀ y : Y,
    RegularDifferentialData f y → RegularDifferentialData g (e y) := regularDataPushforwardTarget_holds

/-- Literal frozen target, preserving the same moved map in every output. -/
theorem actual_native_prepared_normal_clearing :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (HN Z : Type) [TopologicalSpace HN] [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [ChartedSpace HN Z] (I : ModelWithCorners ℝ ℂ HN)
    (f : C(Z,X)), Injective f → (∀ x, JFour.IsInteriorPoint (f x)) →
    ∀ (δ : ℂ → X), Continuous δ → ∀ E : Set ℂ,
    E.Finite → E ⊆ closedBall (0:ℂ) 1 → ContMDiffOn IPlane JFour ∞ δ Eᶜ →
    (∀ z ∈ closedBall (0:ℂ) 1, JFour.IsInteriorPoint (δ z)) →
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ E → Injective (mfderiv IPlane JFour δ z) ∧
      ∀ w ∈ closedBall (0:ℂ) 1, δ w = δ z → w = z) →
    ∀ q : ℂ, q ∈ sphere (0:ℂ) 1 → q ∉ E →
    Position (I:=I) (J:=JFour) f δ E q → ∀ P : Set Z,
    P ⊆ f ⁻¹' (δ '' sphere (0:ℂ) 1) → nativeNormalClearingConclusion I f δ P := nativePreparedNormalClearingTarget_holds

/-- Literal frozen target, preserving the same moved map in every output. -/
theorem actual_original_single_disk_normal_clearing :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk W.collar F N),
      IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      V ⊆ planeCoordinates ⁻¹' interior B.K ∧
      V ⊆ planeCoordinates ⁻¹' interior Bnew.K ∧
      EqOn Bnew.beta B.beta V ∧
      RelativeReplacement B.beta Bnew.beta
        ((planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      originalInteriorSheetPosition Bnew.beta (normalSlice O T a) ∧
      (∀ t : unitInterval,
        Bnew.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)) =
          A.arcs.leftExtension t) ∧
      (∀ t : unitInterval,
        Bnew.beta (planeCoordinates.symm (upper t)) = A.arcs.rightExtension t) ∧
      ∃ α : ℂ → WholeWhitneyCollar.Plane,
        Continuous α ∧ ContDiffOn ℝ ∞ α ActualRoundLensSource.roundCornersᶜ ∧
        EqOn α ActualRoundLensSource.roundLensFormula (Metric.closedBall (0:ℂ) 1) ∧
        (∀ z ∈ Metric.closedBall (0:ℂ) 1, z ∉ ActualRoundLensSource.roundCorners →
          Function.Injective (fderiv ℝ α z) ∧
          ∃ Vα : Set ℂ, IsOpen Vα ∧ z∈Vα ∧ EqOn α ActualRoundLensSource.roundLensFormula Vα) ∧
        let δ := roundDiskMap Bnew.beta α
        let Eδ := roundExceptionSet δ
        Continuous δ ∧ Eδ.Finite ∧ ContMDiffOn IPlane JFour ∞ δ Eδᶜ ∧
        (∀ z ∈ Metric.closedBall (0:ℂ) 1, z ∉ Eδ →
          Function.Injective (mfderiv IPlane JFour δ z) ∧
          ∀ w ∈ Metric.closedBall (0:ℂ) 1, δ w = δ z → w = z) ∧
        {z : ℂ | ‖z‖ < 1 ∧ δ z ∈ range (normalSlice O T a)}.Finite ∧
        (∀ z : ℂ, ‖z‖ < 1 → δ z ∈ range (normalSlice O T a) → z ∉ Eδ) ∧
        Position (I:=sphereComplexModel) (J:=JFour) (originalSphereMap O T a)
          δ Eδ (-Complex.I) ∧
        (-Complex.I) ∈ Metric.sphere (0:ℂ) 1 ∧ (-Complex.I) ∉ Eδ ∧
        nativeNormalClearingConclusion sphereComplexModel (originalSphereMap O T a) δ
          ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1)) := originalSingleDiskNormalClearingTarget_holds

end Poincare4D.ActualClearingNormalDataPushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.actual_double_data_pushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.actual_regular_data_pushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.actual_native_prepared_normal_clearing
#print axioms Poincare4D.ActualClearingNormalDataPushforward.actual_original_single_disk_normal_clearing
