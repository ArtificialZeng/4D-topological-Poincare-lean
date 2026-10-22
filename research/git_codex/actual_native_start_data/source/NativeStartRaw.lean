import NativeStartMain
import OriginalMixedPositionRaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeStartData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualNativeDualClearingNext ManifoldArcRealization.FiniteFamilyDiskClearing

/-- Literal original raw geometry, with StartData for every actual fixed-sphere hit.
The real disk coordinate change is represented only by its value and derivative range. -/
theorem actual_original_mixed_position_with_start_data :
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
      ∀ (q : ℂ × CellBoundary 3),
        q ∈ originalInteriorSheetPairs Bnew.beta (normalSlice O T a) →
        ∀ (δ : ℂ → X) (p : ℂ), δ p = Bnew.beta q.1 →
        (mfderiv 𝓘(ℝ,ℂ) JFour δ p).range = (mfderiv IPlane JFour Bnew.beta q.1).range →
        ∃ d : StartData (I:=sphereComplexModel) (J:=JFour) (normalSlice O T a) δ p,
          d.chart.symm 0 = q.2 := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harcs
  obtain ⟨V,Bnew,hV,hfront,hB,hnew,heq,hrep,hpos,hd,hu⟩ :=
    ActualOriginalMixedPositionAssembly.actual_original_relative_mixed_position
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harcs
  refine ⟨V,Bnew,hV,hfront,hB,hnew,heq,hrep,hpos,hd,hu,?_⟩
  intro q hq δ p hp hderiv
  exact actual_native_start_data r O T a Bnew.beta δ hpos q hq p hp hderiv

end Poincare4D.ActualNativeStartData
