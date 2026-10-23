import BoundaryImageGermMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
universe u v w
namespace Poincare4D.ActualClearedBoundaryImageGerm
open ActualOriginalSingleDiskClearing
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actual_compact_boundary_image_germ :
  ∀ (N : Type u) (M : Type v) [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M] (f g : C(N,M)) (C : Set M),
    (∀ x y, y ∈ C → (g x = y ↔ f x = y)) →
    (∀ x, f x ∈ C → g =ᶠ[𝓝 x] f) →
    ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f)) :=
  compactBoundaryImageGermTarget_holds

theorem actual_boundary_agreement_image_germ :
  ∀ (N : Type u) (M : Type v) [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M] (ι : Type w) [Fintype ι]
    (f g : C(N,M)) (δ : ι → ℂ → M), BoundaryAgreement f g δ →
    ∃ V : Set M, IsOpen V ∧ boundaries δ ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f)) :=
  boundaryAgreementImageGermTarget_holds

theorem actual_native_clearing_image_germ :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (HN Z : Type) [TopologicalSpace HN] [TopologicalSpace Z] [CompactSpace Z]
    [ChartedSpace HN Z] (I : ModelWithCorners ℝ ℂ HN)
    (f : C(Z,X)) (δ : ℂ → X) (P : Set Z),
    nativeClearingConclusion I f δ P →   ∃ g : C(Z,X), Disjoint (range g) (δ '' ball (0:ℂ) 1) ∧
    Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
    BoundaryAgreement f g (fun _ : Unit => δ) ∧ RegularStep (I:=I) (J:=JFour) P f g ∧
    ∃ V : Set X, IsOpen V ∧ (δ '' sphere (0:ℂ) 1) ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f)) :=
  nativeClearingImageGermTarget_holds

theorem actual_original_clearing_boundary_image_germ :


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
        ∃ cleared : C(CellBoundary 3,X),
          Disjoint (range cleared) (δ '' ball (0:ℂ) 1) ∧
          Nonempty ((originalSphereMap O T a).HomotopyRel cleared ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1))) ∧
          (∀ x ∈ ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1)), cleared x = originalSphereMap O T a x) ∧
          BoundaryAgreement (originalSphereMap O T a) cleared (fun _ : Unit => δ) ∧
          RegularStep (I:=sphereComplexModel) (J:=JFour) ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1))
            (originalSphereMap O T a) cleared ∧
          ∃ Vboundary : Set X, IsOpen Vboundary ∧ (δ '' sphere (0:ℂ) 1) ⊆ Vboundary ∧
            (∀ y ∈ Vboundary, ∀ x, cleared x = y ↔ originalSphereMap O T a x = y) ∧
            (∀ y ∈ Vboundary, (y ∈ range cleared ↔ y ∈ range (originalSphereMap O T a))) :=
  originalBoundaryImageGermTarget_holds

end Poincare4D.ActualClearedBoundaryImageGerm
