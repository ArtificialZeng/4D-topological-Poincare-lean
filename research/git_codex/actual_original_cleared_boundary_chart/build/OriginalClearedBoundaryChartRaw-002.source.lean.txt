import OriginalClearedBoundaryChartMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalClearedBoundaryChart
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

open ActualClearingNormalDataPushforward ActualClearedBoundaryImageGerm

open ActualSameClearingNormalBoundary ActualNativeWholeBoundaryChart ActualRoundLensImageTransport

theorem actual_native_original_cleared_boundary_chart :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (HN Z : Type) [TopologicalSpace HN] [TopologicalSpace Z] [ChartedSpace HN Z]
    (I : ModelWithCorners ℝ ℂ HN) (f : C(Z,X)) (β : ℂ → X)
    (α : ℂ → WholeWhitneyCollar.Plane) (P : Set Z),
    EqOn α ActualRoundLensSource.roundLensFormula (closedBall (0:ℂ) 1) →
    nativeSameClearingNormalBoundaryConclusion I f (roundDiskMap β α) P →
    WholeBoundaryChart β (planeCoordinates ⁻¹' lens) (planeCoordinates ⁻¹' frontier lens) →
    let δ := roundDiskMap β α
  ∃ g : C(Z,X), Disjoint (range g) (δ '' ball (0:ℂ) 1) ∧
    Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
    BoundaryAgreement f g (fun _ : Unit => δ) ∧ RegularStep (I:=I) (J:=JFour) P f g ∧
    (∃ Aₙ : Set Z, Aₙ.Finite ∧ (∀ x ∉ Aₙ, ∀ y, g y = g x → y = x) ∧
      ∀ x ∈ Aₙ, DoubleDifferentialData g (g x)) ∧ Disjoint (range g) (β '' (planeCoordinates ⁻¹' interior lens)) ∧
    ∃ Vboundary : Set X, IsOpen Vboundary ∧ (δ '' sphere (0:ℂ) 1) ⊆ Vboundary ∧
      β '' (planeCoordinates ⁻¹' frontier lens) ⊆ Vboundary ∧
      (∀ y ∈ Vboundary, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ Vboundary, (y ∈ range g ↔ y ∈ range f)) ∧
      ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
        (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
        (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = β z) ∧
        ∃ U : Set ℂ, IsOpen U ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ U ∧
          ∃ ρ : ℝ, 0 < ρ ∧ U ×ˢ ball (0:ℂ) ρ ⊆ Φ.source ∧
            MapsTo Φ (U ×ˢ ball (0:ℂ) ρ) Vboundary ∧
            (∀ z ∈ U, Φ (z,0) = β z) ∧
            (∀ p ∈ U ×ˢ ball (0:ℂ) ρ, ∀ x, g x = Φ p ↔ f x = Φ p) ∧
            (∀ p ∈ U ×ˢ ball (0:ℂ) ρ, Φ p ∈ range g ↔ Φ p ∈ range f) :=
  nativeOriginalClearedBoundaryChartTarget_holds

theorem actual_original_cleared_boundary_chart :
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
        let δ := roundDiskMap Bnew.beta α
  ∃ g : C((CellBoundary 3),X), Disjoint (range g) (δ '' ball (0:ℂ) 1) ∧
    Nonempty ((originalSphereMap O T a).HomotopyRel g ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1))) ∧ (∀ x ∈ ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1)), g x = (originalSphereMap O T a) x) ∧
    BoundaryAgreement (originalSphereMap O T a) g (fun _ : Unit => δ) ∧ RegularStep (I:=sphereComplexModel) (J:=JFour) ((originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1)) (originalSphereMap O T a) g ∧
    (∃ Aₙ : Set (CellBoundary 3), Aₙ.Finite ∧ (∀ x ∉ Aₙ, ∀ y, g y = g x → y = x) ∧
      ∀ x ∈ Aₙ, DoubleDifferentialData g (g x)) ∧ Disjoint (range g) (Bnew.beta '' (planeCoordinates ⁻¹' interior lens)) ∧
    ∃ Vboundary : Set X, IsOpen Vboundary ∧ (δ '' sphere (0:ℂ) 1) ⊆ Vboundary ∧
      Bnew.beta '' (planeCoordinates ⁻¹' frontier lens) ⊆ Vboundary ∧
      (∀ y ∈ Vboundary, ∀ x, g x = y ↔ (originalSphereMap O T a) x = y) ∧
      (∀ y ∈ Vboundary, (y ∈ range g ↔ y ∈ range (originalSphereMap O T a))) ∧
      ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
        (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
        (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = Bnew.beta z) ∧
        ∃ U : Set ℂ, IsOpen U ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ U ∧
          ∃ ρ : ℝ, 0 < ρ ∧ U ×ˢ ball (0:ℂ) ρ ⊆ Φ.source ∧
            MapsTo Φ (U ×ˢ ball (0:ℂ) ρ) Vboundary ∧
            (∀ z ∈ U, Φ (z,0) = Bnew.beta z) ∧
            (∀ p ∈ U ×ˢ ball (0:ℂ) ρ, ∀ x, g x = Φ p ↔ (originalSphereMap O T a) x = Φ p) ∧
            (∀ p ∈ U ×ˢ ball (0:ℂ) ρ, Φ p ∈ range g ↔ Φ p ∈ range (originalSphereMap O T a)) :=
  originalClearedBoundaryChartTarget_holds

#print axioms actual_native_original_cleared_boundary_chart
#print axioms actual_original_cleared_boundary_chart

end Poincare4D.ActualOriginalClearedBoundaryChart
