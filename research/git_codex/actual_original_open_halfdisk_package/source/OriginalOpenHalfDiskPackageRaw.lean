import OriginalOpenHalfDiskPackageMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalOpenHalfDiskPackage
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

open ActualOriginalClearedBoundaryChart ActualClearedStationaryOpenGerm
open ActualHalfDiskInteriorFrontier ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension

/-- Literal original input/output telescope; no successful added input. -/
theorem actual_original_open_halfDisk_package :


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
        let P := (originalSphereMap O T a) ⁻¹' (δ '' sphere (0:ℂ) 1)
        ∃ cleared : C(CellBoundary 3,X),
          Disjoint (range cleared) (δ '' ball (0:ℂ) 1) ∧
          Nonempty ((originalSphereMap O T a).HomotopyRel cleared P) ∧
          (∀ x ∈ P, cleared x = originalSphereMap O T a x) ∧
          BoundaryAgreement (originalSphereMap O T a) cleared (fun _ : Unit => δ) ∧
          RegularStep (I:=sphereComplexModel) (J:=JFour) P (originalSphereMap O T a) cleared ∧
          normalData cleared ∧
          Disjoint (range cleared) (Bnew.beta '' (planeCoordinates ⁻¹' interior lens)) ∧
          (∃ Vboundary : Set X, IsOpen Vboundary ∧ (δ '' sphere (0:ℂ) 1) ⊆ Vboundary ∧
            Bnew.beta '' (planeCoordinates ⁻¹' frontier lens) ⊆ Vboundary ∧
            (∀ y ∈ Vboundary, ∀ x, cleared x = y ↔ originalSphereMap O T a x = y) ∧
            (∀ y ∈ Vboundary, (y ∈ range cleared ↔ y ∈ range (originalSphereMap O T a))) ∧
            ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
              (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
              (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = Bnew.beta z) ∧
              ∃ U : Set ℂ, IsOpen U ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ U ∧
                ∃ ρ : ℝ, 0 < ρ ∧ U ×ˢ ball (0:ℂ) ρ ⊆ Φ.source ∧
                  MapsTo Φ (U ×ˢ ball (0:ℂ) ρ) Vboundary ∧
                  (∀ z ∈ U, Φ (z,0) = Bnew.beta z) ∧
                  (∀ v ∈ U ×ˢ ball (0:ℂ) ρ, ∀ x,
                    cleared x = Φ v ↔ originalSphereMap O T a x = Φ v) ∧
                  (∀ v ∈ U ×ˢ ball (0:ℂ) ρ,
                    Φ v ∈ range cleared ↔ Φ v ∈ range (originalSphereMap O T a))) ∧
          IsClosedMap cleared ∧
          ContMDiff IPlane JFour ∞ (globalHalfDiskMap Bnew.beta) ∧
          (∀ z ∈ upperHalfDisk,
            Injective (mfderiv IPlane JFour (globalHalfDiskMap Bnew.beta) z)) ∧
          Disjoint (range cleared) (globalHalfDiskMap Bnew.beta '' interior upperHalfDisk) ∧
          (∀ x y, y ∈ globalHalfDiskMap Bnew.beta '' frontier upperHalfDisk →
            (cleared x = y ↔ originalSphereMap O T a x = y)) ∧
          (∀ x, originalSphereMap O T a x ∈ globalHalfDiskMap Bnew.beta '' frontier upperHalfDisk →
            cleared =ᶠ[𝓝 x] originalSphereMap O T a) ∧
          ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
          ∃ J : Set ℝ, IsOpen J ∧ Icc (-1:ℝ) 1 ⊆ J ∧
            (∀ t ∈ J, (t:ℂ) ∈ c.target) ∧
            (∀ t ∈ J, cleared (c.symm (t:ℂ)) =
              globalHalfDiskMap Bnew.beta (WhitneyBoundaryRealization.UpperArc.circle t)) ∧
            (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
              (∀ x : CellBoundary 3,
                cleared x = globalHalfDiskMap Bnew.beta (WhitneyBoundaryRealization.UpperArc.circle t) ↔
                  x = c.symm (t:ℂ)) ∧
              cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a) ∧
            (∀ t ∈ Ioo (-1:ℝ) 1, globalHalfDiskMap Bnew.beta (t:ℂ) ∉ range cleared) :=
  originalOpenHalfDiskPackageTarget_holds

#print axioms actual_original_open_halfDisk_package
end Poincare4D.ActualOriginalOpenHalfDiskPackage
