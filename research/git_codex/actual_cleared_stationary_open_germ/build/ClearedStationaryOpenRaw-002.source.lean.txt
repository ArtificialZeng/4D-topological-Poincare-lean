import OriginalClearedOpenHalfDiskMain
import OriginalClearedHalfDiskMain
import HalfDiskOriginalRegularity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualClearedStationaryOpenGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualRoundLensSource ActualRoundLensImageTransport ActualOriginalCollarSheetIsolation
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualOriginalStationarySourceChart ActualNativeSheetProducerSpec


open WhitneyBoundaryRealization

theorem actual_same_cleared_open_germ :
  ∀ {X H Z : Type} [TopologicalSpace X] [TopologicalSpace H]
    [TopologicalSpace Z] [ChartedSpace H Z]
    {I_src : ModelWithCorners ℝ ℂ H}
    (f g : C(Z,X)) (a : PartialDiffeomorph I_src IPlane Z ℂ ∞)
    (δ : ℂ → X) (J : Set ℝ),
    IsOpen J → Icc (-1 : ℝ) 1 ⊆ J →
    (∀ t ∈ J, (t : ℂ) ∈ a.target) →
    (∀ t ∈ J, f (a.symm (t : ℂ)) = δ (UpperArc.circle t)) →
    (∀ t ∈ Icc (-1 : ℝ) 1, g =ᶠ[𝓝 (a.symm (t : ℂ))] f) →
    ∃ J' : Set ℝ, IsOpen J' ∧ Icc (-1 : ℝ) 1 ⊆ J' ∧ J' ⊆ J ∧
      (∀ t ∈ J', (t : ℂ) ∈ a.target) ∧
      (∀ t ∈ J', g (a.symm (t : ℂ)) = δ (UpperArc.circle t)) := clearedStationaryOpenGermTarget_holds

#print axioms actual_same_cleared_open_germ

theorem actual_original_cleared_halfdisk_primitives :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ∀ (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    ∀ (cleared : C(CellBoundary 3,X)),
    BoundaryAgreement (originalSphereMap O T a) cleared
      (fun _ : Unit => roundDiskMap B.beta α) →
      IsClosedMap cleared ∧
      ContMDiff IPlane JFour ∞ (globalHalfDiskMap B.beta) ∧
      (∀ z ∈ upperHalfDisk, Injective (mfderiv IPlane JFour (globalHalfDiskMap B.beta) z)) ∧
      ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
        (∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ c.target ∧
          (∀ x : CellBoundary 3,
            cleared x = globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t) ↔
              x = c.symm (t : ℂ)) ∧
          cleared =ᶠ[𝓝 (c.symm (t : ℂ))] originalSphereMap O T a) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1, globalHalfDiskMap B.beta (t : ℂ) ∉ range cleared) := originalClearedHalfDiskPrimitivesTarget_holds

#print axioms actual_original_cleared_halfdisk_primitives

theorem actual_original_cleared_open_halfdisk_primitives :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ∀ (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    ∀ (cleared : C(CellBoundary 3,X)),
    BoundaryAgreement (originalSphereMap O T a) cleared
      (fun _ : Unit => roundDiskMap B.beta α) →
      IsClosedMap cleared ∧
      ContMDiff IPlane JFour ∞ (globalHalfDiskMap B.beta) ∧
      (∀ z ∈ upperHalfDisk, Injective (mfderiv IPlane JFour (globalHalfDiskMap B.beta) z)) ∧
      ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
      ∃ J : Set ℝ, IsOpen J ∧ Icc (-1:ℝ) 1 ⊆ J ∧
        (∀ t ∈ J, (t:ℂ) ∈ c.target) ∧
        (∀ t ∈ J, cleared (c.symm (t:ℂ)) =
          globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t)) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ c.target ∧
          (∀ x : CellBoundary 3,
            cleared x = globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t) ↔
              x = c.symm (t : ℂ)) ∧
          cleared =ᶠ[𝓝 (c.symm (t : ℂ))] originalSphereMap O T a) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1, globalHalfDiskMap B.beta (t : ℂ) ∉ range cleared) := originalClearedOpenHalfDiskPrimitivesTarget_holds

#print axioms actual_original_cleared_open_halfdisk_primitives

end Poincare4D.ActualClearedStationaryOpenGerm
