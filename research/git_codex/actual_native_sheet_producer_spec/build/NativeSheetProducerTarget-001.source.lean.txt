import SameClearingNormalBoundaryMain
import RoundLensImageMain
import CollarIsolationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeSheetProducerSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualRoundLensSource ActualRoundLensImageTransport ActualOriginalCollarSheetIsolation
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The complete original lower fiber and germ, and upper open-arc exclusion,
for the SAME already-cleared map. All new fiber/exclusion facts are outputs;
BoundaryAgreement and the round formula are actual earlier outputs. -/
def originalClearedBoundaryFibersTarget : Prop :=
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
      (∀ t : unitInterval, ∀ x : CellBoundary 3,
        cleared x = B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)) ↔
          x = γL t) ∧
      (∀ t : unitInterval, cleared =ᶠ[𝓝 (γL t)] originalSphereMap O T a) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        B.beta (planeCoordinates.symm (upper t)) ∉ range cleared)

end Poincare4D.ActualNativeSheetProducerSpec
