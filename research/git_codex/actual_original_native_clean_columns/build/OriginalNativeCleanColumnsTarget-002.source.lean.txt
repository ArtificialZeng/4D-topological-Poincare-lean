import OriginalStationaryOpenGermMain
import OriginalStationarySourceMain
import HalfDiskSmoothExtensionConsumer
import ClearedStationaryOpenCore
import NativeSheetProducerCore
import SameClearingNormalBoundaryMain
import RoundLensImageMain
import CollarIsolationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalNativeCleanColumns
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

/-- Full original prepared disk and SAME cleared sphere. The SAME chosen c/J
retain every earlier primitive and additionally have three independent native
boundary columns. No clean/rank/common-column success assumption is added. -/
def originalNativeCleanColumnsTarget : Prop :=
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
        (∀ t ∈ Ioo (-1 : ℝ) 1, globalHalfDiskMap B.beta (t : ℂ) ∉ range cleared) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1,
          LinearIndependent ℝ
            (![mfderiv IPlane JFour
                (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ) (1:ℂ),
               mfderiv IPlane JFour
                (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ) Complex.I,
               mfderiv IPlane JFour (cleared ∘ c.symm) (t:ℂ) Complex.I] :
              Fin 3 → TangentSpace JFour
                ((globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ))))

end Poincare4D.ActualOriginalNativeCleanColumns
