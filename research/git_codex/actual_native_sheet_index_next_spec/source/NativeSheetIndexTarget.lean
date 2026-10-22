import NativeEndpointOrientationRawConsumer
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetIndexSpec
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Actual derivative of the metric-sphere map, evaluated on the genuine
pushforward of the outward ordered source pair. No coordinate derivative is
silently assigned to the identity. -/
def sphereSheetDerivative (f : C(CleanSphereArcs.SphereTwo,X))
    (η : ℝ → CellBoundary 3) (s : ℝ) : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (mfderiv 𝓘(ℝ,E2) JFour f (originalSphereSourceDiffeomorph (η s))).comp
    ((mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) originalSphereSourceDiffeomorph (η s)).comp
      (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η s 1) (canonicalNativeNormal η s)))

def sphereJointDet (f k : C(CleanSphereArcs.SphereTwo,X))
    (ηL ηR : ℝ → CellBoundary 3) (sL sR : ℝ) : ℝ :=
  (ActualIntersectionSign.jointMatrix (sheetMatrix (sphereSheetDerivative f ηL sL))
    (sheetMatrix (sphereSheetDerivative k ηR sR))).det

variable [T2Space X] [IsManifold JFour ∞ X]

def orientedSphereIndex (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (f k : C(CleanSphereArcs.SphereTwo,X))
    (ηL ηR : ℝ → CellBoundary 3) (sL sR : ℝ) : ℤ :=
  nativeOrientationCorrection oX (f (originalSphereSourceDiffeomorph (ηL sL))) *
    integerSign (sphereJointDet f k ηL ηR sL sR)

/-- Intermediate germ theorem. These are full two-dimensional original sheet
germs, not coincidence of selected points or arbitrary label equalities. The
original-band raw target below must derive these germs internally. -/
def twoSheetGermIndexTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (f k : C(CleanSphereArcs.SphereTwo,X)),
    ContMDiff 𝓘(ℝ,E2) JFour ∞ f → ContMDiff 𝓘(ℝ,E2) JFour ∞ k →
    originalFirstSheetGerms E f → originalSecondSheetGerms E k →
    ∀ (t : ℝ), t=0 ∨ t=1 →
    ∀ (ηL ηR : ℝ → CellBoundary 3) (sL sR : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ ηL → ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ ηR →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ηL sL) →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ηR sR) →
    γL t=ηL sL → γR t=ηR sR →
    let cL := changeFactor (γL t).val (ambientVelocity γL t) (ambientVelocity ηL sL)
    let cR := changeFactor (γR t).val (ambientVelocity γR t) (ambientVelocity ηR sR)
    0<cL ∧ 0<cR ∧
    sphereJointDet f k ηL ηR sL sR = cL*cR*originalJointDet E t ∧
    sphereJointDet f k ηL ηR sL sR ≠ 0 ∧
    orientedSphereIndex oX f k ηL ηR sL sR = orientedEndpointCoefficient oX E t ∧
    (orientedSphereIndex oX f k ηL ηR sL sR=1 ∨
      orientedSphereIndex oX f k ηL ηR sL sR= -1) ∧
    actualCoorientedArcIndex O T Q S a ηL sL =
      correctedEndpointFactor oX E 0 * orientedSphereIndex oX f k ηL ηR sL sR

/-- Actual original-g/band/selected-slice consumer. The full sheet identities,
metric-source smoothness and germs are produced from the original named maps;
no sign agreement, sheet-germ, successful frame or vanishing label is an input. -/
def originalBandSphereIndexTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b) (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b),
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∀ (oX : DifferentialGeometry.ManifoldOrientation JFour (FullLevel U g t) 4)
      (v : NormalBall (handleRadius D₂))
      (A : TubeArcData O T Q S v z₃) (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S v z₃ A γL γR),
    let f := originalParallelBeltFamily D₂ h₂ B t ht v
    let k := originalAttachingFamily D₃ h₃ B t ht
    ∀ (j : ℝ), j=0 ∨ j=1 →
    ∀ (ηL ηR : ℝ → CellBoundary 3) (sL sR : ℝ),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ ηL → ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ ηR →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ηL sL) →
    Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ηR sR) →
    γL j=ηL sL → γR j=ηR sR →
    sphereJointDet f k ηL ηR sL sR ≠ 0 ∧
    orientedSphereIndex oX f k ηL ηR sL sR = orientedEndpointCoefficient oX E j ∧
    actualCoorientedArcIndex O T Q S v ηL sL =
      correctedEndpointFactor oX E 0 * orientedSphereIndex oX f k ηL ηR sL sR

end Poincare4D.ActualNativeSheetIndexSpec
