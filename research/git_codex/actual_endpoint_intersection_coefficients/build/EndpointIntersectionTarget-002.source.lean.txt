import EndpointWhitneyConsumer
import ActualIntersectionSignConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointIntersectionCoefficients
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualEndpointWhitneyDeterminants
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Actual ordered standard coordinate columns of a sheet derivative. -/
def sheetMatrix (L : E2 →L[ℝ] E4) : ActualIntersectionSign.SheetMatrix :=
  ActualIntersectionSign.sheetDerivativeMatrix (ActualIntersectionSign.coordinateDerivative L)

/-- Coordinate matrix of the actual second/first normal reading on a sheet. -/
def readingMatrix (N : E4 →L[ℝ] E2) (L : E2 →L[ℝ] E4) : ActualIntersectionSign.SourceMatrix :=
  (ActualIntersectionSign.euclideanCoordinates2.toLinearMap.comp
    ((N.comp L).toLinearMap.comp ActualIntersectionSign.euclideanCoordinates2.symm.toLinearMap)).toMatrix'

/-- Both genuine normal maps, with ordered NT then NS coordinates. -/
def pairedCoordinates (NT NS : E4 →L[ℝ] E2) : ActualIntersectionSign.R4 →L[ℝ] ActualIntersectionSign.R4 :=
  ActualIntersectionSign.splitEuclideanEquiv.symm.toContinuousLinearMap.comp
    ((NT.prod NS).comp ActualIntersectionSign.euclideanCoordinates4.symm.toContinuousLinearMap)

/-- Actual sum of the two sheet derivatives in ordered source coordinates. -/
def jointCoordinates (L R : E2 →L[ℝ] E4) : ActualIntersectionSign.R4 →L[ℝ] ActualIntersectionSign.R4 :=
  (ActualIntersectionSign.coordinateDerivative L).comp ActualIntersectionSign.splitLeft + (ActualIntersectionSign.coordinateDerivative R).comp ActualIntersectionSign.splitRight

def integerSign (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

/-- Frozen linear geometry contract. Annihilation and injectivity are real
linear data; no desired determinant, orientation or successful sign input. -/
def normalIntersectionFactorizationTarget : Prop :=
  ∀ (L R : E2 →L[ℝ] E4) (NT NS : E4 →L[ℝ] E2),
    Injective L → Injective R → Injective (NT.prod NS) →
    (∀ v, NT (L v)=0) → (∀ v, NS (R v)=0) →
    (ActualIntersectionSign.derivativeMatrix ((pairedCoordinates NT NS).comp (jointCoordinates L R))).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det ∧
    (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det * (ActualIntersectionSign.jointMatrix (sheetMatrix L) (sheetMatrix R)).det =
      (readingMatrix NT R).det * (readingMatrix NS L).det ∧
    (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det ≠ 0 ∧
    (readingMatrix NT R).det ≠ 0 ∧ (readingMatrix NS L).det ≠ 0 ∧
    (ActualIntersectionSign.jointMatrix (sheetMatrix L) (sheetMatrix R)).det ≠ 0 ∧
    ActualIntersectionSign.localSign (sheetMatrix L) (sheetMatrix R) *
      integerSign (ActualIntersectionSign.derivativeMatrix (pairedCoordinates NT NS)).det =
      integerSign (readingMatrix NT R).det * integerSign (readingMatrix NS L).det

/-- Ordered native source basis from the actual curve velocity and the
canonical sphere-cross normal; its determinant is not normalized away. -/
def sourcePair (v w : E2) : E2 →L[ℝ] E2 :=
  ((ContinuousLinearMap.proj (0 : Fin 2) : ActualIntersectionSign.R2 →L[ℝ] ℝ).smulRight v +
    (ContinuousLinearMap.proj (1 : Fin 2) : ActualIntersectionSign.R2 →L[ℝ] ℝ).smulRight w).comp
      ActualIntersectionSign.euclideanCoordinates2.toContinuousLinearMap

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def originalLeftDerivative (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 →L[ℝ] E4 :=
  (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)).comp
    (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)
      (CanonicalSphereArcNormal.canonicalNativeNormal γL t))

def originalRightDerivative (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 →L[ℝ] E4 :=
  (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) (γR t)).comp
    (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γR t 1)
      (CanonicalSphereArcNormal.canonicalNativeNormal γR t))

def originalFirstNormal (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E4 →L[ℝ] E2 :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (A.arcs.leftExtension t)
def originalSecondNormal (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E4 →L[ℝ] E2 :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)

def originalPairOrientation (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  (ActualIntersectionSign.derivativeMatrix (pairedCoordinates (originalFirstNormal E t) (originalSecondNormal E t))).det
def originalRightNormalDet (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  (readingMatrix (originalFirstNormal E t) (originalRightDerivative E t)).det
def originalJointDet (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=
  (ActualIntersectionSign.jointMatrix (sheetMatrix (originalLeftDerivative E t)) (sheetMatrix (originalRightDerivative E t))).det
def originalLocalCoefficient (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℤ :=
  ActualIntersectionSign.localSign (sheetMatrix (originalLeftDerivative E t)) (sheetMatrix (originalRightDerivative E t))

/-- Frozen SAME original endpoint consumer. All factors remain literal
computed determinants. No opposite-sign or desired framing premise occurs. -/
def originalEndpointIntersectionTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ), t=0 ∨ t=1 →
    normalSlice O T a (γL t) = normalSlice Q S b (γR t) ∧
    originalPairOrientation E t ≠ 0 ∧ originalRightNormalDet E t ≠ 0 ∧ originalJointDet E t ≠ 0 ∧
    (readingMatrix (originalSecondNormal E t) (originalLeftDerivative E t)).det = endpointDelta E t ∧
    originalPairOrientation E t * originalJointDet E t = originalRightNormalDet E t * endpointDelta E t ∧
    originalLocalCoefficient E t * integerSign (originalPairOrientation E t) =
      integerSign (originalRightNormalDet E t) * integerSign (endpointDelta E t) ∧
    (originalLocalCoefficient E t = 1 ∨ originalLocalCoefficient E t = -1)

end Poincare4D.ActualEndpointIntersectionCoefficients
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.normalIntersectionFactorizationTarget
#print axioms Poincare4D.ActualEndpointIntersectionCoefficients.originalEndpointIntersectionTarget
