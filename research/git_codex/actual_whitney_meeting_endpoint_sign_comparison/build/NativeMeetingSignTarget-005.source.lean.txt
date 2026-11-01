import EndpointSignedMain
import ActualSheetCoefficientConsumers
import ActualCoefficientChanges
import NormalCoordinateChainRule

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient ActualWholeWhitneyBoundarySection
open ActualWhitneyEndpointSignedMeeting ActualSheetCoefficients ActualIntersectionSign
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualMorseSphereNormalFraming TransverseSphereIntersections
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Fixed ordered fold: first normal plane, then actual sphere tangent plane. -/
def productFourEquiv : (E2×E2) ≃L[ℝ] E4 :=
  splitEuclideanEquiv.symm.trans euclideanCoordinates4.symm

/-- Explicit equal-set canonical atlas transport, not an arbitrary source homeomorphism. -/
def equalSetDiffeomorph {Y H F : Type} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (Imodel : ModelWithCorners ℝ F H) {U V : Set Y} (h : U=V) [ChartedSpace H V] :
    letI := equalSetChartedSpace (H:=H) h
    U ≃ₘ⟮Imodel,Imodel⟯ V := by
  subst V
  exact Diffeomorph.refl Imodel U ∞

def cellSphereDiffeomorph : CellBoundary 3 ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ CleanSphereArcs.SphereTwo :=
  equalSetDiffeomorph 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere

def sourceSphere (u : CellBoundary 3) : CleanSphereArcs.SphereTwo := cellSphereDiffeomorph u

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def sliceMap (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) : C(CleanSphereArcs.SphereTwo,X) :=
  ⟨normalSlice O T a ∘ cellSphereDiffeomorph.symm,
    (normalSlice_smooth O T a).continuous.comp cellSphereDiffeomorph.symm.continuous⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem sliceMap_source (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (u : CellBoundary 3) :
    sliceMap O T a (sourceSphere u)=normalSlice O T a u := by
  change normalSlice O T a (cellSphereDiffeomorph.symm (cellSphereDiffeomorph u))=_
  rw [cellSphereDiffeomorph.symm_apply_apply]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem sourceMeeting (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v) :
    sliceMap O T a (sourceSphere u)=sliceMap Q S b (sourceSphere v) :=
  (sliceMap_source O T a u).trans (h.trans (sliceMap_source Q S b v).symm)

/-- Actual inverse second-tube Jacobian, with no assumed orientation. -/
def tubeAmbientEquiv (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) : E4 ≃L[ℝ] E4 :=
  (coordinateTubeDerivativeAt Q S (b,v)).symm.trans productFourEquiv

/-- Actual first-sheet source columns, retaining the original chosen chart. -/
def sourceArcFrame (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 →L[ℝ] E2 :=
  (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere (γL t))).toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph (γL t)).comp
    ((((ContinuousLinearMap.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) +
      ((ContinuousLinearMap.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
        (CanonicalSphereArcNormal.canonicalNativeNormal γL t))).comp
      (euclideanCoordinates2 : E2 →L[ℝ] R2)))

def normalBallMatrix (b : NormalBall s) : SourceMatrix :=
  sourceJacobianMatrix (normalBallValueDerivative b).toContinuousLinearMap

def tubeAmbientMatrix (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) : AmbientMatrix :=
  ambientJacobianMatrix (tubeAmbientEquiv Q S b v).toContinuousLinearMap

def sourceArcMatrix (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : SourceMatrix :=
  sourceJacobianMatrix (sourceArcFrame E t)

def actualJointMatrix (_E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) : AmbientMatrix :=
  jointMatrix
    (sheetDerivativeMatrix (coordinateDerivative (firstSheetDerivative (sliceMap O T a) (sourceSphere (γL t)))))
    (sheetDerivativeMatrix (coordinateDerivative
      (secondSheetDerivative (sliceMap O T a) (sliceMap Q S b)
        (sourceSphere (γL t)) (sourceSphere v) (sourceMeeting (γL t) v h))))

def actualMeetingCoefficient (_E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ) (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v) : ℤ :=
  meetingCoefficient (sliceMap O T a) (sliceMap Q S b)
    (sourceSphere (γL t)) (sourceSphere v) (sourceMeeting (γL t) v h)

def integerSign (x : ℝ) : ℤ := ((SignType.sign x : SignType) : ℤ)

/-- Computed true determinant/sign bridge. All matrices are fixed by original maps/charts;
no orientation, rank, desired block identity, endpoint product or successful framing is input. -/
def nativeMeetingEndpointSignTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (v : CellBoundary 3)
      (h : normalSlice O T a (γL t)=normalSlice Q S b v),
      TransverseSphereIntersections.MeetTransverseAt
        (normalSlice O T a) (normalSlice Q S b) (γL t) v h →
      (normalBallMatrix b).det≠0 ∧
      (tubeAmbientMatrix Q S b v).det≠0 ∧
      (sourceArcMatrix E t).det≠0 ∧
      forwardNormalDeterminant E t=
        (normalBallMatrix b).det * (tubeAmbientMatrix Q S b v).det *
          (actualJointMatrix E t v h).det * (sourceArcMatrix E t).det ∧
      actualMeetingCoefficient E t v h=
        integerSign (forwardNormalDeterminant E t) * integerSign (normalBallMatrix b).det *
          integerSign (tubeAmbientMatrix Q S b v).det * integerSign (sourceArcMatrix E t).det

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.nativeMeetingEndpointSignTarget
