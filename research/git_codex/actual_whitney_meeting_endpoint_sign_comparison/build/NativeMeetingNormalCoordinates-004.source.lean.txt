import NativeMeetingSliceCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion ActualMorseSphereNormalFraming
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ}

/-- True native normal read expressed in the same physical point's ambient chart. -/
def normalReadCoordinates (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) : E4 →L[ℝ] E2 :=
  (NormedSpace.fromTangentSpace (𝕜:=ℝ) (ambientNormal Q S (normalSlice Q S b v))).toContinuousLinearMap.comp
    ((mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice Q S b v)).comp
      (chartTangentEquiv JFour (normalSlice Q S b v)).symm.toContinuousLinearMap)

/-- The first product factor carries the actual normal-ball chart, not an arbitrary identity. -/
theorem product_chart_normal_factor (s : ℝ) (b : NormalBall s) (v : CellBoundary 3) :
    (ContinuousLinearMap.fst ℝ E2 E2).comp
      (chartTangentEquiv NormalProductModel (b,v)).toContinuousLinearMap =
    (chartTangentEquiv 𝓘(ℝ,E2) b).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ E2 E2) := by
  rw [chartTangentEquiv_eq_model,chartTangentEquiv_eq_model]
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- Full ambient-row chain rule needed by the actual joint determinant. The old
normalReading derivative was source-restricted; here the whole tube derivative is retained. -/
theorem normal_read_tube_comp (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) :
    (normalReadCoordinates Q S b v).comp (coordinateTubeDerivativeAt Q S (b,v)).toContinuousLinearMap =
      (normalBallValueDerivative b).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E2 E2) := by
  let w : NormalSphereProduct s := (b,v)
  have hc := mfderiv_comp w
    ((ambientNormal_smoothAt Q S (S w).property).mdifferentiableAt (by simp))
    ((NormalTubeParallelTransversality.wholeTube_smooth Q S).mdifferentiableAt (by simp))
  have heq : (ambientNormal Q S ∘ NormalTubeParallelTransversality.wholeTube Q S)=(fun q : NormalSphereProduct s => q.1.val) :=
    funext (ambientNormal_wholeTube Q S)
  rw [heq,←wholeTubeDerivativeAt_eq Q S w] at hc
  have hf := mfderiv_comp w ((normalBall_val_smooth s).mdifferentiableAt (by simp))
    ((contMDiff_fst : ContMDiff NormalProductModel 𝓘(ℝ,E2) ∞
      (Prod.fst : NormalSphereProduct s → NormalBall s)).mdifferentiableAt (by simp))
  rw [mfderiv_fst] at hf
  apply ContinuousLinearMap.ext
  intro y
  let z := (chartTangentEquiv NormalProductModel w).symm y
  have hder := (DFunLike.congr_fun hc z).symm.trans (DFunLike.congr_fun hf z)
  have hfirst : (chartTangentEquiv 𝓘(ℝ,E2) b) z.1=y.1 := by
    have hh := DFunLike.congr_fun (product_chart_normal_factor s b v) z
    change ((chartTangentEquiv NormalProductModel w) z).1=
      (chartTangentEquiv 𝓘(ℝ,E2) b) z.1 at hh
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hz : z.1=(chartTangentEquiv 𝓘(ℝ,E2) b).symm y.1 :=
    (chartTangentEquiv 𝓘(ℝ,E2) b).injective (hfirst.trans (ContinuousLinearEquiv.apply_symm_apply _ _).symm)
  change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (ambientNormal Q S (NormalTubeParallelTransversality.wholeTube Q S w)))
      (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (NormalTubeParallelTransversality.wholeTube Q S w)
        ((chartTangentEquiv JFour (NormalTubeParallelTransversality.wholeTube Q S w)).symm
          ((chartTangentEquiv JFour (NormalTubeParallelTransversality.wholeTube Q S w)) (wholeTubeDerivativeAt Q S w z)))) =
      (normalBallValueDerivative b) y.1
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hread := congrArg
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (ambientNormal Q S (NormalTubeParallelTransversality.wholeTube Q S w))) hder
  refine hread.trans ?_
  dsimp only [normalBallValueDerivative,ContinuousLinearEquiv.trans_apply]
  rw [openInclusionDerivative_apply]
  change (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (Subtype.val : NormalBall s → E2) b) z.1 =
    (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (Subtype.val : NormalBall s → E2) b)
      ((chartTangentEquiv 𝓘(ℝ,E2) b).symm y.1)
  exact congrArg (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (Subtype.val : NormalBall s → E2) b) hz

/-- Exact K-corrected first row of the actual inverse second-tube Jacobian. -/
theorem normal_read_tube_inverse (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) :
    normalReadCoordinates Q S b v=
      (normalBallValueDerivative b).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ E2 E2).comp
          (coordinateTubeDerivativeAt Q S (b,v)).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := DFunLike.congr_fun (normal_read_tube_comp Q S b v)
    ((coordinateTubeDerivativeAt Q S (b,v)).symm z)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.normal_read_tube_inverse
