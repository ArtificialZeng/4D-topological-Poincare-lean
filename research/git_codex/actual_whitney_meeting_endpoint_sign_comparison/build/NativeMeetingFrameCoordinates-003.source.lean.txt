import NativeMeetingSliceCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualSheetCoefficients ActualIntersectionSign
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualLowerWhitneyRepresentative ActualWhitneyEndpointSignedMeeting PrescribedCornerNormalFrame
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The canonical equal-set source diffeomorphism keeps the literal ambient vector. -/
theorem equalSetDiffeomorph_val {Y H F : Type} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (Imodel : ModelWithCorners ℝ F H) {U V : Set Y} (h : U=V) [ChartedSpace H V] :
    letI := equalSetChartedSpace (H:=H) h
    ∀ u : U,(equalSetDiffeomorph Imodel h u).val=u.val := by
  subst V
  intro u
  rfl

theorem sourceSphere_val (u : CellBoundary 3) : (sourceSphere u).val=u.val :=
  equalSetDiffeomorph_val 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere u

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def nativeArcColumns (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : E2 →L[ℝ] TangentSpace 𝓘(ℝ,E2) (γL t) :=
  (((ContinuousLinearMap.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1))+
    ((ContinuousLinearMap.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
      (CanonicalSphereArcNormal.canonicalNativeNormal γL t))).comp
    (euclideanCoordinates2 : E2 →L[ℝ] R2)

omit [T2Space X] in
theorem nativeArcColumns_apply (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (z : E2) :
    nativeArcColumns E t z=
      (euclideanCoordinates2 z 0) • (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)+
      (euclideanCoordinates2 z 1) • CanonicalSphereArcNormal.canonicalNativeNormal γL t := rfl

omit [T2Space X] in
/-- The explicit canonical source-model derivative cancels in the actual chart;
this is proved for that diffeomorphism, not asserted for arbitrary homeomorphisms. -/
theorem sourceArcFrame_eq_native (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    sourceArcFrame E t=(chartTangentEquiv 𝓘(ℝ,E2) (γL t)).toContinuousLinearMap.comp
      (nativeArcColumns E t) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := DFunLike.congr_fun (cell_source_chart_derivative (γL t))
    ((chartTangentEquiv 𝓘(ℝ,E2) (γL t)) (nativeArcColumns E t z))
  change (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere (γL t)))
    (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph (γL t)
      ((chartTangentEquiv 𝓘(ℝ,E2) (γL t)).symm
        ((chartTangentEquiv 𝓘(ℝ,E2) (γL t)) (nativeArcColumns E t z)))) =
      (chartTangentEquiv 𝓘(ℝ,E2) (γL t)) (nativeArcColumns E t z) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

omit [T2Space X] in
theorem nativeArcColumns_first (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    nativeArcColumns E t (euclideanCoordinates2.symm (Pi.single (0 : Fin 2) 1))=
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1 := by
  rw [nativeArcColumns_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp

omit [T2Space X] in
theorem nativeArcColumns_second (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) :
    nativeArcColumns E t (euclideanCoordinates2.symm (Pi.single (1 : Fin 2) 1))=
      CanonicalSphereArcNormal.canonicalNativeNormal γL t := by
  rw [nativeArcColumns_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp

/-- Literal ordered columns in the fixed Euclidean/Pi coordinates. -/
theorem source_matrix_det_columns (L : E2 →L[ℝ] E2) :
    (sourceJacobianMatrix L).det=
      normalDet (L (euclideanCoordinates2.symm (Pi.single (0 : Fin 2) 1)))
        (L (euclideanCoordinates2.symm (Pi.single (1 : Fin 2) 1))) := by
  rw [Matrix.det_fin_two]
  let e0 := euclideanCoordinates2.symm (Pi.single (0 : Fin 2) 1)
  let e1 := euclideanCoordinates2.symm (Pi.single (1 : Fin 2) 1)
  change (L e0) 0*(L e1) 1-(L e1) 0*(L e0) 1=
    (L e0) 0*(L e1) 1-(L e0) 1*(L e1) 0
  ring

/-- Nonzero determinant of the actual computed source frame is an output of
original regularity and canonical sphere independence, not a successful frame premise. -/
theorem sourceArcMatrix_det_ne_zero
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (sourceArcMatrix E t).det≠0 := by
  let D := (chartTangentEquiv 𝓘(ℝ,E2) (γL t)).toContinuousLinearMap
  have hi := CanonicalSphereArcNormal.canonicalNativeNormal_independent γL
    (actual_ribbon_curve_smooth E.edges.F.P) (same_original_left_gamma_regular A E t ht)
  have hm := hi.map' D.toLinearMap (D.ker_eq_bot.mpr (chartTangentEquiv 𝓘(ℝ,E2) (γL t)).injective)
  have hp : LinearIndependent ℝ
      ![D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1),D (CanonicalSphereArcNormal.canonicalNativeNormal γL t)] := by
    convert hm using 1
    ext j
    fin_cases j <;> rfl
  change (sourceJacobianMatrix (sourceArcFrame E t)).det≠0
  rw [source_matrix_det_columns,sourceArcFrame_eq_native]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [nativeArcColumns_first E t,nativeArcColumns_second E t]
  exact normal_det_ne_zero_of_independent _ _ hp

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.sourceArcMatrix_det_ne_zero
