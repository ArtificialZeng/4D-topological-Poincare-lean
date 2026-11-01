import EndpointProjection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyEndpointSignedMeeting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch ActualWholeWhitneyBoundarySection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Actual second-normal determinant at any original transverse arc meeting is nonzero;
all rank and independent normal inputs are produced from the original geometry. -/
theorem forward_determinant_ne_zero_at_meeting
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) (htime : t∈Icc (0:ℝ) 1)
    (v : CellBoundary 3)
    (h : normalSlice O T a (γL t)=normalSlice Q S b v)
    (ht : TransverseSphereIntersections.MeetTransverseAt
      (normalSlice O T a) (normalSlice Q S b) (γL t) v h) :
    forwardNormalDeterminant E t≠0 := by
  let D := (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL t))).comp
    (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (γL t))
  have hD : Injective D := second_normal_first_slice_injective (γL t) v h ht
  have hγ := actual_ribbon_curve_smooth E.edges.F.P
  have hi := CanonicalSphereArcNormal.canonicalNativeNormal_independent γL hγ
    (same_original_left_gamma_regular A E t htime)
  have hmap : LinearIndependent ℝ
      (D ∘ ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1,CanonicalSphereArcNormal.canonicalNativeNormal γL t]) :=
    hi.map' D.toLinearMap (D.ker_eq_bot.mpr hD)
  have hipair : LinearIndependent ℝ
      ![D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1),D (CanonicalSphereArcNormal.canonicalNativeNormal γL t)] := by
    convert hmap using 1
    ext i
    fin_cases i <;> rfl
  have hn := normal_det_ne_zero_of_independent _ _ hipair
  change normalDet
    (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension t 1))
    (mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)
      (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))≠0
  rw [←same_original_left_arc_velocity A E t,←E.edges.F.left_arc t]
  exact hn

omit [T2Space X] in
/-- The selected original source curve has the actual original two endpoint preimages. -/
theorem original_left_gamma_endpoints
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    γL 0=A.u₀ ∧ γL 1=A.u₁ := by
  constructor
  · have h : (T (a,γL 0)).val=(T (a,A.u₀)).val :=
      (E.edges.F.left_arc 0).trans A.left_zero
    exact congrArg Prod.snd (T.injective (Subtype.ext h))
  · have h : (T (a,γL 1)).val=(T (a,A.u₁)).val :=
      (E.edges.F.left_arc 1).trans A.left_one
    exact congrArg Prod.snd (T.injective (Subtype.ext h))

/-- Both actual endpoint determinants are nonzero from actual transverse meetings,
not from an assigned coefficient, assumed sign or desired boundary frame. -/
theorem actual_endpoint_forward_determinants_ne_zero
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    forwardNormalDeterminant E 0≠0 ∧ forwardNormalDeterminant E 1≠0 := by
  have hu := original_left_gamma_endpoints E
  constructor
  · have hm : normalSlice O T a (γL 0)=normalSlice Q S b A.v₀ := by
      simpa only [hu.1] using A.meet₀
    have ht : TransverseSphereIntersections.MeetTransverseAt
        (normalSlice O T a) (normalSlice Q S b) (γL 0) A.v₀ hm := by
      simpa only [hu.1] using A.transverse₀
    exact forward_determinant_ne_zero_at_meeting E 0 (by constructor <;> norm_num) A.v₀ hm ht
  · have hm : normalSlice O T a (γL 1)=normalSlice Q S b A.v₁ := by
      simpa only [hu.2] using A.meet₁
    have ht : TransverseSphereIntersections.MeetTransverseAt
        (normalSlice O T a) (normalSlice Q S b) (γL 1) A.v₁ hm := by
      simpa only [hu.2] using A.transverse₁
    exact forward_determinant_ne_zero_at_meeting E 1 (by constructor <;> norm_num) A.v₁ hm ht

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.forward_determinant_ne_zero_at_meeting
