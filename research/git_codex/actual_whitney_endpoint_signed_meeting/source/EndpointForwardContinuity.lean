import EndpointNormalReading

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

omit [T2Space X] in
/-- The true forward arc jet is continuous at every actual point in the second tube. -/
theorem forward_normal_velocity_continuousAt_in_tube
    (_E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hpoint : A.arcs.leftExtension t ∈ Q) :
    ContinuousAt (fun q : ℝ =>
      mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension q)
        (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension q 1)) t := by
  let input : ℝ → TangentBundle 𝓘(ℝ,ℝ) ℝ := fun q =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm (q,1)
  have hinput : Continuous input :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  let u : ℝ → TangentBundle JFour X := fun q =>
    ⟨A.arcs.leftExtension q,mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.leftExtension q 1⟩
  have hu : Continuous u :=
    (A.arcs.left_smooth.continuous_tangentMap (by simp)).comp hinput
  have hN : ContMDiffAt JFour 𝓘(ℝ,E2) ∞ (ambientNormal Q S) (u t).1 :=
    ambientNormal_smoothAt Q S hpoint
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ,E2) E2 => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ,E2) (n:=∞)).continuous
  exact hsnd.continuousAt.comp
    ((hN.continuousAt_tangentMap (x₀:=u t) (by simp)).comp hu.continuousAt)

/-- Continuity of the literal determinant at the actual endpoint is not an extra raw premise. -/
theorem forward_normal_determinant_continuousAt_in_tube
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hpoint : A.arcs.leftExtension t ∈ Q) :
    ContinuousAt (forwardNormalDeterminant E) t := by
  have hfirst := forward_normal_velocity_continuousAt_in_tube E t hpoint
  have hsecond := canonical_second_reading_continuousAt_in_tube E t hpoint
  have hdet : Continuous (fun z : E2 × E2 => normalDet z.1 z.2) := by
    simp only [normalDet]
    fun_prop
  exact hdet.continuousAt.comp (hfirst.prodMk hsecond)

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.forward_normal_determinant_continuousAt_in_tube
