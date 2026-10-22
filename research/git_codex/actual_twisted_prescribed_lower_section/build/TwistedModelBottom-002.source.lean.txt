import TwistedAffine
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedPrescribedLowerSection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}


abbrev ModelPatchQuotient (σ : Bool) (q : ℝ×ℝ) :=
  ActualBoundaryTwistStrip.Four ⧸ (fderiv ℝ (modelPatch σ) q).range
/-- The original collar quotient is a distinct object from NewPatchQuotient. -/
abbrev OldCollarQuotient (t : ℝ) :=
  TangentSpace JFour (W.collar.map (diam t)) ⧸
    (mfderiv planeModel JFour W.collar.map (diam t)).range

theorem negative_bottom_class (u : ℝ) :
    (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : ClosedBoundaryTwistPatch.Q (u,0))≠0 := by
  intro hz
  have h := (quotient_zero_iff (u,0)).mp hz
  have hb : Real.cos (angle u)=0 := by
    simpa [b_formula,amplitude_deriv_low (by norm_num : (0:ℝ)<1/2)] using h.1
  have hs : Real.sin (angle u)=0 := by
    have hd := h.2
    simp [d_formula,amplitude_low (by norm_num : (0:ℝ)≤1/2),
      amplitude_deriv_low (by norm_num : (0:ℝ)<1/2)] at hd
    linarith
  have ht := Real.sin_sq_add_cos_sq (angle u)
  norm_num [hb,hs] at ht

theorem model_bottom_class (σ : Bool) (u : ℝ) :
    (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : ModelPatchQuotient σ (u,0))≠0 := by
  cases σ
  · exact negative_bottom_class u
  · change (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : ActualPositiveBoundaryTwist.Qplus (u,0))≠0
    intro hz
    exact negative_bottom_class u ((ActualPositiveBoundaryTwist.positive_zero_iff (u,0)).mp hz)

theorem model_bottom_not_range (σ : Bool) (u : ℝ) :
    ClosedBoundaryTwistPatch.e1∉(fderiv ℝ (modelPatch σ) (u,0)).range := by
  rw [←Submodule.Quotient.mk_eq_zero]
  exact model_bottom_class σ u

end Poincare4D.ActualTwistedPrescribedLowerSection
