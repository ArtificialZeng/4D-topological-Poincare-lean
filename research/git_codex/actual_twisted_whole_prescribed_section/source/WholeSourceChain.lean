import WholeUnchanged
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedWholePrescribedSection
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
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


open ActualTwistedPrescribedLowerSection

theorem inverseSource_smooth (ε τ : ℝ) : ContDiff ℝ ∞ (inverseSource ε τ) := by
  have hp : ContDiff ℝ ∞ (lowerRibbonSource.symm ∘ planeCoordinates) :=
    ribbon_sources_smooth.2.1.comp planeCoordinates.contDiff
  exact ((hp.snd.sub contDiff_const).div_const ε |>.add contDiff_const).prodMk
    (hp.fst.div_const ε)

theorem cast_transport {x y z : X} (h : x=y) (v : TangentSpace JFour x) :
    tangentSpaceCast JFour y z (h ▸ v)=tangentSpaceCast JFour x z v := by
  cases h
  rfl

/-- Local chain rule gives range inclusion in the actual modified tangent
plane, without assuming the desired quotient section. -/
theorem quotient_nonzero_composite
    (f : ActualBoundaryTwistStrip.Plane→X) (k : ℂ→ActualBoundaryTwistStrip.Plane)
    (z : ℂ) (hf : MDifferentiableAt patchPlaneModel JFour f (k z))
    (hk : MDifferentiableAt IPlane patchPlaneModel k z)
    (v : TangentSpace JFour (f (k z)))
    (hv : (Submodule.Quotient.mk v : TangentSpace JFour (f (k z)) ⧸
      (mfderiv patchPlaneModel JFour f (k z)).range)≠0) :
    (Submodule.Quotient.mk v : DiskNormalQuotient (f ∘ k) z)≠0 := by
  intro hz
  apply hv
  rw [Submodule.Quotient.mk_eq_zero] at hz ⊢
  obtain ⟨w,hw⟩ := hz
  rw [mfderiv_comp z hf hk] at hw
  exact ⟨mfderiv IPlane patchPlaneModel k z w,hw⟩

end Poincare4D.ActualTwistedWholePrescribedSection
