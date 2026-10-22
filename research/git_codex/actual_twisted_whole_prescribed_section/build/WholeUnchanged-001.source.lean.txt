import TwistedWholeTarget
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

theorem quotient_nonzero_germ (f g : ℂ→X) (z : ℂ)
    (h : f =ᶠ[𝓝 z] g) (v : TangentSpace JFour (g z))
    (hv : (Submodule.Quotient.mk v : DiskNormalQuotient g z)≠0) :
    (Submodule.Quotient.mk (tangentSpaceCast JFour (g z) (f z) v) :
      DiskNormalQuotient f z)≠0 := by
  intro hz
  apply hv
  rw [Submodule.Quotient.mk_eq_zero] at hz ⊢
  obtain ⟨w,hw⟩ := hz
  refine ⟨w,?_⟩
  have hd := h.mfderiv_eq (I:=IPlane) (I':=JFour)
  change mfderiv IPlane JFour f z=mfderiv IPlane JFour g z at hd
  change mfderiv IPlane JFour f z w=v at hw
  rw [hd] at hw
  exact hw

theorem unchanged_nonzero (room : NativeRoom A E W F N B) (ε τ : ℝ)
    (theta : WholeBoundarySection B) (sg : Bool) (beta : ℂ→X)
    (G : TwistGeometry room ε τ sg beta) (p : Frontier)
    (hp : (frontierBase p:ℂ)∈G.unchanged) :
    (Submodule.Quotient.mk (transportedLift theta beta p) :
      DiskNormalQuotient beta (frontierBase p))≠0 := by
  apply quotient_nonzero_germ beta B.beta (frontierBase p) _ (theta.lift p) (theta.nonzero p)
  filter_upwards [G.unchanged_open.mem_nhds hp] with z hz
  exact G.old_germ hz

end Poincare4D.ActualTwistedWholePrescribedSection
