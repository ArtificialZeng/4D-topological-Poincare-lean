import WholeSourceChain
import WholeCanonical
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

theorem lower_lift_time_cast
    (ν : (t : ℝ)→TangentSpace 𝓘(ℝ,E2) (γL t))
    {t u : ℝ} (h : t=u) :
    tangentSpaceCast JFour (normalSlice O T a (γL t)) (normalSlice O T a (γL u))
      (lowerNativeLift O T a γL ν t)=lowerNativeLift O T a γL ν u := by
  cases h
  rfl

theorem changed_nonzero (room : NativeRoom A E W F N B) (ε τ : ℝ)
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (sg : Bool) (beta : ℂ→X) (G : TwistGeometry room ε τ sg beta)
    (p : Frontier) (hp : (frontierBase p:ℂ)∈G.changed)
    (hb : ChangedBottom room ε τ p) :
    (Submodule.Quotient.mk (transportedLift theta beta p) :
      DiskNormalQuotient beta (frontierBase p))≠0 := by
  obtain ⟨u,hu,t,ht,h0,h1,hfit,rfl,hcoord⟩ := hb
  let z : ℂ := frontierBase (lowerFrontier t)
  let f := ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg
  let k := inverseSource ε τ
  have hsource := G.patch_source z hp
  have hopen : IsOpen (patchSource room ε τ sg) :=
    room.chart.open_source.preimage (scaled_model_smooth ε τ sg).continuous
  have hf := ((native_patch_smooth room ε τ sg).contMDiffAt
    (hopen.mem_nhds hsource)).mdifferentiableAt (by norm_num)
  have hk : MDifferentiableAt IPlane patchPlaneModel k z :=
    (inverseSource_smooth ε τ).contMDiff.mdifferentiableAt (by norm_num)
  obtain ⟨hpoint,_hactual,hq⟩ := prescribed_lower_bottom room ε τ sg u hu hfit
  dsimp only [physicalTime] at ht
  let v : TangentSpace JFour (f (k z)) :=
    tangentSpaceCast JFour (f (u,0)) (f (k z))
      (hpoint.symm ▸ lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ)) :
        TangentSpace JFour (ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg (u,0)))
  have hq' : (Submodule.Quotient.mk v : TangentSpace JFour (f (k z)) ⧸
      (mfderiv patchPlaneModel JFour f (k z)).range)≠0 := by
    dsimp only [v]
    change k z=(u,0) at hcoord
    rw [hcoord]
    exact hq
  have hcomp := quotient_nonzero_composite f k z hf hk v hq'
  have hgerm : beta =ᶠ[𝓝 z] f ∘ k := by
    filter_upwards [G.changed_open.mem_nhds hp] with w hw
    exact G.patch_germ hw
  have hnew := quotient_nonzero_germ beta (f ∘ k) z hgerm v hcomp
  have hn : room.sphere.normal=canonicalNativeNormal γL := funext (canonical_normal_equal room)
  have hvector : transportedLift theta beta (lowerFrontier t)=
      theta.sign • tangentSpaceCast JFour (f (k z)) (beta z) v := by
    rw [transportedLift,literal_lower_middle theta hlit t h0 h1,←hn]
    dsimp only [v]
    change tangentSpaceCast JFour (normalSlice O T a (γL t)) (beta z)
      (theta.sign • lowerNativeLift O T a γL room.sphere.normal t)=
      theta.sign • tangentSpaceCast JFour (f (u,0)) (beta z)
        (hpoint.symm ▸ lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ)) :
        TangentSpace JFour (ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg (u,0)))
    rw [cast_transport hpoint.symm]
    rw [←lower_lift_time_cast room.sphere.normal ht.symm]
    rfl
  rw [hvector]
  change theta.sign • (Submodule.Quotient.mk
    (tangentSpaceCast JFour (f (k z)) (beta z) v) : DiskNormalQuotient beta z)≠0
  exact smul_ne_zero (theta_sign_ne_zero theta) hnew

end Poincare4D.ActualTwistedWholePrescribedSection
