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


theorem chart_derivative_injective
    (e : OpenPartialHomeomorph ActualBoundaryTwistStrip.Four X)
    (hs : ContMDiffOn sourceModel JFour ∞ e e.source)
    (hi : ContMDiffOn JFour sourceModel ∞ e.symm e.target)
    (x : ActualBoundaryTwistStrip.Four) (hx : x∈e.source) :
    Injective (mfderiv sourceModel JFour e x) := by
  have hd : MDifferentiableAt sourceModel JFour e x :=
    (hs.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hdi : MDifferentiableAt JFour sourceModel e.symm (e x) :=
    (hi.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by norm_num)
  have hcomp := mfderiv_comp x hdi hd
  have he : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have heq : mfderiv sourceModel sourceModel (e.symm ∘ e) x=ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four := by
    rw [vector_mfderiv,he.fderiv_eq]
    exact fderiv_id
  have hleft := hcomp.symm.trans heq
  intro v w hvw
  have h := congrArg (mfderiv JFour sourceModel e.symm (e x)) hvw
  change ((mfderiv JFour sourceModel e.symm (e x)).comp (mfderiv sourceModel JFour e x)) v=
    ((mfderiv JFour sourceModel e.symm (e x)).comp (mfderiv sourceModel JFour e x)) w at h
  rw [hleft] at h
  exact h

theorem scaled_model_smooth (ε τ : ℝ) (σ : Bool) :
    ContDiff ℝ ∞ (affine ε τ ∘ modelPatch σ) := (affine_smooth ε τ).comp (model_smooth σ)

theorem native_patch_smooth (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool) :
    ContMDiffOn patchPlaneModel JFour ∞ (nativePatch room ε τ σ) (patchSource room ε τ σ) := by
  exact room.smooth.comp (scaled_model_smooth ε τ σ).contMDiff.contMDiffOn (fun q hq=>hq)

theorem native_patch_derivative (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool)
    (q : ℝ×ℝ) (hq : q∈patchSource room ε τ σ) :
    mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q=
      (mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ q))).comp
        ((ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four).comp (fderiv ℝ (modelPatch σ) q)) := by
  have hc : MDifferentiableAt sourceModel JFour room.chart (affine ε τ (modelPatch σ q)) := (room.smooth.contMDiffAt (room.chart.open_source.mem_nhds hq)).mdifferentiableAt (by norm_num)
  have hg : MDifferentiableAt patchPlaneModel sourceModel (affine ε τ ∘ modelPatch σ) q := (scaled_model_smooth ε τ σ).contMDiff.contMDiffAt.mdifferentiableAt (by norm_num)
  have he := mfderiv_comp q hc hg
  have hd := (affine_hasFDerivAt ε τ (modelPatch σ q)).comp q ((model_smooth σ).differentiable (by norm_num) q).hasFDerivAt
  change mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q=_ at he
  rw [vector_mfderiv,hd.fderiv] at he
  exact he

theorem native_patch_derivative_injective (room : NativeRoom A E W F N B) (ε τ : ℝ) (hε : 0<ε)
    (σ : Bool) (q : ℝ×ℝ) (hq : q∈patchSource room ε τ σ) :
    Injective (mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q) := by
  rw [native_patch_derivative room ε τ σ q hq]
  intro v w he
  have hc := chart_derivative_injective room.chart room.smooth room.inverse_smooth
    (affine ε τ (modelPatch σ q)) hq he
  have hs : ε • (fderiv ℝ (modelPatch σ) q v)=ε • (fderiv ℝ (modelPatch σ) q w) := hc
  exact model_derivative_injective σ q ((scaleEquiv ε hε.ne').injective hs)

theorem nativeDifferentialTarget_holds : nativeDifferentialTarget (B:=B) := by
  intro room ε τ hε
  refine ⟨fun x hx=>chart_derivative_injective room.chart room.smooth room.inverse_smooth x hx,?_⟩
  intro σ
  exact ⟨native_patch_smooth room ε τ σ,fun q hq=>⟨native_patch_derivative room ε τ σ q hq,
    native_patch_derivative_injective room ε τ hε σ q hq⟩⟩
end Poincare4D.ActualTwistedPrescribedLowerSection
