import TwistedNativeDifferential
import TwistedModelBottom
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


theorem bottom_source (room : NativeRoom A E W F N B) (ε τ u : ℝ) (σ : Bool)
    (hu : |(1/2+ε*(u-τ))-1/2|<room.delta) :
    (u,0)∈patchSource room ε τ σ := by
  change affine ε τ (modelPatch σ (u,0))∈room.chart.source
  rw [affine_model_bottom]
  apply room.source_box
  exact ⟨hu,by simpa using room.positive,by simpa using room.positive,by simpa using room.positive⟩

theorem native_bottom_coordinate_class (room : NativeRoom A E W F N B) (ε τ u : ℝ)
    (σ : Bool) (hu : |(1/2+ε*(u-τ))-1/2|<room.delta) :
    (Submodule.Quotient.mk
      (mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1) :
        NewPatchQuotient room ε τ σ (u,0))≠0 := by
  intro hz
  rw [Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨v,hv⟩ := hz
  change mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) (u,0) v=
    mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1 at hv
  rw [native_patch_derivative room ε τ σ (u,0) (bottom_source room ε τ u σ hu)] at hv
  apply model_bottom_not_range σ u
  refine ⟨ε • v,?_⟩
  change fderiv ℝ (modelPatch σ) (u,0) (ε • v)=ClosedBoundaryTwistPatch.e1
  apply chart_derivative_injective room.chart room.smooth room.inverse_smooth
    (affine ε τ (modelPatch σ (u,0))) (bottom_source room ε τ u σ hu)
  rw [map_smul]
  exact hv

theorem fiber_trans {x y z : X} (h : x=y) (k : y=z) (v : TangentSpace JFour x) :
    (h.trans k) ▸ v = k ▸ (h ▸ v) := by cases h; cases k; rfl

theorem fiber_symm_cancel {x y : X} (h : x=y) (v : TangentSpace JFour x) :
    h.symm ▸ (h ▸ v)=v := by cases h; rfl

theorem chart_vector_transport (e : OpenPartialHomeomorph ActualBoundaryTwistStrip.Four X)
    {x y : ActualBoundaryTwistStrip.Four} (h : x=y) :
    (congrArg e h) ▸ mfderiv sourceModel JFour e x ClosedBoundaryTwistPatch.e1=
      mfderiv sourceModel JFour e y ClosedBoundaryTwistPatch.e1 := by cases h; rfl

theorem prescribed_lower_bottom (room : NativeRoom A E W F N B) (ε τ : ℝ) :
    BottomOutput room ε τ := by
  intro σ u _hu hfit
  let t : ℝ := 1/2+ε*(u-τ)
  have hx : affine ε τ (modelPatch σ (u,0))=![t,0,0,0] := affine_model_bottom σ ε τ u
  obtain ⟨haxis,hcanonical⟩ := room.canonical_lift t hfit
  have hpoint : nativePatch room ε τ σ (u,0)=normalSlice O T a (γL t) :=
    (congrArg room.chart hx).trans haxis
  let v : TangentSpace JFour (nativePatch room ε τ σ (u,0)) :=
    mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1
  have hactual : hpoint ▸ v=lowerNativeLift O T a γL room.sphere.normal t := by
    change ((congrArg room.chart hx).trans haxis) ▸
      mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1= _
    rw [fiber_trans,chart_vector_transport room.chart hx]
    exact hcanonical
    all_goals exact congrArg room.chart hx
  refine ⟨hpoint,hactual,?_⟩
  have heq : (hpoint.symm ▸ lowerNativeLift O T a γL room.sphere.normal t :
      TangentSpace JFour (nativePatch room ε τ σ (u,0)))=v := by
    rw [←hactual]
    exact fiber_symm_cancel hpoint v
  rw [heq]
  exact native_bottom_coordinate_class room ε τ u σ hfit
end Poincare4D.ActualTwistedPrescribedLowerSection
