import TwistedLowerMain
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


/-- Expanded genuine native chart/affine/both-sign differential consumer. -/
theorem native_differential_raw_consumer :
∀ (room : NativeRoom A E W F N B) (ε τ : ℝ),
  0<ε → ((∀ x∈room.chart.source, Injective (mfderiv sourceModel JFour room.chart x)) ∧
  (∀ σ : Bool, ContMDiffOn patchPlaneModel JFour ∞ (nativePatch room ε τ σ) (patchSource room ε τ σ) ∧
    ∀ q∈patchSource room ε τ σ,
      mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q=
        (mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ q))).comp
          ((ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four).comp (fderiv ℝ (modelPatch σ) q)) ∧
      Injective (mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q))) := nativeDifferentialTarget_holds
/-- Expanded SAME original-data/NativeRoom consumer; internally selected common tau and literal canonical lift. -/
theorem twisted_lower_raw_consumer :
∀ (room : NativeRoom A E W F N B),
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ActualPositiveBoundaryTwist.positiveGeometryAt τ ∧
    ∀ ε : ℝ, 0<ε → ((∀ x∈room.chart.source, Injective (mfderiv sourceModel JFour room.chart x)) ∧
  (∀ σ : Bool, ContMDiffOn patchPlaneModel JFour ∞ (nativePatch room ε τ σ) (patchSource room ε τ σ) ∧
    ∀ q∈patchSource room ε τ σ,
      mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q=
        (mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ q))).comp
          ((ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four).comp (fderiv ℝ (modelPatch σ) q)) ∧
      Injective (mfderiv patchPlaneModel JFour (nativePatch room ε τ σ) q))) ∧ (∀ σ : Bool, ∀ u∈Icc (0:ℝ) 1, |(1/2+ε*(u-τ))-1/2|<room.delta →
    ∃ h : nativePatch room ε τ σ (u,0)=normalSlice O T a (γL (1/2+ε*(u-τ))),
      (h ▸ mfderiv sourceModel JFour room.chart (affine ε τ (modelPatch σ (u,0))) ClosedBoundaryTwistPatch.e1)=
        lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ)) ∧
      (Submodule.Quotient.mk
        (h.symm ▸ lowerNativeLift O T a γL room.sphere.normal (1/2+ε*(u-τ))) :
          NewPatchQuotient room ε τ σ (u,0))≠0) := twistedPrescribedLowerTarget_holds
theorem actual_patch_source_open (room : NativeRoom A E W F N B) (ε τ : ℝ) (σ : Bool) :
    IsOpen (patchSource room ε τ σ) :=
  room.chart.open_source.preimage (scaled_model_smooth ε τ σ).continuous
end Poincare4D.ActualTwistedPrescribedLowerSection
