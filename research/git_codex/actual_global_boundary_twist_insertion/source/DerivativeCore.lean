import ReplacementGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




theorem native_patch_derivative (room : NativeRoom A E W F N B) {τ ε : ℝ}
    (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hs : affine τ ε (patch sg q)∈room.chart.source) :
    mfderiv planeModel JFour (nativePatch room τ ε sg) q=
      (mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L fderiv ℝ (affine τ ε ∘ patch sg) q := by
  have hi : ContDiff ℝ ∞ (affine τ ε ∘ patch sg) := (affine_smooth τ ε).comp (ActualNativeTwistFitting.patch_smooth sg)
  change mfderiv planeModel JFour (room.chart ∘ (affine τ ε ∘ patch sg)) q=_
  rw [mfderiv_comp q ((room_mdifferentiable room).mdifferentiableAt hs)
    (hi.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  ext v; rfl

theorem replacement_derivative (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hn : nativeLaws room τ ε V)
    (hη : 0<η) (hD : IsOpen D) (hrect : rectangle⊆D) (sg : Bool)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    mfderiv IPlane JFour (replacement room τ ε η D sg) (sourceMap τ ε q)=
      (tangentSpaceCast JFour (nativePatch room τ ε sg q) (replacement room τ ε η D sg (sourceMap τ ε q)) :
        TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
        TangentSpace JFour (replacement room τ ε η D sg (sourceMap τ ε q))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
        ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))) := by
  have he := hf.1
  have hpoint := replacement_rectangle room (τ:=τ) he hη hrect sg q hq
  have hcast : (tangentSpaceCast JFour (nativePatch room τ ε sg q) (replacement room τ ε η D sg (sourceMap τ ε q)) :
        TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
        TangentSpace JFour (replacement room τ ε η D sg (sourceMap τ ε q)))=
        ContinuousLinearMap.id ℝ (TangentSpace JFour (nativePatch room τ ε sg q)) := by
    rw [hpoint]; rfl
  rw [hcast,ContinuousLinearMap.id_comp]
  have hd : inverseSource τ ε (sourceMap τ ε q)∈D := by rw [inverse_source he]; exact hrect hq
  have hv : 0≤(inverseSource τ ε (sourceMap τ ε q)).2 := by rw [inverse_source he]; exact hq.2.1
  rw [(replacement_positive_germ room hη hD sg _ hd hv).mfderiv_eq]
  have hi := ((hn.1 sg).1 q (hf.2.2.1 hq)).contMDiffAt (hf.2.1.mem_nhds (hf.2.2.1 hq))
  rw [mfderiv_comp _ (by simpa only [inverse_source he] using hi.mdifferentiableAt (by simp))
    ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,inverse_source he,
    native_patch_derivative room sg q ((hf.2.2.2.2.1 _ (hf.2.2.1 hq)).2 sg),ContinuousLinearMap.comp_assoc]
  simp only [Function.comp_apply,inverse_source he,hcast,ContinuousLinearMap.id_comp]
  ext v; rfl
end Poincare4D.ActualGlobalBoundaryTwistInsertion
