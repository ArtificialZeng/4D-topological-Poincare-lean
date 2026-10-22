import PastingCore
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




theorem room_mdifferentiable (room : NativeRoom A E W F N B) :
    room.chart.MDifferentiable sourceModel JFour :=
  ⟨room.smooth.mdifferentiableOn (by simp),room.inverse_smooth.mdifferentiableOn (by simp)⟩

theorem room_interior (room : NativeRoom A E W F N B) (x : ActualBoundaryTwistStrip.Four)
    (hx : x∈room.chart.source) : JFour.IsInteriorPoint (room.chart x) := by
  exact ((room_mdifferentiable room).mdifferentiableAt hx).isInteriorPoint_of_surjective_mfderiv
    ((room_mdifferentiable room).mfderiv_surjective hx) BoundarylessManifold.isInteriorPoint

theorem affine_hasFDerivAt (τ ε : ℝ) (x : ActualBoundaryTwistStrip.Four) :
    HasFDerivAt (affine τ ε) (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four) x := by
  have h0 : HasFDerivAt (fun w : ActualBoundaryTwistStrip.Four=>w) (ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four) x := hasFDerivAt_id x
  have h := ((h0.sub_const (offset τ)).const_smul ε).const_add ActualNativeTwistRoom.center
  convert h using 1
  · funext w; exact affine_eq τ ε w

theorem affine_rank {τ ε : ℝ} (he : 0<ε) (x : ActualBoundaryTwistStrip.Four) :
    Injective (fderiv ℝ (affine τ ε) x) := by
  rw [(affine_hasFDerivAt τ ε x).fderiv]
  exact smul_right_injective _ he.ne'

theorem patch_rank (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) : Injective (fderiv ℝ (patch sg) q) := by
  cases sg
  · exact ClosedBoundaryTwistPatch.patch_derivative_injective q
  · change Injective (fderiv ℝ Fplus q)
    rw [positive_fderiv]
    exact T_injective.comp (ClosedBoundaryTwistPatch.patch_derivative_injective q)

theorem native_patch_rank (room : NativeRoom A E W F N B) {τ ε : ℝ} (he : 0<ε)
    (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) (hs : affine τ ε (patch sg q)∈room.chart.source) :
    Injective (mfderiv planeModel JFour (nativePatch room τ ε sg) q) := by
  have hi : ContDiff ℝ ∞ (affine τ ε ∘ patch sg) := (affine_smooth τ ε).comp (ActualNativeTwistFitting.patch_smooth sg)
  have heq : nativePatch room τ ε sg=room.chart ∘ (affine τ ε ∘ patch sg) := rfl
  rw [heq,mfderiv_comp q ((room_mdifferentiable room).mdifferentiableAt hs)
    (hi.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    fderiv_comp q ((affine_smooth τ ε).differentiable (by simp) (x:=patch sg q))
      ((ActualNativeTwistFitting.patch_smooth sg).differentiable (by simp) (x:=q))]
  exact ((room_mdifferentiable room).mfderiv_injective hs).comp ((affine_rank he _).comp (patch_rank sg q))
end Poincare4D.ActualGlobalBoundaryTwistInsertion
