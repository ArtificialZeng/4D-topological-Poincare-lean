import OriginalSheetBridge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull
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




theorem inverse_source_derivative_surjective {τ ε : ℝ} (he : 0<ε)
    (q : ActualBoundaryTwistStrip.Plane) : Surjective (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)) := by
  have hd := fderiv_comp q ((inverseSource_smooth τ ε).differentiable (by simp) (sourceMap τ ε q))
    ((sourceMap_smooth τ ε).differentiable (by simp) q)
  have hid : inverseSource τ ε ∘ sourceMap τ ε=id := funext (inverse_source he)
  rw [hid,fderiv_id] at hd
  intro v
  exact ⟨fderiv ℝ (sourceMap τ ε) q v,(DFunLike.congr_fun hd v).symm⟩

theorem nativeSheetCrossingTarget_holds :
    nativeSheetCrossingTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε η V D h0 h1 ht hp hf hn hη hD hrect sg
  let q : ActualBoundaryTwistStrip.Plane := (τ,1/2)
  let y : ActualBoundaryTwistStrip.Plane := (1/2,extraTransverse sg ε)
  have hq : q∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  have hv : |y.2|<room.delta := by
    have hh := (hf.2.2.2.2.2.2 q hq).2.1
    cases sg <;> simpa [y,q,extraTransverse,div_eq_mul_inv] using hh
  have hty : |y.1-1/2|<room.delta := by simpa [y] using room.positive
  have hx : affine τ ε (patch sg q)=sheetInsert y := affine_crossing ht ε sg
  have hs : sheetInsert y∈room.chart.source := by
    rw [←hx]
    exact (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2 sg
  have hrep := replacement_rectangle room (τ:=τ) hf.1 hη hrect sg q hq
  obtain ⟨_,_,_,_,_,hcross,_,_⟩ := hn.1 sg
  have hmeet : normalSlice O T a (room.sphere.chart y)=replacement room τ ε η D sg (sourceMap τ ε q) :=
    hcross.symm.trans hrep.symm
  refine ⟨hmeet,?_⟩
  rw [ActualGlobalPostInsertionLedger.tangentTransport_eq_cast]
  change IsCompl (mfderiv IPlane JFour (replacement room τ ε η D sg) (sourceMap τ ε q)).range
    (mfderiv sphereModel JFour (normalSlice O T a) (room.sphere.chart y)).range
  obtain ⟨hpoint,hrange⟩ := original_sheet_range room y hty hv
  rw [ActualGlobalPostInsertionLedger.tangentTransport_eq_cast] at hrange
  change ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp sheetInsertDerivative).range=
    (mfderiv sphereModel JFour (normalSlice O T a) (room.sphere.chart y)).range at hrange
  have hmodel := scaled_model_complement sg τ ε hf.1 ht hp
  have hPhi := room_mdifferentiable room
  have hpush := isCompl_pushforward (mfderiv sourceModel JFour room.chart (sheetInsert y)).toLinearMap
    ⟨hPhi.mfderiv_injective hs,hPhi.mfderiv_surjective hs⟩
    (fderiv ℝ (affine τ ε ∘ patch sg) q).toLinearMap sheetInsertDerivative.toLinearMap hmodel
  have hr : (mfderiv IPlane JFour (replacement room τ ε η D sg) (sourceMap τ ε q)).range=
      ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp
        (fderiv ℝ (affine τ ε ∘ patch sg) q)).range := by
    rw [replacement_derivative room hf hn hη hD hrect sg q hq,hx]
    change ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp
      ((fderiv ℝ (affine τ ε ∘ patch sg) q).comp
        (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)))).range=_
    have hsur := inverse_source_derivative_surjective (τ:=τ) hf.1 q
    ext w
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := hsur v
      exact ⟨u,rfl⟩
  rw [hr,←hrange]
  exact hpush
end Poincare4D.ActualNativeSheetCrossing
