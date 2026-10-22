import AffineCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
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


theorem box_open (δ : ℝ) : IsOpen (box δ) := by
  unfold box
  have h (i : Fin 4) (c : ℝ) : IsOpen {q : ActualBoundaryTwistStrip.Four | |q i-c|<δ} :=
    isOpen_lt (by fun_prop) continuous_const
  simpa only [sub_zero,Set.setOf_and] using (h 0 (1/2)).inter ((h 1 0).inter ((h 2 0).inter (h 3 0)))

theorem native_fit (room : NativeRoom A E W F N B) (τ : ℝ)
    (U : Set X) (hU : IsOpen U) (hc : room.chart ActualNativeTwistRoom.center∈U) :
    ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane, fittingData room U τ ε V := by
  let H : Set ActualBoundaryTwistStrip.Four :=
    (room.chart.source ∩ room.chart ⁻¹' U) ∩ box room.delta
  have hH : IsOpen H :=
    (room.chart.continuousOn.isOpen_inter_preimage room.chart.open_source hU).inter (box_open _)
  have hcenter : ActualNativeTwistRoom.center∈H := by
    refine ⟨⟨room.center_source,hc⟩,?_⟩
    simp [box,ActualNativeTwistRoom.center,room.positive]
  obtain ⟨ε,he,V,hV,hrect,hfit⟩ := common_compact_fitting τ H hH hcenter
  refine ⟨ε,V,he,hV,hrect,⟨affineEquiv τ ε he,affineEquiv_apply τ ε he⟩,?_,?_,?_⟩
  · intro q hq; exact ⟨(hfit q hq).1.1.1,fun sg=>(hfit q hq).2 sg |>.1.1⟩
  · intro q hq; exact ⟨(hfit q (hrect hq)).1.1.2,fun sg=>(hfit q (hrect hq)).2 sg |>.1.2⟩
  · intro q hq
    have hb := (hfit q (hrect hq)).1.2
    have hh : |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta := by
      simpa [box,affine_baseline,room.positive] using hb
    obtain ⟨hk,hm,_⟩ := room.baseline (time τ ε q) (ε*q.2) hh.1 hh.2
    have hs : 0≤ε*q.2 := mul_nonneg he.le hq.2.1
    have hs1 : ε*q.2<room.delta := (le_abs_self _).trans_lt hh.2
    exact ⟨hh.1,hh.2,hk,hm,room.source_side _ _ hh.1 hs hs1,
      fun hv=>room.source_interior _ _ hh.1 (mul_pos he hv) hs1⟩
end Poincare4D.ActualNativeTwistFitting
