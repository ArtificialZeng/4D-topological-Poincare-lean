import UniformCompactCore
import IntegerFitting

/-! Exact raw uniform fitting / insertion propositions. Frozen before proofs.
No successful room, fitted map, frame, orientation or Euler equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerUniformFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualIntegerGlobalInsertionSpec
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


/-- ONE native scale fits every actual integer patch in the same requested room. -/
theorem uniform_native_fit (room : NativeRoom A E W F N B) (τ : ℝ)
    (U : Set X) (hU : IsOpen U) (hc : room.chart ActualNativeTwistRoom.center∈U) :
    ∃ ε : ℝ, 0<ε ∧ ∀ m : ℤ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
      multiFittingLaws room U τ ε m V := by
  let H : Set ActualBoundaryTwistStrip.Four :=
    (room.chart.source ∩ room.chart ⁻¹' U) ∩ box room.delta
  have hH : IsOpen H :=
    (room.chart.continuousOn.isOpen_inter_preimage room.chart.open_source hU).inter (box_open _)
  have hcenter : ActualNativeTwistRoom.center∈H := by
    refine ⟨⟨room.center_source,hc⟩,?_⟩
    simp [box,ActualNativeTwistRoom.center,room.positive]
  obtain ⟨ε,he,hall⟩ := uniformCompactFittingTarget_holds τ H hH hcenter
  refine ⟨ε,he,?_⟩
  intro m
  obtain ⟨V,hV,hrect,hfit⟩ := hall m
  have hbox : ∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta := by
    intro q hq
    simpa [box,affine_baseline,room.positive] using (hfit q hq).1.2
  have hbase : EqOn (nativeBaseline room τ ε)
      (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V := by
    intro q hq
    have hh := hbox q hq
    simpa [nativeBaseline,affine_baseline,oldSource] using (room.baseline _ _ hh.1 hh.2).2.2
  have hg : originalGermLaws room τ ε V := by
    refine ⟨hbox,hbase,?_⟩
    intro sg q hq
    have heq : nativePatch room τ ε sg q=nativeBaseline room τ ε q :=
      congrArg (fun x : ActualBoundaryTwistStrip.Four=>room.chart (affine τ ε x)) (patch_germ sg q hq.2)
    exact heq.trans (hbase hq.1)
  refine ⟨V,he,hV,hrect,hg,?_,?_⟩
  · intro q hq
    exact ⟨(hfit q hq).1.1.1,(hfit q hq).2.1.1,(hfit q hq).1.1.2,(hfit q hq).2.1.2⟩
  · intro q hq
    have hh := hbox q (hrect hq)
    obtain ⟨hk,hm,_⟩ := room.baseline (time τ ε q) (ε*q.2) hh.1 hh.2
    have hs : 0≤ε*q.2 := mul_nonneg he.le hq.2.1
    have hs1 : ε*q.2<room.delta := (le_abs_self _).trans_lt hh.2
    exact ⟨hh.1,hh.2,hk,hm,room.source_side _ _ hh.1 hs hs1,
      fun hv=>room.source_interior _ _ hh.1 (mul_pos he hv) hs1⟩

/-- Original geometry chooses room, isolation, τ and ε BEFORE the integer m. -/
theorem originalUniformFittingTarget_holds : originalUniformFittingTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B U hU hc
  obtain ⟨room⟩ := ActualNativeTwistRoomFull.native_room A γL γR E W F N B
  have hcenter : room.chart ActualNativeTwistRoom.center=B.beta p0 :=
    room.center_value.trans (beta_p0 B).symm
  have hread := collarReadout_holds room
  obtain ⟨Ui,hUi,hp,hdis⟩ := original_exterior_isolation B
    (sourcePatch room.delta) hread.1 hread.2.1
  let J := Ui∩U
  have hJ : IsOpen J := hUi.inter hU
  have hpJ : B.beta p0∈J := ⟨hp,by rw [beta_p0]; exact hc⟩
  obtain ⟨τ,h0,h1,ht,hder,_⟩ := crossing_parameter
  obtain ⟨ε,he,hall⟩ := uniform_native_fit room τ J hJ (by rw [hcenter]; exact hpJ)
  exact ⟨room,J,τ,ε,hcenter,hread,hJ,hpJ,inter_subset_right,
    hdis.mono_left inter_subset_left,h0,h1,ht,hder,he,hall⟩

#print axioms uniform_native_fit
#print axioms originalUniformFittingTarget_holds
end Poincare4D.ActualIntegerUniformFitting
