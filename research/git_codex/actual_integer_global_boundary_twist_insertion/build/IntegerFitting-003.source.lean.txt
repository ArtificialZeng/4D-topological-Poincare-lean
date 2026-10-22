import IntegerGlobalTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerGlobalInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec
theorem multi_compact_fitting (m : ℤ) (τ : ℝ) (H : Set ActualBoundaryTwistStrip.Four) (hH : IsOpen H)
    (hc : ActualNativeTwistRoom.center∈H) :
    ∃ ε : ℝ, 0<ε ∧ ∃ V : Set ActualBoundaryTwistStrip.Plane, IsOpen V ∧ rectangle⊆V ∧
      ∀ q∈V, affine τ ε (straightBaseline q)∈H ∧ affine τ ε (multiPatch m q)∈H := by
  have hk : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  let K : Set ActualBoundaryTwistStrip.Four := straightBaseline '' rectangle ∪ multiPatch m '' rectangle
  have hK : IsCompact K := (hk.image ActualNativeTwistFitting.baseline_smooth.continuous).union
    (hk.image (integerFrequencyGeometryTarget_holds.2.2 m).1.continuous)
  have hD : Continuous (fun x : ActualBoundaryTwistStrip.Four=>x-offset τ) := by fun_prop
  obtain ⟨M,hM⟩ := (hK.image hD).isBounded.subset_ball (0:ActualBoundaryTwistStrip.Four)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hH.mem_nhds hc)
  let ε := d/(2*(|M|+1))
  have he : 0<ε := by dsimp [ε]; positivity
  have heq : ε*(|M|+1)=d/2 := by dsimp [ε]; field_simp
  have hfit : ∀ x∈K, affine τ ε x∈H := by
    intro x hx
    have hxM := hM (mem_image_of_mem (fun x : ActualBoundaryTwistStrip.Four=>x-offset τ) hx)
    have hn : ‖x-offset τ‖ < |M|+1 := by
      have : ‖x-offset τ‖<M := by simpa [Metric.mem_ball,dist_eq_norm] using hxM
      linarith [le_abs_self M]
    apply hball
    rw [Metric.mem_ball,affine_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have := mul_lt_mul_of_pos_left hn he
    linarith
  let V : Set ActualBoundaryTwistStrip.Plane := (affine τ ε ∘ straightBaseline) ⁻¹' H ∩
    (affine τ ε ∘ multiPatch m) ⁻¹' H
  have hV : IsOpen V :=
    (hH.preimage ((affine_smooth τ ε).continuous.comp ActualNativeTwistFitting.baseline_smooth.continuous)).inter
      (hH.preimage ((affine_smooth τ ε).continuous.comp (integerFrequencyGeometryTarget_holds.2.2 m).1.continuous))
  refine ⟨ε,he,V,hV,?_,?_⟩
  · intro q hq
    exact ⟨hfit _ (Or.inl (mem_image_of_mem _ hq)),hfit _ (Or.inr (mem_image_of_mem _ hq))⟩
  · intro q hq; exact hq

theorem multi_native_fit (room : NativeRoom A E W F N B) (τ : ℝ) (m : ℤ)
    (U : Set X) (hU : IsOpen U) (hc : room.chart ActualNativeTwistRoom.center∈U) :
    ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane, multiFittingLaws room U τ ε m V := by
  let H : Set ActualBoundaryTwistStrip.Four :=
    (room.chart.source ∩ room.chart ⁻¹' U) ∩ box room.delta
  have hH : IsOpen H :=
    (room.chart.continuousOn.isOpen_inter_preimage room.chart.open_source hU).inter (box_open _)
  have hcenter : ActualNativeTwistRoom.center∈H := by
    refine ⟨⟨room.center_source,hc⟩,?_⟩
    simp [box,ActualNativeTwistRoom.center,room.positive]
  obtain ⟨ε,he,V,hV,hrect,hfit⟩ := multi_compact_fitting m τ H hH hcenter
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
  refine ⟨ε,V,he,hV,hrect,hg,?_,?_⟩
  · intro q hq
    exact ⟨(hfit q hq).1.1.1,(hfit q hq).2.1.1,(hfit q hq).1.1.2,(hfit q hq).2.1.2⟩
  · intro q hq
    have hh := hbox q (hrect hq)
    obtain ⟨hk,hm,_⟩ := room.baseline (time τ ε q) (ε*q.2) hh.1 hh.2
    have hs : 0≤ε*q.2 := mul_nonneg he.le hq.2.1
    have hs1 : ε*q.2<room.delta := (le_abs_self _).trans_lt hh.2
    exact ⟨hh.1,hh.2,hk,hm,room.source_side _ _ hh.1 hs hs1,
      fun hv=>room.source_interior _ _ hh.1 (mul_pos he hv) hs1⟩

theorem selected_integer_isolated_fit (U : Set X) (hU : IsOpen U)
    (hc : A.arcs.leftExtension (1/2)∈U) (m : ℤ) :
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε : ℝ)
      (V : Set ActualBoundaryTwistStrip.Plane),
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ collarReadout room ∧
      IsOpen Ui ∧ B.beta p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      multiFittingLaws room Ui τ ε m V := by
  obtain ⟨room⟩ := ActualNativeTwistRoomFull.native_room A γL γR E W F N B
  have hcenter : room.chart ActualNativeTwistRoom.center=B.beta p0 :=
    room.center_value.trans (beta_p0 B).symm
  have hread := collarReadout_holds room
  obtain ⟨Ui,hUi,hp,hdis⟩ := original_exterior_isolation B (sourcePatch room.delta) hread.1 hread.2.1
  let J := Ui∩U
  have hJ : IsOpen J := hUi.inter hU
  have hpJ : B.beta p0∈J := ⟨hp,by rw [beta_p0]; exact hc⟩
  obtain ⟨τ,h0,h1,ht,hder,_⟩ := crossing_parameter
  obtain ⟨ε,V,hf⟩ := multi_native_fit room τ m J hJ (by rw [hcenter];exact hpJ)
  exact ⟨room,J,τ,ε,V,hcenter,hread,hJ,hpJ,inter_subset_right,
    hdis.mono_left inter_subset_left,h0,h1,ht,hder,hf⟩
#print axioms multi_native_fit
#print axioms selected_integer_isolated_fit
end Poincare4D.ActualIntegerGlobalInsertion
