import IntegerPasting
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
theorem multi_native_smoothAt (room : NativeRoom A E W F N B) (m : ℤ) {τ ε : ℝ}
    (q : ActualBoundaryTwistStrip.Plane) (hs : affine τ ε (multiPatch m q)∈room.chart.source) :
    ContMDiffAt planeModel JFour ∞ (multiNative room τ ε m) q := by
  change ContMDiffAt planeModel JFour ∞ (room.chart ∘ (affine τ ε ∘ multiPatch m)) q
  exact ((room.smooth _ hs).contMDiffAt (room.chart.open_source.mem_nhds hs)).comp q
    (((affine_smooth τ ε).comp (integerFrequencyGeometryTarget_holds.2.2 m).1).contMDiff.contMDiffAt)

theorem multi_native_derivative (room : NativeRoom A E W F N B) (m : ℤ) {τ ε : ℝ}
    (q : ActualBoundaryTwistStrip.Plane) (hs : affine τ ε (multiPatch m q)∈room.chart.source) :
    mfderiv planeModel JFour (multiNative room τ ε m) q=
      (mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q))) ∘L
        fderiv ℝ (affine τ ε ∘ multiPatch m) q := by
  have hi := (affine_smooth τ ε).comp (integerFrequencyGeometryTarget_holds.2.2 m).1
  change mfderiv planeModel JFour (room.chart ∘ (affine τ ε ∘ multiPatch m)) q=_
  rw [mfderiv_comp q ((room_mdifferentiable room).mdifferentiableAt hs)
    (hi.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  ext v; rfl

theorem multi_native_rank (room : NativeRoom A E W F N B) (m : ℤ) {τ ε : ℝ} (he : 0<ε)
    (q : ActualBoundaryTwistStrip.Plane) (hs : affine τ ε (multiPatch m q)∈room.chart.source) :
    Injective (mfderiv planeModel JFour (multiNative room τ ε m) q) := by
  rw [multi_native_derivative room m q hs,
    fderiv_comp q ((affine_smooth τ ε).differentiable (by simp) (x:=multiPatch m q))
      ((integerFrequencyGeometryTarget_holds.2.2 m).1.differentiable (by simp) (x:=q))]
  exact ((room_mdifferentiable room).mfderiv_injective hs).comp
    ((affine_rank he _).comp ((integerFrequencyGeometryTarget_holds.2.2 m).2.1 q))

theorem multi_uncut_germ (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (hη : 0<η) (hD : IsOpen D)
    (z : ℂ) (hd : inverseSource τ ε z∈D) (hp : -η/2<(inverseSource τ ε z).2) :
    multiReplacement room τ ε η D m =ᶠ[𝓝 z] multiNative room τ ε m ∘ inverseSource τ ε := by
  have hi := (inverseSource_smooth τ ε).continuous
  filter_upwards [(hD.preimage hi).mem_nhds hd,
    (isOpen_lt continuous_const (continuous_snd.comp hi)).mem_nhds hp] with w hw hvw
  change -η/2<(inverseSource τ ε w).2 at hvw
  change multiReplacement room τ ε η D m w=multiNative room τ ε m (inverseSource τ ε w)
  rw [multi_replacement_local room m (τ:=τ) (ε:=ε) (η:=η) (D:=D) (z:=w)
    (show inverseSource τ ε w∈D from hw),multi_cut_plateau hη m _ hvw.le]
  rfl

theorem multi_replacement_rank (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} {U : Set X}
    (hf : multiFittingLaws room U τ ε m V) (hη : 0<η)
    (hD : IsOpen D) (hKD : sourceSupport η⊆D) (hDV : D⊆V)
    (z : ℂ) (hz : planeCoordinates z∈lens) :
    Injective (mfderiv IPlane JFour (multiReplacement room τ ε η D m) z) := by
  have he := hf.1
  by_cases hd : inverseSource τ ε z∈D
  · have hq : planeCoordinates (sourceMap τ ε (inverseSource τ ε z))∈lens := by rw [source_inverse he]; exact hz
    have hv := source_lens_side he _ hq
    have hp : -η/2<(inverseSource τ ε z).2 := by linarith
    rw [(multi_uncut_germ room m hη hD z hd hp).mfderiv_eq]
    have hs := (hf.2.2.2.2.1 _ (hDV hd)).2.1
    have hi := multi_native_smoothAt room m _ hs
    rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (multi_native_rank room m he _ hs).comp (inverseSource_rank he z)
  · have hk : inverseSource τ ε z∉sourceSupport η := fun h=>hd (hKD h)
    rw [(multi_replacement_outside_germ room m he hη hf.2.2.2.1 hDV hk).mfderiv_eq]
    exact B.rank z hz

theorem multi_replacement_interior (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane}
    (hsource : ∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source)
    (z : ℂ) (hz : planeCoordinates z∈lens) :
    JFour.IsInteriorPoint (multiReplacement room τ ε η D m z) := by
  by_cases hd : inverseSource τ ε z∈D
  · rw [multi_replacement_local room m hd]
    exact room_interior room _ (hsource _ hd)
  · simpa [multiReplacement,hd] using B.interior_target z hz

theorem multi_replacement_boundary (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (z : ℂ)
    (hz : planeCoordinates z∈frontier lens) : multiReplacement room τ ε η D m z=B.beta z := by
  by_cases hd : inverseSource τ ε z∈D
  · let q := inverseSource τ ε z
    have hq : sourceMap τ ε q=z := source_inverse he z
    have hmem : planeCoordinates (sourceMap τ ε q)∈lens := by
      rw [hq]; exact lens_closed.frontier_subset hz
    have hv := source_lens_side he q hmem
    have hb := hg.1 q (hDV hd)
    have hv0 : q.2=0 := by
      by_contra hn
      have hvp : 0<q.2 := lt_of_le_of_ne hv (Ne.symm hn)
      have hs := room.source_interior (time τ ε q) (ε*q.2) hb.1 (mul_pos he hvp)
        ((le_abs_self _).trans_lt hb.2)
      have hx : planeCoordinates z∈interior lens := by rw [←hq];exact hs
      exact hz.2 hx
    rw [multi_replacement_local room m hd]
    have hcut : multiCut η m q=straightBaseline q := by
      have hp : q=(q.1,0) := Prod.ext rfl hv0
      rw [hp,multi_cut_bottom]
    rw [hcut]
    have hbase := hg.2.1 (hDV hd)
    change nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) at hbase
    rw [hq] at hbase
    exact hbase
  · simp [multiReplacement,hd]
#print axioms multi_replacement_rank
end Poincare4D.ActualIntegerGlobalInsertion
