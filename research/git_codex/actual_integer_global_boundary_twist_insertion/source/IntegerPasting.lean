import IntegerNegativeStrip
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
theorem multi_replacement_local (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} {z : ℂ}
    (hz : inverseSource τ ε z∈D) : multiReplacement room τ ε η D m z=
      room.chart (affine τ ε (multiCut η m (inverseSource τ ε z))) := by
  simp [multiReplacement,hz]

theorem multi_replacement_old (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V)
    (z : ℂ) (hz : inverseSource τ ε z∉sourceSupport η) :
    multiReplacement room τ ε η D m z=B.beta z := by
  by_cases hd : inverseSource τ ε z∈D
  · rw [multi_replacement_local room m hd,multi_cut_off_support hη m _ hz]
    have hb := hg.2.1 (hDV hd)
    change room.chart (affine τ ε (straightBaseline (inverseSource τ ε z)))=_ at hb
    change room.chart (affine τ ε (straightBaseline (inverseSource τ ε z)))=B.beta (sourceMap τ ε (inverseSource τ ε z)) at hb
    rw [source_inverse he] at hb; exact hb
  · simp [multiReplacement,hd]

theorem multi_replacement_smooth (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hD : IsOpen D) (hKD : sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source)
    : ContMDiff IPlane JFour ∞ (multiReplacement room τ ε η D m) := by
  intro z
  have hi := (inverseSource_smooth τ ε).continuous
  by_cases hd : inverseSource τ ε z∈D
  · have hinner : ContMDiff IPlane sourceModel ∞
        (fun w=>affine τ ε (multiCut η m (inverseSource τ ε w))) :=
      ((affine_smooth τ ε).comp ((multi_cut_smooth η m).comp
        (inverseSource_smooth τ ε))).contMDiff
    have hs := hsource _ hd
    have hout := (room.smooth _ hs).contMDiffAt (room.chart.open_source.mem_nhds hs)
    apply (hout.comp z hinner.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [(hD.preimage hi).mem_nhds hd] with w hw
    exact multi_replacement_local room m hw
  · have hk : inverseSource τ ε z∉sourceSupport η := fun h=>hd (hKD h)
    have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
    apply (B.smooth z).congr_of_eventuallyEq
    filter_upwards [(hc.isOpen_compl.preimage hi).mem_nhds hk] with w hw
    exact multi_replacement_old room m he hη hg hDV w hw

theorem multi_replacement_rectangle (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hrect : rectangle⊆D) (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    multiReplacement room τ ε η D m (sourceMap τ ε q)=multiNative room τ ε m q := by
  rw [multi_replacement_local room m (by simpa only [inverse_source he] using hrect hq),inverse_source he,
    multi_cut_positive hη m q hq.2.1]
  rfl

theorem multi_replacement_outside_germ (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) {z : ℂ}
    (hz : inverseSource τ ε z∉sourceSupport η) :
    multiReplacement room τ ε η D m =ᶠ[𝓝 z] B.beta := by
  have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
  filter_upwards [(hc.isOpen_compl.preimage (inverseSource_smooth τ ε).continuous).mem_nhds hz] with w hw
  exact multi_replacement_old room m he hη hg hDV w hw
#print axioms multi_replacement_smooth
end Poincare4D.ActualIntegerGlobalInsertion
