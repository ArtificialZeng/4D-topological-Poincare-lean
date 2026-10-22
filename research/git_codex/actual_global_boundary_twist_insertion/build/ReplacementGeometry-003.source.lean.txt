import ChartCore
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




theorem inverseSource_rank {τ ε : ℝ} (he : 0<ε) (z : ℂ) : Injective (fderiv ℝ (inverseSource τ ε) z) := by
  have hd := fderiv_comp z ((sourceMap_smooth τ ε).differentiable (by simp) (x:=inverseSource τ ε z))
    ((inverseSource_smooth τ ε).differentiable (by simp) (x:=z))
  have hid : sourceMap τ ε ∘ inverseSource τ ε=id := funext (source_inverse he)
  rw [hid,fderiv_id] at hd
  exact (show LeftInverse (fderiv ℝ (sourceMap τ ε) (inverseSource τ ε z))
    (fderiv ℝ (inverseSource τ ε) z) from fun v=>(DFunLike.congr_fun hd v).symm).injective

theorem replacement_positive_germ (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (hη : 0<η) (hD : IsOpen D)
    (sg : Bool) (z : ℂ) (hd : inverseSource τ ε z∈D) (hv : 0≤(inverseSource τ ε z).2) :
    replacement room τ ε η D sg =ᶠ[𝓝 z] nativePatch room τ ε sg ∘ inverseSource τ ε := by
  have hi := (inverseSource_smooth τ ε).continuous
  have hp : -η/2<(inverseSource τ ε z).2 := by linarith
  filter_upwards [(hD.preimage hi).mem_nhds hd,
    (isOpen_lt continuous_const (continuous_snd.comp hi)).mem_nhds hp] with w hw hvw
  change -η/2<(inverseSource τ ε w).2 at hvw
  change replacement room τ ε η D sg w=nativePatch room τ ε sg (inverseSource τ ε w)
  rw [replacement,if_pos (show inverseSource τ ε w∈D from hw),cutPatch,negativeCutoff_one hη hvw.le]
  simp [nativePatch]

theorem replacement_rank (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} {U : Set X}
    (hf : fittingData room U τ ε V) (hη : 0<η) (hg : originalGermLaws room τ ε V)
    (hD : IsOpen D) (hKD : sourceSupport η⊆D) (hDV : D⊆V)
    (sg : Bool) (z : ℂ) (hz : planeCoordinates z∈lens) :
    Injective (mfderiv IPlane JFour (replacement room τ ε η D sg) z) := by
  have he := hf.1
  by_cases hd : inverseSource τ ε z∈D
  · have hq : planeCoordinates (sourceMap τ ε (inverseSource τ ε z))∈lens := by rw [source_inverse he]; exact hz
    have hv := source_lens_side he _ hq
    rw [(replacement_positive_germ room hη hD sg z hd hv).mfderiv_eq]
    have hs := (hf.2.2.2.2.1 _ (hDV hd)).2 sg
    have hi : ContMDiffAt planeModel JFour ∞ (nativePatch room τ ε sg) (inverseSource τ ε z) := by
      change ContMDiffAt planeModel JFour ∞ (room.chart ∘ (affine τ ε ∘ patch sg)) (inverseSource τ ε z)
      exact ((room.smooth _ hs).contMDiffAt (room.chart.open_source.mem_nhds hs)).comp (inverseSource τ ε z)
        (((affine_smooth τ ε).comp (ActualNativeTwistFitting.patch_smooth sg)).contMDiff.contMDiffAt)
    rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (native_patch_rank room he sg _ hs).comp (inverseSource_rank he z)
  · have hk : inverseSource τ ε z∉sourceSupport η := fun h=>hd (hKD h)
    have hc : IsClosed (sourceSupport η) := (isCompact_Icc.prod isCompact_Icc).isClosed
    have heq : replacement room τ ε η D sg =ᶠ[𝓝 z] B.beta := by
      filter_upwards [(hc.isOpen_compl.preimage (inverseSource_smooth τ ε).continuous).mem_nhds hk] with w hw
      exact replacement_old room he hη hg hDV sg w hw
    rw [heq.mfderiv_eq]
    exact B.rank z hz

theorem replacement_interior (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane}
    (hsource : ∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source)
    (sg : Bool) (z : ℂ) (hz : planeCoordinates z∈lens) :
    JFour.IsInteriorPoint (replacement room τ ε η D sg z) := by
  by_cases hd : inverseSource τ ε z∈D
  · rw [replacement_local room sg hd]
    exact room_interior room _ (hsource sg _ hd)
  · simpa [replacement,hd] using B.interior_target z hz

theorem lens_closed : IsClosed lens := by
  have h1 : IsClosed {p : ActualBoundaryTwistStrip.Plane | (0:ℝ)≤p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ActualBoundaryTwistStrip.Plane | p.1≤(1:ℝ)} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {p : ActualBoundaryTwistStrip.Plane | (0:ℝ)≤p.2} := isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {p : ActualBoundaryTwistStrip.Plane | p.2≤p.1*(1-p.1)} :=
    isClosed_le continuous_snd (continuous_fst.mul (continuous_const.sub continuous_fst))
  simpa only [lens,Set.mem_Icc,Set.setOf_and] using ((h1.inter h2).inter (h3.inter h4))

theorem replacement_boundary (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) (sg : Bool) (z : ℂ)
    (hz : planeCoordinates z∈frontier lens) : replacement room τ ε η D sg z=B.beta z := by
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
      have hx : planeCoordinates z∈interior lens := by
        rw [←hq]; exact hs
      exact hz.2 hx
    rw [replacement_local room sg hd]
    have hcut : cutPatch (negativeCutoff η) sg q=straightBaseline q := by
      have hp : q=(q.1,0) := Prod.ext rfl hv0
      rw [hp,cutPatch_bottom]
    rw [hcut]
    have hbase := hg.2.1 (hDV hd)
    change nativeBaseline room τ ε q=B.beta (sourceMap τ ε q) at hbase
    rw [hq] at hbase
    exact hbase
  · simp [replacement,hd]
end Poincare4D.ActualGlobalBoundaryTwistInsertion
