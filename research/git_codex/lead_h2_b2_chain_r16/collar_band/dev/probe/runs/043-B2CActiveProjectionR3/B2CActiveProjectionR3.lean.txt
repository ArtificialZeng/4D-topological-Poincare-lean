import B2CActiveStripBandR3
import NativeRegularFlowDomain
import NativeThickTrajectoryEntry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {a b : ℝ} {crit : Finset (W U)} {G : GradientLikeStrip fiveModel S.f a b crit}

omit [T2Space P] in
/-- The two support constraints for rebuilding the actual state. -/
def bandOrderingRoom (D : BoundaryData Z) : Set (W U) :=
  originalCancellationRoom D ∩ nativeModel.interior (W U)

omit [T2Space P] in
theorem bandOrderingRoom_open (D : BoundaryData Z) : IsOpen (bandOrderingRoom D) :=
  (isOpen_interior.sdiff isClosed_closure).inter (nativeModel.isOpen_interior (n := ∞) (by simp))

private theorem height_sub_in_segment {h c t : ℝ} (ht : t ∈ uIcc 0 (h-c)) :
    h-t ∈ uIcc h c := by
  rw [mem_uIcc] at ht ⊢
  rcases ht with ht | ht
  · exact Or.inr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  · exact Or.inl ⟨by linarith [ht.2],by linarith [ht.1]⟩

omit [T2Space P] in
theorem band_flow_between_initial_height_and_section (F : RelativeGradientFlow G)
    {c : ℝ} (hc : c ∈ Ioo a b) {x : W U} (hx : S.f x ∈ Ioo a b)
    {t : ℝ} (ht : t ∈ uIcc 0 (S.f x-c)) : S.f (F.flow t x) ∈ Ioo a b := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hj : OrdConnected (Ioo a b) := inferInstance
  exact hj.uIcc_subset hx (hj.uIcc_subset hx hc (height_sub_in_segment ht))
    (F.f_flow_mem_uIcc hf x t)

theorem band_flow_preserves_ordering_room (A : AdmissibleInputR3 D) (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G) (hab : a < b)
    {x : W U} (hx : x ∈ bandOrderingRoom D) (hxwin : S.f x ∈ Icc a b)
    {t : ℝ} (ht : S.f (F.flow t x) ∈ Icc a b) : F.flow t x ∈ bandOrderingRoom D :=
  ⟨b2c_flow_preserves_active_room_local A F B hab hx.1 hxwin ht,
    (F.flow_interior_iff x t).2 hx.2⟩

theorem band_projection_of_excluded_point (A : AdmissibleInputR3 D) (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G)
    (hchart : ∀ p hp, (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' ⊆ bandOrderingRoom D)
    {c : ℝ} (hc : c ∈ Ioo a b) {x : W U} (hx : x ∉ bandOrderingRoom D)
    (hxwin : S.f x ∈ Ioo a b) : x ∈ F.regularFlowDomain c ∧ F.π c x ∉ bandOrderingRoom D := by
  have hAvoid (s : ℝ) (hs : s ∈ uIcc 0 (S.f x-c)) : F.flow s x ∉ bandOrderingRoom D := by
    intro h
    have hw := band_flow_between_initial_height_and_section F hc hxwin hs
    have hEnd : S.f (F.flow (-s) (F.flow s x)) ∈ Icc a b := by
      rw [F.flow_neg_flow]
      exact Ioo_subset_Icc_self hxwin
    have he := band_flow_preserves_ordering_room A F B (hc.1.trans hc.2) h
      (Ioo_subset_Icc_self hw) hEnd
    rw [F.flow_neg_flow] at he
    exact hx he
  refine ⟨⟨hxwin,?_⟩,hAvoid _ right_mem_uIcc⟩
  intro s hs p hp hm
  exact hAvoid s hs (hchart p hp (G.closedSmallBall_subset_image_ball p hp hm))

/-- The actual upper-thick footprint stays in the room. This is the
section seed required for the closed-side cutoff. -/
theorem upper_thick_in_band_ordering_room (A : AdmissibleInputR3 D)
    (F : RelativeGradientFlow G) (B : B2CActiveStripBand A S G)
    {p : W U} (hp : p ∈ crit)
    (hChart : (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' ⊆ bandOrderingRoom D)
    {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ Ioo a b) (hcp : c < S.f p - ε)
    (hr : (G.chart p hp).r₀ ^ 2 ≤ 2 * ε) (hR : 3 * ε ≤ (G.chart p hp).R ^ 2) :
    F.thick p hp ε c (G.chart p hp).r₀ ⊆ bandOrderingRoom D := by
  have hnot : ¬ S.f p < c := by linarith
  intro x hx
  change x ∈ F.thick p hp ε c _ at hx
  rw [RelativeGradientFlow.thick,ite_eq_right hnot] at hx
  obtain ⟨y,⟨z,hz,rfl⟩,rfl⟩ := hx
  let d := G.chart p hp
  have hRz := d.leftTube_subset_le hε hr hR hz
  have hInit : S.f (d.χ z) = S.f p - ε := by
    rw [d.hnorm z hRz]
    exact hz.1
  have hroom := hChart (d.image_leftTube_subset_image_ball hε hr hR ⟨z,hz,rfl⟩)
  have hInitWin : S.f (d.χ z) ∈ Ioo a b := by
    rw [hInit]
    exact ⟨hc.1.trans hcp,by linarith [(G.f_mem_Ioo p hp).2]⟩
  have hTime : S.f p - ε - c ∈ uIcc 0 (S.f (d.χ z)-c) := by
    rw [hInit]
    exact right_mem_uIcc
  have hEnd := band_flow_between_initial_height_and_section F hc hInitWin hTime
  exact band_flow_preserves_ordering_room A F B (hc.1.trans hc.2) hroom
    (Ioo_subset_Icc_self hInitWin) (Ioo_subset_Icc_self hEnd)

end Poincare4D.B2S
