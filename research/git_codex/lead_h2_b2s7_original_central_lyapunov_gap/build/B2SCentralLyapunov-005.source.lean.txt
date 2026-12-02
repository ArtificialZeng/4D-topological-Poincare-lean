import B2SCentralLyapunovRoom
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

namespace OriginalCentralLyapunovPatch

variable {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}
  (L : OriginalCentralLyapunovPatch R)

abbrev room : Set (W U) := calibratedSubTube B L.l L.r L.V

omit [T2Space P] in
private def rerestrict : OriginalCommonCalibratedPatch A :=
  ⟨L.l,L.r,⟨R.order.1.trans L.order.1.le,L.order.2.1,L.order.2.2.1,
    L.order.2.2.2.le.trans R.order.2.2.2⟩,L.V,L.open_V,
    (subset_closure.trans L.section_in).trans R.V_subset,L.anchor_mem,L.compact_V,
    L.admitted.trans R.admitted⟩

omit [T2Space P] in
theorem open_room : IsOpen L.room := L.rerestrict.open_room

theorem room_eq_swept : L.room =
    (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
      (Ioo L.l L.r ×ˢ commonRegularSection C B.cp L.V) :=
  L.rerestrict.room_eq_swept

theorem switch_center_in_room : commonCenter B '' Icc A.lo A.hi ⊆ L.room :=
  L.rerestrict.shorter_center_in_room

theorem switch_sweep_mem {s : ℝ} (hs : s ∈ Icc A.lo A.hi) {y : W U}
    (hy : y ∈ commonRegularSection C B.cp L.V) :
    commonRegularMove C B.cp s y ∈ L.room := by
  rw [L.room_eq_swept]
  exact mem_image_of_mem _ (show (s,y) ∈ Ioo L.l L.r ×ˢ commonRegularSection C B.cp L.V from
    ⟨⟨L.order.2.1.trans_le hs.1, hs.2.trans_lt L.order.2.2.1⟩,hy⟩)

omit [T2Space P] in
theorem unit_height_rate {x : W U} (hx : x ∈ L.room) :
    dfV fiveModel S.f C.strip.V x = -1 := B.unit_rate hx.1

theorem axial_smooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ A.centralAxial L.room :=
  R.centralAxial_smooth.mono L.admitted

omit [T2Space P] in
theorem quadratic_smooth (η : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (A.centralQuadratic η) L.room :=
  (R.centralQuadratic_smooth η).mono L.admitted

theorem axial_rate {x : W U} (hx : x ∈ L.room) :
    dfV fiveModel A.centralAxial C.strip.V x =
      A.weightP x * dfV fiveModel B.pAxial C.strip.V x +
      A.weightQ x * dfV fiveModel B.qCalibrated C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pAxial x - B.qCalibrated x) :=
  R.centralAxial_rate (L.admitted hx)

theorem quadratic_rate {x : W U} (hx : x ∈ L.room) (η : ℝ) :
    dfV fiveModel (A.centralQuadratic η) C.strip.V x =
      A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pQuadratic η x - B.qQuadratic η x) :=
  R.quadratic_blend_rate (L.admitted hx) η

theorem quadratic_rate_lower_bound {x : W U} (hx : x ∈ L.room) {η : ℝ} (hη : η ∈ Ioc 0 L.η₀) :
    A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (commonMixedNormSq B x / 2) ≤
        dfV fiveModel (A.centralQuadratic η) C.strip.V x :=
  R.centralQuadratic_rate_lower_bound (L.admitted hx) η (L.quadratic_gap η hη x hx)

theorem crossing_values {x : W U} (hx : x ∈ L.room) (hγ : x ∈ range X.gamma) (η : ℝ) :
    A.centralQuadratic η x = 0 ∧ A.centralAxial x = Real.sqrt (2 * (S.f x - S.f C.p)) := by
  have hxR := L.admitted hx
  obtain ⟨hp,hq,hax,_⟩ := R.coincidence_on_crossing hxR hγ η 0
  refine ⟨by simp only [OriginalCommonBlendCutoffs.blend,hp,hq,mul_zero,add_zero],?_⟩
  calc
    A.centralAxial x = (A.weightP x + A.weightQ x) * B.pAxial x := by
      change A.weightP x * B.pAxial x + A.weightQ x * B.qCalibrated x = _
      rw [hax,add_mul]
    _ = B.pAxial x := by rw [(R.weights_nonneg_sum hxR).2.2,one_mul]
    _ = _ := lowerExtended_pArc_on_crossing B.lower (Or.inr hx.1.1.1) hγ

/-- Both central signs on the actual smaller patch, including
vanishing of the quadratic rate on the literal connecting orbit. -/
theorem rate_signs {x : W U} (hx : x ∈ L.room) {η : ℝ} (hη : η ∈ Ioc 0 L.η₀) :
    dfV fiveModel A.centralAxial C.strip.V x < 0 ∧
    (0 < dfV fiveModel (A.centralQuadratic η) C.strip.V x ↔ x ∉ range X.gamma) ∧
    (dfV fiveModel (A.centralQuadratic η) C.strip.V x = 0 ↔ x ∈ range X.gamma) := by
  have hpos := R.centralQuadratic_rate_pos_iff (L.admitted hx) hη.1 (L.quadratic_gap η hη x hx)
  refine ⟨(L.axial_contraction x hx).trans_lt (neg_neg_of_pos L.axialMargin_pos),hpos,?_,?_⟩
  · intro hz
    by_contra hγ
    exact (hpos.mpr hγ).ne' hz
  · exact fun hγ => R.quadratic_blend_zero_on_crossing (L.admitted hx) hγ hη.1

end OriginalCentralLyapunovPatch

/-- Original central Lyapunov data, starting with the original protected
orbit clearance and retaining the same complete flow and chart marks. -/
theorem exists_originalCentralLyapunovBand (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    ∃ (B : OriginalCommonRegularTube X) (A : OriginalCommonBlendCutoffs B)
      (R : OriginalCommonCalibratedPatch A), Nonempty (OriginalCentralLyapunovPatch R) := by
  obtain ⟨B,A,⟨R⟩⟩ := exists_originalCommonCalibratedBand X hclear
  exact ⟨B,A,R,exists_originalCentralLyapunovPatch R⟩

end Poincare4D.B2S
