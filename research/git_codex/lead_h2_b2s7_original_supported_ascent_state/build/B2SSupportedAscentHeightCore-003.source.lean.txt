import B2SOriginalMarkedDefectClearance
import B2SOriginalAlignedCancellation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelTransit

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}
  {c : SourceData fiveModel S.f C.a C.b}

/-- The actual support of the chosen calibrated height change. Points
where the height agrees on a neighborhood do not belong to this set. -/
def originalCalibratedHeightSupport (T : Transit c) : Set (W U) :=
  tsupport (fun x => calibrated T x - S.f x)

omit [T2Space P] in
theorem originalCalibratedHeightSupport_closed (T : Transit c) :
    IsClosed (originalCalibratedHeightSupport T) := isClosed_tsupport _

omit [T2Space P] in
theorem original_calibrated_eq_off_heightSupport (T : Transit c) :
    EqOn (calibrated T) S.f (originalCalibratedHeightSupport T)ᶜ := by
  intro x hx
  exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport
    (f := fun y => calibrated T y - S.f y) hx)

/-- A compact envelope for the actual height change uses the exact old
defect sweep and is trimmed by the original transit's own height collars. -/
theorem originalCalibratedHeightSupport_subset_defect_core
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field) :
    originalCalibratedHeightSupport T ⊆ A.defectCalibrationSweep ∩
      S.f ⁻¹' Icc (C.a+c.η₀/2) (C.b-c.η₀/2) := by
  apply closure_minimal _ (A.defectCalibrationSweep_compact.isClosed.inter
    (isClosed_Icc.preimage S.smooth.continuous))
  intro x hx
  change calibrated T x - S.f x ≠ 0 at hx
  have hne := sub_ne_zero.mp hx
  refine ⟨?_,⟨?_,?_⟩⟩
  · by_contra h
    exact hne (A.calibrated_eq_old_off_defectCalibrationSweep T hfield h)
  · by_contra h
    exact hne (original_calibrated_eq_of_low T (le_of_lt (lt_of_not_ge h)))
  · by_contra h
    exact hne (original_calibrated_eq_of_high T (le_of_lt (lt_of_not_ge h)))

theorem originalCalibratedHeightSupport_in_open_strip
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field) :
    originalCalibratedHeightSupport T ⊆ S.f ⁻¹' Ioo C.a C.b := by
  intro x hx
  have hi := (originalCalibratedHeightSupport_subset_defect_core A T hfield hx).2
  exact ⟨by linarith [hi.1,c.η₀_pos],by linarith [hi.2,c.η₀_pos]⟩

theorem originalCalibratedHeightSupport_compact
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field) : IsCompact (originalCalibratedHeightSupport T) :=
  A.defectCalibrationSweep_compact.of_isClosed_subset (originalCalibratedHeightSupport_closed T)
    ((originalCalibratedHeightSupport_subset_defect_core A T hfield).trans inter_subset_left)

/-- Once the actual change-support sweep is clear, only the old defect
visits in the closed inner band can obstruct the calibrated height support. -/
theorem original_heightSupport_room_of_old_defect
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field)
    (hA : originalSweep C (C.b-C.a) A.changeSupport ⊆ originalCancellationRoom D)
    (hOld : originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Icc (C.a+c.η₀/2) (C.b-c.η₀/2) ⊆ originalCancellationRoom D) :
    originalCalibratedHeightSupport T ⊆ originalCancellationRoom D := by
  intro x hx
  have hx' := originalCalibratedHeightSupport_subset_defect_core A T hfield hx
  rw [A.defectCalibrationSweep_eq_union] at hx'
  exact hx'.1.elim (fun h => hA h) (fun h => hOld ⟨h,hx'.2⟩)

end Poincare4D.B2S
