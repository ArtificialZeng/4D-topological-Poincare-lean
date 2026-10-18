import ConnectedDoubleChart

/-! The existing signed closed-port quotient embeds into the ACTUAL double
point of the connected finger. The entire closed tube parameters, including
normal boundaries, are retained. This is a local plumbing realization; it
does not yet assemble a global regular neighborhood or reembed a tower. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedFingerPlumbing
open Set Metric Topology KinkyPlumbing

def negative (y : ℝ) : Bool := decide (0 < y)

def ambientComparison (y : ℝ) (p : Ambient) : Ambient :=
  ConnectedDoubleChart.crossingMap y (KinkyPlumbing.crossingFrame (negative y) p)

theorem hasFDerivAt_ambientComparison (y : ℝ) :
    HasFDerivAt (ambientComparison y)
      ((ConnectedFinger.crossingFrame y).comp
        (KinkyPlumbing.crossingFrame (negative y)).toContinuousLinearMap) 0 := by
  have hh : HasFDerivAt (ConnectedDoubleChart.crossingMap y) (ConnectedFinger.crossingFrame y)
      (KinkyPlumbing.crossingFrame (negative y) 0) := by
    rw [map_zero]
    exact ConnectedDoubleChart.hasFDerivAt_crossingMap y
  convert hh.comp (0 : Ambient)
    (KinkyPlumbing.crossingFrame (negative y)).hasFDerivAt using 1
  simp [Function.comp_def]
  rfl

/-- With the chosen plumbing sign, the ambient comparison preserves orientation.
The sign is therefore checked against the actual derivative, not just named. -/
theorem comparison_det (y : ℝ) :
    ((ConnectedFinger.crossingFrame y).comp
      (KinkyPlumbing.crossingFrame (negative y)).toContinuousLinearMap).toLinearMap.det =
        32 * |y| := by
  change (((ConnectedFinger.crossingFrame y).toLinearMap).comp
    (KinkyPlumbing.crossingFrame (negative y)).toLinearMap).det = _
  rw [LinearMap.det_comp, ConnectedFinger.det_crossingFrame, KinkyPlumbing.det_crossingFrame]
  by_cases hy : 0 < y
  · simp [negative, hy, abs_of_pos hy]
  · simp [negative, hy, abs_of_nonpos (le_of_not_gt hy)]

theorem comparison_det_pos {y : ℝ} (hy : y ≠ 0) :
    0 < ((ConnectedFinger.crossingFrame y).comp
      (KinkyPlumbing.crossingFrame (negative y)).toContinuousLinearMap).toLinearMap.det := by
  rw [comparison_det]
  exact mul_pos (by norm_num) (abs_pos.mpr hy)

theorem actual_comparison_preserves_orientation {y : ℝ} (hy : y ≠ 0) :
    0 < (fderiv ℝ (ambientComparison y) 0).toLinearMap.det := by
  rw [(hasFDerivAt_ambientComparison y).fderiv]
  exact comparison_det_pos hy

def radius {y : ℝ} (hy : y ≠ 0) : ℝ :=
  (ConnectedDoubleChart.exists_closed_bidisk_in_source hy).choose

theorem radius_pos {y : ℝ} (hy : y ≠ 0) : 0 < radius hy :=
  (ConnectedDoubleChart.exists_closed_bidisk_in_source hy).choose_spec.1

theorem radius_mem {y : ℝ} (hy : y ≠ 0) (u v : Plane)
    (hu : ‖u‖ ≤ radius hy) (hv : ‖v‖ ≤ radius hy) :
    (u, v) ∈ (ConnectedDoubleChart.chart hy).source :=
  (ConnectedDoubleChart.exists_closed_bidisk_in_source hy).choose_spec.2 u v hu hv

theorem half_radius_le {y : ℝ} (hy : y ≠ 0) : radius hy / 2 ≤ radius hy :=
  half_le_self (radius_pos hy).le

abbrev Model {y : ℝ} (hy : y ≠ 0) := ClosedPlumbing (negative y) (half_radius_le hy)

def coordinates {y : ℝ} (hy : y ≠ 0) (p : Model hy) : Ambient :=
  KinkyPlumbing.crossingFrame (negative y) (closedRealization (negative y) (half_radius_le hy) p)

theorem coordinates_mem {y : ℝ} (hy : y ≠ 0) (p : Model hy) :
    coordinates hy p ∈ (ConnectedDoubleChart.chart hy).source := by
  have hp := (closedPlumbingHomeomorph (negative y) (half_radius_le hy) p).2
  rcases hp with hp | hp
  · apply radius_mem
    · exact hp.1
    · simpa [coordinates, KinkyPlumbing.crossingFrame_apply] using hp.2.trans (half_radius_le hy)
  · apply radius_mem
    · exact hp.1.trans (half_radius_le hy)
    · simpa [coordinates, KinkyPlumbing.crossingFrame_apply] using hp.2

def embedding {y : ℝ} (hy : y ≠ 0) (p : Model hy) : Ambient :=
  ConnectedDoubleChart.chart hy (coordinates hy p)

theorem continuous_embedding {y : ℝ} (hy : y ≠ 0) : Continuous (embedding hy) := by
  have hc : Continuous (coordinates hy) :=
    (KinkyPlumbing.crossingFrame (negative y)).continuous.comp
      (continuous_subtype_val.comp (closedPlumbingHomeomorph (negative y) (half_radius_le hy)).continuous)
  exact (ConnectedDoubleChart.chart hy).continuousOn.comp_continuous hc (coordinates_mem hy)

theorem injective_embedding {y : ℝ} (hy : y ≠ 0) : Function.Injective (embedding hy) := by
  intro p q he
  have hc := (ConnectedDoubleChart.chart hy).injOn (coordinates_mem hy p) (coordinates_mem hy q) he
  have hr := (KinkyPlumbing.crossingFrame (negative y)).injective hc
  exact (closedPlumbingHomeomorph (negative y) (half_radius_le hy)).injective (Subtype.ext hr)

theorem isClosedEmbedding_embedding {y : ℝ} (hy : y ≠ 0) :
    IsClosedEmbedding (embedding hy) := by
  have : CompactSpace (closedCrossSet (radius hy / 2) (radius hy)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedTube (radius hy / 2) (radius hy)).union
      (isCompact_closedTube (radius hy) (radius hy / 2)))
  have : CompactSpace (Model hy) :=
    (closedPlumbingHomeomorph (negative y) (half_radius_le hy)).symm.compactSpace
  exact (continuous_embedding hy).isClosedEmbedding (injective_embedding hy)

theorem entire_left_tube {y : ℝ} (hy : y ≠ 0)
    (p : closedTube (radius hy / 2) (radius hy)) :
    embedding hy (DifferentialGeometry.Topology.adjunctionLower
      (i := closedPortInclusion (half_radius_le hy))
      (closedPortTransition (negative y) (half_radius_le hy)) p) =
      ConnectedDoubleChart.crossingMap y (p.1.1, planeTwist (negative y) p.1.2) := by
  rfl

theorem entire_right_tube {y : ℝ} (hy : y ≠ 0)
    (p : closedTube (radius hy / 2) (radius hy)) :
    embedding hy (DifferentialGeometry.Topology.adjunctionCell
      (closedPortInclusion (half_radius_le hy))
      (closedPortTransition (negative y) (half_radius_le hy)) p) =
      ConnectedDoubleChart.crossingMap y (planeTwist (negative y) p.1.2, p.1.1) := by
  change ConnectedDoubleChart.crossingMap y
    (KinkyPlumbing.crossingFrame (negative y) (signedSwap (negative y) p)) = _
  simp [KinkyPlumbing.crossingFrame_apply, signedSwap_apply]

def coreParameter {y : ℝ} (hy : y ≠ 0) (z : closedBall (0 : Plane) (radius hy)) :
    closedTube (radius hy / 2) (radius hy) :=
  ⟨(z, 0), mem_closedBall_zero_iff.mp z.2, by simpa using (half_pos (radius_pos hy)).le⟩

theorem left_core_is_actual_sheet {y : ℝ} (hy : y ≠ 0)
    (z : closedBall (0 : Plane) (radius hy)) :
    embedding hy (DifferentialGeometry.Topology.adjunctionLower
      (i := closedPortInclusion (half_radius_le hy))
      (closedPortTransition (negative y) (half_radius_le hy)) (coreParameter hy z)) =
      ConnectedFinger.map (y ^ 2) (ConnectedFinger.positiveSource y + z) := by
  rw [entire_left_tube]
  simpa [coreParameter] using ConnectedDoubleChart.positive_axis y z

theorem right_core_is_actual_sheet {y : ℝ} (hy : y ≠ 0)
    (z : closedBall (0 : Plane) (radius hy)) :
    embedding hy (DifferentialGeometry.Topology.adjunctionCell
      (closedPortInclusion (half_radius_le hy))
      (closedPortTransition (negative y) (half_radius_le hy)) (coreParameter hy z)) =
      ConnectedFinger.map (y ^ 2) (ConnectedFinger.negativeSource y + z) := by
  rw [entire_right_tube]
  simpa [coreParameter] using ConnectedDoubleChart.negative_axis y z

end Poincare4D.CoreReembedding.ConnectedFingerPlumbing
