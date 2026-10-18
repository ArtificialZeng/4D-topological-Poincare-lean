import ConnectedFingerNormal

/-! A simultaneous coordinate chart for the TWO ACTUAL sheets at either
nondegenerate double point. The two coordinate planes map exactly onto the
two original immersed patches, not merely onto planes with the same tangent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedDoubleChart
open Set Metric Topology KinkyPlumbing
open scoped ContDiff
open ConnectedFinger

def crossingMap (y : ℝ) (p : Ambient) : Ambient :=
  map (y ^ 2) (positiveSource y + p.1) + map (y ^ 2) (negativeSource y + p.2) -
    map (y ^ 2) (positiveSource y)

theorem positive_axis (y : ℝ) (u : Plane) :
    crossingMap y (u, 0) = map (y ^ 2) (positiveSource y + u) := by
  simp only [crossingMap, add_zero, ← pair_points_equal]
  exact add_sub_cancel_right _ _

theorem negative_axis (y : ℝ) (v : Plane) :
    crossingMap y (0, v) = map (y ^ 2) (negativeSource y + v) := by
  simp only [crossingMap, add_zero]
  exact add_sub_cancel_left _ _

theorem crossingMap_zero (y : ℝ) :
    crossingMap y 0 = map (y ^ 2) (positiveSource y) := by
  change crossingMap y (0, 0) = _
  simpa only [add_zero] using positive_axis y 0

theorem contDiff_crossingMap (y : ℝ) : ContDiff ℝ ∞ (crossingMap y) :=
  (((contDiff_map (y ^ 2)).comp (contDiff_const.add contDiff_fst)).add
    ((contDiff_map (y ^ 2)).comp (contDiff_const.add contDiff_snd))).sub contDiff_const

theorem hasFDerivAt_crossingMap (y : ℝ) :
    HasFDerivAt (crossingMap y) (crossingFrame y) 0 := by
  have hp : HasFDerivAt (fun p : Ambient => map (y ^ 2) (positiveSource y + p.1))
      ((derivative (y ^ 2) (positiveSource y)).comp (.fst ℝ Plane Plane)) 0 := by
    convert (hasFDerivAt_map (y ^ 2) (positiveSource y + (0 : Ambient).1)).comp
      (0 : Ambient) ((ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.const_add
        (positiveSource y)) using 1 <;> simp [Function.comp_def]
  have hm : HasFDerivAt (fun p : Ambient => map (y ^ 2) (negativeSource y + p.2))
      ((derivative (y ^ 2) (negativeSource y)).comp (.snd ℝ Plane Plane)) 0 := by
    convert (hasFDerivAt_map (y ^ 2) (negativeSource y + (0 : Ambient).2)).comp
      (0 : Ambient) ((ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.const_add
        (negativeSource y)) using 1 <;> simp [Function.comp_def]
  convert (hp.add hm).sub_const (map (y ^ 2) (positiveSource y)) using 1
  · rfl
  · ext p <;> simp [ConnectedFinger.crossingFrame, fderiv_map]

def crossingEquiv {y : ℝ} (hy : y ≠ 0) : Ambient ≃L[ℝ] Ambient :=
  (LinearEquiv.ofInjectiveEndo (crossingFrame y).toLinearMap
    (bijective_crossingFrame hy).1).toContinuousLinearEquiv

theorem hasStrictFDerivAt_crossingMap {y : ℝ} (hy : y ≠ 0) :
    HasStrictFDerivAt (crossingMap y) (crossingEquiv hy : Ambient →L[ℝ] Ambient) 0 :=
  (contDiff_crossingMap y).contDiffAt.hasStrictFDerivAt'
    (hasFDerivAt_crossingMap y) (by simp)

def chart {y : ℝ} (hy : y ≠ 0) : OpenPartialHomeomorph Ambient Ambient :=
  (hasStrictFDerivAt_crossingMap hy).toOpenPartialHomeomorph (crossingMap y)

theorem zero_mem_source {y : ℝ} (hy : y ≠ 0) : (0 : Ambient) ∈ (chart hy).source :=
  (hasStrictFDerivAt_crossingMap hy).mem_toOpenPartialHomeomorph_source

theorem chart_apply {y : ℝ} (hy : y ≠ 0) (p : Ambient) : chart hy p = crossingMap y p := rfl

theorem chart_positive_axis {y : ℝ} (hy : y ≠ 0) (u : Plane) :
    chart hy (u, 0) = map (y ^ 2) (positiveSource y + u) := positive_axis y u

theorem chart_negative_axis {y : ℝ} (hy : y ≠ 0) (v : Plane) :
    chart hy (0, v) = map (y ^ 2) (negativeSource y + v) := negative_axis y v

theorem sheets_meet_only_at_origin {y : ℝ} (hy : y ≠ 0) {u v : Plane}
    (hu : (u, (0 : Plane)) ∈ (chart hy).source)
    (hv : ((0 : Plane), v) ∈ (chart hy).source) :
    map (y ^ 2) (positiveSource y + u) = map (y ^ 2) (negativeSource y + v) ↔
      u = 0 ∧ v = 0 := by
  constructor
  · intro he
    rw [← chart_positive_axis hy, ← chart_negative_axis hy] at he
    have hp := (chart hy).injOn hu hv he
    exact ⟨congrArg Prod.fst hp, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨rfl, rfl⟩
    simpa using pair_points_equal y

/-- The simultaneous chart includes complete sufficiently small normal disks. -/
theorem exists_closed_bidisk_in_source {y : ℝ} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ u v : Plane, ‖u‖ ≤ r → ‖v‖ ≤ r → (u, v) ∈ (chart hy).source := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp
    ((chart hy).open_source.mem_nhds (zero_mem_source hy))
  refine ⟨ε / 2, half_pos hε, fun u v hu hv => he ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt (lt_of_le_of_lt hu (half_lt_self hε)) (lt_of_le_of_lt hv (half_lt_self hε))

end Poincare4D.CoreReembedding.ConnectedDoubleChart
