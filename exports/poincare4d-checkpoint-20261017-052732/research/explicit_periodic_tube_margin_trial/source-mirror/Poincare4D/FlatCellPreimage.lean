import Poincare4D.RegularCollarPreimage
import Poincare4D.FlatCellNarrowCollar
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual inverse-image four-cells from a regular flat-cell boundary

A closed obstacle missing the parameterized unit sphere misses a sufficiently
narrow full closed annulus. For the closure of singular values this yields an
actual regular collar, which lifts through a compact continuous surjection.
Generalized Schoenflies then constructs the inverse-image cell.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.FlatCellPreimage

open DifferentialGeometry.Topology FlatCellNarrowCollar

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial normalization realizes the distance to the unit sphere along the
given nonzero ray. -/
theorem dist_normalize_eq_abs_norm_sub_one {x : E} (hx : x ≠ 0) :
    dist x (NormedSpace.normalize x) = |‖x‖ - 1| := by
  rw [dist_eq_norm]
  calc
    ‖x - NormedSpace.normalize x‖ =
        ‖(‖x‖ - 1) • NormedSpace.normalize x‖ := by
      rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize]
    _ = |‖x‖ - 1| := by
      rw [norm_smul, NormedSpace.norm_normalize hx, Real.norm_eq_abs, mul_one]

variable [ProperSpace E]
variable {Z : Type v} [TopologicalSpace Z]

/-- A closed obstacle missing an actual chart sphere misses a whole narrow
closed annulus. No distance or compactness assumption on the ambient base
space is needed. -/
theorem exists_annulus_width_of_disjoint_sphere {φ : E → Z}
    (hφ : IsOpenEmbedding φ) {K : Set Z} (hK : IsClosed K)
    (hboundary : Disjoint (φ '' sphere (0 : E) 1) K) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧
      Disjoint (φ '' {x : E | ‖x‖ ∈ Icc (1 - w) (1 + w)}) K := by
  have hF : IsClosed (φ ⁻¹' K) := hK.preimage hφ.continuous
  have hsub : sphere (0 : E) 1 ⊆ (φ ⁻¹' K)ᶜ := by
    intro x hx
    exact fun hxK => disjoint_left.mp hboundary (mem_image_of_mem φ hx) hxK
  obtain ⟨η, hη, hthick⟩ :=
    (isCompact_sphere (0 : E) 1).exists_thickening_subset_open hF.isOpen_compl hsub
  let w : ℝ := min (η / 2) (1 / 2)
  have hw : 0 < w := lt_min (half_pos hη) (by norm_num)
  have hwhalf : w ≤ 1 / 2 := min_le_right _ _
  have hwη : w < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  refine ⟨w, hw, hwhalf, disjoint_left.mpr ?_⟩
  rintro z ⟨x, hx, rfl⟩ hzK
  have hxpos : 0 < ‖x‖ := by
    have hxlo := hx.1
    linarith
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  have hxnear : dist x (NormedSpace.normalize x) < η := by
    rw [dist_normalize_eq_abs_norm_sub_one hxne]
    apply lt_of_le_of_lt (abs_le.mpr ?_) hwη
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hunit : NormedSpace.normalize x ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hxne)
  exact hthick (mem_thickening_iff.mpr
    ⟨NormedSpace.normalize x, hunit, hxnear⟩) hzK

/-- If the actual flat-cell boundary misses the closure of all singular
values, its entire inverse-image cell is an actual closed four-disk in the
sphere source. The source-side disk and its boundary are constructed from the
derived regular collar by generalized Schoenflies. -/
theorem exists_four_disk_preimage_of_regular_flat_boundary
    {X : Type*} [MetricSpace X] [CompactSpace X] [T2Space Z]
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (r : X → Z) (hr : Continuous r) (hrsurj : Function.Surjective r)
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ)
    (hboundary : Disjoint (φ '' sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (closure (SingularValues r))) :
    ∃ e : Disk 4 → X, IsClosedEmbedding e ∧
      range e = r ⁻¹' (φ '' closedBall 0 1) ∧
      e '' diskSphere 4 = r ⁻¹' (φ '' sphere 0 1) := by
  obtain ⟨w, hw, hwhalf, hbandAvoid⟩ :=
    exists_annulus_width_of_disjoint_sphere hφ isClosed_closure hboundary
  obtain ⟨t, ht, Φ, hΦ, hside, hzero, hband⟩ :=
    exists_narrow_flatCell_height_collar hφ hw hwhalf
  have hregular : Disjoint {z : Z | t z ∈ Icc (-1 : ℝ) 1} (SingularValues r) := by
    rw [hband]
    exact hbandAvoid.mono_right subset_closure
  obtain ⟨hinside, -⟩ := exists_four_disks_preimage_of_regular_height_collar
    eX r hr hrsurj t ht Φ hΦ hregular
  simpa only [hside, hzero] using hinside

end Poincare4D.FlatCellPreimage
