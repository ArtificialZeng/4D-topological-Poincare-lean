import I3CExchangeSelection
import DifferentialGeometry.Topology.PlanarJordan.InnermostDisk
import DifferentialGeometry.Topology.PlanarJordan.Crosscut

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies

theorem isArcBetween_range_of_isEmbedding {α : unitInterval → Plane}
    (hα : Topology.IsEmbedding α) : IsArcBetween (range α) (α 0) (α 1) := by
  let f : ℝ → Plane := fun t => α (projIcc 0 1 (by norm_num) t)
  refine ⟨f, (hα.continuous.comp continuous_projIcc).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := hα.injective hxy
    simpa only [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hx,
      projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hy, Subtype.mk.injEq] using h
  · apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact mem_range_self _
    · rintro z ⟨t, rfl⟩
      exact ⟨t, t.property, by
        dsimp [f]; rw [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) t.property]⟩
  · simp [f]
  · simp [f]

/-- A contour interval whose two ends are ordered along the upper edge. -/
structure UpperCutArc (edge : unitInterval → Disk 2) where
  left : unitInterval
  right : unitInterval
  ordered : left < right
  curve : Path (edge left) (edge right)
  embedded : IsEmbedding (curve : unitInterval → Disk 2)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → curve t ∈ cutBall

namespace UpperCutArc

variable {edge : unitInterval → Disk 2}

def endpoints (C : UpperCutArc edge) : Set (Disk 2) := {edge C.left, edge C.right}

def wall (C : UpperCutArc edge) : Set (Disk 2) := edge '' Icc C.left C.right

theorem curve_arc (C : UpperCutArc edge) :
    IsArcBetween (range C.curve) (edge C.left) (edge C.right) := by
  simpa only [C.curve.source,C.curve.target] using isArcBetween_range_of_isEmbedding C.embedded

theorem curve_away_from_ends (C : UpperCutArc edge) :
    range C.curve \ C.endpoints ⊆ cutBall := by
  rintro _ ⟨⟨t,rfl⟩,hn⟩
  apply C.inside t
  · intro ht
    subst t
    exact hn (by simp [endpoints,C.curve.source])
  · intro ht
    subst t
    exact hn (by simp [endpoints,C.curve.target])

theorem ordered_real (C : UpperCutArc edge) : C.left.val < C.right.val := C.ordered

/-- Increasing affine parametrization of the required upper interval. -/
def along (C : UpperCutArc edge) (t : unitInterval) : unitInterval :=
  ⟨(C.left : ℝ) + (C.right.val-C.left.val)*t.val,
    ⟨by nlinarith [C.left.property.1,t.property.1,sub_pos.mpr C.ordered_real],
     by nlinarith [C.right.property.2,t.property.2,sub_pos.mpr C.ordered_real]⟩⟩

theorem along_continuous (C : UpperCutArc edge) : Continuous C.along :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem along_injective (C : UpperCutArc edge) : Injective C.along := by
  intro s t h
  apply Subtype.ext
  have e := congrArg Subtype.val h
  change C.left.val + (C.right.val-C.left.val)*s.val =
    C.left.val + (C.right.val-C.left.val)*t.val at e
  exact (mul_right_inj' (sub_ne_zero.mpr C.ordered_real.ne')).mp (add_left_cancel e)

theorem along_range (C : UpperCutArc edge) : range C.along = Icc C.left C.right := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    constructor
    · change C.left.val ≤ C.left.val + (C.right.val-C.left.val)*t.val
      nlinarith [t.property.1,sub_pos.mpr C.ordered_real]
    · change C.left.val + (C.right.val-C.left.val)*t.val ≤ C.right.val
      nlinarith [t.property.2,sub_pos.mpr C.ordered_real]
  · intro x hx
    have hΔ : 0 < C.right.val-C.left.val := sub_pos.mpr C.ordered_real
    let t : unitInterval := ⟨(x.val-C.left.val)/(C.right.val-C.left.val),
      div_nonneg (sub_nonneg.mpr hx.1) hΔ.le,
      (div_le_one hΔ).mpr (sub_le_sub_right (show x.val ≤ C.right.val from hx.2) _)⟩
    refine ⟨t,Subtype.ext ?_⟩
    change C.left.val + (C.right.val-C.left.val)*((x.val-C.left.val)/(C.right.val-C.left.val)) = x.val
    field_simp [hΔ.ne'] <;> ring

theorem wall_arc (C : UpperCutArc edge) (he : IsEmbedding edge) :
    IsArcBetween C.wall (edge C.left) (edge C.right) := by
  have hA := isArcBetween_range_of_isEmbedding (he.comp
    (C.along_continuous.isClosedEmbedding C.along_injective).isEmbedding)
  have hRange : range (edge ∘ C.along) = C.wall := by
    rw [range_comp,C.along_range]
    rfl
  have h₀ : C.along 0 = C.left := Subtype.ext (by simp [along])
  have h₁ : C.along 1 = C.right := Subtype.ext (by simp [along])
  simpa only [hRange,Function.comp_apply,h₀,h₁] using hA

end UpperCutArc

theorem unit_circle_isJordanCurve : IsJordanCurve (cutCircle : Set (Disk 2)) := by
  simpa using isJordanCurve_image_sphere (Homeomorph.refl Plane) (0 : Plane) one_pos

theorem unit_circle_inside : Schoenflies.inside (cutCircle : Set (Disk 2)) = cutBall := by
  simpa using (image_ball_eq_inside_image_sphere (Homeomorph.refl Plane) (0 : Plane) one_pos).symm

/-- The closed side bounded by the specified upper interval of the crosscut.
Both sides and the trace on the unit circle are kept for the innermost test. -/
theorem upper_crosscut_cap {edge : unitInterval → Disk 2} (he : IsEmbedding edge)
    (hCircle : ∀ t, edge t ∈ cutCircle) (C : UpperCutArc edge) :
    ∃ R S : Set (Disk 2), IsCompact R ∧ IsClosed S ∧
      R ∪ S = cutDisk ∧ R ∩ S = range C.curve ∧
      R ∩ cutCircle = C.wall ∧ frontier R = range C.curve ∪ C.wall := by
  have hp := hCircle C.left
  have hq := hCircle C.right
  have hpq := fun h => C.ordered.ne (he.injective h)
  have hWall := C.wall_arc he
  have hWallSub : C.wall ⊆ cutCircle := by rintro _ ⟨t,_,rfl⟩; exact hCircle t
  obtain ⟨A,B,hCut⟩ := exists_isCutPair unit_circle_isJordanCurve hp hq hpq
  have hChoose : ∃ B', IsCutPair cutCircle (edge C.left) (edge C.right) C.wall B' := by
    rcases eq_or_eq_of_isArcBetween_subset_isCutPair hCut hWall hWallSub with h | h
    · exact ⟨B,h.symm ▸ hCut⟩
    · exact ⟨A,h.symm ▸ hCut.symm⟩
  obtain ⟨B',hChosen⟩ := hChoose
  have hPC : range C.curve \ {edge C.left,edge C.right} ⊆ Schoenflies.inside cutCircle := by
    rw [unit_circle_inside]
    exact C.curve_away_from_ends
  let R := closure (Schoenflies.inside (C.wall ∪ range C.curve))
  let S := closure (Schoenflies.inside (B' ∪ range C.curve))
  obtain ⟨hU,hI⟩ := closed_crosscut_regions unit_circle_isJordanCurve C.curve_arc hChosen hPC
  have hUS : R ∪ S = cutDisk := by
    rw [unit_circle_inside] at hU
    refine hU.trans ?_
    ext z
    change z ∈ sphere (0 : Disk 2) 1 ∪ ball 0 1 ↔ z ∈ closedBall 0 1
    simp only [mem_union,mem_sphere_zero_iff_norm,mem_ball_zero_iff,mem_closedBall_zero_iff]
    exact le_iff_eq_or_lt.symm
  have hRD : R ⊆ cutDisk := by rw [← hUS]; exact subset_union_left
  have hR : IsCompact R := (isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset isClosed_closure hRD
  have hTrace := (crosscut_regions unit_circle_isJordanCurve C.curve_arc hChosen hPC).2.2.1
  have hFr := frontier_closure_inside (isJordanCurve_cut_arc_union C.curve_arc hChosen hPC)
  exact ⟨R,S,hR,isClosed_closure,hUS,hI,hTrace,hFr.trans (union_comm _ _)⟩

end Poincare4D.H1.Handle.I3C
