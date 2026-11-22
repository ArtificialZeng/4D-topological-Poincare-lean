import VAXRimChart
import R4DAssembly

noncomputable section
set_option autoImplicit false

namespace Poincare4D.VAX
open Set
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped ContDiff

theorem row3Geometry_isEmpty_of_port (Q : LevelTree) (h : Nonempty (PortIndex Q 1)) :
    IsEmpty (Row3Geometry Q) := by
  constructor
  intro E
  obtain ⟨a⟩ := h
  obtain ⟨p,hp⟩ := torus_has_no_chart_at_rim Q 1 a
  have hreg := (E.torus_immersion a).image_regular p ((E.torus_regular a).symm ▸ mem_univ p)
  change ((E.torus a p).val.val : Handle Q) ∈ E.charts.regular at hreg
  let x := (E.torus a p).val.val
  let c := E.charts.chart x
  have hx : x ∈ c.source := E.charts.mem_source x hreg
  have heq : x = _ := congrArg Subtype.val (E.torus_eq a p)
  apply hp c.symm
  change (distinguishedTorus Q 2 1 one_le_two a.1 a.2 p).val ∈ c.source
  rw [← heq]
  exact hx

private def emptyChart {X : Type} [TopologicalSpace X] (x : X) :
    OpenPartialHomeomorph X FourSpace where
  toFun := fun _ => 0
  invFun := fun _ => x
  source := ∅
  target := ∅
  map_source' := by simp
  map_target' := by simp
  left_inv' := by simp
  right_inv' := by simp
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn
  open_source := isOpen_empty
  open_target := isOpen_empty

private def emptyCharts {X : Type} [TopologicalSpace X] (x : X) :
    OrientedCharts FourSpace X where
  regular := ∅
  open_regular := isOpen_empty
  chart := fun _ => emptyChart x
  source_subset := fun _ => Subset.rfl
  mem_source := by simp
  smooth_transition := by
    intro a b
    change ContDiffOn ℝ ∞ _ (∅ ∩ _)
    rw [empty_inter]
    exact contDiffOn_empty
  positive_transition := by simp [emptyChart]

private def row3Geometry_of_terminal (Q : LevelTree) [IsEmpty (PortIndex Q 1)] (b : Complement Q) :
    Row3Geometry Q where
  charts := emptyCharts b.val.val
  base := b
  core a := isEmptyElim a
  core_proper a := isEmptyElim a
  core_image a := isEmptyElim a
  core_immersion a := isEmptyElim a
  core_regular a := isEmptyElim a
  core_based a := isEmptyElim a
  torus a := isEmptyElim a
  torus_eq a := isEmptyElim a
  torus_immersion a := isEmptyElim a
  torus_regular a := isEmptyElim a
  single a := isEmptyElim a
  other_core a := isEmptyElim a

/-- The only possible inhabitance of the frozen geometry has no torus ports. -/
theorem row3Geometry_nonempty_iff (Q : LevelTree) :
    Nonempty (Row3Geometry Q) ↔ IsEmpty (PortIndex Q 1) ∧ Nonempty (Complement Q) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨⟨fun a => (row3Geometry_isEmpty_of_port Q ⟨a⟩).false E⟩,⟨E.base⟩⟩
  · rintro ⟨h,⟨b⟩⟩
    letI := h
    exact ⟨row3Geometry_of_terminal Q b⟩

/-- The frozen bridge is provable globally. Its only inhabited geometric inputs
have no torus ports, so it never supplies a positive-stage dual. -/
theorem vacuous_torusCompressionBridge : torusCompressionBridgeTarget := by
  intro Q R E
  letI : IsEmpty (PortIndex Q 1) := ((row3Geometry_nonempty_iff Q).mp ⟨E⟩).1
  exact ⟨{
    sphere := fun a => isEmptyElim a
    from_compression := fun a => isEmptyElim a
    immersion := fun a => isEmptyElim a
    regular := fun a => isEmptyElim a
    based := fun a => isEmptyElim a
    intersections := fun a => isEmptyElim a
    pairing := fun a => isEmptyElim a }⟩

end Poincare4D.VAX
