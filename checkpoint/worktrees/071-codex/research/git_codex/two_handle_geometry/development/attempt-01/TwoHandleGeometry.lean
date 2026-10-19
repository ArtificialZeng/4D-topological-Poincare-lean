import LashofHandleContract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace LashofTwoHandleGeometry
open LashofHandleContract

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := Plane × Plane

def expanded : TopologicalSpace.Opens Space :=
  ⟨{x | ‖x.1‖ < 2 ∧ ‖x.2‖ < 2},
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩
def core : Set Space := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}
def attaching : Set Space := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}
def outerAttaching : Set Space := {x | 1 < ‖x.1‖ ∧ x ∈ expanded}
def collar : TopologicalSpace.Opens Space :=
  ⟨{x | (1/2 : ℝ) < ‖x.1‖ ∧ x ∈ expanded},
    (isOpen_lt continuous_const continuous_fst.norm).inter expanded.isOpen⟩

abbrev Axis := {u : Plane // (1/2 : ℝ) < ‖u‖ ∧ ‖u‖ < 2}
abbrev Fiber := ball (0 : Plane) 2
abbrev Direction := sphere (0 : Plane) 1
abbrev Radial := Ioo (1/2 : ℝ) 2

theorem core_subset_expanded : core ⊆ expanded := by
  intro x hx
  exact ⟨hx.1.trans_lt (by norm_num),hx.2.trans_lt (by norm_num)⟩
theorem attaching_subset_collar : attaching ⊆ collar := by
  intro x hx
  refine ⟨?_,core_subset_expanded ⟨hx.1.le,hx.2⟩⟩
  rw [hx.1]
  norm_num

theorem isCompact_core : IsCompact core := by
  convert (isCompact_closedBall (0 : Plane) 1).prod
    (isCompact_closedBall (0 : Plane) 1) using 1
  ext x
  simp [core,mem_closedBall,dist_zero_right]
theorem isCompact_attaching : IsCompact attaching := by
  convert (isCompact_sphere (0 : Plane) 1).prod
    (isCompact_closedBall (0 : Plane) 1) using 1
  ext x
  simp [attaching,mem_sphere,mem_closedBall,dist_zero_right]

theorem identity_handle_data (k : ℕ) :
    ∃ (f : RegularFamily (Cube k) expanded Space)
      (g : RegularFamily (Cube k × unitInterval) collar Space),
      AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨RegularFamily.inclusion _ expanded,RegularFamily.inclusion _ collar,
    collar,attaching_subset_collar,(fun _ hx => hx.2),le_rfl,?_⟩
  intro p x
  rfl

theorem attaching_nonempty : attaching.Nonempty := by
  let u : Plane := EuclideanSpace.single 0 1
  refine ⟨(u,0),?_,by simp⟩
  simp [u,EuclideanSpace.norm_single]

/-- Literal two-dimensional side and free coordinates of the SAME four-space. -/
def collarCoordinates : collar ≃ₜ Axis × Fiber where
  toFun x := (⟨x.val.1,x.property.1,x.property.2.1⟩,
    ⟨x.val.2,by simpa only [mem_ball,dist_zero_right] using x.property.2.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property.1,z.1.property.2,
    by simpa only [mem_ball,dist_zero_right] using z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] theorem collarCoordinates_side (x : collar) :
    (collarCoordinates x).1.val = x.val.1 := rfl
@[simp] theorem collarCoordinates_free (x : collar) :
    (collarCoordinates x).2.val = x.val.2 := rfl

/-- Native polar coordinates restricted to the actual side annulus. -/
def axisPolar : Axis ≃ₜ Direction × Radial where
  toFun u :=
    let z := homeomorphUnitSphereProd Plane
      ⟨u.val,by simpa only [mem_compl_iff,mem_singleton_iff] using
        (norm_pos_iff.mp (lt_trans (by norm_num) u.property.1))⟩
    (z.1,⟨z.2.val,by simpa using u.property⟩)
  invFun z :=
    ⟨(homeomorphUnitSphereProd Plane).symm
      (z.1,⟨z.2.val,lt_trans (by norm_num) z.2.property.1⟩),by
        simpa [norm_smul,Real.norm_eq_abs,abs_of_pos
          (lt_trans (by norm_num : (0 : ℝ) < 1/2) z.2.property.1),
          mem_sphere_zero_iff_norm.mp z.1.property] using z.2.property⟩
  left_inv u := by
    apply Subtype.ext
    simpa using congrArg Subtype.val
      ((homeomorphUnitSphereProd Plane).symm_apply_apply
        ⟨u.val,by simpa only [mem_compl_iff,mem_singleton_iff] using
          (norm_pos_iff.mp (lt_trans (by norm_num) u.property.1))⟩)
  right_inv z := by
    have h := (homeomorphUnitSphereProd Plane).apply_symm_apply
      (z.1,⟨z.2.val,lt_trans (by norm_num) z.2.property.1⟩)
    apply Prod.ext
    · exact congrArg Prod.fst h
    · apply Subtype.ext
      exact congrArg (fun w : Direction × Ioi (0 : ℝ) => w.2.val) h
  continuous_toFun := by
    let a : Axis → ({0}ᶜ : Set Plane) := fun u => ⟨u.val,by
      simpa only [mem_compl_iff,mem_singleton_iff] using
        (norm_pos_iff.mp (lt_trans (by norm_num) u.property.1))⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    exact (((homeomorphUnitSphereProd Plane).continuous.comp ha).fst).prodMk
      ((((homeomorphUnitSphereProd Plane).continuous.comp ha).snd.subtype_val).subtype_mk _)
  continuous_invFun := by
    have hp : Continuous (fun z : Direction × Radial =>
        (z.1,(⟨z.2.val,lt_trans (by norm_num) z.2.property.1⟩ : Ioi (0 : ℝ)))) :=
      continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)
    exact (continuous_subtype_val.comp
      ((homeomorphUnitSphereProd Plane).symm.continuous.comp hp)).subtype_mk _

/-- Actual angular, radial and free coordinates; the free factor is still a ball. -/
def collarPolar : collar ≃ₜ Direction × (Radial × Fiber) :=
  (collarCoordinates.trans (axisPolar.prodCongr (Homeomorph.refl Fiber))).trans
    (Homeomorph.prodAssoc Direction Radial Fiber)

/-- A chart of the entire free open disk onto the actual two-dimensional vector space. -/
def fiberChart : Fiber ≃ₜ Plane := by
  let e : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univBall 0 2
  have h : (univ : Set Plane) ≃ₜ Fiber := by
    have hs : e.source = univ := OpenPartialHomeomorph.univBall_source 0 2
    have ht : e.target = ball 0 2 :=
      OpenPartialHomeomorph.univBall_target 0 (by norm_num : (0 : ℝ) < 2)
    exact (Homeomorph.setCongr hs).symm.trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))
  exact ((Homeomorph.Set.univ _).symm.trans h).symm

end LashofTwoHandleGeometry
