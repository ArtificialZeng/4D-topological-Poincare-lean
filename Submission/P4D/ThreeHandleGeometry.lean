import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace LashofThreeHandleGeometry
open LashofHandleContract

abbrev Side := EuclideanSpace ℝ (Fin 3)
abbrev Free := EuclideanSpace ℝ (Fin 1)
abbrev Space := Side × Free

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

abbrev Axis := {u : Side // (1/2 : ℝ) < ‖u‖ ∧ ‖u‖ < 2}
abbrev Fiber := ball (0 : Free) 2
abbrev Direction := sphere (0 : Side) 1
abbrev Radial := Ioo (1/2 : ℝ) 2

theorem finrank_space : Module.finrank ℝ Space = 4 := by simp [Space,Side,Free]

theorem core_subset_expanded : core ⊆ expanded := by
  intro x hx
  exact ⟨hx.1.trans_lt (by norm_num),hx.2.trans_lt (by norm_num)⟩
theorem attaching_subset_collar : attaching ⊆ collar := by
  intro x hx
  refine ⟨?_,core_subset_expanded ⟨hx.1.le,hx.2⟩⟩
  rw [hx.1]
  norm_num

theorem isCompact_core : IsCompact core := by
  convert (isCompact_closedBall (0 : Side) 1).prod
    (isCompact_closedBall (0 : Free) 1) using 1
  ext x
  simp [core,mem_closedBall,dist_zero_right]
theorem isCompact_attaching : IsCompact attaching := by
  convert (isCompact_sphere (0 : Side) 1).prod
    (isCompact_closedBall (0 : Free) 1) using 1
  ext x
  simp [attaching,mem_closedBall,dist_zero_right]

theorem identity_handle_data (k : ℕ) :
    ∃ (f : RegularFamily (Cube k) expanded Space)
      (g : RegularFamily (Cube k × unitInterval) collar Space),
      AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨RegularFamily.inclusion _ expanded,RegularFamily.inclusion _ collar,
    collar,attaching_subset_collar,(fun _ hx => hx.2),le_rfl,?_⟩
  intro p x
  rfl

theorem attaching_nonempty : attaching.Nonempty := by
  let u : Side := EuclideanSpace.single 0 1
  refine ⟨(u,0),?_,by simp⟩
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0

/-- Literal three-dimensional side and one-dimensional free coordinates of the SAME four-space. -/
def collarCoordinates : collar ≃ₜ Axis × Fiber where
  toFun x := (⟨x.val.1,x.property.1,x.property.2.1⟩,
    ⟨x.val.2,by simpa only [mem_ball,dist_zero_right] using x.property.2.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property.1,z.1.property.2,
    by simpa only [mem_ball,dist_zero_right] using z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.fst.subtype_mk (fun x => ⟨x.property.1,x.property.2.1⟩)).prodMk
      (continuous_subtype_val.snd.subtype_mk (fun x => by
        simpa only [mem_ball,dist_zero_right] using x.property.2.2))
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] theorem collarCoordinates_side (x : collar) :
    (collarCoordinates x).1.val = x.val.1 := rfl
@[simp] theorem collarCoordinates_free (x : collar) :
    (collarCoordinates x).2.val = x.val.2 := rfl

/-- Native S² polar coordinates restricted to the actual three-dimensional side annulus. -/
def axisPolar : Axis ≃ₜ Direction × Radial where
  toFun u :=
    let z := homeomorphUnitSphereProd Side
      ⟨u.val,by simpa only [mem_compl_iff,mem_singleton_iff] using
        (norm_pos_iff.mp (lt_trans (by norm_num) u.property.1))⟩
    (z.1,⟨‖u.val‖,u.property⟩)
  invFun z := ⟨z.2.val • z.1.val,by
    have hn : ‖z.2.val • z.1.val‖ = z.2.val := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos
        (lt_trans (by norm_num : (0 : ℝ) < 1/2) z.2.property.1),
        mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
    rw [hn]
    exact z.2.property⟩
  left_inv u := by
    apply Subtype.ext
    have hn : ‖u.val‖ ≠ 0 := ne_of_gt (lt_trans (by norm_num) u.property.1)
    simp only [homeomorphUnitSphereProd_apply_fst_coe,smul_smul,mul_inv_cancel₀ hn,one_smul]
  right_inv z := by
    have h := (homeomorphUnitSphereProd Side).apply_symm_apply
      (z.1,⟨z.2.val,lt_trans (by norm_num) z.2.property.1⟩)
    apply Prod.ext
    · change ((homeomorphUnitSphereProd Side)
        ((homeomorphUnitSphereProd Side).symm
          (z.1,⟨z.2.val,lt_trans (by norm_num) z.2.property.1⟩))).1 = z.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      change ‖z.2.val • z.1.val‖ = z.2.val
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos
        (lt_trans (by norm_num : (0 : ℝ) < 1/2) z.2.property.1),
        mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
  continuous_toFun := by
    let a : Axis → ({0}ᶜ : Set Side) := fun u => ⟨u.val,by
      simpa only [mem_compl_iff,mem_singleton_iff] using
        (norm_pos_iff.mp (lt_trans (by norm_num) u.property.1))⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    exact (((homeomorphUnitSphereProd Side).continuous.comp ha).fst).prodMk
      (continuous_subtype_val.norm.subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk (fun z => by
        change (1/2 : ℝ) < ‖z.2.val • z.1.val‖ ∧ ‖z.2.val • z.1.val‖ < 2
        have hn : ‖z.2.val • z.1.val‖ = z.2.val := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos
            (lt_trans (by norm_num : (0 : ℝ) < 1/2) z.2.property.1),
            mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
        rw [hn]
        exact z.2.property)

/-- Actual angular, radial and free coordinates; the free factor is still a ball. -/
def collarPolar : collar ≃ₜ Direction × (Radial × Fiber) :=
  (collarCoordinates.trans (axisPolar.prodCongr (Homeomorph.refl Fiber))).trans
    (Homeomorph.prodAssoc Direction Radial Fiber)

@[simp] theorem axisPolar_radius (u : Axis) : (axisPolar u).2.val = ‖u.val‖ := rfl
@[simp] theorem axisPolar_inverse (z : Direction × Radial) :
    (axisPolar.symm z).val = z.2.val • z.1.val := rfl
@[simp] theorem collarPolar_radius (x : collar) :
    (collarPolar x).2.1.val = ‖x.val.1‖ := rfl
@[simp] theorem collarPolar_free (x : collar) :
    (collarPolar x).2.2.val = x.val.2 := rfl
@[simp] theorem collarPolar_inverse (z : Direction × (Radial × Fiber)) :
    (collarPolar.symm z).val = (z.2.1.val • z.1.val,z.2.2.val) := rfl

theorem collarPolar_reconstruct_side (x : collar) :
    (collarPolar x).2.1.val • (collarPolar x).1.val = x.val.1 :=
  congrArg (fun y : collar => y.val.1) (collarPolar.symm_apply_apply x)

/-- A chart of the entire free open disk onto the actual one-dimensional vector space. -/
def fiberChart : Fiber ≃ₜ Free := by
  let e : OpenPartialHomeomorph Free Free := OpenPartialHomeomorph.univBall 0 2
  have h : (univ : Set Free) ≃ₜ Fiber := by
    have hs : e.source = univ := OpenPartialHomeomorph.univBall_source 0 2
    have ht : e.target = ball 0 2 :=
      OpenPartialHomeomorph.univBall_target 0 (by norm_num : (0 : ℝ) < 2)
    exact (Homeomorph.setCongr hs).symm.trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))
  exact ((Homeomorph.Set.univ _).symm.trans h).symm

end LashofThreeHandleGeometry
