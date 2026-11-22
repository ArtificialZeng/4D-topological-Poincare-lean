import ActualAntichainExpansionMark
import ActualAntichainExpansionLeftClamp
import ActualAntichainExpansionOverlapClamp
import ActualUnaryShellDeformationBasic

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Function
open scoped unitInterval ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase)

private def nestedDeformation {Z : Type*} [TopologicalSpace Z] {D A : Set Z} {U : Set D}
    (hDA : A ⊆ D) (hU : ∀ a : A, Set.inclusion hDA a ∈ U)
    (H : C(unitInterval × U,U)) (hzero : ∀ x, H (0,x) = x)
    (hone : ∀ x, (H (1,x)).val.val ∈ A)
    (hfixed : ∀ t (x : U), x.val.val ∈ A → H (t,x) = x) : ShellDeformation U A where
  inclusion := ⟨fun x => ⟨Set.inclusion hDA x,hU x⟩,
    (ContinuousMap.inclusion hDA).continuous.subtype_mk _⟩
  retract := ⟨fun x => ⟨(H (1,x)).val.val,hone x⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  motion := H
  zero := hzero
  one _ := Subtype.ext (Subtype.ext rfl)
  retract_inclusion x :=
    Subtype.ext (congrArg (fun y : U => y.val.val) (hfixed 1 ⟨Set.inclusion hDA x,hU x⟩ x.property))

variable {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow)

def leftDeformation : ShellDeformation (E.leftOpen W) E.oldShell :=
  nestedDeformation (fun a ha => (E.oldIntoTotal ⟨a,ha⟩).property)
    (fun x => E.old_mem_leftOpen W (x := E.oldIntoTotal x) x.property)
    (E.leftClamp W) (E.leftClamp_zero W) (E.leftClamp_terminal W) (E.leftClamp_fixed W)

def rightDeformation : ShellDeformation (E.rightOpen W) E.newShell :=
  nestedDeformation (fun a ha => (E.newIntoTotal ⟨a,ha⟩).property)
    (fun x => E.new_mem_rightOpen W (x := E.newIntoTotal x) x.property)
    (E.rightClamp W) (E.rightClamp_zero W) (E.rightClamp_terminal W) (E.rightClamp_fixed W)

def overlapDeformation : ShellDeformation ↥(E.leftOpen W ∩ E.rightOpen W : Set _) InnerBoundaryParameters := by
  let F := E.sharedRimHomeomorph
  let H := E.overlapClamp W
  let Z := ↥(E.leftOpen W ∩ E.rightOpen W : Set _)
  let R : C(Z,frontier E.tube) :=
    ⟨fun x => ⟨(H (1,x)).val.val,E.overlapClamp_terminal W x⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  refine ⟨E.markIntoOverlap W,⟨fun x => F.symm (R x),F.symm.continuous.comp R.continuous⟩,
    H,E.overlapClamp_zero W,?_,?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (H (1,x)).val.val = (E.rightMark (F.symm (R x))).val
    have he := congrArg Subtype.val (F.apply_symm_apply (R x))
    change (E.sharedRimHomeomorph (F.symm (R x))).val = _ at he
    rw [E.sharedRimHomeomorph_read] at he
    exact he.symm
  · intro p
    apply F.injective
    change F (F.symm (R (E.markIntoOverlap W p))) = F p
    rw [F.apply_symm_apply]
    apply Subtype.ext
    exact congrArg (fun z : Z => z.val.val) (E.overlapClamp_fixed W 1
      (E.markIntoOverlap W p) (E.rightMark_mem_frontier p))

theorem leftOpen_pathConnected : PathConnectedSpace (E.leftOpen W) := by
  let : PathConnectedSpace E.oldShell := actualAntichainShell_pathConnected T E.root E.leaves E.desc E.anti
  exact (E.leftDeformation W).pathConnectedSpace

theorem rightOpen_pathConnected : PathConnectedSpace (E.rightOpen W) := by
  let : PathConnectedSpace E.newShell := multiChildShell_pathConnected T (E.depth+1) E.vertex
  exact (E.rightDeformation W).pathConnectedSpace

theorem overlap_pathConnected : PathConnectedSpace ↥(E.leftOpen W ∩ E.rightOpen W : Set _) := by
  let : PathConnectedSpace InnerBoundaryParameters := innerBoundaryParameters_pathConnected
  exact (E.overlapDeformation W).pathConnectedSpace

end Poincare4D.ActualFrontier.AntichainExpansion
