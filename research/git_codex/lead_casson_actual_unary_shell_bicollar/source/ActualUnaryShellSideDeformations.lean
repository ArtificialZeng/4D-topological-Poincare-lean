import ActualUnaryShellMark
import ActualUnaryShellLeftClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase)

/-- Package the clamp on two nested subtypes before specializing its
physical points to the original finite shell. -/
private def nestedShellDeformation {Z : Type*} [TopologicalSpace Z] {D A : Set Z} {U : Set D}
    (hDA : A ⊆ D) (hU : ∀ a : A, Set.inclusion hDA a ∈ U)
    (H : C(unitInterval × U,U))
    (hzero : ∀ x, H (0,x) = x)
    (hone : ∀ x, (H (1,x)).val.val ∈ A)
    (hfixed : ∀ t (x : U), x.val.val ∈ A → H (t,x) = x) :
    ShellDeformation U A where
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

def unaryShellLeftDeformation (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    ShellDeformation (unaryShellCoverLeft T b d e W) (signedFiniteShell T b d e) :=
  nestedShellDeformation
    (fun a ha => (unaryShellEarlierIncl T b d e ⟨a,ha⟩).property)
    (fun x => earlierShell_mem_unaryShellCoverLeft T b d e W (x := unaryShellEarlierIncl T b d e x) x.property)
    (unaryShellLeftClamp T b d e W) (unaryShellLeftClamp_zero T b d e W)
    (unaryShellLeftClamp_terminal T b d e W) (unaryShellLeftClamp_fixed T b d e W)

def unaryShellRightDeformation (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    ShellDeformation (unaryShellCoverRight T b d e W) (signedClosedShell T b (d+e+1)) :=
  nestedShellDeformation
    (fun a ha => (unaryShellLaterIncl T b d e ⟨a,ha⟩).property)
    (fun x => laterShell_mem_unaryShellCoverRight T b d e W (x := unaryShellLaterIncl T b d e x) x.property)
    (unaryShellRightClamp T b d e W) (unaryShellRightClamp_zero T b d e W)
    (unaryShellRightClamp_terminal T b d e W) (unaryShellRightClamp_fixed T b d e W)

end Poincare4D.ActualFrontier
