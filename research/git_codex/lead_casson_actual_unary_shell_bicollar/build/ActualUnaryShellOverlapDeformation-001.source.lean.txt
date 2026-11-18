import ActualUnaryShellMark
import ActualUnaryShellOverlapClamp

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

def unaryShellOverlapDeformation (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    ShellDeformation ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)
      InnerBoundaryParameters := by
  let E := signedSharedTorusHomeomorph T b (d+e) W.unary
  let H := unaryShellOverlapClamp T b d e W
  let Z := ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)
  let R : C(Z,frontier (signedTube T b (d+e+1))) :=
    ⟨fun x => ⟨(H (1,x)).val.val,unaryShellOverlapClamp_terminal T b d e W x⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  refine ⟨unaryShellMarkIntoOverlap T b d e W,⟨fun x => E.symm (R x),E.symm.continuous.comp R.continuous⟩,
    H,unaryShellOverlapClamp_zero T b d e W,?_,?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (H (1,x)).val.val = (unaryShellPhysicalMark T b d e W (E.symm (R x)))
    have he := congrArg Subtype.val (E.apply_symm_apply (R x))
    rw [signedSharedTorusHomeomorph_read] at he
    exact he.symm
  · intro p
    apply E.injective
    change E (E.symm (R (unaryShellMarkIntoOverlap T b d e W p))) = E p
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact congrArg (fun z : Z => z.val.val) (unaryShellOverlapClamp_fixed T b d e W 1
      (unaryShellMarkIntoOverlap T b d e W p) (E p).property)

end Poincare4D.ActualFrontier
