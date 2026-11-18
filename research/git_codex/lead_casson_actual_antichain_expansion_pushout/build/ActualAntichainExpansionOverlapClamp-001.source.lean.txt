import ActualAntichainExpansionCover
import ActualUnaryShellRadialClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)

variable {T : LevelTree} (E : AntichainExpansion T)

private def rawAnnulusInterpolation (W : E.RadialWindow) :
    C(unitInterval × E.rawAnnulus W,E.rawAnnulus W) :=
  ⟨fun z => ⟨rawInterpolateToRim z.1 z.2.val,by
    have h := rawInterpolateToRim_radius_between z.1 z.2.val (W.lower_pos.trans z.2.property.1)
    exact ⟨(lt_min z.2.property.1 W.lower_lt).trans_le h.1,
      h.2.trans_lt (max_lt z.2.property.2 W.upper_lt)⟩⟩,by
    let f : unitInterval × E.rawAnnulus W → unitInterval × rawPositiveRadius :=
      fun z => (z.1,⟨z.2.val,W.lower_pos.trans z.2.property.1⟩)
    have hf : Continuous f := continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    exact (continuous_rawInterpolateToRim.comp hf).subtype_mk _⟩

/-- A radial deformation of the complete open overlap fixes the actual
pointwise shared torus and lands precisely there at time one. -/
def overlapClamp (W : E.RadialWindow) :
    C(unitInterval × ↥(E.leftOpen W ∩ E.rightOpen W : Set _),
      ↥(E.leftOpen W ∩ E.rightOpen W : Set _)) :=
  let H := E.overlapHomeomorph W
  ⟨fun z => H (rawAnnulusInterpolation E W (z.1,H.symm z.2)),
    H.continuous.comp ((rawAnnulusInterpolation E W).continuous.comp
      (continuous_fst.prodMk (H.symm.continuous.comp continuous_snd)))⟩

theorem overlapClamp_zero (W : E.RadialWindow)
    (x : ↥(E.leftOpen W ∩ E.rightOpen W : Set _)) :
    E.overlapClamp W (0,x) = x := by
  let H := E.overlapHomeomorph W
  change H (rawAnnulusInterpolation E W (0,H.symm x)) = x
  have h : rawAnnulusInterpolation E W (0,H.symm x) = H.symm x :=
    Subtype.ext (rawInterpolateToRim_zero _)
  rw [h,H.apply_symm_apply]

theorem overlapClamp_terminal (W : E.RadialWindow)
    (x : ↥(E.leftOpen W ∩ E.rightOpen W : Set _)) :
    (E.overlapClamp W (1,x)).val.val ∈ frontier E.tube := by
  let H := E.overlapHomeomorph W
  let p := H.symm x
  change (H (rawAnnulusInterpolation E W (1,p))).val.val ∈ _
  rw [E.overlapHomeomorph_read,E.mem_frontier_iff]
  exact rawInterpolateToRim_terminal p.val (W.lower_pos.trans p.property.1)

theorem overlapClamp_fixed (W : E.RadialWindow) (t : unitInterval)
    (x : ↥(E.leftOpen W ∩ E.rightOpen W : Set _))
    (hx : x.val.val ∈ frontier E.tube) :
    E.overlapClamp W (t,x) = x := by
  let H := E.overlapHomeomorph W
  let p := H.symm x
  have h : (H p).val.val ∈ frontier E.tube := by
    change (H (H.symm x)).val.val ∈ _
    rw [H.apply_symm_apply]
    exact hx
  rw [E.overlapHomeomorph_read,E.mem_frontier_iff] at h
  have hp : rawAnnulusInterpolation E W (t,p) = p :=
    Subtype.ext (rawInterpolateToRim_fixed t p.val h)
  change H (rawAnnulusInterpolation E W (t,p)) = x
  rw [hp]
  exact H.apply_symm_apply x

end Poincare4D.ActualFrontier.AntichainExpansion
