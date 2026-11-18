import ActualUnaryShellRadialClamp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualDesignDatum (PrototypeAmbient)

private def rawAnnulusInterpolation {T : LevelTree} {b : End T} {n : ℕ}
    (W : UnaryShellRadialWindow T b n) :
    C(unitInterval × rawUnaryShellAnnulus W,rawUnaryShellAnnulus W) :=
  ⟨fun z => ⟨rawInterpolateToRim z.1 z.2.val,by
    have h := rawInterpolateToRim_radius_between z.1 z.2.val (W.lower_pos.trans z.2.property.1)
    exact ⟨(lt_min z.2.property.1 W.lower_lt).trans_le h.1,
      h.2.trans_lt (max_lt z.2.property.2 W.upper_lt)⟩⟩,by
    let f : unitInterval × rawUnaryShellAnnulus W → unitInterval × rawPositiveRadius :=
      fun z => (z.1,⟨z.2.val,W.lower_pos.trans z.2.property.1⟩)
    have hf : Continuous f := continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    exact (continuous_rawInterpolateToRim.comp hf).subtype_mk _⟩

/-- A radial deformation of the complete open overlap fixes the actual
pointwise shared torus and lands precisely there at time one. -/
def unaryShellOverlapClamp (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(unitInterval × ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _),
      ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)) :=
  let E := unaryShellOverlapHomeomorph T b d e W
  ⟨fun z => E (rawAnnulusInterpolation W (z.1,E.symm z.2)),
    E.continuous.comp ((rawAnnulusInterpolation W).continuous.comp
      (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))⟩

theorem unaryShellOverlapClamp_zero (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e))
    (x : ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)) :
    unaryShellOverlapClamp T b d e W (0,x) = x := by
  let E := unaryShellOverlapHomeomorph T b d e W
  change E (rawAnnulusInterpolation W (0,E.symm x)) = x
  have h : rawAnnulusInterpolation W (0,E.symm x) = E.symm x :=
    Subtype.ext (rawInterpolateToRim_zero _)
  rw [h,E.apply_symm_apply]

theorem unaryShellOverlapClamp_terminal (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e))
    (x : ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)) :
    (unaryShellOverlapClamp T b d e W (1,x)).val.val ∈ frontier (signedTube T b (d+e+1)) := by
  let E := unaryShellOverlapHomeomorph T b d e W
  let p := E.symm x
  change (E (rawAnnulusInterpolation W (1,p))).val.val ∈ _
  rw [unaryShellOverlapHomeomorph_read,unaryShellRadialChart_mem_frontier_iff T b (d+e) W.unary]
  exact rawInterpolateToRim_terminal p.val (W.lower_pos.trans p.property.1)

theorem unaryShellOverlapClamp_fixed (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (t : unitInterval)
    (x : ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _))
    (hx : x.val.val ∈ frontier (signedTube T b (d+e+1))) :
    unaryShellOverlapClamp T b d e W (t,x) = x := by
  let E := unaryShellOverlapHomeomorph T b d e W
  let p := E.symm x
  have h : (E p).val.val ∈ frontier (signedTube T b (d+e+1)) := by
    change (E (E.symm x)).val.val ∈ _
    rw [E.apply_symm_apply]
    exact hx
  rw [unaryShellOverlapHomeomorph_read,unaryShellRadialChart_mem_frontier_iff T b (d+e) W.unary] at h
  have hp : rawAnnulusInterpolation W (t,p) = p :=
    Subtype.ext (rawInterpolateToRim_fixed t p.val h)
  change E (rawAnnulusInterpolation W (t,p)) = x
  rw [hp]
  exact E.apply_symm_apply x

end Poincare4D.ActualFrontier
