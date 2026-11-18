import B7RestrictedRoofMotion

/-! The actual collar motions preserve phase and every mask on that phase. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RoofCover (seam torus depthMotion radialMotion stripCoordinates patchStageCoordinates
  StripSpace PatchSpace strict_subset_closedStrip patch_subset_closed seam_delta_pos)
open B7Parent (zeroRead closedImage_delta)
open SmoothStageLead (closedSeam)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin

/-- The new principal support on this branch is the literal accepted compression shell. -/
theorem shellStrip_eq_shell (a : PortIndex Q 0) :
    shellStrip h41 G pin a = B7Exterior.shell ((coverInput G pin).collar a) ((D).h a)
      (B7Theorem42Actual.half Q a) := by
  have he : Row4Design.branchSet Q 2 a \ canonicalRange h41 G pin a =
      B7Exterior.shell ((coverInput G pin).collar a) ((D).h a) (B7Theorem42Actual.half Q a) := by
    simpa only [B7RoofCover.seamPort_seam] using
      (B7Exterior.branch_diff_range ((coverInput G pin).collar a) ((D).h_pos a) ((D).h_lt a)
        (B7Theorem42Actual.half_pos Q a) (B7Theorem42Actual.half_lt_one Q a)
        (show (seam Q a).val.d = 0 from rfl))
  apply Subset.antisymm
  · intro x hx
    exact he ▸ (show x ∈ Row4Design.branchSet Q 2 a \ canonicalRange h41 G pin a from
      ⟨B7RoofCover.strip_subset_branch D a hx.1,hx.2⟩)
  · intro x hx
    have hb := (Set.ext_iff.mp he x).2 hx
    obtain ⟨q,hq,hx⟩ := hx
    exact ⟨⟨q,⟨hq.1,hq.2.1,hq.2.2.2⟩,hx⟩,hb.2⟩

/-- The phase read on the exact shell point after the motion equals its original phase. -/
theorem depth_preserves_phase (a : PortIndex Q 0) (u : I) (x : StripSpace D a)
    (hx : x.val ∈ shellStrip h41 G pin a) :
    ((stripCoordinates D a).symm ⟨depthMotion D a (u,x),
      strict_subset_closedStrip D a (depth_preserves_shell h41 G pin a u x hx).1⟩).1 =
        ((stripCoordinates D a).symm x).1 := by
  change ((stripCoordinates D a).symm (stripCoordinates D a _)).1 = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The phase read on the expanded patch point is unchanged under the clamp. -/
theorem radial_preserves_phase (a : PortIndex Q 0) (u : I) (x : PatchSpace D a)
    (hx : x.val ∈ patchOpen h41 G pin a) :
    ((patchStageCoordinates D a).symm ⟨radialMotion D a (u,x),
      patch_subset_closed D a (radial_preserves_patch h41 G pin a u x hx).1⟩).1 =
        ((patchStageCoordinates D a).symm x).1 := by
  change ((patchStageCoordinates D a).symm (patchStageCoordinates D a _)).1 = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem depth_phase_mask (a : PortIndex Q 0) (u : I) (x : StripSpace D a)
    (hx : x.val ∈ shellStrip h41 G pin a) (M : Set loopCircle) :
    ((stripCoordinates D a).symm ⟨depthMotion D a (u,x),
      strict_subset_closedStrip D a (depth_preserves_shell h41 G pin a u x hx).1⟩).1 ∈ M ↔
        ((stripCoordinates D a).symm x).1 ∈ M := by
  rw [depth_preserves_phase h41 G pin a u x hx]

theorem radial_phase_mask (a : PortIndex Q 0) (u : I) (x : PatchSpace D a)
    (hx : x.val ∈ patchOpen h41 G pin a) (M : Set loopCircle) :
    ((patchStageCoordinates D a).symm ⟨radialMotion D a (u,x),
      patch_subset_closed D a (radial_preserves_patch h41 G pin a u x hx).1⟩).1 ∈ M ↔
        ((patchStageCoordinates D a).symm x).1 ∈ M := by
  rw [radial_preserves_phase h41 G pin a u x hx]

/-- The two periodic phase reads coincide wherever the closed patch and strip meet. -/
theorem patch_strip_phase_agrees (a : PortIndex Q 0)
    (x : PatchSpace D a) (y : StripSpace D a) (he : x.val = y.val) :
    ((patchStageCoordinates D a).symm x).1 = ((stripCoordinates D a).symm y).1 := by
  obtain ⟨⟨θ,z⟩,rfl⟩ := (patchStageCoordinates D a).surjective x
  obtain ⟨⟨φ,v,w⟩,rfl⟩ := (stripCoordinates D a).surjective y
  let C := (coverInput G pin).collar a
  have surj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r,rfl⟩ := surj θ
  obtain ⟨t,rfl⟩ := surj φ
  simp only [Homeomorph.symm_apply_apply]
  rw [B7RoofCover.patchStageCoordinates_eq, B7RoofCover.stripCoordinates_eq] at he
  have hm := B7Parent.zeroCoord_mem_model C (t := r)
    ((mem_closedBall_zero_iff.mp z.property).trans_lt ((D).R_lt a))
  have hw : (⟨t,v.val⟩,w.val) ∈ SmoothStageLead.SeamCompression.strip (seam Q a).val.delta ((D).h a) :=
    ⟨v.property.1,v.property.2,mem_closedBall_zero_iff.mp w.property⟩
  obtain ⟨_,_,n,hn⟩ := C.inj _ hm _
    (B7BBranch.strip_subset_seamModel C ((D).h_lt a) hw) he
  change t = r + (n : ℝ) at hn
  have h0 : ((n : ℝ) : loopCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n,zsmul_one n⟩
  rw [hn, AddCircle.coe_add, h0, add_zero]

/-- A point on the exact annulus at the original zero phase, strictly between both radii. -/
def annularAnchor (a : PortIndex Q 0) : annulus h41 G pin a := by
  let d := (seam Q a).val.delta
  let z : ℂ := ↑((3 / 4 : ℝ) * d)
  let C := (coverInput G pin).collar a
  have hd : 0 < d := seam_delta_pos (coverInput G pin) a
  have hz : ‖z‖ = (3 / 4 : ℝ) * d := by
    change ‖((↑((3 / 4 : ℝ) * d)) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr : d / 2 < ‖z‖ ∧ ‖z‖ < d := by rw [hz]; constructor <;> linarith
  refine ⟨zeroRead C (0,z), ?_, ?_⟩
  · change zeroRead C (0,z) ∈ closedSeam Q 3 _
    rw [← closedImage_delta C]
    exact ⟨(0,z),hr.2.le,rfl⟩
  · exact (zero_torus_outside_iff h41 G pin a 0 hr.2.le).2 (by linarith [hr.1])

end Poincare4D.B7RestrictedRoof
