import B7RestrictedRoofPhase
import B7RestrictedRoofWhiskers
import B7AnnularRooms

/-! The phase-preserving radial slide to the deleted joint, in the old roof. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7RoofCover (seam torus face_branch_overlap patch_subset_closed closedPatch_subset_face
  patchStageCoordinates patchStageCoordinates_eq PatchSpace PatchParams seam_delta_pos)
open B7Parent (zeroRead NormalDisk)
open B7Thinning (rootPort_surjective rootPort rootAttach_stage)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)

theorem zeroRead_oldJoint (a : PortIndex Q 0) :
    zeroRead ((coverInput G pin).collar a) (0,0) = B7UpperAccess.joint Q a := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let b := rootPort Q k
  let s := (seam Q b).val
  let C := (coverInput G pin).collar b
  have hd : 0 < s.delta := seam_delta_pos (coverInput G pin) b
  have hq := B7Parent.zeroCoord_mem_model C (t := 0)
    (z := (0 : ℂ)) (by rw [norm_zero]; exact add_pos hd C.ε_pos)
  obtain ⟨p,hphase,hnorm,he⟩ := C.seam ((0 : ℝ),0) hq (Complex.ofReal_im 0)
    (by simpa only [norm_zero] using hd.le)
  have hp : p = B7UpperAccess.jointParameter Q b := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change p.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (0 : loopCircle)
      simpa using hphase
    · change (p.2 : ℂ) = 0
      simpa only [smul_zero] using hnorm
  change zeroRead C (0,0) = _
  exact he.trans ((congrArg s.childMark hp).trans
    (rootAttach_stage Q k (B7UpperAccess.jointParameter Q b)).symm)

variable (h41 : theorem41Strong)
local notation "D" => radii h41 G pin

private def annulusInPatch (a : PortIndex Q 0) :
    C(↥(annulus h41 G pin a), PatchSpace D a) :=
  ContinuousMap.inclusion ((annulus_subset_patch h41 G pin a).trans
    (fun _ hx => patch_subset_closed D a hx.1))

private def scaleDisk (a : PortIndex Q 0) (p : I × NormalDisk ((D).R a)) :
    NormalDisk ((D).R a) := by
  refine ⟨(1-p.1.val) • p.2.val,mem_closedBall_zero_iff.mpr ?_⟩
  have h : 0 ≤ 1-p.1.val := sub_nonneg.mpr p.1.property.2
  rw [norm_smul,Real.norm_of_nonneg h]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])).trans
    (mem_closedBall_zero_iff.mp p.2.property)

private theorem continuous_scaleDisk (a : PortIndex Q 0) :
    Continuous (scaleDisk G pin h41 a) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)

private def slideCoords (a : PortIndex Q 0) (p : I × ↥(annulus h41 G pin a)) : PatchParams D a :=
  let x := (patchStageCoordinates D a).symm (annulusInPatch G pin h41 a p.2)
  (x.1,scaleDisk G pin h41 a (p.1,x.2))

private theorem continuous_slideCoords (a : PortIndex Q 0) :
    Continuous (slideCoords G pin h41 a) := by
  let f := fun p : I × ↥(annulus h41 G pin a) =>
    (patchStageCoordinates D a).symm (annulusInPatch G pin h41 a p.2)
  have hf : Continuous f := (patchStageCoordinates D a).symm.continuous.comp
    ((annulusInPatch G pin h41 a).continuous.comp continuous_snd)
  exact (continuous_fst.comp hf).prodMk ((continuous_scaleDisk G pin h41 a).comp
    (continuous_fst.prodMk (continuous_snd.comp hf)))

/-- A jointly continuous radial homotopy on the annulus, taking values in the old roof. -/
def oldRadialTrack (a : PortIndex Q 0) :
    C(I × ↥(annulus h41 G pin a), ↥(B7Roof.roof Q)) :=
  ⟨fun p => ⟨(patchStageCoordinates D a (slideCoords G pin h41 a p)).val,
    Or.inl (closedPatch_subset_face D a (patchStageCoordinates D a (slideCoords G pin h41 a p)).property)⟩,
    (continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp
      (continuous_slideCoords G pin h41 a))).subtype_mk _⟩

theorem oldRadialTrack_coords (a : PortIndex Q 0) (u : I) (r : ℝ)
    (z : NormalDisk ((D).R a))
    (h : (patchStageCoordinates D a ((r : loopCircle),z)).val ∈ annulus h41 G pin a) :
    (oldRadialTrack G pin h41 a (u,⟨(patchStageCoordinates D a ((r : loopCircle),z)).val,h⟩)).val =
      zeroRead ((coverInput G pin).collar a) (r,(1-u.val) • z.val) := by
  change (patchStageCoordinates D a
    (slideCoords G pin h41 a (u,⟨(patchStageCoordinates D a ((r : loopCircle),z)).val,h⟩))).val = _
  simp only [slideCoords, show annulusInPatch G pin h41 a
    ⟨(patchStageCoordinates D a ((r : loopCircle),z)).val,h⟩ = patchStageCoordinates D a ((r : loopCircle),z)
    from Subtype.ext rfl, Homeomorph.symm_apply_apply]
  exact patchStageCoordinates_eq D a r _

theorem oldRadialTrack_zero (a : PortIndex Q 0) (x : annulus h41 G pin a) :
    (oldRadialTrack G pin h41 a (0,x)).val = x.val := by
  let p := (patchStageCoordinates D a).symm (annulusInPatch G pin h41 a x)
  have hz : scaleDisk G pin h41 a (0,p.2) = p.2 := by
    apply Subtype.ext
    change (1-(0 : I).val) • p.2.val = p.2.val
    simp
  change (patchStageCoordinates D a (p.1,scaleDisk G pin h41 a (0,p.2))).val = _
  rw [hz,Prod.eta,Homeomorph.apply_symm_apply]
  rfl

def oldAnchorRoof (a : PortIndex Q 0) : ↥(B7Roof.roof Q) :=
  ⟨(annularAnchor h41 G pin a).val,Or.inl
    ((Set.ext_iff.mp (face_branch_overlap D a) _).2 (annularAnchor h41 G pin a).property.1).1⟩

def oldJointRoof (a : PortIndex Q 0) : ↥(B7Roof.roof Q) :=
  ⟨B7UpperAccess.joint Q a, Or.inl ((Set.ext_iff.mp (face_branch_overlap D a) _).2
    (B7RoofCover.joint_mem_torus D a)).1⟩

theorem oldRadial_at_anchor (a : PortIndex Q 0) (u : I) :
    (oldRadialTrack G pin h41 a (u,annularAnchor h41 G pin a)).val =
      zeroRead ((coverInput G pin).collar a)
        (0,(1-u.val) • (((3 / 4 : ℝ) * (seam Q a).val.delta : ℝ) : ℂ)) := by
  let δ := (seam Q a).val.delta
  let z : ℂ := ↑((3 / 4 : ℝ) * δ)
  have hd : 0 < δ := seam_delta_pos (coverInput G pin) a
  have hn : ‖z‖ ≤ ((D).R a) := by
    change ‖((↑((3 / 4 : ℝ) * δ)) : ℂ)‖ ≤ ((D).R a)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (by linarith : (3 / 4 : ℝ) * δ ≤ δ).trans ((D).delta_lt a).le
  let w : NormalDisk ((D).R a) := ⟨z,mem_closedBall_zero_iff.mpr hn⟩
  have he : (patchStageCoordinates D a ((0 : ℝ),w)).val = (annularAnchor h41 G pin a).val :=
    patchStageCoordinates_eq D a 0 w
  have hw : (patchStageCoordinates D a ((0 : ℝ),w)).val ∈ annulus h41 G pin a :=
    he.symm ▸ (annularAnchor h41 G pin a).property
  have hx : (⟨_,hw⟩ : annulus h41 G pin a) = annularAnchor h41 G pin a := Subtype.ext he
  exact hx ▸ oldRadialTrack_coords G pin h41 a u 0 w hw

/-- The bridge to the deleted normal-zero joint is a path in the original roof. -/
def oldAnnularSlide (a : PortIndex Q 0) :
    Path (oldAnchorRoof G pin h41 a) (oldJointRoof G pin h41 a) where
  toFun u := oldRadialTrack G pin h41 a (u,annularAnchor h41 G pin a)
  continuous_toFun := (oldRadialTrack G pin h41 a).continuous.comp (continuous_id.prodMk continuous_const)
  source' := Subtype.ext (oldRadialTrack_zero G pin h41 a _)
  target' := by
    apply Subtype.ext
    change (oldRadialTrack G pin h41 a (1,annularAnchor h41 G pin a)).val = B7UpperAccess.joint Q a
    rw [oldRadial_at_anchor]
    simpa using zeroRead_oldJoint G pin a

theorem oldSlide_endpoint_deleted (a : PortIndex Q 0) :
    (oldAnnularSlide G pin h41 a 1).val ∉ outside h41 G pin := by
  rw [(oldAnnularSlide G pin h41 a).target]
  exact original_joint_excluded h41 G pin a

/-- Basepoint transport along the actual radial segment in the old roof. -/
def oldAnnularBaseChange (a : PortIndex Q 0) :
    FundamentalGroup ↥(B7Roof.roof Q) (oldAnchorRoof G pin h41 a) ≃*
      FundamentalGroup ↥(B7Roof.roof Q) (oldJointRoof G pin h41 a) :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath (oldAnnularSlide G pin h41 a)

def faceToOldRoof (Q : LevelTree) : C(↥(B7WholeExterior.positiveExterior Q), ↥(B7Roof.roof Q)) :=
  ContinuousMap.inclusion (fun _ hx => Or.inl hx.1)

def faceToExterior :
    C(↥(B7WholeExterior.positiveExterior Q), (B7Theorem42Actual.actualPlacement h41 G pin).I.Outside) :=
  ContinuousMap.inclusion (fun x hx =>
    ((Set.ext_iff.mp (B7WholeExterior.positiveExterior_eq h41 G pin) x).1 hx).2)

theorem oldRoof_retract_face :
    ((B7Roof.actualDeformation G pin).retract.comp
      ((B7Theorem42Actual.actualPlacement h41 G pin).I.outsideInclusion G.spines
        (B7WholeExterior.lowerSpine_subset h41 G pin))).comp (faceToExterior G pin h41) =
      faceToOldRoof Q := by
  apply ContinuousMap.ext
  intro x
  exact (B7Roof.actualDeformation G pin).retract_inclusion (faceToOldRoof Q x)

end Poincare4D.B7AnnularAccess
