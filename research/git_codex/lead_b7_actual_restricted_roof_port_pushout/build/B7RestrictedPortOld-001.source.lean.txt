import B7RestrictedPortStep

/-! Literal inclusions into the old finite port step and the slide in its overlap. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7AnnularAccess (oldAnnularSlide oldRadial_at_anchor)
open B7RoofCover (seam torus torus_in_face torus_in_branch seam_delta_pos)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin

theorem joined_subset_old (F : Set (PortIndex Q 0)) :
    joinedPart h41 G pin F ⊆ B7RoofCover.joinedPart D F :=
  union_subset_union (fun _ h => h.1.1) (iUnion_mono fun _ => inter_subset_left)

def toOldStep (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    C(↥(stepSpace h41 G pin F a), ↥(B7RoofCover.stepSpace D F a)) :=
  ContinuousMap.inclusion (union_subset_union (joined_subset_old h41 G pin F) inter_subset_left)

def toOldLeft (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    C(↥(stepLeft h41 G pin F a), ↥(B7RoofCover.stepLeft D F a)) :=
  ⟨fun x => ⟨toOldStep h41 G pin F a x.val,joined_subset_old h41 G pin F x.property⟩,
    ((toOldStep h41 G pin F a).continuous.comp continuous_subtype_val).subtype_mk _⟩

def toOldRight (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    C(↥(stepRight h41 G pin F a), ↥(B7RoofCover.stepRight D F a)) :=
  ⟨fun x => ⟨toOldStep h41 G pin F a x.val,x.property.1⟩,
    ((toOldStep h41 G pin F a).continuous.comp continuous_subtype_val).subtype_mk _⟩

def toOldOverlap (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    C(↥(stepLeft h41 G pin F a ∩ stepRight h41 G pin F a),
      ↥(B7RoofCover.stepLeft D F a ∩ B7RoofCover.stepRight D F a)) :=
  ⟨fun x => ⟨toOldStep h41 G pin F a x.val,
    joined_subset_old h41 G pin F x.property.1,x.property.2.1⟩,
    ((toOldStep h41 G pin F a).continuous.comp continuous_subtype_val).subtype_mk _⟩

variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

def overlapAnchor : ↥(stepLeft h41 G pin F a ∩ stepRight h41 G pin F a) :=
  ⟨stepAnchor h41 G pin F a,stepAnchor_mem h41 G pin F a⟩

def oldOverlapAnchor : ↥(B7RoofCover.stepLeft D F a ∩ B7RoofCover.stepRight D F a) :=
  ⟨B7RoofCover.stepAnchor D F a,B7RoofCover.stepAnchor_mem D F a⟩

/-- The radial segment lives in the old full attaching torus at every time. -/
theorem oldSlide_mem_torus (u : I) : (oldAnnularSlide G pin h41 a u).val ∈ torus Q a := by
  change (B7AnnularAccess.oldRadialTrack G pin h41 a
    (u,annularAnchor h41 G pin a)).val ∈ SmoothStageLead.closedSeam Q 3 (seam Q a).val
  rw [oldRadial_at_anchor, ← B7Parent.closedImage_delta ((coverInput G pin).collar a)]
  let δ := (seam Q a).val.delta
  have hδ : 0 < δ := seam_delta_pos (coverInput G pin) a
  have hn : ‖(((3 / 4 : ℝ) * δ : ℝ) : ℂ)‖ = (3 / 4 : ℝ) * δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨(0,(1-u.val) • (((3 / 4 : ℝ) * δ : ℝ) : ℂ)), ?_,rfl⟩
  change ‖(1-u.val) • (((3 / 4 : ℝ) * δ : ℝ) : ℂ)‖ ≤ δ
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr u.property.2),hn]
  calc
    _ ≤ (3 / 4 : ℝ) * δ := mul_le_of_le_one_left (by positivity) (by linarith [u.property.1])
    _ ≤ _ := by linarith

/-- Lift the accepted old-roof slide to the old port overlap. Every other vertex
uses its image under the literal inclusion. -/
def overlapSlide : Path (toOldOverlap h41 G pin F a (overlapAnchor h41 G pin F a))
    (oldOverlapAnchor h41 G pin F a) where
  toFun u :=
    let s := oldAnnularSlide G pin h41 a u
    let hm := oldSlide_mem_torus h41 G pin a u
    ⟨⟨s.val,Or.inr (Or.inl (torus_in_branch D a hm))⟩,
      Or.inl (Or.inl (torus_in_face D a hm)),Or.inl (torus_in_branch D a hm)⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp (oldAnnularSlide G pin h41 a).continuous).subtype_mk _).subtype_mk _
  source' := Subtype.ext (Subtype.ext (congrArg (fun s : ↥(B7Roof.roof Q) => s.val)
    (oldAnnularSlide G pin h41 a).source))
  target' := Subtype.ext (Subtype.ext (congrArg (fun s : ↥(B7Roof.roof Q) => s.val)
    (oldAnnularSlide G pin h41 a).target))

theorem old_portPushout (ha : a ∉ F) :
    DifferentialGeometry.Topology.VanKampen.basedGroupSquareIsPushoutStatement
      (B7RoofCover.stepLeft D F a) (B7RoofCover.stepRight D F a)
      (B7RoofCover.stepAnchor D F a) (B7RoofCover.stepAnchor_mem D F a) :=
  B7RoofCover.portPushout D F a ha

end Poincare4D.B7RestrictedPort
