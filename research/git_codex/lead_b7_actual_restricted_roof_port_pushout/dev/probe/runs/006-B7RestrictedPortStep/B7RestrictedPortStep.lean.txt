import B7RestrictedPortConnected
import B7RoofVanKampen

/-! The literal finite restricted port step and its based van Kampen square. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7WholeExterior (restrictedRoof)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "P" => principalOpen h41 G pin
local notation "U" => childOpen h41 G pin

def joinedPart (F : Set (PortIndex Q 0)) : Set (Stage Q 3) := P ∪ ⋃ b : ↥F, U b.val

theorem joined_rel_open (F : Set (PortIndex Q 0)) :
    IsOpen (relative h41 G pin (joinedPart h41 G pin F)) := by
  change IsOpen (Subtype.val ⁻¹' (P ∪ ⋃ b : ↥F, U b.val) : Set ↥(restrictedRoof h41 G pin))
  rw [preimage_union, preimage_iUnion]
  exact (principal_rel_open h41 G pin).union (isOpen_iUnion fun b => child_rel_open h41 G pin b.val)

theorem child_subset_roof (a : PortIndex Q 0) : U a ⊆ restrictedRoof h41 G pin := by
  rw [← covers h41 G pin]
  exact (subset_iUnion _ a).trans subset_union_right

theorem joined_subset_roof (F : Set (PortIndex Q 0)) :
    joinedPart h41 G pin F ⊆ restrictedRoof h41 G pin := by
  apply union_subset
  · rw [← covers h41 G pin]
    exact subset_union_left
  · exact iUnion_subset fun b => child_subset_roof h41 G pin b.val

theorem joined_inter_child (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    joinedPart h41 G pin F ∩ U a = P ∩ U a := by
  apply Subset.antisymm
  · rintro x ⟨h | h,hx⟩
    · exact ⟨h,hx⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (child_pairwise h41 G pin
        (fun e : b.val = a => ha (e ▸ b.property))) hb hx).elim
  · exact inter_subset_inter_left _ subset_union_left

theorem joined_pathConnected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    IsPathConnected (joinedPart h41 G pin F) := by
  let b := (annularAnchor h41 G pin a).val
  have hb : b ∈ P := ((overlapRetraction h41 G pin a).included (annularAnchor h41 G pin a).property).1
  refine ⟨b,Or.inl hb,?_⟩
  rintro y (hy | hy)
  · exact ((principal_pathConnected h41 G pin a).joinedIn b hb y hy).mono subset_union_left
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hy
    let b' := annularAnchor h41 G pin c.val
    have hbc := (overlapRetraction h41 G pin c.val).included b'.property
    exact (((principal_pathConnected h41 G pin a).joinedIn b hb b'.val hbc.1).mono subset_union_left).trans
      (((child_pathConnected h41 G pin c.val).joinedIn b'.val hbc.2 y hc).mono
        ((subset_iUnion (fun d : ↥F => U d.val) c).trans subset_union_right))

def stepSpace (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  joinedPart h41 G pin F ∪ U a

theorem step_eq_insert (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepSpace h41 G pin F a = joinedPart h41 G pin (insert a F) := by
  ext x
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨⟨b.val,mem_insert_of_mem _ b.property⟩,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a,mem_insert _ _⟩,h⟩)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨⟨b,hb⟩,hx⟩ := mem_iUnion.mp h
      rcases mem_insert_iff.mp hb with rfl | hb
      · exact Or.inr hx
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩))

theorem step_subset_roof (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepSpace h41 G pin F a ⊆ restrictedRoof h41 G pin :=
  union_subset (joined_subset_roof h41 G pin F) (child_subset_roof h41 G pin a)

abbrev stepLeft (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set ↥(stepSpace h41 G pin F a) :=
  Subtype.val ⁻¹' joinedPart h41 G pin F

abbrev stepRight (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set ↥(stepSpace h41 G pin F a) :=
  Subtype.val ⁻¹' U a

theorem stepLeft_open (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    IsOpen (stepLeft h41 G pin F a) :=
  (joined_rel_open h41 G pin F).preimage (ContinuousMap.inclusion (step_subset_roof h41 G pin F a)).continuous

theorem stepRight_open (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    IsOpen (stepRight h41 G pin F a) :=
  (child_rel_open h41 G pin a).preimage (ContinuousMap.inclusion (step_subset_roof h41 G pin F a)).continuous

theorem step_cover (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepLeft h41 G pin F a ∪ stepRight h41 G pin F a = univ :=
  eq_univ_of_forall fun x => x.property

def stepAnchor (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : ↥(stepSpace h41 G pin F a) :=
  ⟨(annularAnchor h41 G pin a).val,
    Or.inr ((overlapRetraction h41 G pin a).included (annularAnchor h41 G pin a).property).2⟩

theorem stepAnchor_mem (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepAnchor h41 G pin F a ∈ stepLeft h41 G pin F a ∩ stepRight h41 G pin F a := by
  have hm := (overlapRetraction h41 G pin a).included (annularAnchor h41 G pin a).property
  exact ⟨Or.inl hm.1,hm.2⟩

theorem stepLeft_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    PathConnectedSpace ↥(stepLeft h41 G pin F a) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (joined_pathConnected h41 G pin F a)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage subset_union_left

theorem stepRight_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    PathConnectedSpace ↥(stepRight h41 G pin F a) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (child_pathConnected h41 G pin a)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage subset_union_right

theorem stepOverlap_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    PathConnectedSpace ↥(stepLeft h41 G pin F a ∩ stepRight h41 G pin F a) := by
  change PathConnectedSpace ↥(Subtype.val ⁻¹' joinedPart h41 G pin F ∩ Subtype.val ⁻¹' U a :
    Set ↥(stepSpace h41 G pin F a))
  rw [← preimage_inter]
  let : PathConnectedSpace ↥(joinedPart h41 G pin F ∩ U a) :=
    isPathConnected_iff_pathConnectedSpace.mp ((joined_inter_child h41 G pin F a ha).symm ▸
      overlap_pathConnected h41 G pin a)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage (inter_subset_left.trans subset_union_left)

/-- The actual based square at the literal surviving annular anchor. -/
theorem portPushout (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    basedGroupSquareIsPushoutStatement (stepLeft h41 G pin F a) (stepRight h41 G pin F a)
      (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a) := by
  let := stepLeft_connected h41 G pin F a
  let := stepRight_connected h41 G pin F a
  let := stepOverlap_connected h41 G pin F a ha
  exact fundamentalGroup_isPushout _ _ (stepLeft_open h41 G pin F a) (stepRight_open h41 G pin F a)
    (step_cover h41 G pin F a) (stepAnchor h41 G pin F a) (stepAnchor_mem h41 G pin F a)

end Poincare4D.B7RestrictedPort
