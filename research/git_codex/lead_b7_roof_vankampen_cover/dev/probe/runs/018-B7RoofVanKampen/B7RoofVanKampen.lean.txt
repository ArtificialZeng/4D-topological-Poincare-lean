import B7RoofCoverConnected
import Poincare4D.OpenCoverLoopTriviality

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage blockIn)
open B7Roof (roof positiveFace)
open Row4Design (branchSet)
open B7Parent (parentIn attach parentIn_attach)
open SmoothStageLead (SeamIndex)
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} {J : Input Q} (D : Radii J)

def subsetMap {Y : Type} [TopologicalSpace Y] {A B : Set Y} (h : A ⊆ B) : C(↥A,↥B) :=
  ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩

namespace Retraction
variable {A K : Set (Stage Q 3)} (R : Retraction A K)

def pi1Equiv (b : ↥A) : FundamentalGroup ↥A b ≃* FundamentalGroup ↥K (R.retract b) :=
  MulEquiv.ofBijective (FundamentalGroup.map R.retract b) (by
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv R.homotopyEquiv
    constructor
    · intro x y h
      apply CategoryTheory.End.ext
      exact E.fullyFaithfulFunctor.map_injective
        (congrArg (fun z : FundamentalGroup ↥K (R.retract b) => z.asHom) h)
    · intro y
      obtain ⟨x,hx⟩ := E.fullyFaithfulFunctor.map_surjective
        (X := FundamentalGroupoid.mk b) (Y := FundamentalGroupoid.mk b) y.asHom
      exact ⟨CategoryTheory.End.of x,CategoryTheory.End.ext hx⟩)

theorem pi1Equiv_fromPath {b : ↥A} (p : Path b b) :
    R.pi1Equiv b (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦p.map R.retract.continuous⟧ := rfl
end Retraction

include D in
theorem torus_in_face (a : PortIndex Q 0) : torus Q a ⊆ positiveFace Q :=
  (torus_subset_patch D a).trans (patch_subset_face D a)

include D in
theorem torus_in_branch (a : PortIndex Q 0) : torus Q a ⊆ branchSet Q 2 a :=
  (torus_subset_strip D a).trans (strip_subset_branch D a)

def markedTorus (a : PortIndex Q 0) :
    C(FiniteKinkPorts.OuterTorus (seam Q a).val.count, ↥(torus Q a)) := by
  let s := (seam Q a).val
  refine ⟨fun p => ⟨s.childMark p, mem_range_self p⟩,?_⟩
  have hc : Continuous s.childMark :=
    (blockIn Q 3 (s.d+1) s.hd s.w).continuous.comp
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous
  exact hc.subtype_mk _

def markedTorusHomeo (a : PortIndex Q 0) :
    FiniteKinkPorts.OuterTorus (seam Q a).val.count ≃ₜ ↥(torus Q a) := by
  have h : Function.Bijective (markedTorus a) := by
    constructor
    · intro x y he
      let s := (seam Q a).val
      exact (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective
        ((SmoothStageLead.isEmbedding_blockIn Q 3 _ s.hd s.w).injective
          (congrArg (fun p : ↥(torus Q a) => p.val) he))
    · intro x
      obtain ⟨p,hp⟩ := x.property
      exact ⟨p,Subtype.ext hp⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (markedTorus a) h)
    (markedTorus a).continuous

theorem markedTorus_parent (a : PortIndex Q 0) (p : FiniteKinkPorts.OuterTorus (seam Q a).val.count) :
    (markedTorus a p).val = parentIn (seam Q a).val (attach (seam Q a).val p) :=
  (parentIn_attach (seam Q a).val p).symm

/-- The two maps after the retractions are the original closed-torus inclusions. -/
theorem torus_legs (a : PortIndex Q 0) :
    ((principalRetraction D).retract.comp
      (subsetMap (inter_subset_left : principal D ∩ childOpen D a ⊆ principal D))).comp
        (overlapRetraction D a).inclusion = subsetMap (torus_in_face D a) ∧
    ((childRetraction D a).retract.comp
      (subsetMap (inter_subset_right : principal D ∩ childOpen D a ⊆ childOpen D a))).comp
        (overlapRetraction D a).inclusion = subsetMap (torus_in_branch D a) := by
  constructor
  · apply ContinuousMap.ext
    intro x
    exact (principalRetraction D).retract_inclusion (⟨x.val,torus_in_face D a x.property⟩)
  · apply ContinuousMap.ext
    intro x
    exact (childRetraction D a).retract_inclusion (⟨x.val,torus_in_branch D a x.property⟩)

/-- All previously added ports retain their original open child pieces. -/
def joinedPart (F : Set (PortIndex Q 0)) : Set (Stage Q 3) :=
  principal D ∪ ⋃ b : ↥F, childOpen D b.val

theorem joined_rel_open (F : Set (PortIndex Q 0)) : IsOpen (relative (joinedPart D F)) := by
  change IsOpen (Subtype.val ⁻¹' (principal D ∪ ⋃ b : ↥F, childOpen D b.val) : Set ↥(roof Q))
  rw [preimage_union, preimage_iUnion]
  exact (principal_rel_open D).union (isOpen_iUnion fun b => child_rel_open D b.val)

theorem joined_subset_roof (F : Set (PortIndex Q 0)) : joinedPart D F ⊆ roof Q :=
  union_subset (principal_subset_roof D) (iUnion_subset fun b => child_subset_roof D b.val)

theorem joined_inter_child (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    joinedPart D F ∩ childOpen D a = principal D ∩ childOpen D a := by
  apply Subset.antisymm
  · rintro x ⟨hp,hx⟩
    rcases hp with h | h
    · exact ⟨h,hx⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact False.elim (disjoint_left.mp (childOpen_disjoint D
        (fun e : b.val = a => ha (e ▸ b.property))) hb hx)
  · exact inter_subset_inter_left _ subset_union_left

theorem joined_pathConnected (F : Set (PortIndex Q 0)) : IsPathConnected (joinedPart D F) := by
  obtain ⟨b,hb⟩ := (principal_pathConnected D).nonempty
  refine ⟨b,Or.inl hb,?_⟩
  rintro y (hy | hy)
  · exact ((principal_pathConnected D).joinedIn b hb y hy).mono subset_union_left
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hy
    have jt := joint_mem_torus D a.val
    have h1 : B7UpperAccess.joint Q a.val ∈ principal D :=
      Or.inl (torus_in_face D a.val jt)
    have h2 : B7UpperAccess.joint Q a.val ∈ childOpen D a.val :=
      Or.inl (torus_in_branch D a.val jt)
    exact (((principal_pathConnected D).joinedIn b hb _ h1).mono subset_union_left).trans
      (((childOpen_pathConnected D a.val).joinedIn _ h2 y ha).mono
        ((subset_iUnion (fun k : ↥F => childOpen D k.val) a).trans subset_union_right))

def stepSpace (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  joinedPart D F ∪ childOpen D a

theorem joined_empty : joinedPart D (∅ : Set (PortIndex Q 0)) = principal D := by
  ext x
  simp [joinedPart]

theorem joined_univ : joinedPart D (univ : Set (PortIndex Q 0)) = roof Q := by
  rw [← (openCover D).covers]
  ext x
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨b.val,hb⟩)
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨⟨b,mem_univ b⟩,hb⟩)

theorem step_eq_insert (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepSpace D F a = joinedPart D (insert a F) := by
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

abbrev stepLeft (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set ↥(stepSpace D F a) :=
  Subtype.val ⁻¹' joinedPart D F

abbrev stepRight (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : Set ↥(stepSpace D F a) :=
  Subtype.val ⁻¹' childOpen D a

theorem step_subset (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : stepSpace D F a ⊆ roof Q :=
  union_subset (joined_subset_roof D F) (child_subset_roof D a)

theorem stepLeft_open (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : IsOpen (stepLeft D F a) :=
  (joined_rel_open D F).preimage (subsetMap (step_subset D F a)).continuous

theorem stepRight_open (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : IsOpen (stepRight D F a) :=
  (child_rel_open D a).preimage (subsetMap (step_subset D F a)).continuous

theorem step_cover (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepLeft D F a ∪ stepRight D F a = univ :=
  eq_univ_of_forall fun x => x.property

def stepAnchor (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) : ↥(stepSpace D F a) :=
  ⟨B7UpperAccess.joint Q a,Or.inr (Or.inl (torus_in_branch D a (joint_mem_torus D a)))⟩

theorem stepAnchor_mem (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    stepAnchor D F a ∈ stepLeft D F a ∩ stepRight D F a :=
  ⟨Or.inl (Or.inl (torus_in_face D a (joint_mem_torus D a))),
   Or.inl (torus_in_branch D a (joint_mem_torus D a))⟩

theorem stepLeft_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    PathConnectedSpace ↥(stepLeft D F a) := by
  let h := isPathConnected_iff_pathConnectedSpace.mp (joined_pathConnected D F)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage subset_union_left

theorem stepRight_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    PathConnectedSpace ↥(stepRight D F a) := by
  let h := isPathConnected_iff_pathConnectedSpace.mp (childOpen_pathConnected D a)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage subset_union_right

theorem stepOverlap_connected (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    PathConnectedSpace ↥(stepLeft D F a ∩ stepRight D F a) := by
  change PathConnectedSpace ↥(Subtype.val ⁻¹' joinedPart D F ∩ Subtype.val ⁻¹' childOpen D a :
    Set ↥(stepSpace D F a))
  rw [← preimage_inter]
  let h : PathConnectedSpace ↥(joinedPart D F ∩ childOpen D a) := by
    rw [joined_inter_child D F a ha]
    exact isPathConnected_iff_pathConnectedSpace.mp (overlap_pathConnected D a)
  exact AdjunctionGroupGeneration.pathConnectedSpace_preimage
    (inter_subset_left.trans subset_union_left)

/-- A genuine based Van Kampen pushout at a new port. Taking F empty is
the one-port cover. Any order of the actual ports can use this step. -/
theorem portPushout (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    basedGroupSquareIsPushoutStatement (stepLeft D F a) (stepRight D F a)
      (stepAnchor D F a) (stepAnchor_mem D F a) := by
  let _ := stepLeft_connected D F a
  let _ := stepRight_connected D F a
  let _ := stepOverlap_connected D F a ha
  exact fundamentalGroup_isPushout (stepLeft D F a) (stepRight D F a) (stepLeft_open D F a)
    (stepRight_open D F a) (step_cover D F a) (stepAnchor D F a) (stepAnchor_mem D F a)

def fromUpperInput (K : B7UpperAccess.Input Q) : Input Q :=
  ⟨K.G,K.pin,K.B,fun s => K.C s.val⟩

/-- Transport the original common whisker by the original roof retraction,
with its endpoint identified with the actual marked joint in this cover. -/
def commonRoofWhisker (K : B7UpperAccess.Input Q) (E : Radii (fromUpperInput K))
    (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    let R := B7Roof.actualDeformation K.G K.pin
    let W := B7UpperAccess.actualWitness K
    Path (R.retract W.base) (subsetMap (step_subset E F a) (stepAnchor E F a)) := by
  let R := B7Roof.actualDeformation K.G K.pin
  let W := B7UpperAccess.actualWitness K
  have he : subsetMap (step_subset E F a) (stepAnchor E F a) =
      R.retract (W.oldMap (W.old.anchor a)) := by
    apply Subtype.ext
    change B7UpperAccess.joint Q a = (R.retract (W.oldMap (W.old.anchor a))).val
    exact ((R.retract_oldMap W (W.old.anchor a)).trans (W.old.anchor_eq a)).symm
  exact ((R.accessOnRoof W.oldAccess).whisker a).cast rfl he

def ambientToJointPi1 (K : B7UpperAccess.Input Q) (E : Radii (fromUpperInput K))
    (F : Set (PortIndex Q 0)) (a : PortIndex Q 0) :
    FundamentalGroup (B7Roof.X K.G) (B7UpperAccess.actualWitness K).base ≃*
      FundamentalGroup ↥(roof Q) (subsetMap (step_subset E F a) (stepAnchor E F a)) :=
  ((B7Roof.actualDeformation K.G K.pin).roofRead (B7UpperAccess.actualWitness K).base).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (commonRoofWhisker K E F a))

end Poincare4D.B7RoofCover
