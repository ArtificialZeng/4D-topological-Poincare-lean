import B7RoofCoverGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open B7Roof (roof positiveFace)
open B7Parent (boundaryIn isEmbedding_boundaryIn isOpen_openPatch)
open B7BBranch (collarBelow isOpen_collarBelow branchSet_pairwise_disjoint)
open Row4Design (branchSet)
open Thm51Rows34 (upperPart)

variable {Q : LevelTree} {J : Input Q}

theorem relative_open_of_closed_cover {Y ι : Type} [TopologicalSpace Y] [Finite ι]
    {A U : Set Y} (P : ι → Set Y) (hA : A = ⋃ i, P i)
    (hP : ∀ i, IsClosed (P i))
    (hU : ∀ i, ∃ V : Set Y, IsOpen V ∧ U ∩ P i = V ∩ P i) :
    IsOpen (Subtype.val ⁻¹' U : Set ↥A) := by
  classical
  choose V hopen hV using hU
  have hc : IsClosed (⋃ i, P i \ V i) :=
    isClosed_iUnion_of_finite fun i => (hP i).sdiff (hopen i)
  have he : (Subtype.val ⁻¹' U : Set ↥A)ᶜ = Subtype.val ⁻¹' (⋃ i, P i \ V i) := by
    ext x
    constructor
    · intro hx
      have ha : x.val ∈ ⋃ i, P i := hA ▸ x.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      refine mem_iUnion.mpr ⟨i, hi, ?_⟩
      intro hv
      have ht : x.val ∈ U ∩ P i := (hV i).symm ▸ (show x.val ∈ V i ∩ P i from ⟨hv,hi⟩)
      exact hx ht.1
    · intro hx hu
      obtain ⟨i, hi, hv⟩ := mem_iUnion.mp hx
      have ht : x.val ∈ V i ∩ P i := hV i ▸ (show x.val ∈ U ∩ P i from ⟨hu,hi⟩)
      exact hv ht.1
  rw [← isClosed_compl_iff, he]
  exact hc.preimage continuous_subtype_val

theorem patch_open_trace (D : Radii J) (a : PortIndex Q 0) :
    ∃ V : Set (Stage Q 3), IsOpen V ∧ patch D a ∩ positiveFace Q = V ∩ positiveFace Q := by
  obtain ⟨V,hV,he⟩ := (isEmbedding_boundaryIn (seam Q a).val).isInducing.isOpen_iff.mp
    (isOpen_openPatch (J.collar a) (D.R_lt a).le)
  refine ⟨V,hV,?_⟩
  ext x
  constructor
  · rintro ⟨hp,hx⟩
    obtain ⟨b, rfl⟩ := face_subset_boundary_range a hx
    have ht : b ∈ boundaryIn (seam Q a).val ⁻¹' V := he.symm ▸ hp
    exact ⟨ht,hx⟩
  · rintro ⟨hv,hx⟩
    obtain ⟨b, rfl⟩ := face_subset_boundary_range a hx
    have ht : b ∈ B7Parent.openPatch (J.collar a) (D.R a) :=
      he ▸ (show b ∈ boundaryIn (seam Q a).val ⁻¹' V from hv)
    exact ⟨ht,hx⟩

theorem patch_branch_disjoint (D : Radii J) {a b : PortIndex Q 0} (hab : a ≠ b) :
    Disjoint (patch D a) (branchSet Q 2 b) := by
  rw [disjoint_left]
  intro x ha hb
  have htor : x ∈ torus Q b := face_branch_overlap D b ▸
    (show x ∈ positiveFace Q ∩ branchSet Q 2 b from ⟨patch_subset_face D a ha,hb⟩)
  exact disjoint_left.mp (D.disjoint hab) (patch_subset_closed D a ha)
    (patch_subset_closed D b (torus_subset_patch D b htor))

theorem childOpen_disjoint (D : Radii J) :
    Pairwise fun a b => Disjoint (childOpen D a) (childOpen D b) := by
  intro a b hab
  exact disjoint_union_left.mpr ⟨
    disjoint_union_right.mpr ⟨branchSet_pairwise_disjoint Q 2 hab, (patch_branch_disjoint D hab.symm).symm⟩,
    disjoint_union_right.mpr ⟨patch_branch_disjoint D hab,
      (D.disjoint hab).mono (patch_subset_closed D a) (patch_subset_closed D b)⟩⟩

theorem principal_inter_branch (D : Radii J) (a : PortIndex Q 0) :
    principal D ∩ branchSet Q 2 a = childStrip D a := by
  apply Subset.antisymm
  · rintro x ⟨hx, ha⟩
    rcases hx with hf | hs
    · exact torus_subset_strip D a (face_branch_overlap D a ▸
        (show x ∈ positiveFace Q ∩ branchSet Q 2 a from ⟨hf,ha⟩))
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hs
      have he : b = a := by
        by_contra hn
        exact disjoint_left.mp (branchSet_pairwise_disjoint Q 2 hn)
          (strip_subset_branch D b hb) ha
      exact he ▸ hb
  · exact subset_inter (fun _ hx => Or.inr (mem_iUnion.mpr ⟨a,hx⟩)) (strip_subset_branch D a)

theorem childOpen_inter_face (D : Radii J) (a : PortIndex Q 0) :
    childOpen D a ∩ positiveFace Q = patch D a := by
  apply Subset.antisymm
  · rintro x ⟨h | h,hf⟩
    · exact torus_subset_patch D a (face_branch_overlap D a ▸
        (show x ∈ positiveFace Q ∩ branchSet Q 2 a from ⟨hf,h⟩))
    · exact h
  · exact subset_inter (fun _ hx => Or.inr hx) (patch_subset_face D a)

theorem exact_overlap (D : Radii J) (a : PortIndex Q 0) :
    principal D ∩ childOpen D a = patch D a ∪ childStrip D a := by
  change principal D ∩ (branchSet Q 2 a ∪ patch D a) = _
  have hp : patch D a ⊆ principal D := (patch_subset_face D a).trans subset_union_left
  rw [inter_union_distrib_left, principal_inter_branch, inter_eq_right.mpr hp, union_comm]

theorem roof_eq_closed_cover (Q : LevelTree) :
    roof Q = ⋃ i : Option (PortIndex Q 0), i.elim (positiveFace Q) (branchSet Q 2) := by
  change positiveFace Q ∪ upperPart Q 3 = _
  rw [B7UpperAccess.upper_eq_union]
  ext x
  constructor
  · rintro (hf | hb)
    · exact mem_iUnion.mpr ⟨none,hf⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨some a,ha⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases i with
    | none => exact Or.inl hi
    | some a => exact Or.inr (mem_iUnion.mpr ⟨a,hi⟩)

theorem subset_upper (a : PortIndex Q 0) : branchSet Q 2 a ⊆ upperPart Q 3 := by
  rw [B7UpperAccess.upper_eq_union]
  exact subset_iUnion _ a

theorem principal_subset_roof (D : Radii J) : principal D ⊆ roof Q :=
  union_subset_union_right _ (iUnion_subset fun a => (strip_subset_branch D a).trans (subset_upper a))

theorem child_subset_roof (D : Radii J) (a : PortIndex Q 0) : childOpen D a ⊆ roof Q :=
  union_subset ((subset_upper a).trans subset_union_right) ((patch_subset_face D a).trans subset_union_left)

theorem principal_rel_open (D : Radii J) : IsOpen (relative (principal D)) := by
  apply relative_open_of_closed_cover _ (roof_eq_closed_cover Q)
  · intro i
    cases i with
    | none => exact face_isClosed Q
    | some a => exact branch_isClosed Q a
  · intro i
    cases i with
    | none => exact ⟨univ,isOpen_univ,(inter_eq_right.mpr subset_union_left).trans (univ_inter _).symm⟩
    | some a =>
      exact ⟨collarBelow (J.collar a) (D.h a), isOpen_collarBelow _ _,
        (principal_inter_branch D a).trans ((branch_inter_cutoff D a).symm.trans (inter_comm _ _))⟩

theorem child_rel_open (D : Radii J) (a : PortIndex Q 0) : IsOpen (relative (childOpen D a)) := by
  classical
  apply relative_open_of_closed_cover _ (roof_eq_closed_cover Q)
  · intro i
    cases i with
    | none => exact face_isClosed Q
    | some b => exact branch_isClosed Q b
  · intro i
    cases i with
    | none =>
      obtain ⟨V,hV,he⟩ := patch_open_trace D a
      exact ⟨V,hV,(childOpen_inter_face D a).trans
        ((inter_eq_left.mpr (patch_subset_face D a)).symm.trans he)⟩
    | some b =>
      by_cases h : a = b
      · subst b
        exact ⟨univ,isOpen_univ,(inter_eq_right.mpr subset_union_left).trans (univ_inter _).symm⟩
      · exact ⟨∅,isOpen_empty,(disjoint_iff_inter_eq_empty.mp
          ((childOpen_disjoint D h).mono_right subset_union_left)).trans (empty_inter _).symm⟩

theorem openCover (D : Radii J) : Cover D where
  principal_subset := principal_subset_roof D
  child_subset := child_subset_roof D
  principal_open := principal_rel_open D
  child_open := child_rel_open D
  covers := by
    apply Subset.antisymm (union_subset (principal_subset_roof D) (iUnion_subset (child_subset_roof D)))
    change positiveFace Q ∪ upperPart Q 3 ⊆ _
    rw [B7UpperAccess.upper_eq_union]
    exact union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun a => subset_union_left.trans ((subset_iUnion (childOpen D) a).trans subset_union_right))
  root_overlap := face_branch_overlap D
  overlap := exact_overlap D
  pairwise := childOpen_disjoint D
  anchor := joint_mem_torus D

theorem actualOpenCover : actualOpenCoverTarget :=
  fun _ J => ⟨chooseRadii J, openCover (chooseRadii J)⟩

end Poincare4D.B7RoofCover
