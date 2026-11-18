import B7PrincipalTubeGroups

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior positiveExterior_eq negativeCorner)
open B7RestrictedRoof (coverInput)
open B7AnnularAccess (cornerFree removed_mark_inside positiveExterior_join)
open B7RoofCover (seam seam_delta_pos)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def filled (F : Finset (PortIndex Q 0)) : Set (Stage Q 3) :=
  positiveExterior Q ∪ ⋃ b : ↥F, portTube G pin b.val

theorem mem_filled (F : Finset (PortIndex Q 0)) {y : Stage Q 3} :
    y ∈ filled G pin F ↔ y ∈ positiveExterior Q ∨ ∃ a ∈ F, y ∈ portTube G pin a := by
  unfold filled
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop]

theorem filled_empty : filled G pin ∅ = positiveExterior Q := by
  ext y
  simp [mem_filled]

theorem filled_insert [DecidableEq (PortIndex Q 0)] (F : Finset (PortIndex Q 0)) (a : PortIndex Q 0) :
    filled G pin (insert a F) = filled G pin F ∪ portTube G pin a := by
  ext y
  simp only [mem_filled,mem_union,Finset.mem_insert]
  aesop

theorem positive_in_filled (F : Finset (PortIndex Q 0)) : positiveExterior Q ⊆ filled G pin F :=
  subset_union_left

theorem positive_in_cornerFree : positiveExterior Q ⊆ cornerFree Q := by
  intro y hy
  exact ⟨hy.1,fun h => hy.2 (Or.inr h)⟩

include h41 in
theorem filled_in_cornerFree (F : Finset (PortIndex Q 0)) : filled G pin F ⊆ cornerFree Q :=
  union_subset positive_in_cornerFree (iUnion_subset fun a => portTube_safe h41 G pin a.val)

include h41 in
theorem filled_univ : filled G pin (Finset.univ : Finset (PortIndex Q 0)) = cornerFree Q := by
  refine (filled_in_cornerFree h41 G pin _).antisymm ?_
  intro y hy
  by_cases h : y ∈ positiveExterior Q
  · exact Or.inl h
  · have hf : y ∈ positiveFace Q := hy.1
    have hm : y ∈ ⋃ k, B7Thinning.newAttach Q (B7Theorem42Actual.half Q)
        (B7Theorem42Actual.half_pos Q) (B7Theorem42Actual.half_lt_one Q) k := by
      by_contra hn
      exact h ⟨hf,fun hz => hz.elim hn hy.2⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    let a := B7Thinning.rootPort Q k
    have hd := seam_delta_pos (coverInput G pin) a
    have ho : y ∈ portTube G pin a := removed_mark_inside h41 G pin k
      (r := (seam Q a).val.delta) (by change (1/2 : ℝ) * _ < _; linarith) le_rfl ⟨hf,hk⟩
    exact (mem_filled G pin _).mpr (Or.inr ⟨a,Finset.mem_univ a,ho⟩)

include h41 in
theorem fill_overlap (F : Finset (PortIndex Q 0)) (a : PortIndex Q 0) (ha : a ∉ F) :
    filled G pin F ∩ portTube G pin a = exteriorTube G pin a := by
  ext y
  constructor
  · rintro ⟨hy,hb⟩
    rcases (mem_filled G pin F).mp hy with h | ⟨b,hbF,hby⟩
    · exact ⟨h,hb⟩
    · have hne : b ≠ a := fun e => ha (e ▸ hbF)
      exact ((disjoint_left.mp (portTube_pairwise h41 G pin hne)) hby hb).elim
  · exact fun h => ⟨positive_in_filled G pin F h.1,h.2⟩

include h41 G pin in
theorem positive_relOpen : IsOpen (Subtype.val ⁻¹' positiveExterior Q : Set ↥(positiveFace Q)) := by
  let J := (B7Theorem42Actual.actualPlacement h41 G pin).I
  have hc : IsClosed (range J.into) := (isCompact_range J.into.continuous).isClosed
  rw [positiveExterior_eq h41 G pin]
  have e : (Subtype.val ⁻¹' (positiveFace Q ∩ (range J.into)ᶜ) : Set ↥(positiveFace Q)) =
      Subtype.val ⁻¹' (range J.into)ᶜ := by
    ext x
    exact ⟨And.right,fun h => ⟨x.property,h⟩⟩
  rw [e]
  exact hc.isOpen_compl.preimage continuous_subtype_val

include h41 in
theorem filled_relOpen (F : Finset (PortIndex Q 0)) :
    IsOpen (Subtype.val ⁻¹' filled G pin F : Set ↥(positiveFace Q)) := by
  unfold filled
  rw [preimage_union,preimage_iUnion]
  exact (positive_relOpen h41 G pin).union
    (isOpen_iUnion fun a => portTube_relOpen G pin a.val)

include h41 in
theorem filled_pathConnected (F : Finset (PortIndex Q 0)) (x : ↥(positiveExterior Q)) :
    PathConnectedSpace ↥(filled G pin F) := by
  have h (y : Stage Q 3) (hy : y ∈ filled G pin F) :
      JoinedIn (filled G pin F) x.val y := by
    rcases (mem_filled G pin F).mp hy with he | ⟨a,ha,hy⟩
    · exact (positiveExterior_join h41 G pin x.property he).mono (positive_in_filled G pin F)
    · let t := tubeAnchor h41 G pin a
      letI := tube_pathConnected h41 G pin a
      have hc : IsPathConnected (portTube G pin a) :=
        isPathConnected_iff_pathConnectedSpace.mpr inferInstance
      have htt : JoinedIn (portTube G pin a) t.val y :=
        hc.joinedIn t.val t.property.2 y hy
      exact ((positiveExterior_join h41 G pin x.property t.property.1).mono
        (positive_in_filled G pin F)).trans
        (htt.mono fun z hz => (mem_filled G pin F).mpr (Or.inr ⟨a,ha,hz⟩))
  exact isPathConnected_iff_pathConnectedSpace.mp
    ⟨x.val,positive_in_filled G pin F x.property,h⟩

end Poincare4D.B7InitialPrincipal
