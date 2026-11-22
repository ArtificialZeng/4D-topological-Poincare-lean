import B7RestrictedRightComparison

/-! The deleted set is the original signed immersed core in the original child block. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildRootCore

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique childCount)
open PlacementContractR3 (GeometricTower Stage blockIn lowerSpine RootTorus rootMark)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (branchSet theorem42Branches)
open B7RestrictedPort (oldChildCoreComplement)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0)

local notation "T" => B7A.tree Q a
local notation "v" => rootVertex T
local notation "P" => theorem42Branches G pin a
local notation "s" => T.sign 0 v
local notation "K" => oldChildCoreComplement G pin a
local notation "B" => branchSet Q 2 a

abbrev ChildSign (Q : LevelTree) (a : PortIndex Q 0) :=
  (B7A.tree Q a).sign 0 (rootVertex (B7A.tree Q a))

def sourceRootBlock (Q : LevelTree) (a : PortIndex Q 0) :
    C(FiniteKinkPlumbing.Space (ChildSign Q a),Stage (B7A.tree Q a) 2) :=
  blockIn (B7A.tree Q a) 2 0 (Nat.zero_le _) (rootVertex (B7A.tree Q a))

def originalChildBlock (Q : LevelTree) (a : PortIndex Q 0) :
    C(FiniteKinkPlumbing.Space (ChildSign Q a), Stage Q 3) :=
  blockIn Q 3 1 (by decide) (B7A.vertex Q a 0 (rootVertex (B7A.tree Q a)))

theorem sourceRootBlock_into :
    (B7A.into Q a 2).comp (sourceRootBlock Q a) = originalChildBlock Q a := by
  apply ContinuousMap.ext
  intro p
  exact B7A.into_block Q a 2 0 (Nat.zero_le _) v p

def sourceRootCore (Q : LevelTree) (a : PortIndex Q 0) : Set (Stage (B7A.tree Q a) 2) :=
  range ((sourceRootBlock Q a).comp (FiniteKinkCore.coreDisk (ChildSign Q a)))

theorem source_lowerSpine_eq : lowerSpine (P).tower.spines 0 = sourceRootCore Q a := by
  rw [B7A.lowerSpine_model _ ((P).pin)]
  unfold B7A.modelSpine
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      change Fin 1 at d
      have he : d = (0 : Fin 1) := Subsingleton.elim _ _
      subst d
      obtain ⟨w, hw⟩ := mem_iUnion.mp hd
      change x ∈ B7A.coreRange T 2 0 (Nat.zero_le _) w at hw
      rwa [rootVertex_unique T w] at hw
    · obtain ⟨d, _⟩ := mem_iUnion.mp hx
      exact Fin.elim0 d
  · intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨v, hx⟩⟩)

theorem deleted_core_eq :
    B7A.into Q a 2 '' lowerSpine (P).tower.spines 0 =
      range ((originalChildBlock Q a).comp (FiniteKinkCore.coreDisk (ChildSign Q a))) := by
  rw [source_lowerSpine_eq G pin a]
  exact B7A.image_coreRange Q a 2 0 (Nat.zero_le _) v

theorem complement_eq :
    K = B \ range ((originalChildBlock Q a).comp (FiniteKinkCore.coreDisk (ChildSign Q a))) := by
  change B \ B7A.into Q a 2 '' lowerSpine (P).tower.spines 0 = _
  rw [deleted_core_eq G pin a]

def branchCoordinates : Stage T 2 ≃ₜ ↥B :=
  (B7A.into_embedding Q a 2).toHomeomorph.trans (Homeomorph.setCongr (B7A.into_range Q a 2))

theorem branchCoordinates_val (x : Stage T 2) :
    (branchCoordinates a x).val = B7A.into Q a 2 x := rfl

def oldCoreCoordinates : ↥((sourceRootCore Q a)ᶜ) ≃ₜ ↥K := by
  let e := branchCoordinates a
  let f := e.subtype (p := fun x => x ∉ sourceRootCore Q a)
    (q := fun y => y.val ∉ B7A.into Q a 2 '' lowerSpine (P).tower.spines 0) (by
      intro x
      change x ∉ sourceRootCore Q a ↔
        B7A.into Q a 2 x ∉ B7A.into Q a 2 '' lowerSpine (P).tower.spines 0
      rw [source_lowerSpine_eq G pin a]
      exact not_congr ((B7A.into_injective Q a 2).mem_set_image).symm)
  have hs : {y : ↥B | y.val ∉ B7A.into Q a 2 '' lowerSpine (P).tower.spines 0} =
      Subtype.val ⁻¹' K := by
    ext y
    exact ⟨fun h => ⟨y.property,h⟩,fun h => h.2⟩
  exact f.trans ((Homeomorph.setCongr hs).trans
    (AdjunctionGroupGeneration.nestedHomeomorph (sdiff_subset : K ⊆ B)))

theorem originalChildBlock_deleted_iff (p : FiniteKinkPlumbing.Space (ChildSign Q a)) :
    originalChildBlock Q a p ∈ B7A.into Q a 2 '' lowerSpine (P).tower.spines 0 ↔
      p ∈ range (FiniteKinkCore.coreDisk (ChildSign Q a)) := by
  rw [deleted_core_eq G pin a]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, (SmoothStageLead.isEmbedding_blockIn Q 3 1 (by decide) _).injective hz⟩
  · rintro ⟨z,rfl⟩
    exact mem_range_self z

theorem originalChildBlock_mem_branch (p : FiniteKinkPlumbing.Space (ChildSign Q a)) :
    originalChildBlock Q a p ∈ B := by
  rw [← B7A.into_range Q a 2]
  exact ⟨sourceRootBlock Q a p, B7A.into_block Q a 2 0 (Nat.zero_le _) v p⟩

theorem originalChildBlock_mem_complement_iff (p : FiniteKinkPlumbing.Space (ChildSign Q a)) :
    originalChildBlock Q a p ∈ K ↔ p ∉ range (FiniteKinkCore.coreDisk (ChildSign Q a)) := by
  exact ⟨fun hp => mt ((originalChildBlock_deleted_iff G pin a p).mpr) hp.2,
    fun hp => ⟨originalChildBlock_mem_branch a p, mt ((originalChildBlock_deleted_iff G pin a p).mp) hp⟩⟩

def blockIntoBranch : C(FiniteKinkPlumbing.Space (ChildSign Q a), ↥B) :=
  ⟨fun p => ⟨originalChildBlock Q a p,originalChildBlock_mem_branch a p⟩,
    (originalChildBlock Q a).continuous.subtype_mk _⟩

def blockIntoComplement : C(↥((range (FiniteKinkCore.coreDisk (ChildSign Q a)))ᶜ), ↥K) :=
  ⟨fun p => ⟨originalChildBlock Q a p.val,(originalChildBlock_mem_complement_iff G pin a p.val).mpr p.property⟩,
    ((originalChildBlock Q a).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem originalRootMark_read (p : RootTorus T) :
    B7A.into Q a 2 (rootMark T 2 p) =
      originalChildBlock Q a (FiniteCorrectedOuterMark.correctedMark (ChildSign Q a) p) :=
  B7A.into_block Q a 2 0 (Nat.zero_le _) v _

end Poincare4D.B7ChildRootCore
