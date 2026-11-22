import B7RestrictedRoofTrace

/-! Pull back the old roof cover, with the principal support restricted to the actual shells. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open B7WholeExterior
open Row4Design (theorem41Strong branchSet)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "E" => outside h41 G pin

def outsideCanonical : Set (Stage Q 3) := (⋃ a, canonicalRange h41 G pin a)ᶜ

theorem outsideCanonical_iff {x : Stage Q 3} :
    x ∈ outsideCanonical h41 G pin ↔ ∀ a, x ∉ canonicalRange h41 G pin a := by
  simp only [outsideCanonical, mem_compl_iff, mem_iUnion, not_exists]

def principalOpen : Set (Stage Q 3) :=
  B7RoofCover.principal D ∩ E ∩ outsideCanonical h41 G pin

def childOpen (a : PortIndex Q 0) : Set (Stage Q 3) := B7RoofCover.childOpen D a ∩ E

def patchOpen (a : PortIndex Q 0) : Set (Stage Q 3) := B7RoofCover.patch D a ∩ E

def shellStrip (a : PortIndex Q 0) : Set (Stage Q 3) :=
  B7RoofCover.childStrip D a \ canonicalRange h41 G pin a

def relative (A : Set (Stage Q 3)) : Set ↥(restrictedRoof h41 G pin) := Subtype.val ⁻¹' A

theorem positive_subset_principal : positiveExterior Q ⊆ principalOpen h41 G pin := by
  intro x hx
  have h := (Set.ext_iff.mp (positiveExterior_eq h41 G pin) x).1 hx
  exact ⟨⟨Or.inl h.1,h.2⟩,(outsideCanonical_iff h41 G pin).2
    (face_outside_noncanonical h41 G pin h.1 h.2)⟩

theorem shellStrip_subset_principal (a : PortIndex Q 0) :
    shellStrip h41 G pin a ⊆ principalOpen h41 G pin := by
  rintro x ⟨hs,hn⟩
  have hb := B7RoofCover.strip_subset_branch D a hs
  refine ⟨⟨Or.inr (mem_iUnion.mpr ⟨a,hs⟩),branch_outside_of_noncanonical h41 G pin a hb hn⟩,
    (outsideCanonical_iff h41 G pin).2 ?_⟩
  intro b hc
  by_cases h : a = b
  · exact hn (h.symm ▸ hc)
  · exact (disjoint_left.mp (B7BBranch.branchSet_pairwise_disjoint Q 2 h))
      hb (canonical_subset_branch h41 G pin b hc)

theorem principal_eq :
    principalOpen h41 G pin = positiveExterior Q ∪ ⋃ a, shellStrip h41 G pin a := by
  apply Subset.antisymm
  · rintro x ⟨⟨(hf | hs),he⟩,hc⟩
    · exact Or.inl ((Set.ext_iff.mp (positiveExterior_eq h41 G pin) x).2 ⟨hf,he⟩)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      exact Or.inr (mem_iUnion.mpr ⟨a,ha,(outsideCanonical_iff h41 G pin).1 hc a⟩)
  · exact union_subset (positive_subset_principal h41 G pin)
      (iUnion_subset (shellStrip_subset_principal h41 G pin))

theorem principal_rel_open : IsOpen (relative h41 G pin (principalOpen h41 G pin)) := by
  have hp := (B7RoofCover.principal_rel_open D).preimage (roofInclusion h41 G pin).continuous
  have hc : IsOpen (outsideCanonical h41 G pin) :=
    (isClosed_iUnion_of_finite (canonical_isClosed h41 G pin)).isOpen_compl
  have hs : relative h41 G pin (principalOpen h41 G pin) =
      (roofInclusion h41 G pin) ⁻¹' B7RoofCover.relative (B7RoofCover.principal D) ∩
      Subtype.val ⁻¹' outsideCanonical h41 G pin := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,x.property.2⟩,h.2⟩⟩
  rw [hs]
  exact hp.inter (hc.preimage continuous_subtype_val)

theorem child_rel_open (a : PortIndex Q 0) : IsOpen (relative h41 G pin (childOpen h41 G pin a)) := by
  have he : relative h41 G pin (childOpen h41 G pin a) =
      (roofInclusion h41 G pin) ⁻¹' B7RoofCover.relative (B7RoofCover.childOpen D a) := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,x.property.2⟩⟩
  rw [he]
  exact (B7RoofCover.child_rel_open D a).preimage (roofInclusion h41 G pin).continuous

theorem covers :
    principalOpen h41 G pin ∪ (⋃ a, childOpen h41 G pin a) = restrictedRoof h41 G pin := by
  apply Subset.antisymm
  · rintro x (hp | hs)
    · exact ⟨B7RoofCover.principal_subset_roof D hp.1.1,hp.1.2⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      exact ⟨B7RoofCover.child_subset_roof D a ha.1,ha.2⟩
  · intro x hx
    by_cases hc : x ∈ outsideCanonical h41 G pin
    · have hu := (Set.ext_iff.mp (B7RoofCover.openCover D).covers x).2 hx.1
      rcases hu with hp | hs
      · exact Or.inl ⟨⟨hp,hx.2⟩,hc⟩
      · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
        exact Or.inr (mem_iUnion.mpr ⟨a,ha,hx.2⟩)
    · rw [outsideCanonical_iff] at hc
      obtain ⟨a,hn⟩ := not_forall.mp hc
      have ha := not_not.mp hn
      exact Or.inr (mem_iUnion.mpr ⟨a,Or.inl (canonical_subset_branch h41 G pin a ha),hx.2⟩)

theorem child_pairwise :
    Pairwise fun a b => Disjoint (childOpen h41 G pin a) (childOpen h41 G pin b) :=
  fun _ _ hab => (B7RoofCover.childOpen_disjoint D hab).mono inter_subset_left inter_subset_left

theorem patchOpen_subset_overlap (a : PortIndex Q 0) :
    patchOpen h41 G pin a ⊆ principalOpen h41 G pin ∩ childOpen h41 G pin a := by
  rintro x ⟨hp,he⟩
  have hf := B7RoofCover.patch_subset_face D a hp
  exact ⟨⟨⟨Or.inl hf,he⟩,(outsideCanonical_iff h41 G pin).2
    (face_outside_noncanonical h41 G pin hf he)⟩,⟨Or.inr hp,he⟩⟩

theorem exact_overlap (a : PortIndex Q 0) :
    principalOpen h41 G pin ∩ childOpen h41 G pin a =
      patchOpen h41 G pin a ∪ shellStrip h41 G pin a := by
  apply Subset.antisymm
  · rintro x ⟨hp,hc⟩
    rcases (Set.ext_iff.mp (B7RoofCover.exact_overlap D a) x).1 ⟨hp.1.1,hc.1⟩ with ht | hs
    · exact Or.inl ⟨ht,hc.2⟩
    · exact Or.inr ⟨hs,(outsideCanonical_iff h41 G pin).1 hp.2 a⟩
  · apply union_subset (patchOpen_subset_overlap h41 G pin a)
    intro x hx
    have hp := shellStrip_subset_principal h41 G pin a hx
    exact ⟨hp,⟨Or.inl (B7RoofCover.strip_subset_branch D a hx.1),hp.1.2⟩⟩

theorem annulus_subset_patch (a : PortIndex Q 0) :
    annulus h41 G pin a ⊆ patchOpen h41 G pin a :=
  fun _ h => ⟨B7RoofCover.torus_subset_patch D a h.1,h.2⟩

theorem endpoint_overlap (a : PortIndex Q 0) :
    positiveExterior Q ∩ childExterior h41 G pin a = annulus h41 G pin a := by
  rw [positiveExterior_eq h41 G pin, childExterior_eq h41 G pin, annulus,
    ← B7RoofCover.face_branch_overlap D a]
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩

end Poincare4D.B7RestrictedRoof
