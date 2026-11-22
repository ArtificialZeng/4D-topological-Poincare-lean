import R3CB4ExtendedCore
import R3CB4B5Pipeline

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.Row34R3
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (Plane)
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)

/-- Splitting off the last block disks and their incoming cylinders gives
precisely the extended cores, with the shared lower spine restored. -/
theorem fullSpine_read_extendedCores (Q : LevelTree) :
    lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 2 =
      lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ∪ ⋃ a, extendedCoreSet Q a := by
  let D := SpinesR3Assembly.finiteSpines Q 2
  ext x
  change x ∈ lowerSpine D 2 ↔ x ∈ lowerSpine D 1 ∪ ⋃ a, extendedCoreSet Q a
  classical
  by_cases hlow : x ∈ lowerSpine D 1
  · have hmono : lowerSpine D 1 ⊆ lowerSpine D 2 := by
      rintro y (h | h)
      · obtain ⟨d,hd⟩ := mem_iUnion.mp h
        have hlt : d.val < 2 := d.isLt
        exact Or.inl (mem_iUnion.mpr ⟨⟨d.val, show d.val < 3 by omega⟩,hd⟩)
      · obtain ⟨d,hd⟩ := mem_iUnion.mp h
        have hlt : d.val < 1 := d.isLt
        exact Or.inr (mem_iUnion.mpr ⟨⟨d.val, show d.val < 2 by omega⟩,hd⟩)
    exact ⟨fun _ => Or.inl hlow,fun _ => hmono hlow⟩
  · constructor
    · intro h
      right
      rcases h with h | h
      · obtain ⟨d,hd⟩ := mem_iUnion.mp h
        obtain ⟨v,hv⟩ := mem_iUnion.mp hd
        rcases d with ⟨d,hdad⟩
        by_cases hd : d < 2
        · exact (hlow (Or.inl (mem_iUnion.mpr ⟨⟨d,hd⟩,mem_iUnion.mpr ⟨v,hv⟩⟩))).elim
        have hd' : d = 2 := by omega
        subst d
        let a := Q.children 1 v
        have hs : ((Q.children 1).symm a) = v := (Q.children 1).symm_apply_apply v
        have hx : x ∈ range (extDisk Q a) := by
          change x ∈ range ((blockIn Q 2 2 le_rfl ((Q.children 1).symm a)).comp
            (FiniteKinkCore.coreDisk (Q.sign 2 ((Q.children 1).symm a))))
          rwa [hs]
        exact mem_iUnion.mpr ⟨a,by rw [extendedCoreSet_read]; exact ⟨Or.inl hx,hlow⟩⟩
      · obtain ⟨d,hd⟩ := mem_iUnion.mp h
        obtain ⟨a,ha⟩ := mem_iUnion.mp hd
        rcases d with ⟨d,hdd⟩
        by_cases hd : d < 1
        · exact (hlow (Or.inr (mem_iUnion.mpr ⟨⟨d,hd⟩,mem_iUnion.mpr ⟨a,ha⟩⟩))).elim
        have hd' : d = 1 := by omega
        subst d
        exact mem_iUnion.mpr ⟨a,by rw [extendedCoreSet_read]; exact ⟨Or.inr ha,hlow⟩⟩
    · rintro (h | h)
      · exact (hlow h).elim
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      rw [extendedCoreSet_read] at ha
      rcases ha.1 with hd | hc
      · exact Or.inl (mem_iUnion.mpr ⟨(2 : Fin 3),mem_iUnion.mpr ⟨(Q.children 1).symm a,hd⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨(1 : Fin 2),mem_iUnion.mpr ⟨a,hc⟩⟩)

theorem finiteSpine_compact (Q : LevelTree) (m : ℕ) (D : Spines Q m) (j : Fin (m+1)) :
    IsCompact (lowerSpine D j) := by
  unfold lowerSpine
  exact (isCompact_iUnion (fun _ => isCompact_iUnion (fun _ => isCompact_range (by fun_prop)))).union
    (isCompact_iUnion (fun _ => isCompact_iUnion (fun _ => isCompact_range (by fun_prop))))

namespace MovedCores
variable {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)

/-- The support in the target of the entire move, including both endpoints. -/
def trackFootprint : Set (Stage Q 2) :=
  ⋃ a, (Subtype.val ∘ M.track a) '' ((univ : Set unitInterval) ×ˢ M.support a)

theorem trackFootprint_compact : IsCompact M.trackFootprint := by
  unfold trackFootprint
  exact isCompact_iUnion fun a => (isCompact_univ.prod (M.support_compact a)).image
    (continuous_subtype_val.comp (M.track a).continuous)

theorem lowerSpine_disjoint_trackFootprint :
    Disjoint (lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1) M.trackFootprint := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a,p,_,hp⟩ := mem_iUnion.mp hy
  change (M.track a p).val = x at hp
  exact (M.track a p).property (hp.symm ▸ hx)

private theorem core_point_outside_footprint {a : PortIndex Q 1} {z : Plane}
    (h : (M.core a z).val ∉ M.trackFootprint) : M.core a z = E.core a z := by
  have hz : z ∉ M.support a := by
    intro hs
    exact h (mem_iUnion.mpr ⟨a,⟨(1,z),⟨mem_univ _,hs⟩,congrArg Subtype.val (M.track_one a z)⟩⟩)
  exact (M.track_one a z).symm.trans (M.track_fixed a 1 z hz)

private theorem original_point_outside_footprint {a : PortIndex Q 1} {z : Plane}
    (h : (E.core a z).val ∉ M.trackFootprint) : M.core a z = E.core a z := by
  have hz : z ∉ M.support a := by
    intro hs
    exact h (mem_iUnion.mpr ⟨a,⟨(0,z),⟨mem_univ _,hs⟩,congrArg Subtype.val (M.track_zero a z)⟩⟩)
  exact (M.track_one a z).symm.trans (M.track_fixed a 1 z hz)

/-- The actual original and moved spines agree on one open neighborhood of
the entire lower spine. This is the relative germ needed for B5 placement. -/
theorem spine_agrees_near_lower :
    ∃ U : Set (Stage Q 2), IsOpen U ∧ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ⊆ U ∧
      M.spine ∩ U = lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 2 ∩ U := by
  refine ⟨M.trackFootprintᶜ,M.trackFootprint_compact.isClosed.isOpen_compl,
    fun _ hx hy => disjoint_left.mp M.lowerSpine_disjoint_trackFootprint hx hy,?_⟩
  rw [fullSpine_read_extendedCores]
  ext x
  change (x ∈ _ ∪ ⋃ a, Subtype.val '' range (M.core a)) ∧ x ∉ M.trackFootprint ↔
    (x ∈ _ ∪ ⋃ a, extendedCoreSet Q a) ∧ x ∉ M.trackFootprint
  constructor
  · rintro ⟨hx,hu⟩
    refine ⟨?_,hu⟩
    rcases hx with h | h
    · exact Or.inl h
    · right
      obtain ⟨a,_,⟨z,rfl⟩,rfl⟩ := mem_iUnion.mp h
      have he := M.core_point_outside_footprint hu
      exact mem_iUnion.mpr ⟨a,by rw [← E.core_image a]; exact ⟨_,mem_range_self z,
        congrArg Subtype.val he.symm⟩⟩
  · rintro ⟨hx,hu⟩
    refine ⟨?_,hu⟩
    rcases hx with h | h
    · exact Or.inl h
    · right
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      rw [← E.core_image a] at ha
      obtain ⟨_,⟨z,rfl⟩,rfl⟩ := ha
      exact mem_iUnion.mpr ⟨a,⟨_,mem_range_self z,
        congrArg Subtype.val (M.original_point_outside_footprint hu)⟩⟩

/-- The moved spine is closed in the actual finite stage. The lower spine
contains all limit points that could escape the complement of the cores. -/
theorem spine_isClosed : IsClosed M.spine := by
  let K : Set (Stage Q 2) := lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1
  let X : Set (Complement Q) := movedUnion M
  have hK : IsClosed K := (finiteSpine_compact Q 2 _ 1).isClosed
  have hX : IsClosed X := isClosed_movedUnion M
  have he : M.spineᶜ = (Subtype.val : Complement Q → Stage Q 2) '' Xᶜ := by
    ext x
    change x ∉ K ∪ ⋃ a, Subtype.val '' range (M.core a) ↔
      x ∈ (Subtype.val : Complement Q → Stage Q 2) '' Xᶜ
    constructor
    · intro h
      have hxK : x ∉ K := fun hx => h (Or.inl hx)
      let y : Complement Q := ⟨x,hxK⟩
      refine ⟨y,fun hy => h (Or.inr ?_),rfl⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨a,⟨y,ha,rfl⟩⟩
    · rintro ⟨y,hy,rfl⟩ (h | h)
      · exact y.property h
      · obtain ⟨a,z,hz,he⟩ := mem_iUnion.mp h
        exact hy (mem_iUnion.mpr ⟨a,Subtype.ext he ▸ hz⟩)
  apply isOpen_compl_iff.mp
  rw [he]
  exact hK.isOpen_compl.isOpenMap_subtype_val _ hX.isOpen_compl

theorem spine_subset_original_union_footprint :
    M.spine ⊆ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 2 ∪ M.trackFootprint := by
  intro x hx
  by_cases h : x ∈ M.trackFootprint
  · exact Or.inr h
  · left
    rw [fullSpine_read_extendedCores]
    rcases hx with hl | hc
    · exact Or.inl hl
    · right
      obtain ⟨a,_,⟨z,rfl⟩,rfl⟩ := mem_iUnion.mp hc
      rw [mem_iUnion]
      refine ⟨a,?_⟩
      rw [← E.core_image a]
      exact ⟨_,mem_range_self z,congrArg Subtype.val (M.core_point_outside_footprint h).symm⟩

theorem spine_isCompact : IsCompact M.spine :=
  ((finiteSpine_compact Q 2 _ 2).union M.trackFootprint_compact).of_isClosed_subset
    M.spine_isClosed M.spine_subset_original_union_footprint

/-- The exact contact of the spine with the physical boundary is preserved
during B4 and comes from its retained lower part. -/
theorem spine_physicalBoundary_read :
    M.spine ∩ physicalBoundary Q 2 =
      lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 2 ∩ physicalBoundary Q 2 := by
  rw [fullSpine_read_extendedCores]
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    rcases hx with hl | hm
    · exact ⟨Or.inl hl,hb⟩
    · obtain ⟨a,_,⟨z,rfl⟩,rfl⟩ := mem_iUnion.mp hm
      exact (M.off_boundary a z hb).elim
  · rintro ⟨hx,hb⟩
    rcases hx with hl | hc
    · exact ⟨Or.inl hl,hb⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
      exact (disjoint_left.mp (extendedCoreSet_off_physicalBoundary Q a) ha hb).elim

end MovedCores
end Poincare4D.Row34R3
