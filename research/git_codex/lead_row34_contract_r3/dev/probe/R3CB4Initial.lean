import R3CB4ExtendedCore
import R3CB4Moves

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.Row34R3
open Thm51Rows34 PlacementContractR3 SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem extDisk_port_eq {Q : LevelTree} {a b : PortIndex Q 1}
    {z : FiniteKinkCore.SourceDisk (childCount Q 1 a)}
    {w : FiniteKinkCore.SourceDisk (childCount Q 1 b)}
    (h : extDisk Q a z = extDisk Q b w) : a = b :=
  (Q.children 1).symm.injective (nodeBlock_same_depth_vertex (congrArg Subtype.val h))

private theorem extCylinder_extDisk_port_eq {Q : LevelTree} {a b : PortIndex Q 1}
    {p : extGenerator Q a × unitInterval} {z : FiniteKinkCore.SourceDisk (childCount Q 1 b)}
    (h : extCylinder Q a p = extDisk Q b z) : a = b := by
  by_cases ht : (p.2 : ℝ) < 1
  · exact (extConnector_off_block_boundary Q a p ht
      (nodeBlock_adjacent_boundary (congrArg Subtype.val h)).1).elim
  · rcases p with ⟨x,t⟩
    have ht' : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    subst t
    rw [← extDisk_extCylinder_end] at h
    exact extDisk_port_eq h

private theorem connecting_product (Q : LevelTree) (a : PortIndex Q 1)
    (p : extGenerator Q a × unitInterval) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a p =
      BlockSpineConstruction.cylinderProductCandidate (Q.sign 1 a.1)
        ((SpinesR3Assembly.finiteSpines Q 2).edge (1 : Fin 2) a p.1,p.2) := rfl

private theorem extCylinder_port_eq {Q : LevelTree} {a b : PortIndex Q 1}
    {p : extGenerator Q a × unitInterval} {q : extGenerator Q b × unitInterval}
    (ht : 0 < p.2.val) (h : extCylinder Q a p = extCylinder Q b q) : a = b := by
  have hv : a.1 = b.1 := nodeBlock_same_depth_vertex (congrArg Subtype.val h)
  rcases a with ⟨v,k⟩
  rcases b with ⟨w,l⟩
  change v = w at hv
  subst w
  let a : PortIndex Q 1 := ⟨v,k⟩
  let b : PortIndex Q 1 := ⟨v,l⟩
  change blockIn Q 2 1 one_le_two v (connecting _ (1 : Fin 2) a p) =
    blockIn Q 2 1 one_le_two v (connecting _ (1 : Fin 2) b q) at h
  have he := SmoothStageLead.blockIn_injective Q 2 1 one_le_two v h
  rw [connecting_product,connecting_product] at he
  have htime := congrArg (BlockSpineConstruction.height (Q.sign 1 v)) he
  rw [BlockSpineConstruction.height_product,BlockSpineConstruction.height_product] at htime
  rcases p with ⟨z,t⟩
  rcases q with ⟨y,u⟩
  have htu : t = u := Subtype.ext htime
  subst u
  let D := SpinesR3Assembly.finiteSpines Q 2
  let ep := D.edge (1 : Fin 2) a z
  let eq := D.edge (1 : Fin 2) b y
  have hg := BlockSpineConstruction.run_injective_positive (Q.sign 1 v) t ht
    ep.val eq.val ep.property eq.property he
  have hleft : ep.val = generatorCircle Q 1 a z := D.edge_eq _ _ _
  have hright : eq.val = generatorCircle Q 1 b y := D.edge_eq _ _ _
  rw [hleft,hright] at hg
  by_contra hab
  have hkl : k ≠ l := fun hkl => hab (by cases hkl; rfl)
  have hd := CoreFramedTubeBridge.disjoint_explicitAttachMaps (Q.sign 1 v)
    (fun j => childCount Q 1 ⟨v,j⟩) hkl
  exact disjoint_left.mp hd ⟨(z,GlobalPlumbingCore.normalZero),rfl⟩
    ⟨(y,GlobalPlumbingCore.normalZero),hg.symm⟩

/-- Two actual extended cores in the corrected stage have disjoint images
after deleting the lower spine. No smooth structure is used. -/
theorem extendedCoreSet_pairwiseDisjoint (Q : LevelTree) :
    Pairwise (fun a b : PortIndex Q 1 => Disjoint (extendedCoreSet Q a) (extendedCoreSet Q b)) := by
  intro a b hab
  rw [extendedCoreSet_read,extendedCoreSet_read,disjoint_left]
  rintro x ⟨ha,hal⟩ ⟨hb,hbl⟩
  rcases ha with ⟨z,rfl⟩ | ⟨p,rfl⟩
  · rcases hb with ⟨w,h⟩ | ⟨q,h⟩
    · exact hab (extDisk_port_eq h.symm)
    · exact hab (extCylinder_extDisk_port_eq h).symm
  · rcases hb with ⟨w,h⟩ | ⟨q,h⟩
    · exact hab (extCylinder_extDisk_port_eq h.symm)
    · have hp : 0 < p.2.val := by
        by_contra hn
        have hz : p.2 = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) p.2.property.1)
        exact hal (by simpa [← hz] using extCylinder_zero_mem_lower Q a p.1)
      exact hab (extCylinder_port_eq hp h.symm)

/-- Prepare the original cores preserving the exact parametrizations. The
separation and off-boundary properties come from their actual image sets. -/
def B4Configuration.original {Q : LevelTree}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row3Geometry Q}
    (A : Row3AlgebraicDualOutput R E)
    (cross : ∀ a, NormalCrossings (E.core_immersion a)) : B4Configuration E := by
  have hm (a : PortIndex Q 1) z : (E.core a z).val ∈ extendedCoreSet Q a := by
    rw [← E.core_image a]
    exact ⟨E.core a z,mem_range_self z,rfl⟩
  have hoff (a : PortIndex Q 1) z : (E.core a z).val ∉ physicalBoundary Q 2 :=
    fun hx => disjoint_left.mp (extendedCoreSet_off_physicalBoundary Q a) (hm a z) hx
  have hdisj (a b : PortIndex Q 1) (hab : a ≠ b) :
      Disjoint (range (E.core a)) (range (E.core b)) := by
    rw [disjoint_left]
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    exact disjoint_left.mp (extendedCoreSet_pairwiseDisjoint Q hab) (hm a z)
      (congrArg Subtype.val h ▸ hm b w)
  exact B4Configuration.ofOriginal A cross hoff hdisj

/-- The exact cores of an algebraic Row 3 family already satisfy the
off-boundary and separation clauses. The initial tracks are constant. -/
theorem b4InitialConfigurationTarget_holds : B4InitialConfigurationTarget := by
  intro Q _ R E cross A
  exact ⟨B4Configuration.original A (fun a => (cross a).some),
    fun a => ⟨SupportedCoreHomotopy.stationary (E.core a)⟩⟩

end Poincare4D.Row34R3
