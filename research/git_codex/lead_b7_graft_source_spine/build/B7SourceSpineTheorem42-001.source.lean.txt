import B7SourceSpine

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex rootVertex_unique childCount)
open PlacementContractR3 Row4Design
open Thm51Rows34.R2 (BlockPin)

section Canonical
variable {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1)) (pin : BlockPin G)
variable (J : ∀ a : PortIndex Q 0, Reembedding (B7A.topologicalSubTower Q m G pin a).tower n)

/-- The graft entrance cylinder is the original connecting map of the host
in the common block coordinates, with the full parameter transported. -/
theorem canonical_rootCylinder_point (a : PortIndex Q 0) (z : CylinderParameter (childCount Q 0 a)) :
    B7A.localConnecting (Q.sign 0 a.1) a.2
        (childCount (tree Q (fun b => (J b).tree)) 0 (rootPortEquiv Q (fun b => (J b).tree) a))
        (cylinderParameterCast (canonical_entrance_childCount G pin J a).symm z) =
      connecting G.spines ⟨0, Nat.zero_lt_succ _⟩ a z := by
  rw [B7A.connecting_local G.spines pin]
  exact (localConnecting_cast (s := signature Q 0 a.1) (k := a.2) (l := a.2)
    rfl rfl (canonical_entrance_childCount G pin J a).symm z).symm

theorem canonical_rootCylinder_range (a : PortIndex Q 0) :
    B7A.cylinderRange (tree Q (fun b => (J b).tree)) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q (fun b => (J b).tree) a) =
      range ((rootBlock Q (fun b => (J b).tree) n a.1).comp (connecting G.spines ⟨0, Nat.zero_lt_succ _⟩ a)) := by
  let h := (canonical_entrance_childCount G pin J a).symm
  let f := (rootBlock Q (fun b => (J b).tree) n a.1).comp (B7A.localConnecting (Q.sign 0 a.1) a.2
    (childCount (tree Q (fun b => (J b).tree)) 0 (rootPortEquiv Q (fun b => (J b).tree) a)))
  change range f = _
  refine (cylinderParameterCast_range h f).symm.trans ?_
  exact congrArg range (funext (fun z =>
    congrArg (rootBlock Q (fun b => (J b).tree) n a.1) (canonical_rootCylinder_point G pin J a z)))

end Canonical

/-- The original four-stage source reads its root core and root cylinders in the
unchanged parent coordinates and its upper terms in the actual reembedded children. -/
theorem theorem42_sourceLowerSpine (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) (j : ℕ) (hj : j ≤ 2) :
    let J := (theorem42ChildReembeddings h41 G pin).J
    let T := fun a => (J a).tree
    lowerSpine (theorem42Tower h41 G pin).spines ⟨j+1, by omega⟩ =
      (range ((rootBlock Q T 2 (rootVertex Q)).comp
        (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q)))) ∪
        ⋃ a : PortIndex Q 0,
          range ((rootBlock Q T 2 a.1).comp (connecting G.spines ⟨0, by decide⟩ a))) ∪
        (⋃ a, into Q T a 2 '' lowerSpine (J a).tower.spines ⟨j, Nat.lt_succ_of_le hj⟩) := by
  dsimp only
  let J := (theorem42ChildReembeddings h41 G pin).J
  change lowerSpine (sourceTower G (fun a => (J a).tower)).spines _ = _
  rw [sourceSpineTarget_holds G (fun a => (J a).tower) (fun a => (J a).pin) j hj]
  simp only [canonical_rootCylinder_range G pin J]
  rfl

private theorem block_mem_branch (Q : LevelTree) (m d : ℕ) (hd : d ≤ m)
    (v : Vertex Q (d+1)) (p : Block (Q.sign (d+1) v)) :
    blockIn Q (m+1) (d+1) (Nat.succ_le_succ hd) v p ∈ branchSet Q m (rootPortOf Q d v) :=
  mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩, mem_iUnion.mpr ⟨v,
    mem_iUnion.mpr ⟨rfl,mem_range_self p⟩⟩⟩

/-- The host lower spine is covered by its root terms and its intersections
with the actual original branches. -/
theorem host_lowerSpine_decomposition {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (pin : BlockPin G) (j : ℕ) (hj : j ≤ m) :
    lowerSpine G.spines ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ =
      (B7A.coreRange Q (m+1) 0 (Nat.zero_le _) (rootVertex Q) ∪
        ⋃ a : PortIndex Q 0, range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
          (connecting G.spines ⟨0,Nat.zero_lt_succ _⟩ a))) ∪
      (⋃ a, branchSet Q m a ∩ lowerSpine G.spines ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩) := by
  have hcyl : (⋃ a : PortIndex Q 0, range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
        (connecting G.spines ⟨0,Nat.zero_lt_succ _⟩ a))) =
      (⋃ a : PortIndex Q 0, B7A.cylinderRange Q (m+1) 0 (Nat.zero_le _) a) := by
    apply iUnion_congr
    intro a
    rw [B7A.connecting_local G.spines pin]
    rfl
  rw [hcyl]
  let L := lowerSpine G.spines ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩
  have hmodel : L = B7A.modelSpine Q (m+1) ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ :=
    B7A.lowerSpine_model G.spines pin _
  ext x
  change x ∈ L ↔ _
  constructor
  · intro hx
    have hm := hmodel ▸ hx
    rcases hm with hc | hz
    · rw [iUnion_fin_add_one_eq_iUnion_succ] at hc
      rcases hc with hc | hc
      · obtain ⟨v,hv⟩ := mem_iUnion.mp hc
        rw [show v = rootVertex Q from rootVertex_unique Q v] at hv
        exact Or.inl (Or.inl hv)
      · obtain ⟨d,hd⟩ := mem_iUnion.mp hc
        obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
        have hv := block_mem_branch Q m d.val (by omega) v
          (FiniteKinkCore.coreDisk (Q.sign (d.val+1) v) p)
        exact Or.inr (mem_iUnion.mpr ⟨rootPortOf Q d.val v, hp ▸ hv, hx⟩)
    · rw [iUnion_fin_add_one_eq_iUnion_succ] at hz
      rcases hz with hz | hz
      · exact Or.inl (Or.inr hz)
      · obtain ⟨d,hd⟩ := mem_iUnion.mp hz
        obtain ⟨a,z,hz⟩ := mem_iUnion.mp hd
        have hv := block_mem_branch Q m d.val (by omega) a.1
          (B7A.localConnecting (Q.sign (d.val+1) a.1) a.2 (childCount Q (d.val+1) a) z)
        exact Or.inr (mem_iUnion.mpr ⟨rootPortOf Q d.val a.1, hz ▸ hv, hx⟩)
  · rintro ((hc | hc) | hb)
    · rw [hmodel]
      exact Or.inl (mem_iUnion.mpr ⟨(0 : Fin (j+2)), mem_iUnion.mpr ⟨rootVertex Q,hc⟩⟩)
    · rw [hmodel]
      exact Or.inr (mem_iUnion.mpr ⟨(0 : Fin (j+1)), hc⟩)
    · obtain ⟨_,_,hx⟩ := mem_iUnion.mp hb
      exact hx

end Poincare4D.B7GraftSource
