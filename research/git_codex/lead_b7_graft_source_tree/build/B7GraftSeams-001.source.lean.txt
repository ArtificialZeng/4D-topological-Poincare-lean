import B7GraftStage
import B7GraftTower

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology

namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount rootVertex rootVertex_unique)
open PlacementContractR3 Row4Design
open CassonDesignRealization.ArbitraryTree
open Thm51Rows34 (castTorus upperPart)
open Thm51Rows34.R2 (BlockPin)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

/-- Child maps respect the given finite stage inclusions with the literal successor bound. -/
theorem into_stageMap (a : PortIndex Q 0) {k n : ℕ} (h : k ≤ n) (x : Stage (T a) k) :
    stageMap (tree Q T) (Nat.succ_le_succ h) (into Q T a k x) =
      into Q T a n (stageMap (T a) h x) := rfl

theorem into_mem_region (a : PortIndex Q 0) (n : ℕ) (x : Stage (T a) n) :
    (into Q T a n x).val ∈ region (tree Q T) 1 (vertex Q T a 0 (rootVertex (T a))) :=
  mem_range_self (handleCast (kinkCount_vertex Q T a 0 (rootVertex (T a))).symm x.val)

/-- Distinct child stages lie in disjoint actual first-level caps. -/
theorem disjoint_child_ranges (n : ℕ) :
    Pairwise (fun a b : PortIndex Q 0 => Disjoint (range (into Q T a n)) (range (into Q T b n))) := by
  intro a b hab
  have hw : vertex Q T a 0 (rootVertex (T a)) ≠ vertex Q T b 0 (rootVertex (T b)) := by
    intro h
    apply hab
    simpa only [vertexEquiv_vertex] using congrArg (fun v => (vertexEquiv Q T 0 v).1) h
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  exact disjoint_left.mp (disjoint_regions (tree Q T) 1 hw)
    (into_mem_region Q T a n x) (hy ▸ into_mem_region Q T b n y)

private theorem rootBlock_mem_region_iff (a : PortIndex Q 0) (p : Block (Q.sign 0 a.1)) :
    nodeBlock (tree Q T) 0 a.1 p ∈ region (tree Q T) 1 (vertex Q T a 0 (rootVertex (T a))) ↔
      p ∈ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
        (fun _ => childCount (tree Q T) 0 (rootPortEquiv Q T a)) a.2) := by
  let S := tree Q T
  let w := vertex Q T a 0 (rootVertex (T a))
  have read (b : PortIndex S 0) (hb : S.children 0 w = b) :
      ∀ q : Block (S.sign 0 b.1), nodeBlock S 0 b.1 q ∈ region S 1 w ↔
        q ∈ range (CoreFramedTubeBridge.explicitAttachMap (S.sign 0 b.1)
          (fun _ => S.kinkCount 1 w) b.2) := by
    subst b
    exact node_overlap S 0 w
  exact read (rootPortEquiv Q T a) (children_root Q T a _) p

private theorem castTorus_inverse {r s : ℕ} (h : r = s) (x : FiniteKinkPorts.OuterTorus r) :
    castTorus h.symm (castTorus h x) = x := by
  cases h
  rfl

/-- The source seam is the entire intersection of the root block and the selected child. -/
theorem rootBlock_inter_child (a : PortIndex Q 0) (n : ℕ) :
    range (rootBlock Q T n a.1) ∩ range (into Q T a n) = range (rootAttach Q T n a) := by
  ext z
  constructor
  · rintro ⟨⟨p,rfl⟩,⟨y,hy⟩⟩
    have h := hy ▸ into_mem_region Q T a n y
    obtain ⟨u,hu⟩ := (rootBlock_mem_region_iff Q T a p).mp h
    refine ⟨castTorus (entrance_childCount Q T a) u, ?_⟩
    unfold rootAttach
    rw [castTorus_inverse]
    have he := explicitAttachMap_cast (Q.sign 0 a.1)
      (fun k => childCount (tree Q T) 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2 rfl u
    exact congrArg (rootBlock Q T n a.1) (he.trans hu)
  · rintro ⟨x,rfl⟩
    exact ⟨mem_range_self _, ⟨rootMark (T a) n x, into_rootMark Q T a n x⟩⟩

/-- The whole finite source is the original root block together with the child stages. -/
theorem rootBlock_union_children (n : ℕ) :
    range (rootBlock Q T n (rootVertex Q)) ∪ (⋃ a, range (into Q T a n)) = univ := by
  rw [← upperPart_eq Q T n]
  apply eq_univ_of_forall
  intro x
  obtain ⟨⟨d,hd⟩,hx⟩ := mem_iUnion.mp x.property
  cases d with
  | zero =>
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hx
    have hv : v = rootVertex Q := rootVertex_unique Q v
    subst v
    exact Or.inl ⟨p, Subtype.ext hp⟩
  | succ d =>
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨d, Nat.lt_of_succ_lt_succ hd⟩,
      mem_iUnion.mpr ⟨v, p, Subtype.ext hp⟩⟩)

omit T in
/-- For actual canonical reembeddings, the source torus has the original parent's radius
and exact attaching parameter, expressed in the common root-block coordinates. -/
theorem canonical_into_rootMark {m n : ℕ} (G : GeometricTower Q (m+1)) (pin : BlockPin G)
    (J : ∀ a : PortIndex Q 0, Reembedding (B7A.topologicalSubTower Q m G pin a).tower n)
    (a : PortIndex Q 0) (x : RootTorus (J a).tree) :
    into Q (fun b => (J b).tree) a n (rootMark (J a).tree n x) =
      rootBlock Q (fun b => (J b).tree) n a.1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
          (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
          (castTorus ((J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) x)) := by
  rw [into_rootMark]
  unfold rootAttach
  apply congrArg (rootBlock Q (fun b => (J b).tree) n a.1)
  rw [explicitAttachMap_cast, explicitAttachMap_cast]

end Poincare4D.B7GraftSource
