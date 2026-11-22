import B7AReduce
import Nov18SmoothStageClosed
import R4DAssembly

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open PlacementContractR3
open Thm51Rows34 (castTorus InternalTower)
open Thm51Rows34.R2 (BlockPin)

namespace Row4Design

/-- The original marked branch with a smooth structure on its own stage. -/
structure TopologicalSubTower {Q : LevelTree} {m : ℕ}
    (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) where
  tree : LevelTree
  tower : GeometricTower tree m
  pin : BlockPin tower
  into : C(Stage tree m, Stage Q (m+1))
  embedding : IsEmbedding into
  range_eq : range into = branchSet Q m a
  spine_eq : ∀ j : Fin (m+1),
    into '' lowerSpine tower.spines j = range into ∩ lowerSpine G.spines ⟨j.val+1, by omega⟩
  root_eq : into '' range (rootMark tree m) =
    range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1,k⟩) a.2))

namespace TopologicalSubTower
variable {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)} {a : PortIndex Q 0}
    (P : TopologicalSubTower G a)

/-- The child reembedding followed by the topological inclusion of its original branch. -/
def reembeddingInto {n : ℕ} (J : Reembedding P.tower n) : C(Stage J.tree n, Stage Q (m+1)) :=
  P.into.comp J.into.into

theorem reembeddingInto_embedding {n : ℕ} (J : Reembedding P.tower n) :
    IsEmbedding (P.reembeddingInto J) :=
  P.embedding.comp J.into.embedding

theorem reembeddingInto_range {n : ℕ} (J : Reembedding P.tower n) :
    range (P.reembeddingInto J) = P.into '' range J.into.into :=
  range_comp P.into J.into.into

theorem reembeddingInto_spine_eq {n j : ℕ} (J : Reembedding P.tower n)
    (hm : j ≤ m) (hn : j ≤ n) (h : J.AgreesUpTo j hm hn) (i : ℕ) (hi : i ≤ j) :
    P.reembeddingInto J '' lowerSpine J.tower.spines ⟨i, by omega⟩ =
      branchSet Q m a ∩ lowerSpine G.spines ⟨i+1, by omega⟩ := by
  calc
    _ = P.into '' (J.into.into '' lowerSpine J.tower.spines ⟨i, by omega⟩) :=
      (image_image P.into J.into.into _).symm
    _ = P.into '' lowerSpine P.tower.spines ⟨i, by omega⟩ :=
      congrArg (fun s => P.into '' s) (h i hi)
    _ = _ := (P.spine_eq ⟨i, by omega⟩).trans (congrArg (fun s => s ∩ _) P.range_eq)

end TopologicalSubTower
end Row4Design

namespace B7A
open Row4Design
open CassonDesignRealization.ArbitraryTree (block block_outer nodeEmbedding node_trace)

/-- The actual finite branch on the independently smoothed restricted tree. -/
def topologicalSubTower (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1))
    (pin : BlockPin G) (a : PortIndex Q 0) : TopologicalSubTower G a :=
  let S := Classical.choice (ParentCollarLead.smoothStageTarget_holds_nov18 (tree Q a) m)
  { tree := tree Q a
    tower := tower G a S
    pin := tower_pin G a S
    into := into Q a m
    embedding := into_embedding Q a m
    range_eq := into_range Q a m
    spine_eq := spine_eq G pin a
    root_eq := root_eq Q a m }

/-- Kink-count identification for the actual branch root and the original parent port. -/
theorem branchRootKinks_eq (Q : LevelTree) (a : PortIndex Q 0) :
    CoreCassonTarget.rootKinks (tree Q a) = childCount Q 0 a := by
  change Q.kinkCount 1 (vertex Q a 0 (rootVertex (tree Q a))) = _
  rw [root_vertex]
  rfl

private theorem explicitAttachMap_cast {n r : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ)
    (k : Fin n) (h : r = count k) (x : FiniteKinkPorts.OuterTorus r) :
    CoreFramedTubeBridge.explicitAttachMap s count k (castTorus h x) =
      CoreFramedTubeBridge.explicitAttachMap s (fun _ => r) k x := by
  subst r
  rfl

/-- The pointwise original attachment formula, using the full root torus parameter. -/
theorem into_rootMark_eq (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (x : RootTorus (tree Q a)) :
    into Q a m (rootMark (tree Q a) m x) =
      blockIn Q (m+1) 0 (Nat.zero_le _) a.1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
          (fun k => childCount Q 0 ⟨a.1,k⟩) a.2 (castTorus (branchRootKinks_eq Q a) x)) := by
  let w := vertex Q a 0 (rootVertex (tree Q a))
  have hw : Q.children 0 w = a := vertex_mem Q a 0 _
  have trace : into Q a m (rootMark (tree Q a) m x) =
      blockIn Q (m+1) 0 (Nat.zero_le _) (Q.children 0 w).1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
          (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2 x) := by
    change into Q a m (blockIn (tree Q a) m 0 (by omega) _ _) = _
    rw [into_block]
    apply Subtype.ext
    change nodeEmbedding Q 1 w
      (block ((tree Q a).sign 0 (rootVertex (tree Q a)))
        (FiniteCorrectedOuterMark.correctedMark ((tree Q a).sign 0 (rootVertex (tree Q a))) x)) = _
    rw [block_outer]
    exact node_trace Q 0 w x
  have readPort (b : PortIndex Q 0) (hb : Q.children 0 w = b) :
      blockIn Q (m+1) 0 (Nat.zero_le _) (Q.children 0 w).1
          (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
            (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2 x) =
        blockIn Q (m+1) 0 (Nat.zero_le _) b.1
          (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 b.1)
            (fun k => childCount Q 0 ⟨b.1,k⟩) b.2
            (castTorus (show Q.kinkCount 1 w = childCount Q 0 b by
              rw [← hb]; simp only [childCount, Equiv.symm_apply_apply]) x)) := by
    subst b
    rw [explicitAttachMap_cast]
  exact trace.trans (readPort a hw)

end B7A

namespace Row4Design

/-- The actual simultaneous family of three-stage branches of the given four-stage tower. -/
def theorem42Branches {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) : TopologicalSubTower (m := 2) G a :=
  B7A.topologicalSubTower Q 2 G pin a

/-- The data passed from the branchwise application of Theorem 4.1 to grafting. -/
structure Theorem42ChildReembeddings {Q : LevelTree} {G : GeometricTower Q 3}
    (P : ∀ a : PortIndex Q 0, TopologicalSubTower (m := 2) G a) where
  J : ∀ a : PortIndex Q 0, Reembedding (P a).tower 2
  agrees : ∀ a, (J a).AgreesUpTo 1 (by decide) (by decide)
  negligible : ∀ a, (J a).into.Negligible (P a).tower.spines

/-- The branchwise step of `theorem42Strong_of` using the actual finite branch supplier. -/
def theorem42ChildReembeddings (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) :
    Theorem42ChildReembeddings (theorem42Branches G pin) := by
  let P := theorem42Branches G pin
  have hJ (a : PortIndex Q 0) : ∃ R : Reembedding (P a).tower 2,
      R.AgreesUpTo 1 (by decide) (by decide) ∧ R.into.Negligible (P a).tower.spines :=
    h41 (P a).tree (P a).tower (P a).pin
  exact ⟨fun a => (hJ a).choose, fun a => (hJ a).choose_spec.1, fun a => (hJ a).choose_spec.2⟩

/-- The input to the adjusted graft retains the original parent port with the child root parameter transported
along the exact kink-count equality of its reembedding and of the branch. -/
theorem theorem42_branch_rootMark_eq {Q : LevelTree} {G : GeometricTower Q 3}
    {pin : BlockPin G} {a : PortIndex Q 0} (J : Reembedding (theorem42Branches G pin a).tower 2)
    (x : RootTorus J.tree) :
    (theorem42Branches G pin a).reembeddingInto J (rootMark J.tree 2 x) =
      blockIn Q 3 0 (Nat.zero_le _) a.1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1,k⟩)
          a.2 (castTorus (J.into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) x)) := by
  change B7A.into Q a 2 (J.into.into (rootMark J.tree 2 x)) = _
  rw [J.into.root_eq]
  change B7A.into Q a 2 (rootMark (B7A.tree Q a) 2 (castTorus J.into.rootKinks_eq x)) = _
  rw [B7A.into_rootMark_eq, castTorus_trans]

end Row4Design
end Poincare4D
