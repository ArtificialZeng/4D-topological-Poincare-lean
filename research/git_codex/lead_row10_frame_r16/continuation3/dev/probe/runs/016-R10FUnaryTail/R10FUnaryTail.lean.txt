import R10FUnarySource

/-! Literal finite unary tails. The shift is the original iterated corrected
cap map and keeps the marking at the first block of the selected tail. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.Unary

open JointAssociation (unary)
open FiniteBranchingPlumbingTower (Vertex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree (nodeEmbedding nodeBlock cap
  isClosedEmbedding_nodeEmbedding)
open FiniteCorrectedOuterMark (correctedMark)

abbrev vertex (n : ℕ) : Vertex unary n := (0 : Fin 1)

theorem vertex_unique (n : ℕ) (v : Vertex unary n) : v = vertex n :=
  Fin.eq_zero v

private abbrev sign : Fin 1 → Bool := fun _ => false

theorem nodeEmbedding_succ (n : ℕ) :
    nodeEmbedding unary (n+1) (vertex (n+1)) =
      (nodeEmbedding unary n (vertex n)).comp (cap sign 0 1) := rfl

theorem nodeEmbedding_add (d n : ℕ) :
    nodeEmbedding unary (d+n) (vertex (d+n)) =
      (nodeEmbedding unary d (vertex d)).comp (nodeEmbedding unary n (vertex n)) := by
  induction n with
  | zero =>
    apply ContinuousMap.ext
    intro x
    rfl
  | succ n ih =>
    rw [Nat.add_succ, nodeEmbedding_succ, nodeEmbedding_succ, ih]
    rfl

theorem nodeBlock_add (d n : ℕ) (p : FiniteKinkPlumbing.Space sign) :
    nodeEmbedding unary d (vertex d) (nodeBlock unary n (vertex n) p) =
      nodeBlock unary (d+n) (vertex (d+n)) p := by
  unfold nodeBlock
  rw [nodeEmbedding_add]
  rfl

def tailStages (d n : ℕ) : Set (Stage unary (d+n)) :=
  ⋃ j : Fin (n+1), range (blockIn unary (d+n) (d+j.val) (by omega) (vertex (d+j.val)))

private theorem shiftedVal_mem (d n : ℕ) (x : Stage unary n) :
    nodeEmbedding unary d (vertex d) x.val ∈ stageSet unary (d+n) := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
  obtain ⟨v, p, hp⟩ := mem_iUnion.mp hj
  have hv := vertex_unique j.val v
  subst v
  rw [← hp, nodeBlock_add]
  exact mem_iUnion.mpr ⟨⟨d+j.val, by omega⟩, mem_iUnion.mpr ⟨vertex _, mem_range_self p⟩⟩

def shiftStage (d n : ℕ) : C(Stage unary n, Stage unary (d+n)) :=
  ⟨fun x => ⟨nodeEmbedding unary d (vertex d) x.val, shiftedVal_mem d n x⟩,
    ((nodeEmbedding unary d (vertex d)).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem shiftStage_embedding (d n : ℕ) : IsEmbedding (shiftStage d n) :=
  IsEmbedding.of_comp (shiftStage d n).continuous continuous_subtype_val
    ((isClosedEmbedding_nodeEmbedding unary d (vertex d)).isEmbedding.comp IsEmbedding.subtypeVal)

theorem shiftStage_block (d n j : ℕ) (hj : j ≤ n) (p : FiniteKinkPlumbing.Space sign) :
    shiftStage d n (blockIn unary n j hj (vertex j) p) =
      blockIn unary (d+n) (d+j) (by omega) (vertex (d+j)) p :=
  Subtype.ext (nodeBlock_add d j p)

theorem shiftStage_range (d n : ℕ) : range (shiftStage d n) = tailStages d n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hj
    have hv := vertex_unique j.val v
    subst v
    have he : blockIn unary n j.val (by omega) (vertex j.val) p = x := Subtype.ext hp
    rw [← he, shiftStage_block]
    exact mem_iUnion.mpr ⟨j, mem_range_self p⟩
  · intro hz
    obtain ⟨j, p, rfl⟩ := mem_iUnion.mp hz
    exact ⟨blockIn unary n j.val (by omega) (vertex j.val) p, shiftStage_block d n j.val (by omega) p⟩

theorem shiftStage_root (d n : ℕ) (a : RootTorus unary) :
    shiftStage d n (rootMark unary n a) =
      blockIn unary (d+n) d (by omega) (vertex d) (correctedMark sign a) :=
  shiftStage_block d n 0 (Nat.zero_le n) (correctedMark sign a)

theorem shiftStage_root_seam (d n : ℕ) (a : RootTorus unary) :
    shiftStage (d+1) n (rootMark unary n a) =
      blockIn unary (d+1+n) d (by omega) (vertex d)
        (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 1) 0 a) := by
  rw [shiftStage_root]
  apply Subtype.ext
  change nodeBlock unary (d+1) (vertex (d+1)) (correctedMark sign a) =
    nodeBlock unary d (vertex d) (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 1) 0 a)
  change nodeEmbedding unary (d+1) (vertex (d+1))
    (CassonDesignRealization.ArbitraryTree.block sign (correctedMark sign a)) = _
  rw [CassonDesignRealization.ArbitraryTree.block_outer]
  exact CassonDesignRealization.ArbitraryTree.node_trace unary d (vertex (d+1)) a

/-- The complete original depth-one branch in the six-layer host, with its
own full attaching parameter. This certifies the carrier read of the unary
B7a slice before the relative re-embedding and graft. -/
theorem firstSubTower_carrier :
    ∃ j : C(Stage unary 4, Stage unary 5), IsEmbedding j ∧
      range j = tailStages 1 4 ∧ ∀ a : RootTorus unary,
        j (rootMark unary 4 a) =
          blockIn unary 5 1 (by decide) (vertex 1) (correctedMark sign a) :=
  ⟨shiftStage 1 4, shiftStage_embedding 1 4, shiftStage_range 1 4, shiftStage_root 1 4⟩

end Poincare4D.R10F.Unary
