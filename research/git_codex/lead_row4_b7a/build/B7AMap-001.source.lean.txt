import B7ATree

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7A
open FiniteBranchingPlumbingTower
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open Row4Design

/-- The ambient embedding of the first child handle, using its own block coordinates. -/
def handleIn (Q : LevelTree) (a : PortIndex Q 0) : C(Handle (tree Q a),Handle Q) :=
  nodeEmbedding Q 1 (vertex Q a 0 (rootVertex (tree Q a)))

theorem handleIn_node (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) (x : NodeHandle (tree Q a) d v) :
    handleIn Q a (nodeEmbedding (tree Q a) d v x) =
      nodeEmbedding Q (d+1) (vertex Q a d v) x := by
  induction d with
  | zero =>
    have hv := rootVertex_unique (tree Q a) v
    subst v
    rfl
  | succ d ih =>
    change handleIn Q a (nodeEmbedding (tree Q a) d ((tree Q a).children d v).1
      (cap
        ((tree Q a).sign d ((tree Q a).children d v).1)
        ((tree Q a).children d v).2 ((tree Q a).kinkCount (d+1) v) x)) = _
    rw [ih]
    have h := children_comm Q a d v
    unfold port at h
    change _ = nodeEmbedding Q (d+1) (Q.children (d+1) (vertex Q a (d+1) v)).1
      (cap
        (Q.sign (d+1) (Q.children (d+1) (vertex Q a (d+1) v)).1)
        (Q.children (d+1) (vertex Q a (d+1) v)).2 _ x)
    rw [← h]
    rfl

theorem handleIn_block (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) (p : Block ((tree Q a).sign d v)) :
    handleIn Q a (nodeBlock (tree Q a) d v p) =
      nodeBlock Q (d+1) (vertex Q a d v) p :=
  handleIn_node Q a d v _

theorem handleIn_mem_stage (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (x : PlacementContractR3.Stage (tree Q a) m) : handleIn Q a x.val ∈ stageSet Q (m+1) := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp x.property
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
  rw [← hp,handleIn_block]
  exact mem_iUnion.mpr ⟨⟨d.val+1,by omega⟩,mem_iUnion.mpr ⟨vertex Q a d.val v,p,rfl⟩⟩

def into (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    C(PlacementContractR3.Stage (tree Q a) m,PlacementContractR3.Stage Q (m+1)) :=
  ⟨fun x => ⟨handleIn Q a x.val,handleIn_mem_stage Q a m x⟩,
    ((handleIn Q a).continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem into_block (Q : LevelTree) (a : PortIndex Q 0) (m d : ℕ)
    (hd : d ≤ m) (v : Vertex (tree Q a) d) (p : Block ((tree Q a).sign d v)) :
    into Q a m (blockIn (tree Q a) m d hd v p) =
      blockIn Q (m+1) (d+1) (by omega) (vertex Q a d v) p := by
  apply Subtype.ext
  exact handleIn_block Q a d v p

theorem into_injective (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    Function.Injective (into Q a m) := by
  intro x y h
  apply Subtype.ext
  exact (isClosedEmbedding_nodeEmbedding Q 1 _).injective (congrArg Subtype.val h)

theorem into_embedding (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    IsEmbedding (into Q a m) :=
  ((into Q a m).continuous.isClosedEmbedding (into_injective Q a m)).isEmbedding

theorem into_range (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    range (into Q a m) = branchSet Q m a := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp y.property
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
    have hy : y = blockIn (tree Q a) m d.val (by omega) v p := Subtype.ext hp.symm
    rw [hy,into_block]
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨vertex Q a d.val v,
      mem_iUnion.mpr ⟨vertex_mem Q a d.val v,mem_range_self p⟩⟩⟩
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hd
    obtain ⟨ha,p,hp⟩ := mem_iUnion.mp hv
    have hs : ∀ (z : Fiber Q a d.val)
        (q : Block (Q.sign (d.val+1) z.val)),
        blockIn Q (m+1) (d.val+1) (by omega) z.val q ∈ range (into Q a m) := by
      intro z
      obtain ⟨w,rfl⟩ := (vertexEquiv Q a d.val).surjective z
      intro q
      exact ⟨blockIn (tree Q a) m d.val (by omega) w q,
        into_block Q a m d.val (by omega) w q⟩
    rw [← hp]
    exact hs ⟨v,ha⟩ p


end Poincare4D.B7A
