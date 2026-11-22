import B7GraftTargets

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount rootVertex rootVertex_unique)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Thm51Rows34 (castTorus upperPart)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

/-- The compact handle is transported only by literal equality of its count. -/
def handleCast {r s : ℕ} (h : r = s) : C(CompactHandle r, CompactHandle s) := by
  subst s
  exact ContinuousMap.id _

private theorem handleCast_injective {r s : ℕ} (h : r = s) :
    Function.Injective (handleCast h) := by
  subst s
  exact Function.injective_id

private theorem cast_cap {s t : Signature} (h : s = t) {k : Fin s.1} {l : Fin t.1}
    (hk : k.val = l.val) {r u : ℕ} (hc : r = u) (x : CompactHandle r) :
    handleCast (congrArg Sigma.fst h) (cap s.2 k r x) =
      cap t.2 l u (handleCast hc x) := by
  cases h
  cases hc
  have hl : k = l := Fin.ext hk
  subst l
  rfl

private theorem cast_block {s t : Signature} (h : s = t) (x : Block s.2) :
    handleCast (congrArg Sigma.fst h) (block s.2 x) = block t.2 (blockCast h x) := by
  cases h
  rfl

private theorem blockCast_surjective {s t : Signature} (h : s = t) :
    Function.Surjective (blockCast h) := by
  cases h
  exact Function.surjective_id

/-- The whole child handle enters the canonical cap of its first-level vertex. -/
def handleIn (a : PortIndex Q 0) : C(RootHandle (T a), RootHandle (tree Q T)) :=
  (nodeEmbedding (tree Q T) 1 (vertex Q T a 0 (rootVertex (T a)))).comp
    (handleCast (kinkCount_vertex Q T a 0 (rootVertex (T a))).symm)

theorem handleIn_node (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d)
    (x : NodeHandle (T a) d v) :
    handleIn Q T a (nodeEmbedding (T a) d v x) =
      nodeEmbedding (tree Q T) (d+1) (vertex Q T a d v)
        (handleCast (kinkCount_vertex Q T a d v).symm x) := by
  induction d with
  | zero =>
    have hv := rootVertex_unique (T a) v
    subst v
    rfl
  | succ d ih =>
    let p := (T a).children d v
    let S := tree Q T
    let w := vertex Q T a (d+1) v
    change handleIn Q T a (nodeEmbedding (T a) d p.1
        (cap ((T a).sign d p.1) p.2 ((T a).kinkCount (d+1) v) x)) =
      nodeEmbedding S (d+1) (S.children (d+1) w).1
        (cap (S.sign (d+1) (S.children (d+1) w).1) (S.children (d+1) w).2
          (S.kinkCount (d+2) w) (handleCast (kinkCount_vertex Q T a (d+1) v).symm x))
    rw [ih, children_comm Q T a d v]
    exact congrArg (nodeEmbedding S (d+1) (port Q T a d p).1)
      (cast_cap (signature_vertex Q T a d p.1).symm (port_index_val Q T a d p).symm
        (kinkCount_vertex Q T a (d+1) v).symm x)

theorem handleIn_block (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d)
    (p : Block ((T a).sign d v)) :
    handleIn Q T a (nodeBlock (T a) d v p) =
      nodeBlock (tree Q T) (d+1) (vertex Q T a d v) (vertexBlock Q T a d v p) := by
  change handleIn Q T a (nodeEmbedding (T a) d v (block _ p)) =
    nodeEmbedding (tree Q T) (d+1) (vertex Q T a d v) (block _ (vertexBlock Q T a d v p))
  rw [handleIn_node]
  exact congrArg (nodeEmbedding (tree Q T) (d+1) (vertex Q T a d v))
    (cast_block (signature_vertex Q T a d v).symm p)

private theorem handleIn_mem_stage (a : PortIndex Q 0) (n : ℕ) (x : Stage (T a) n) :
    handleIn Q T a x.val ∈ stageSet (tree Q T) (n+1) := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp x.property
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
  rw [← hp, handleIn_block]
  exact mem_iUnion.mpr ⟨⟨d.val+1, Nat.succ_lt_succ d.isLt⟩,
    mem_iUnion.mpr ⟨vertex Q T a d.val v, vertexBlock Q T a d.val v p, rfl⟩⟩

/-- The literal continuous inclusion into the finite graft source. -/
def into (a : PortIndex Q 0) (n : ℕ) : C(Stage (T a) n, Stage (tree Q T) (n+1)) :=
  ⟨fun x => ⟨handleIn Q T a x.val, handleIn_mem_stage Q T a n x⟩,
    ((handleIn Q T a).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem into_embedding (a : PortIndex Q 0) (n : ℕ) : IsEmbedding (into Q T a n) := by
  apply ((into Q T a n).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y h
  apply Subtype.ext
  apply handleCast_injective (kinkCount_vertex Q T a 0 (rootVertex (T a))).symm
  exact (isClosedEmbedding_nodeEmbedding (tree Q T) 1 _).injective (congrArg Subtype.val h)

@[simp] theorem into_block (a : PortIndex Q 0) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex (T a) d) (p : Block ((T a).sign d v)) :
    into Q T a n (blockIn (T a) n d hd v p) =
      blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd)
        (vertex Q T a d v) (vertexBlock Q T a d v p) :=
  Subtype.ext (handleIn_block Q T a d v p)

private theorem cast_standardMark {r s : ℕ} (h : r = s) (x : FiniteKinkPorts.OuterTorus r) :
    handleCast h (standardMark r x) = standardMark s (castTorus h x) := by
  cases h
  rfl

theorem explicitAttachMap_cast {n r : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ)
    (k : Fin n) (h : r = count k) (x : FiniteKinkPorts.OuterTorus r) :
    CoreFramedTubeBridge.explicitAttachMap s count k (castTorus h x) =
      CoreFramedTubeBridge.explicitAttachMap s (fun _ => r) k x := by
  subst r
  rfl

/-- The entrance is attached along its full closed root torus, point for point. -/
theorem into_rootMark (a : PortIndex Q 0) (n : ℕ) (x : RootTorus (T a)) :
    into Q T a n (rootMark (T a) n x) = rootAttach Q T n a x := by
  let S := tree Q T
  let w := vertex Q T a 0 (rootVertex (T a))
  let h := (kinkCount_vertex Q T a 0 (rootVertex (T a))).symm
  let y := castTorus h x
  apply Subtype.ext
  change nodeEmbedding S 1 w (handleCast h (block _
      (FiniteCorrectedOuterMark.correctedMark ((T a).sign 0 (rootVertex (T a))) x))) =
    nodeBlock S 0 a.1
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
        (fun k => childCount S 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2 y)
  rw [block_outer]
  change nodeEmbedding S 1 w (handleCast h (standardMark _ x)) = _
  rw [cast_standardMark]
  change nodeEmbedding S 1 w (standardMark _ y) = _
  refine (node_trace S 0 w y).trans ?_
  dsimp only [w, S]
  rw [children_root]
  exact congrArg (nodeBlock S 0 a.1)
    (explicitAttachMap_cast (Q.sign 0 a.1)
      (fun k => childCount S 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2 rfl y).symm

/-- The graft's global attaching mark is still the original corrected root mark in block coordinates. -/
theorem rootMark_eq (n : ℕ) (x : RootTorus Q) :
    rootMark (tree Q T) (n+1) (castTorus (rootKinks_eq Q T).symm x) =
      rootBlock Q T n (rootVertex Q)
        (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) := rfl

/-- All positive-depth blocks and all points of each such block lie in the child images. -/
theorem upperPart_eq (n : ℕ) : upperPart (tree Q T) (n+1) = ⋃ a, range (into Q T a n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hd
    obtain ⟨⟨a,w⟩,rfl⟩ := (vertexEquiv Q T d.val).symm.surjective v
    have h : d.val ≤ n := Nat.le_of_lt_succ d.isLt
    obtain ⟨q,rfl⟩ := blockCast_surjective (signature_vertex Q T a d.val w).symm p
    exact mem_iUnion.mpr ⟨a, blockIn (T a) n d.val h w q, into_block Q T a n d.val h w q⟩
  · intro hx
    obtain ⟨a,z,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp z.property
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
    have h : d.val ≤ n := Nat.le_of_lt_succ d.isLt
    have hz : z = blockIn (T a) n d.val h v p := Subtype.ext hp.symm
    rw [hz, into_block]
    exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨vertex Q T a d.val v, mem_range_self _⟩⟩

theorem childStagesTarget_holds : childStagesTarget := by
  intro Q T n
  exact ⟨fun a => into Q T a n, fun a => into_embedding Q T a n,
    fun a d hd v p => into_block Q T a n d hd v p, fun a => into_rootMark Q T a n, upperPart_eq Q T n⟩

end Poincare4D.B7GraftSource
