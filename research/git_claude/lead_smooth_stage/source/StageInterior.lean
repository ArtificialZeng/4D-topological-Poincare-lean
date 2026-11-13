import SpinesR3Target
import SpinesR3Instances
import PlacementSanityR3
import Poincare4D.FiniteOrientationTransitions

/-!
# LEAD-CL-SMOOTH-STAGE, supplier: block interiors inside the corrected Stage

Topology only.  For every block `(d, v)` with `d ≤ m`, the non-boundary points of the block form an OPEN subset of
`Stage T m`, the block map restricted to them is an open embedding, distinct blocks have disjoint interior images,
and no interior image meets `blockBoundary` (hence none meets `physicalBoundary`).  The proof uses only the original
generated edge relation (`evaluation_eq_iff_generated`): both ends of every edge are block-boundary points.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (BlockSum Index Edge Generated blockPoint evaluation evaluation_eq_iff_generated)
open PlacementContractR3 (Stage stageSet blockIn Block physicalBoundary blockBoundary openSeams)
open ThreeStageSmoothAtlas (blockInterior blockSrc blockMap blockFamily)

/-- A point of the disjoint block sum that is a boundary point of its own block. -/
def BdPoint (T : LevelTree) (x : BlockSum T) : Prop :=
  x.2 ∈ FiniteKinkBoundary.boundarySet (T.sign x.1.1 x.1.2)

theorem correctedMark_mem_boundary {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.OuterTorus n) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ FiniteKinkBoundary.boundarySet sign := by
  change FiniteKinkPlumbing.outsideInclusion sign
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a)) ∈ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff]
  intro h
  have h1 : ‖((FiniteCorrectedOuterMark.markingTwist sign a).1 : ℂ)‖ < FiniteKinkPorts.outerRadius n := h.1
  have h2 := (FiniteCorrectedOuterMark.markingTwist sign a).1.property
  rw [mem_sphere_zero_iff_norm] at h2
  exact absurd h2 (ne_of_lt h1)

theorem edge_bd {T : LevelTree} {x y : BlockSum T} (h : Edge T x y) : BdPoint T x ∧ BdPoint T y := by
  cases h with
  | seam d w a =>
    exact ⟨CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign d (T.children d w).1)
      (fun _ => T.kinkCount (d + 1) w) (T.children d w).2 a, correctedMark_mem_boundary _ a⟩

theorem generated_eq_of_not_bd {T : LevelTree} {x y : BlockSum T} (h : Generated T x y) :
    (¬ BdPoint T x ∨ ¬ BdPoint T y) → x = y := by
  induction h with
  | rel x y h =>
    intro hh
    rcases hh with hh | hh
    · exact absurd (edge_bd h).1 hh
    · exact absurd (edge_bd h).2 hh
  | refl x => intro _; rfl
  | symm x y _ ih => intro hh; exact (ih hh.symm).symm
  | trans x y z _ _ ih1 ih2 =>
    intro hh
    rcases hh with hx | hz
    · have h1 := ih1 (Or.inl hx)
      subst h1
      exact ih2 (Or.inl hx)
    · have h2 := ih2 (Or.inr hz)
      subst h2
      exact ih1 (Or.inr hz)

/-- A non-boundary point of a block is identified with no other point of the block sum. -/
theorem nodeBlock_eq_of_interior (T : LevelTree) {d e : ℕ} {v : Vertex T d} {w : Vertex T e}
    {p : Block (T.sign d v)} {q : Block (T.sign e w)}
    (hp : p ∉ FiniteKinkBoundary.boundarySet (T.sign d v))
    (h : nodeBlock T d v p = nodeBlock T e w q) :
    (⟨⟨d, v⟩, p⟩ : BlockSum T) = ⟨⟨e, w⟩, q⟩ :=
  generated_eq_of_not_bd ((evaluation_eq_iff_generated T ⟨⟨d, v⟩, p⟩ ⟨⟨e, w⟩, q⟩).mp (Subtype.ext h))
    (Or.inl hp)

variable (T : LevelTree) (m : ℕ)

/-- The image in the Stage of the non-boundary points of the block `(d, v)`. -/
def interiorImage (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Set (Stage T m) :=
  blockIn T m d hd v '' blockInterior (T.sign d v)

/-- The union of all block interiors of the Stage. -/
def interiorRegion : Set (Stage T m) :=
  ⋃ d : Fin (m + 1), ⋃ v : Vertex T d.val, interiorImage T m d.val (by omega) v

theorem blockIn_injective (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Function.Injective (blockIn T m d hd v) :=
  fun _ _ h => (isClosedEmbedding_nodeBlock T d v).injective (congrArg Subtype.val h)

theorem isEmbedding_blockIn (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : IsEmbedding (blockIn T m d hd v) :=
  IsEmbedding.of_comp (blockIn T m d hd v).continuous continuous_subtype_val
    (isClosedEmbedding_nodeBlock T d v).isEmbedding

/-- The closed set of the handle whose complement in the Stage is the interior image of `(d, v)`. -/
def offInterior (d : ℕ) (v : Vertex T d) : Set (RootHandle T) :=
  nodeBlock T d v '' FiniteKinkBoundary.boundarySet (T.sign d v) ∪
    ⋃ e : Fin (m + 1), ⋃ w : Vertex T e.val, ⋃ _ : (⟨e.val, w⟩ : Index T) ≠ ⟨d, v⟩, range (nodeBlock T e.val w)

theorem isClosed_offInterior (d : ℕ) (v : Vertex T d) : IsClosed (offInterior T m d v) := by
  refine IsClosed.union ?_ ?_
  · exact (isClosedEmbedding_nodeBlock T d v).isClosedMap _ (FiniteKinkBoundary.isClosed_boundarySet _)
  · exact isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun w =>
      isClosed_iUnion_of_finite fun _ => (isClosedEmbedding_nodeBlock T e.val w).isClosed_range

theorem interiorImage_eq (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    interiorImage T m d hd v = (Subtype.val ⁻¹' offInterior T m d v)ᶜ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩ hx
    rcases hx with ⟨p', hp', hpp⟩ | hx
    · have : p' = p := (isClosedEmbedding_nodeBlock T d v).injective hpp
      exact hp (this ▸ hp')
    · obtain ⟨e, hx⟩ := mem_iUnion.mp hx
      obtain ⟨w, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hne, q, hq⟩ := mem_iUnion.mp hx
      have hs := nodeBlock_eq_of_interior T hp hq.symm
      exact hne (congrArg Sigma.fst hs).symm
  · intro hx
    obtain ⟨y, hy⟩ := x
    obtain ⟨⟨e, he⟩, hy'⟩ := mem_iUnion.mp hy
    obtain ⟨w, q, rfl⟩ := mem_iUnion.mp hy'
    by_cases hi : (⟨e, w⟩ : Index T) = ⟨d, v⟩
    · cases hi
      exact ⟨q, fun hq => hx (Or.inl (mem_image_of_mem _ hq)), rfl⟩
    · refine absurd ?_ hx
      change nodeBlock T e w q ∈ offInterior T m d v
      refine Or.inr (mem_iUnion.mpr ⟨⟨e, he⟩, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hi, ?_⟩⟩⟩)
      exact ⟨q, rfl⟩

theorem isOpen_interiorImage (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : IsOpen (interiorImage T m d hd v) := by
  rw [interiorImage_eq]
  exact ((isClosed_offInterior T m d v).preimage continuous_subtype_val).isOpen_compl

theorem isOpen_interiorRegion : IsOpen (interiorRegion T m) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interiorImage T m _ _ _

/-- The block map on non-boundary points. -/
def interiorMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (p : blockInterior (T.sign d v)) : Stage T m :=
  blockIn T m d hd v p.val

theorem range_interiorMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    range (interiorMap T m d hd v) = interiorImage T m d hd v := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- **The block map is an open embedding of the block interior into the Stage.** -/
theorem isOpenEmbedding_interiorMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    IsOpenEmbedding (interiorMap T m d hd v) :=
  ⟨(isEmbedding_blockIn T m d hd v).comp IsEmbedding.subtypeVal, by
    rw [range_interiorMap]; exact isOpen_interiorImage T m d hd v⟩

/-- Distinct blocks have disjoint interior images. -/
theorem disjoint_interiorImage {d e : ℕ} (hd : d ≤ m) (he : e ≤ m) (v : Vertex T d) (w : Vertex T e)
    (hne : (⟨d, v⟩ : Index T) ≠ ⟨e, w⟩) :
    Disjoint (interiorImage T m d hd v) (interiorImage T m e he w) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, _, hq⟩
  exact hne (congrArg Sigma.fst (nodeBlock_eq_of_interior T hp (congrArg Subtype.val hq).symm))

/-- No block-interior point is a block-boundary point of the Stage. -/
theorem interiorImage_not_blockBoundary (d : ℕ) (hd : d ≤ m) (v : Vertex T d) {x : Stage T m}
    (hx : x ∈ interiorImage T m d hd v) : x ∉ blockBoundary T m := by
  obtain ⟨p, hp, rfl⟩ := hx
  intro hb
  obtain ⟨⟨e, he⟩, hb⟩ := mem_iUnion.mp hb
  obtain ⟨w, q, hq, hqe⟩ := mem_iUnion.mp hb
  have hs := nodeBlock_eq_of_interior T hp (congrArg Subtype.val hqe).symm
  cases hs
  exact hp hq

theorem interiorImage_not_physicalBoundary (d : ℕ) (hd : d ≤ m) (v : Vertex T d) {x : Stage T m}
    (hx : x ∈ interiorImage T m d hd v) : x ∉ physicalBoundary T m :=
  fun h => interiorImage_not_blockBoundary T m d hd v hx h.1

/-- Every Stage point is a block-interior point or a block-boundary point. -/
theorem interior_or_blockBoundary (x : Stage T m) : x ∈ interiorRegion T m ∨ x ∈ blockBoundary T m := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨⟨e, he⟩, hy'⟩ := mem_iUnion.mp hy
  obtain ⟨w, q, rfl⟩ := mem_iUnion.mp hy'
  by_cases hq : q ∈ FiniteKinkBoundary.boundarySet (T.sign e w)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨e, he⟩, mem_iUnion.mpr ⟨w, q, hq, rfl⟩⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨⟨e, he⟩, mem_iUnion.mpr ⟨w, q, hq, rfl⟩⟩)

/-- The canonical block chart map into the Stage: the literal map of `SmoothStage.block_charts`. -/
def stageBlockMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (p : blockSrc i) : Stage T m :=
  blockIn T m d hd v (blockMap (T.sign d v) i p).val

theorem isOpenEmbedding_stageBlockMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) : IsOpenEmbedding (stageBlockMap T m d hd v i) :=
  (isOpenEmbedding_interiorMap T m d hd v).comp ((blockFamily (T.sign d v)).emb i)

theorem stageBlockMap_mem (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (p : blockSrc i) :
    stageBlockMap T m d hd v i p ∈ interiorImage T m d hd v :=
  ⟨_, (blockMap (T.sign d v) i p).property, rfl⟩

end Poincare4D.SmoothStageLead
