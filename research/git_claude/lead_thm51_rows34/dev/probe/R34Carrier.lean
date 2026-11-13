import PlacementSuppliersR3
import FiniteSpinesInstances

/-!
# LEAD-CL-THM51-R34, module 1: the corrected carrier for rows 3 and 4

Everything here lives on the revision-3 corrected carrier `PlacementContractR3.Stage T m`, the finite
union of the literal `nodeBlock` images, with the revision-3 `Spines` and `lowerSpine`.

* `carriedSpines T m` : the accepted block cylinders (`BlockSpineInstances.blockSpine`) and the accepted
  generator edges, as a revision-3 `Spines`.  PROVISIONAL: this is the row-2 wrapper (it repeats the
  reviewer's probe 006 of LEAD-CX-REVIEW-PLACEMENT-R3).  When the official row-2 wrapper lands, this
  definition is to be replaced by it; nothing below uses more than `block = blockSpine` and `edge_eq`.
* `Spines.restrict` : the same spines seen in a lower finite stage.
* `SpineComplement D j` : the complement `T_{m+1} − C_{1..j+1}` of the corrected low spine in the
  whole finite stage.  Row 3 is `m = 2`, `j = 1`.
* `spineInclusion`, `complementStageMap` : the two literal inclusions of complements.

No statement here is deep; all are proved.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3

/-- Only the generators at normal ZERO of the explicit and the original tubes coincide. -/
theorem generator_eq_old (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    PlacementContractR3.generatorCircle T d a = PlacementContract.generatorCircle T d a := by
  ext z
  change ExplicitFiniteGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (ExplicitFiniteGeneratorTubes.radius (T.sign d a.1) a.2)
      (ExplicitFiniteGeneratorTubes.radius_pos (T.sign d a.1) a.2) (z,GlobalPlumbingCore.normalZero)) =
    FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (FiniteKinkGeneratorTubes.radius (T.sign d a.1) a.2)
      (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2) (z,GlobalPlumbingCore.normalZero))
  rw [FiniteOuterCoordinates.torusCoordinates_core,FiniteOuterCoordinates.torusCoordinates_core]
  change ExplicitFiniteGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z) =
    FiniteKinkGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z)
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]

/-- PROVISIONAL row-2 wrapper: the accepted cylinders and edges as revision-3 spines. -/
def carriedSpines (T : LevelTree) (m : ℕ) : Spines T m :=
  spinesOfEdges T m (FiniteSpinesAssembly.finiteSpines T m).edge (by
    intro d a z
    rw [generator_eq_old]
    exact (FiniteSpinesAssembly.finiteSpines T m).edge_eq d a z)

theorem carriedSpines_block (T : LevelTree) (m : ℕ) (d : Fin (m+1)) (v : Vertex T d.val) :
    (carriedSpines T m).block d v = BlockSpineInstances.blockSpine (T.sign d.val v) := rfl

/-- The same spines in a lower finite stage. -/
def restrictSpines {T : LevelTree} {n m : ℕ} (h : n ≤ m) (D : Spines T m) : Spines T n where
  block d v := D.block ⟨d.val,by omega⟩ v
  edge d a := D.edge ⟨d.val,by omega⟩ a
  edge_eq d a z := D.edge_eq ⟨d.val,by omega⟩ a z

theorem restrict_carried (T : LevelTree) {n m : ℕ} (h : n ≤ m) :
    restrictSpines h (carriedSpines T m) = carriedSpines T n := rfl

theorem stageMap_blockIn (T : LevelTree) {n m : ℕ} (h : n ≤ m) (d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (p : Block (T.sign d v)) :
    stageMap T h (blockIn T n d hd v p) = blockIn T m d (hd.trans h) v p := rfl

theorem stageMap_injective (T : LevelTree) {n m : ℕ} (h : n ≤ m) :
    Function.Injective (stageMap T h) := Set.inclusion_injective (stageSet_mono T h)

/-- The low spine is the SAME set at every finite stage. -/
theorem stageMap_lowerSpine {T : LevelTree} {n m : ℕ} (h : n ≤ m) (D : Spines T m) (j : Fin (n+1)) :
    stageMap T h '' lowerSpine (restrictSpines h D) j = lowerSpine D ⟨j.val,by omega⟩ := by
  unfold lowerSpine
  simp only [image_union,image_iUnion,← range_comp]
  rfl

theorem stageMap_mem_lowerSpine {T : LevelTree} {n m : ℕ} (h : n ≤ m) (D : Spines T m)
    (j : Fin (n+1)) (x : Stage T n) :
    stageMap T h x ∈ lowerSpine D ⟨j.val,by omega⟩ ↔ x ∈ lowerSpine (restrictSpines h D) j := by
  rw [← stageMap_lowerSpine h D j]
  exact (stageMap_injective T h).mem_set_image

/-- More levels give a larger low spine. -/
theorem lowerSpine_mono {T : LevelTree} {m : ℕ} (D : Spines T m) {j k : Fin (m+1)} (h : j ≤ k) :
    lowerSpine D j ⊆ lowerSpine D k := by
  have hjk : j.val ≤ k.val := h
  rintro x (hx | hx)
  · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    exact Or.inl (mem_iUnion.mpr ⟨⟨d.val,by omega⟩,hx⟩)
  · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨d.val,by omega⟩,hx⟩)

/-- `T_{m+1} − C_{1..j+1}`: the complement of the corrected low spine in the whole finite stage. -/
abbrev SpineComplement {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1)) :=
  ↥(lowerSpine D j)ᶜ

/-- The literal inclusion `T − C_{1..k+1} → T − C_{1..j+1}` for `j ≤ k`. -/
def spineInclusion {T : LevelTree} {m : ℕ} (D : Spines T m) {j k : Fin (m+1)} (h : j ≤ k) :
    C(SpineComplement D k,SpineComplement D j) :=
  ⟨fun x => ⟨x.val,fun hx => x.property (lowerSpine_mono D h hx)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The literal inclusion of complements along a stage inclusion. -/
def complementStageMap {T : LevelTree} {n m : ℕ} (h : n ≤ m) (D : Spines T m) (j : Fin (n+1)) :
    C(SpineComplement (restrictSpines h D) j,SpineComplement D ⟨j.val,by omega⟩) :=
  ⟨fun x => ⟨stageMap T h x.val,fun hx => x.property ((stageMap_mem_lowerSpine h D j x.val).mp hx)⟩,
    ((stageMap T h).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem blockIn_injective (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    Function.Injective (blockIn T m d hd v) := by
  intro p q hpq
  exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T d v).injective
    (congrArg Subtype.val hpq)

/-- The core of the node `(d,v)` in the finite stage. -/
def coreIn (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Set (Stage T m) :=
  range ((blockIn T m d hd v).comp (FiniteKinkCore.coreDisk (T.sign d v)))

theorem coreIn_subset_lowerSpine {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1))
    (d : ℕ) (hd : d ≤ j.val) (v : Vertex T d) :
    coreIn T m d (hd.trans (Nat.le_of_lt_succ j.isLt)) v ⊆ lowerSpine D j :=
  fun _ hx => Or.inl (mem_iUnion.mpr ⟨⟨d,by omega⟩,mem_iUnion.mpr ⟨v,hx⟩⟩)

end Poincare4D.Thm51Rows34
