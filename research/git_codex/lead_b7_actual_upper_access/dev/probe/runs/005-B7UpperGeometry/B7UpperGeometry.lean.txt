import B7UpperAccessTarget
import BlockFlatPieces
import Poincare4D.FiniteKinkAttachmentPaths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
namespace Poincare4D.B7UpperAccess

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage blockIn lowerSpine rootMark stageSet)
open Row4Design (branchSet rootPortOf theorem42ChildReembeddings)
open Thm51Rows34 (upperPart castTorus)
open Thm51Rows34.R2 (upperInclusion)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding isClosedEmbedding_nodeBlock
  node_trace block_outer)
open FiniteKinkAttachmentPaths (markingPoint)
open SmoothStageLead.SeamCompression (compressMark)

variable {Q : LevelTree}

theorem upper_eq_union (Q : LevelTree) : upperPart Q 3 = ⋃ a, oldPiece Q a := by
  ext x
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := mem_iUnion.mp hx
    obtain ⟨v, hv⟩ := mem_iUnion.mp hd
    exact mem_iUnion.mpr ⟨rootPortOf Q d.val v,
      mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨rfl, hv⟩⟩⟩⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨d, hd⟩ := mem_iUnion.mp ha
    obtain ⟨v, hv⟩ := mem_iUnion.mp hd
    obtain ⟨_, h⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨v, h⟩⟩

theorem newPiece_subset (I : Input Q) (a : PortIndex Q 0) :
    newPiece I a ⊆ oldPiece Q a :=
  ((B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt).child a).range_subset

theorem newUpper_subset (I : Input Q) : newUpper I ⊆ upperPart Q 3 := by
  rw [upper_eq_union]
  exact iUnion_mono (newPiece_subset I)

theorem joint_mem_oldPiece (Q : LevelTree) (a : PortIndex Q 0) :
    joint Q a ∈ oldPiece Q a := by
  change joint Q a ∈ branchSet Q 2 a
  rw [← B7A.into_range Q a 2]
  let e := B7A.branchRootKinks_eq Q a
  refine ⟨rootMark (B7A.tree Q a) 2 (castTorus e.symm (jointParameter Q a)), ?_⟩
  rw [B7A.into_rootMark_eq, Row4Design.castTorus_symm e]
  rfl

theorem compressMark_jointParameter (I : Input Q) (a : PortIndex Q 0) :
    compressMark (I.lam a) (I.hpos a) (I.hlt a) (jointParameter Q a) = jointParameter Q a := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change I.lam a • (0 : ℂ) = 0
  exact smul_zero _

theorem joint_mem_newPiece (I : Input Q) (a : PortIndex Q 0) :
    joint Q a ∈ newPiece I a := by
  let D := theorem42ChildReembeddings I.h41 I.G I.pin
  let F := B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt
  let e := (D.J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)
  change joint Q a ∈ range (F.child a).map
  refine ⟨rootMark (D.J a).tree 2 (castTorus e.symm (jointParameter Q a)), ?_⟩
  rw [(F.child a).root_eq, Row4Design.castTorus_symm e, compressMark_jointParameter I a]
  rfl

theorem rootSpine_eq (I : Input Q) : lowerSpine I.G.spines 0 =
    B7A.coreRange Q 3 0 (Nat.zero_le _) (rootVertex Q) := by
  rw [B7A.lowerSpine_model _ I.pin]
  unfold B7A.modelSpine
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      change Fin 1 at d
      have he : d = (0 : Fin 1) := Subsingleton.elim _ _
      subst d
      obtain ⟨v, hv⟩ := mem_iUnion.mp hd
      change x ∈ B7A.coreRange Q 3 0 (Nat.zero_le _) v at hv
      rwa [rootVertex_unique Q v] at hv
    · obtain ⟨d, _⟩ := mem_iUnion.mp hx
      exact Fin.elim0 d
  · intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, hx⟩⟩)

theorem rootBlock_mem_spine_iff (I : Input Q) (v : Vertex Q 0)
    (z : FiniteKinkPlumbing.Space (Q.sign 0 v)) :
    blockIn Q 3 0 (Nat.zero_le _) v z ∈ lowerSpine I.G.spines 0 ↔
      z ∈ FiniteKinkRetraction.coreSet (Q.sign 0 v) := by
  have hv := rootVertex_unique Q v
  subst v
  rw [rootSpine_eq I, ← FiniteKinkRetraction.range_coreDisk]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (isClosedEmbedding_nodeBlock Q 0 _).injective (congrArg Subtype.val hp)⟩
  · rintro ⟨p, rfl⟩
    exact mem_range_self p

theorem oldPiece_off (I : Input Q) (a : PortIndex Q 0) :
    oldPiece Q a ⊆ (lowerSpine I.G.spines 0)ᶜ := by
  change branchSet Q 2 a ⊆ _
  rw [← B7A.into_range Q a 2, rootSpine_eq I]
  rintro x ⟨y, rfl⟩ hx
  let w := (Q.children 0).symm a
  have hcore : B7A.into Q a 2 y ∈ B7A.coreRange Q 3 0 (Nat.zero_le _) (Q.children 0 w).1 := by
    rw [rootVertex_unique Q (Q.children 0 w).1]
    exact hx
  obtain ⟨p, hp⟩ := hcore
  have hv := congrArg Subtype.val hp
  change nodeBlock Q 0 (Q.children 0 w).1 (FiniteKinkCore.coreDisk _ p) =
    (B7A.into Q a 2 y).val at hv
  apply B7A.root_core_not_region Q w ⟨_, mem_range_self p⟩
  rw [hv]
  exact B7A.into_mem_region Q a 2 y

theorem oldUpper_off (I : Input Q) : upperPart Q 3 ⊆ (lowerSpine I.G.spines 0)ᶜ := by
  rw [upper_eq_union]
  exact iUnion_subset (oldPiece_off I)

theorem newUpper_off (I : Input Q) : newUpper I ⊆ (lowerSpine I.G.spines 0)ᶜ :=
  (newUpper_subset I).trans (oldUpper_off I)

theorem rootBase_off (I : Input Q) : rootBase Q ∈ (lowerSpine I.G.spines 0)ᶜ := by
  change blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q)
    (FiniteKinkPlumbing.outsideInclusion (Q.sign 0 (rootVertex Q))
      (ThreeStageMeridian.meridianOutside _ Thm51Rows34.one)) ∉ lowerSpine I.G.spines 0
  rw [rootBlock_mem_spine_iff I, ActualLowSpinePi1Proof.outside_core_iff]
  norm_num [ThreeStageMeridian.meridianOutside, Thm51Rows34.one, ThreeStageMeridian.meridianRadius]

theorem sharedWhisker (I : Input Q) (a : PortIndex Q 0) :
    Nonempty (Path (⟨rootBase Q, rootBase_off I⟩ : X I)
      ⟨joint Q a, oldPiece_off I a (joint_mem_oldPiece Q a)⟩) := by
  have hbase := rootBase_off I
  have hgoal := oldPiece_off I a (joint_mem_oldPiece Q a)
  have hr := rootVertex_unique Q a.1
  let start := FiniteKinkPlumbing.outsideInclusion (Q.sign 0 a.1)
    (ThreeStageMeridian.meridianOutside _ Thm51Rows34.one)
  have hstart : blockIn Q 3 0 (Nat.zero_le _) a.1 start = rootBase Q := by
    dsimp [start, rootBase, Thm51Rows34.linkingCircle]
    exact congrArg (fun v : Vertex Q 0 => blockIn Q 3 0 (Nat.zero_le _) v
      (FiniteKinkPlumbing.outsideInclusion (Q.sign 0 v)
        (ThreeStageMeridian.meridianOutside _ Thm51Rows34.one))) hr
  have hs : start ∉ FiniteKinkRetraction.coreSet (Q.sign 0 a.1) :=
    fun h => hbase (hstart ▸ (rootBlock_mem_spine_iff I a.1 start).mpr h)
  have hg : jointBlock Q a ∉ FiniteKinkRetraction.coreSet (Q.sign 0 a.1) :=
    fun h => hgoal ((rootBlock_mem_spine_iff I a.1 (jointBlock Q a)).mpr h)
  obtain ⟨p, hp, _⟩ := ActualLowSpinePi1Proof.block_path_pushoff (Q.sign 0 a.1) hs hg
    (PathConnectedSpace.somePath start (jointBlock Q a))
  let f := blockIn Q 3 0 (Nat.zero_le _) a.1
  exact ⟨{
    toFun t := ⟨f (p t), fun h => hp t ((rootBlock_mem_spine_iff I a.1 (p t)).mp h)⟩
    continuous_toFun := (f.continuous.comp p.continuous).subtype_mk _
    source' := Subtype.ext (show f (p 0) = rootBase Q by rw [p.source]; exact hstart)
    target' := Subtype.ext (show f (p 1) = joint Q a by rw [p.target]; rfl) }⟩

end Poincare4D.B7UpperAccess
