import B7UpperAccessTarget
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
open PlacementContractR3 (Stage Handle stageSet)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding node_trace block_outer)

theorem isPathConnected_stageSet (T : LevelTree) (m : ℕ) : IsPathConnected (stageSet T m) := by
  let b := nodeBlock T 0 (rootVertex T) (FiniteKinkFundamentalGroup.actualBasepoint _)
  have containsBlock (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
      range (nodeBlock T d v) ⊆ stageSet T m :=
    fun _ hx => mem_iUnion.mpr ⟨⟨d, by omega⟩, mem_iUnion.mpr ⟨v, hx⟩⟩
  have hb : b ∈ stageSet T m := containsBlock 0 (Nat.zero_le _) _ (mem_range_self _)
  have joinBlock (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
      (p : FiniteKinkPlumbing.Space (T.sign d v)) : JoinedIn (stageSet T m) b (nodeBlock T d v p) := by
    induction d with
    | zero =>
        have hv := rootVertex_unique T v
        subst v
        exact ((isPathConnected_range (nodeBlock T 0 (rootVertex T)).continuous).joinedIn
          b (mem_range_self _) _ (mem_range_self p)).mono (containsBlock 0 hd _)
    | succ d ih =>
        let a := FiniteKinkAttachmentPaths.markingPoint (T.kinkCount (d + 1) v)
        let z := FiniteCorrectedOuterMark.correctedMark (T.sign (d + 1) v) a
        let w := (T.children d v).1
        let z' := CoreFramedTubeBridge.explicitAttachMap (T.sign d w)
          (fun _ => T.kinkCount (d + 1) v) (T.children d v).2 a
        have glue : nodeBlock T (d + 1) v z = nodeBlock T d w z' := by
          change nodeEmbedding T (d + 1) v
            (CassonDesignRealization.ArbitraryTree.block (T.sign (d + 1) v) z) = _
          dsimp only [z]
          rw [block_outer]
          exact node_trace T d v a
        have fromMark := ((isPathConnected_range (nodeBlock T (d + 1) v).continuous).joinedIn
          (nodeBlock T (d + 1) v z) (mem_range_self z) _ (mem_range_self p)).mono
            (containsBlock (d + 1) hd v)
        rw [glue] at fromMark
        exact (ih (by omega) w z').trans fromMark
  refine ⟨b, hb, ?_⟩
  intro y hy
  obtain ⟨d, hd⟩ := mem_iUnion.mp hy
  obtain ⟨v, p, rfl⟩ := mem_iUnion.mp hd
  exact joinBlock d.val (by omega) v p

theorem stage_pathConnected (T : LevelTree) (m : ℕ) : PathConnectedSpace (Stage T m) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_stageSet T m)

variable {Q : LevelTree}

/-- A piece of a finite disjoint closed cover is clopen in the covered carrier. -/
theorem piece_isClopen {A : Set (Stage Q 3)} {P : PortIndex Q 0 → Set (Stage Q 3)}
    (cover : A = ⋃ a, P a) (closed : ∀ a, IsClosed (P a))
    (disjoint : Pairwise (fun a b => Disjoint (P a) (P b))) (a : PortIndex Q 0) :
    IsClopen (Subtype.val ⁻¹' P a : Set ↥A) := by
  classical
  have hc : IsClosed (Subtype.val ⁻¹' P a : Set ↥A) :=
    (closed a).preimage continuous_subtype_val
  have hother : (Subtype.val ⁻¹' P a : Set ↥A)ᶜ =
      ⋃ b : {b : PortIndex Q 0 // b ≠ a}, (Subtype.val ⁻¹' P b.val : Set ↥A) := by
    ext x
    constructor
    · intro hx
      have hxA : x.val ∈ ⋃ b, P b := cover ▸ x.property
      obtain ⟨b, hb⟩ := mem_iUnion.mp hxA
      have hba : b ≠ a := by
        intro h
        subst b
        exact hx hb
      exact mem_iUnion.mpr ⟨⟨b, hba⟩, hb⟩
    · intro hx ha
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (disjoint b.property) hb ha
  have ho : IsClosed (Subtype.val ⁻¹' P a : Set ↥A)ᶜ := by
    rw [hother]
    exact isClosed_iUnion_of_finite (fun b => (closed b.val).preimage continuous_subtype_val)
  exact ⟨hc, isClosed_compl_iff.mp ho⟩

/-- Label by the unique containing port piece. The coverage witness is chosen at
each point, so an empty port index needs no default label. -/
def portAccessOfPieces {A : Set (Stage Q 3)} {P : PortIndex Q 0 → Set (Stage Q 3)}
    (cover : A = ⋃ a, P a) (closed : ∀ a, IsClosed (P a))
    (disjoint : Pairwise (fun a b => Disjoint (P a) (P b)))
    (connected : ∀ a, IsPathConnected (P a)) (joint_mem : ∀ a, joint Q a ∈ P a) :
    PortAccess A P := by
  classical
  have contained (a : PortIndex Q 0) : P a ⊆ A := by
    rw [cover]
    exact subset_iUnion P a
  have hasLabel (x : ↥A) : ∃ a, x.val ∈ P a := by
    have hx : x.val ∈ ⋃ a, P a := cover ▸ x.property
    exact mem_iUnion.mp hx
  let label (x : ↥A) : PortIndex Q 0 := (hasLabel x).choose
  have memLabel (x : ↥A) : x.val ∈ P (label x) := (hasLabel x).choose_spec
  have unique (x : ↥A) (a : PortIndex Q 0) (hx : x.val ∈ P a) : label x = a := by
    by_contra h
    exact Set.disjoint_left.mp (disjoint h) (memLabel x) hx
  let anchor (a : PortIndex Q 0) : ↥A := ⟨joint Q a, contained a (joint_mem a)⟩
  refine ⟨label, memLabel, anchor, fun _ => rfl, fun a => unique _ _ (joint_mem a), ?_, ?_⟩
  · intro x
    let a := label x
    have join := (connected a).joinedIn _ (joint_mem a) _ (memLabel x)
    exact (join.joined_subtype.map
      (f := Set.inclusion (contained a)) (continuous_subtype_val.subtype_mk _)).somePath
  · intro x y h
    obtain ⟨p⟩ := h
    let F : Set ↥A := Subtype.val ⁻¹' P (label x)
    have hF : IsClopen F := piece_isClopen cover closed disjoint (label x)
    have hx : x ∈ range p ∩ F := ⟨⟨0, p.source⟩, memLabel x⟩
    let hinterval : PathConnectedSpace ↥unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    have hsub : range p ⊆ F :=
      (isPreconnected_range p.continuous).subset_left_of_subset_union
        hF.isOpen hF.isClosed.isOpen_compl disjoint_compl_right
        (by rw [union_compl_self]; exact subset_univ _) ⟨x, hx⟩
    exact (unique y (label x) (hsub ⟨1, p.target⟩)).symm

end Poincare4D.B7UpperAccess
