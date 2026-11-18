import B7GraftPasteTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.B7GraftPaste
open B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex rootVertex_unique)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree (isClosedEmbedding_nodeBlock)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)

theorem rootBlock_injective : Function.Injective (rootBlock Q T n (rootVertex Q)) := by
  intro p q h
  exact (isClosedEmbedding_nodeBlock (tree Q T) 0 (rootVertex Q)).injective (congrArg Subtype.val h)

/-- The coordinate transport at a root port yields the literal source attaching point. -/
theorem rootBlock_attach (a : PortIndex Q 0) (x : RootTorus (T a)) :
    rootBlock Q T n (rootVertex Q) (attachInRoot Q T a x) = rootAttach Q T n a x := by
  obtain ⟨v,k⟩ := a
  have h := rootVertex_unique Q v
  subst v
  rfl

private theorem source_root_child_overlap (a : PortIndex Q 0) :
    range (rootBlock Q T n (rootVertex Q)) ∩ range (into Q T a n) =
      range (rootAttach Q T n a) := by
  have h := congrArg (fun v => range (rootBlock Q T n v)) (rootVertex_unique Q a.1)
  rw [← h]
  exact rootBlock_inter_child Q T a n

/-- Source equality of a root point and a child point is exactly their equality in the host. -/
theorem root_child_eq_iff {m : ℕ} (R : C(RootBlock Q, Stage Q (m+1)))
    (a : PortIndex Q 0) (J : C(Stage (T a) n, Stage Q (m+1)))
    (hR : IsEmbedding R) (hJ : IsEmbedding J)
    (hOverlap : range R ∩ range J = range (fun x : RootTorus (T a) => J (rootMark (T a) n x)))
    (hAttach : ∀ x, R (attachInRoot Q T a x) = J (rootMark (T a) n x))
    (p : RootBlock Q) (y : Stage (T a) n) :
    rootBlock Q T n (rootVertex Q) p = into Q T a n y ↔ R p = J y := by
  constructor
  · intro h
    have hmem : rootBlock Q T n (rootVertex Q) p ∈
        range (rootBlock Q T n (rootVertex Q)) ∩ range (into Q T a n) :=
      ⟨mem_range_self p, ⟨y,h.symm⟩⟩
    rw [source_root_child_overlap] at hmem
    obtain ⟨x,hx⟩ := hmem
    have hp : attachInRoot Q T a x = p :=
      rootBlock_injective Q T n ((rootBlock_attach Q T n a x).trans hx)
    have hy : rootMark (T a) n x = y :=
      (into_embedding Q T a n).injective ((into_rootMark Q T a n x).trans (hx.trans h))
    rw [← hp, ← hy, hAttach]
  · intro h
    have hmem : R p ∈ range R ∩ range J := ⟨mem_range_self p, ⟨y,h.symm⟩⟩
    rw [hOverlap] at hmem
    obtain ⟨x,hx⟩ := hmem
    have hp : attachInRoot Q T a x = p := hR.injective ((hAttach x).trans hx)
    have hy : rootMark (T a) n x = y := hJ.injective (hx.trans h)
    rw [← hp, ← hy, rootBlock_attach, into_rootMark]

/-- Index the original root by `none` and the children by their original root ports. -/
abbrev Piece : Option (PortIndex Q 0) → Type
  | none => RootBlock Q
  | some a => Stage (T a) n

instance pieceTopology (i : Option (PortIndex Q 0)) : TopologicalSpace (Piece Q T n i) := by
  cases i <;> exact inferInstance

def sourcePiece (i : Option (PortIndex Q 0)) : C(Piece Q T n i, Stage (tree Q T) (n+1)) :=
  match i with
  | none => rootBlock Q T n (rootVertex Q)
  | some a => into Q T a n

def hostPiece {m : ℕ} (R : C(RootBlock Q, Stage Q (m+1)))
    (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1)))
    (i : Option (PortIndex Q 0)) : C(Piece Q T n i, Stage Q (m+1)) :=
  match i with
  | none => R
  | some a => J a

theorem sourcePiece_embedding (i : Option (PortIndex Q 0)) :
    IsEmbedding (sourcePiece Q T n i) := by
  cases i with
  | none =>
    exact ((rootBlock Q T n (rootVertex Q)).continuous.isClosedEmbedding
      (rootBlock_injective Q T n)).isEmbedding
  | some a => exact into_embedding Q T a n

theorem sourcePiece_closed (i : Option (PortIndex Q 0)) :
    IsClosed (range (sourcePiece Q T n i)) := by
  cases i with
  | none => exact (isCompact_range (rootBlock Q T n (rootVertex Q)).continuous).isClosed
  | some a => exact (isCompact_range (into Q T a n).continuous).isClosed

theorem sourcePiece_cover : (⋃ i, range (sourcePiece Q T n i)) = univ := by
  apply eq_univ_of_forall
  intro z
  have hz : z ∈ range (rootBlock Q T n (rootVertex Q)) ∪ (⋃ a, range (into Q T a n)) := by
    rw [rootBlock_union_children]
    exact mem_univ z
  rcases hz with hz | hz
  · exact mem_iUnion.mpr ⟨none,hz⟩
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨some a,ha⟩

/-- The piece maps induce precisely the same point identifications on source and host. -/
theorem piece_eq_iff {m : ℕ} (R : C(RootBlock Q, Stage Q (m+1)))
    (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1)))
    (hR : IsEmbedding R) (hJ : ∀ a, IsEmbedding (J a))
    (hDisjoint : Pairwise (fun a b => Disjoint (range (J a)) (range (J b))))
    (hOverlap : ∀ a, range R ∩ range (J a) =
      range (fun x : RootTorus (T a) => J a (rootMark (T a) n x)))
    (hAttach : ∀ a x, R (attachInRoot Q T a x) = J a (rootMark (T a) n x))
    (i j : Option (PortIndex Q 0)) (p : Piece Q T n i) (q : Piece Q T n j) :
    sourcePiece Q T n i p = sourcePiece Q T n j q ↔ hostPiece Q T n R J i p = hostPiece Q T n R J j q := by
  cases i with
  | none =>
    cases j with
    | none => exact (rootBlock_injective Q T n).eq_iff.trans hR.injective.eq_iff.symm
    | some a => exact root_child_eq_iff Q T n R a (J a) hR (hJ a) (hOverlap a) (hAttach a) p q
  | some a =>
    cases j with
    | none =>
      exact eq_comm.trans
        ((root_child_eq_iff Q T n R a (J a) hR (hJ a) (hOverlap a) (hAttach a) q p).trans eq_comm)
    | some b =>
      change into Q T a n p = into Q T b n q ↔ J a p = J b q
      by_cases hab : a = b
      · subst b
        exact (into_embedding Q T a n).injective.eq_iff.trans (hJ a).injective.eq_iff.symm
      · constructor
        · intro h
          exact (disjoint_left.mp (disjoint_child_ranges Q T n hab) (mem_range_self p) ⟨q,h.symm⟩).elim
        · intro h
          exact (disjoint_left.mp (hDisjoint hab) (mem_range_self p) ⟨q,h.symm⟩).elim

end Poincare4D.B7GraftPaste
