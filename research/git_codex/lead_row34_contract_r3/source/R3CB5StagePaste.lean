import R3CB5MarkedRead
import R3CB4CoreBoundary

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.Row34R3.B5
open Thm51Rows34 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)

abbrev StagePieces (T : LevelTree) :=
  Stage T 1 ⊕ (Σ v : Vertex T 2, Block (T.sign 2 v))

private def assemblePieces {Q T : LevelTree} (lower : C(Stage T 1,Stage Q 2))
    (upper : ∀ v : Vertex T 2, C(Block (T.sign 2 v),Stage Q 2)) :
    C(StagePieces T,Stage Q 2) :=
  ⟨Sum.elim lower (fun p => upper p.1 p.2),
    continuous_sum_dom.mpr ⟨lower.continuous,continuous_sigma_iff.mpr fun v => (upper v).continuous⟩⟩

def sourcePieces (T : LevelTree) : C(StagePieces T,Stage T 2) :=
  assemblePieces (stageMap T one_le_two) (fun v => blockIn T 2 2 le_rfl v)

theorem sourcePieces_surjective (T : LevelTree) : Surjective (sourcePieces T) := by
  intro x
  obtain ⟨d,hdx⟩ := mem_iUnion.mp x.property
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp hdx
  rcases d with ⟨d,hd⟩
  by_cases he : d = 2
  · subst d
    exact ⟨Sum.inr ⟨v,p⟩,Subtype.ext hp⟩
  · have hsmall : d < 2 := by omega
    let y : Stage T 1 := ⟨x.val,mem_iUnion.mpr ⟨⟨d,hsmall⟩,
      mem_iUnion.mpr ⟨v,⟨p,hp⟩⟩⟩⟩
    exact ⟨Sum.inl y,rfl⟩

private theorem sourcePieces_quotient (T : LevelTree) : IsQuotientMap (sourcePieces T) :=
  (sourcePieces T).continuous.isClosedMap.isQuotientMap (sourcePieces T).continuous
    (sourcePieces_surjective T)

/-- Proposed block maps on the retained two-stage part and on the last
blocks. Two blocks must meet the placed lower part along exactly the old
attaching identifications, with the indicated parametrized seam reads. -/
structure ThirdStagePlacement (Q T : LevelTree) where
  lower : C(Stage T 1,Stage Q 2)
  upper : ∀ v : Vertex T 2, C(Block (T.sign 2 v),Stage Q 2)
  lower_embedding : IsEmbedding lower
  upper_embedding : ∀ v, IsEmbedding (upper v)
  distinct_upper : Pairwise (fun v w => Disjoint (range (upper v)) (range (upper w)))
  seam_eq : ∀ x v p, lower x = upper v p ↔
    stageMap T one_le_two x = blockIn T 2 2 le_rfl v p

namespace ThirdStagePlacement
variable {Q T : LevelTree} (P : ThirdStagePlacement Q T)

private theorem source_upper_injective {v : Vertex T 2} :
    Injective (blockIn T 2 2 le_rfl v) :=
  SmoothStageLead.blockIn_injective T 2 2 le_rfl v

private theorem source_lower_injective : Injective (stageMap T one_le_two) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Stage T 2 => z.val) h)

private theorem source_upper_distinct {v w : Vertex T 2} (h : v ≠ w) :
    Disjoint (range (blockIn T 2 2 le_rfl v)) (range (blockIn T 2 2 le_rfl w)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,he⟩
  exact h (nodeBlock_same_depth_vertex (congrArg Subtype.val he.symm))

private abbrev pieces := assemblePieces P.lower P.upper

private theorem fibers (x y : StagePieces T) :
    sourcePieces T x = sourcePieces T y ↔ P.pieces x = P.pieces y := by
  rcases x with x | ⟨v,p⟩ <;> rcases y with y | ⟨w,q⟩
  · exact source_lower_injective.eq_iff.trans P.lower_embedding.injective.eq_iff.symm
  · exact (P.seam_eq x w q).symm
  · exact eq_comm.trans ((P.seam_eq y v p).symm.trans eq_comm)
  · by_cases he : v = w
    · subst w
      exact source_upper_injective.eq_iff.trans (P.upper_embedding v).injective.eq_iff.symm
    · constructor
      · intro h
        exact (disjoint_left.mp (source_upper_distinct he) (mem_range_self p) ⟨q,h.symm⟩).elim
      · intro h
        exact (disjoint_left.mp (P.distinct_upper he) (mem_range_self p) ⟨q,h.symm⟩).elim

/-- Paste the actual closed pieces of the canonical source stage. -/
def paste : C(Stage T 2,Stage Q 2) :=
  (sourcePieces_quotient T).lift P.pieces (fun x y => (P.fibers x y).mp)

private theorem paste_read (x : StagePieces T) : P.paste (sourcePieces T x) = P.pieces x :=
  DFunLike.congr_fun ((sourcePieces_quotient T).lift_comp P.pieces
    (fun x y => (P.fibers x y).mp)) x

theorem paste_lower (x : Stage T 1) : P.paste (stageMap T one_le_two x) = P.lower x :=
  P.paste_read (Sum.inl x)

theorem paste_upper (v : Vertex T 2) (p : Block (T.sign 2 v)) :
    P.paste (blockIn T 2 2 le_rfl v p) = P.upper v p :=
  P.paste_read (Sum.inr ⟨v,p⟩)

theorem paste_embedding : IsEmbedding P.paste := by
  apply (P.paste.continuous.isClosedEmbedding ?_).isEmbedding
  intro x y he
  obtain ⟨p,rfl⟩ := sourcePieces_surjective T x
  obtain ⟨q,rfl⟩ := sourcePieces_surjective T y
  rw [P.paste_read,P.paste_read] at he
  exact (P.fibers p q).mpr he

theorem paste_range :
    range P.paste = range P.lower ∪ ⋃ v, range (P.upper v) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨p,rfl⟩ := sourcePieces_surjective T y
    rw [P.paste_read]
    rcases p with z | ⟨v,z⟩
    · exact Or.inl (mem_range_self z)
    · exact Or.inr (mem_iUnion.mpr ⟨v,mem_range_self z⟩)
  · rintro (⟨y,rfl⟩ | h)
    · exact ⟨_,P.paste_lower y⟩
    · obtain ⟨v,z,rfl⟩ := mem_iUnion.mp h
      exact ⟨_,P.paste_upper v z⟩

/-- The actual corrected stage gives a model of the exact seam conditions
and exercises the paste on its genuine, completely occupied pieces. -/
def canonical (T : LevelTree) : ThirdStagePlacement T T where
  lower := stageMap T one_le_two
  upper v := blockIn T 2 2 le_rfl v
  lower_embedding := ((stageMap T one_le_two).continuous.isClosedEmbedding
    source_lower_injective).isEmbedding
  upper_embedding v := ((blockIn T 2 2 le_rfl v).continuous.isClosedEmbedding
    source_upper_injective).isEmbedding
  distinct_upper := fun _ _ => source_upper_distinct
  seam_eq _ _ _ := Iff.rfl

theorem canonical_paste (T : LevelTree) : (canonical T).paste = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨p,rfl⟩ := sourcePieces_surjective T x
  exact (canonical T).paste_read p

/-- Impose the actual root mark and the complete physical-boundary read on
the pasted map to obtain an internal tower. The requirements are pointwise
on the chosen lower-stage placement and on the union of its block images. -/
def toInternal (hK : CoreCassonTarget.rootKinks T = CoreCassonTarget.rootKinks Q)
    (hRoot : ∀ a : RootTorus T, P.lower (rootMark T 1 a) = rootMark Q 2 (castTorus hK a))
    (hBound : (range P.lower ∪ ⋃ v, range (P.upper v)) ∩ physicalBoundary Q 2 =
      range (rootMark Q 2)) : InternalTower Q 2 T 2 where
  into := P.paste
  embedding := P.paste_embedding
  rootKinks_eq := hK
  root_eq a := (P.paste_lower (rootMark T 1 a)).trans (hRoot a)
  boundary_meet := P.paste_range ▸ hBound

end ThirdStagePlacement
/-- A B5 marked neighborhood follows from the blockwise embedding and its
exact root, boundary and spine reads. The common model is the signed
crossing tree with its positive third-stage counts. -/
def markedNeighbourhood_from_pieces {Q : LevelTree} (G : GeometricTower Q 2)
    (hpin : BlockPin G) {E : Row3Geometry Q} (M : MovedCores E)
    (hpos : ∀ a, 0 < (M.crossings a).count)
    (P : ThirdStagePlacement Q (movedCrossingTree M))
    (hK : CoreCassonTarget.rootKinks (movedCrossingTree M) = CoreCassonTarget.rootKinks Q)
    (hRoot : ∀ a : RootTorus (movedCrossingTree M),
      P.lower (rootMark (movedCrossingTree M) 1 a) = rootMark Q 2 (castTorus hK a))
    (hBound : (range P.lower ∪ ⋃ v, range (P.upper v)) ∩ physicalBoundary Q 2 =
      range (rootMark Q 2))
    (hLower : ∀ (j : ℕ) (hj : j ≤ 1),
      P.paste '' lowerSpine (SpinesR3Assembly.finiteSpines (movedCrossingTree M) 2) ⟨j,by omega⟩ =
        lowerSpine G.spines ⟨j,by omega⟩)
    (hPorts : ∀ a, P.paste '' extendedCoreSet (movedCrossingTree M) a =
      Subtype.val '' range (M.core a)) : B5MarkedNeighbourhood G M :=
  markedNeighbourhood_of_crossingTree G M hpos (P.toInternal hK hRoot hBound)
    hLower hPorts hpin

end Poincare4D.Row34R3.B5
