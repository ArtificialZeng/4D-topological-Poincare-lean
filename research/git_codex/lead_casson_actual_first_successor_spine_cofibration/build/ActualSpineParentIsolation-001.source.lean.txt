import ActualSpineParentChart

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (physicalBoundary)

variable (T : LevelTree) (v : Vertex T 6)
local notation "W" => BranchVertex T v 1

private def placeParent : C(ParentBlock T v,Branch T v 1) :=
  branchBlock T v (Nat.zero_le 1) ⟨v,rfl⟩

private theorem placeParent_injective : Function.Injective (placeParent T v) := by
  intro p q h
  exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 6 v).injective
    (congrArg (fun x : Branch T v 1 => x.val.val) h)

def firstPhysicalBackbone : C(ParentBackbone T v,Branch T v 1) :=
  (placeParent T v).comp (firstParentBackbone T v)

def firstPhysicalLeg (w : W) : C(I,Branch T v 1) :=
  (placeParent T v).comp (firstParentConnectorLeg T v w)

private def physicalEntries : C(W × I,Branch T v 1) :=
  (placeParent T v).comp (firstParentEntryFamily T v)

private def badAtFoot (w : W) : Set (Branch T v 1) :=
  range (firstChildComplexMap T v) ∪ range (physicalEntries T v) ∪
    ⋃ u : {u : W // u ≠ w}, range (firstPhysicalLeg T v u.val)

private theorem badAtFoot_closed (w : W) : IsClosed (badAtFoot T v w) := by
  apply IsClosed.union
  · exact (isClosedEmbedding_firstChildComplexMap T v).isClosed_range.union
      (isCompact_range (physicalEntries T v).continuous).isClosed
  · exact isClosed_iUnion_of_finite (fun u =>
      (isCompact_range (firstPhysicalLeg T v u.val).continuous).isClosed)

theorem firstPhysicalBackbone_read (x : ParentBackbone T v) :
    firstPhysicalBackbone T v x =
      firstSuccessorComplexMap T v (firstSpineBackbonePoint T v x) := rfl

theorem firstPhysicalLeg_read (w : W) (t : I) :
    firstPhysicalLeg T v w t =
      firstSuccessorComplexMap T v (firstSpineLegPoint T v w t) := rfl

private theorem firstFoot_not_bad (w : W) :
    firstPhysicalBackbone T v (firstBranchFoot T v w) ∉ badAtFoot T v w := by
  let x := firstBranchFoot T v w
  let p : FirstParentTree T v :=
    adjunctionLower (i := firstLegTip T v) (firstCombExit T v)
      (adjunctionLower (i := firstLegTip T v) (firstBranchFoot T v) x)
  rintro ((⟨a,ha⟩ | ⟨⟨u,t⟩,ha⟩) | he)
  · obtain ⟨u,hu,_⟩ := (firstParentTree_eq_child_iff T v p a).mp ha.symm
    have h : firstParentBackbone T v x = firstParentArc T v u 0 :=
      congrArg (firstParentTreeMap T v) hu
    exact firstParentBackbone_ne_arc T v x u 0 h
  · exact firstParentBackbone_ne_arc T v x u t ((placeParent_injective T v ha).symm)
  · obtain ⟨u,⟨t,ht⟩⟩ := mem_iUnion.mp he
    have hm := (firstParentConnectorLeg_eq_backbone_iff T v u.val t x).mp
      (placeParent_injective T v ht)
    exact u.property ((firstBranchFoot_injective T v hm.2).symm)

private theorem firstGraph_pieces (a : FirstSuccessorComplex T v) :
    firstSuccessorComplexMap T v a ∈
      range (firstPhysicalBackbone T v) ∪ range (firstChildComplexMap T v) ∪
        range (physicalEntries T v) ∪ ⋃ u : W, range (firstPhysicalLeg T v u) := by
  induction a using Quot.ind with
  | mk a =>
    rcases a with p | q
    · induction p using Quot.ind with
      | mk p =>
        rcases p with ⟨u,t⟩ | b
        · exact Or.inl (Or.inr ⟨(u,t),rfl⟩)
        · induction b using Quot.ind with
          | mk b =>
            rcases b with ⟨u,t⟩ | p
            · exact Or.inr (mem_iUnion.mpr ⟨u,⟨t,rfl⟩⟩)
            · exact Or.inl (Or.inl (Or.inl ⟨p,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨q,rfl⟩))

/-- At each actual backbone junction there is an open neighborhood in the
original outside chart meeting the physical graph in only the backbone and
its own affine leg. No other parent entry or child piece meets this neighborhood. -/
theorem firstParentFoot_exact_neighborhood (w : W) :
    ∃ U : Set (Branch T v 1), IsOpen U ∧
      firstPhysicalBackbone T v (firstBranchFoot T v w) ∈ U ∧
      U ⊆ range (firstParentOutsideChart T v) ∧
      (∀ y : U, y.val.val ∉ physicalBoundary T 7) ∧
      U ∩ range (firstSuccessorComplexMap T v) =
        U ∩ (range (firstPhysicalBackbone T v) ∪ range (firstPhysicalLeg T v w)) := by
  let U := range (firstParentOutsideChart T v) ∩ (badAtFoot T v w)ᶜ
  have hU : IsOpen U := (firstParentOutsideChart_isOpenEmbedding T v).isOpen_range.inter
    (badAtFoot_closed T v w).isOpen_compl
  obtain ⟨p,_,hp⟩ := firstSpineBackbone_chart_read T v (firstBranchFoot T v w)
  refine ⟨U,hU,⟨⟨p,(firstPhysicalBackbone_read T v _).trans hp |>.symm⟩,
    firstFoot_not_bad T v w⟩,fun _ h => h.1,?_,?_⟩
  · rintro ⟨y,⟨⟨q,rfl⟩,_⟩⟩
    exact firstParentOutsideChart_off_boundary T v q
  · ext y
    constructor
    · rintro ⟨hy,⟨a,rfl⟩⟩
      refine ⟨hy,?_⟩
      rcases firstGraph_pieces T v a with ((h | h) | h) | h
      · exact Or.inl h
      · exact (hy.2 (Or.inl (Or.inl h))).elim
      · exact (hy.2 (Or.inl (Or.inr h))).elim
      · obtain ⟨u,hu⟩ := mem_iUnion.mp h
        by_cases h : u = w
        · exact Or.inr (h ▸ hu)
        · exact (hy.2 (Or.inr (mem_iUnion.mpr ⟨⟨u,h⟩,hu⟩))).elim
    · rintro ⟨hy,(⟨p,rfl⟩ | ⟨t,rfl⟩)⟩
      · exact ⟨hy,⟨firstSpineBackbonePoint T v p,(firstPhysicalBackbone_read T v p).symm⟩⟩
      · exact ⟨hy,⟨firstSpineLegPoint T v w t,(firstPhysicalLeg_read T v w t).symm⟩⟩

end Poincare4D.ActualMitosis
