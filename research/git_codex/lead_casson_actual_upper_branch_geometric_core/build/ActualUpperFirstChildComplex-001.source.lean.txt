import ActualUpperFirstPhysical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph (PinchedInterval)
open FiniteKinkParentReplacement (inclusion)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstGraphFamily :=
  Σ w : BranchVertex T v 1, PinchedInterval (FirstCount T v w)

def collarArcFoot (w : BranchVertex T v 1) : BranchVertex T v 1 × I := (w,0)

def innerGraphTip : C(BranchVertex T v 1,FirstGraphFamily T v) :=
  ⟨fun w => ⟨w,axisGraphEndpoint (FirstSign T v w)⟩, continuous_of_discreteTopology⟩

/-- Each original child graph with its one physical collar edge. -/
abbrev FirstChildComplex :=
  AdjunctionSpace (collarArcFoot T v) (innerGraphTip T v)

private def childComplexRep : (BranchVertex T v 1 × I) ⊕ FirstGraphFamily T v → Branch T v 1 :=
  Sum.elim (firstCollarArcFamily T v) (firstInnerGraphs T v)

private theorem childComplexRep_rel (x y : (BranchVertex T v 1 × I) ⊕ FirstGraphFamily T v)
    (h : adjunctionRel (collarArcFoot T v) (innerGraphTip T v) x y) :
    childComplexRep T v x = childComplexRep T v y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact firstCollarArc_zero T v a
  · exact (firstCollarArc_zero T v a).symm

instance : CompactSpace (FirstChildComplex T v) :=
  (isQuotientMap_adjunctionMk (collarArcFoot T v) (innerGraphTip T v)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

/-- Closed embedding of the actual child-side finite one-complex in the first branch successor. -/
def firstChildComplexMap : C(FirstChildComplex T v,Branch T v 1) :=
  ⟨Quot.lift (childComplexRep T v) (childComplexRep_rel T v),
    continuous_adjunction_lift _ _ _ ((firstCollarArcFamily T v).continuous.sumElim
      (firstInnerGraphs T v).continuous)⟩

private theorem childComplex_cross (a : BranchVertex T v 1 × I) (b : FirstGraphFamily T v)
    (h : firstCollarArcFamily T v a = firstInnerGraphs T v b) :
    adjunctionCell (collarArcFoot T v) (innerGraphTip T v) a =
      adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v) b := by
  rcases a with ⟨w,t⟩
  obtain ⟨ht,hb⟩ := (firstCollarArc_eq_innerChild_iff T v w t
    ⟨b.1,inclusion (FirstSign T v b.1) b.2⟩).mp h
  subst t
  have hgraph : b = innerGraphTip T v w := by
    apply (isClosedEmbedding_firstInnerGraphs T v).injective
    exact congrArg (firstInnerChild T v) hb
  rw [hgraph]
  exact adjunction_coherence (collarArcFoot T v) (innerGraphTip T v) w

theorem isClosedEmbedding_firstChildComplexMap : IsClosedEmbedding (firstChildComplexMap T v) := by
  apply (firstChildComplexMap T v).continuous.isClosedEmbedding
  intro a b h
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b =>
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg (adjunctionCell (collarArcFoot T v) (innerGraphTip T v))
          ((isClosedEmbedding_firstCollarArcFamily T v).injective h)
      · exact childComplex_cross T v a b h
      · exact (childComplex_cross T v b a h.symm).symm
      · exact congrArg (adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v))
          ((isClosedEmbedding_firstInnerGraphs T v).injective h)

theorem firstChildComplexMap_arc (w : BranchVertex T v 1) (t : I) :
    firstChildComplexMap T v (adjunctionCell (collarArcFoot T v) (innerGraphTip T v) (w,t)) =
      firstCollarArc T v w t := rfl

theorem firstChildComplexMap_graph (p : FirstGraphFamily T v) :
    firstChildComplexMap T v (adjunctionLower (i := collarArcFoot T v) (innerGraphTip T v) p) =
      firstInnerGraphs T v p := rfl

end Poincare4D.ActualMitosis
