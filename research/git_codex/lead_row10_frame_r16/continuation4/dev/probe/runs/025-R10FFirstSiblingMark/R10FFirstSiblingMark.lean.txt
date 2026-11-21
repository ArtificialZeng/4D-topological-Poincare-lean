import R10FForkFamilies
import R10FSourceFromPlacements

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 PlacementContractR4
open JointAssociation (unary)
open JointAssociationR4 (finiteInKR4)
open FiniteCorrectedOuterMark (isClosedEmbedding_correctedMark)
open CassonDesignRealization.ArbitraryTree (isClosedEmbedding_nodeBlock)

theorem rootMark_embedding (T : LevelTree) (m : ℕ) : IsEmbedding (rootMark T m) := by
  apply IsEmbedding.of_comp (rootMark T m).continuous continuous_subtype_val
  exact (isClosedEmbedding_nodeBlock T 0 (rootVertex T)).isEmbedding.comp
    (isClosedEmbedding_correctedMark (T.sign 0 (rootVertex T))).isEmbedding

theorem canonical_closedAttaching_embedding {T : LevelTree} (D : SBDefiningData T)
    (hD : R10F.DefinesActual D) : IsEmbedding D.closedAttaching := by
  change D = ActualStableStage.definingData T D.infinite at hD
  have hm : D.closedAttaching = finiteInKR4 D 5 ∘ rootMark T 5 :=
    funext (fun a => (congrArg D.q (D.finite_root 5 a)).symm)
  have he : IsEmbedding (finiteInKR4 D 5) :=
    hD.symm ▸ R4NonVacuity.explicit_finiteInKR4_embedding T D.infinite 5
  rw [hm]
  exact he.comp (rootMark_embedding T 5)

section Read

variable (S : SourcePlacementR4 R10F.Unary.host) (hS : R10F.DefinesActual S.defining)

def placedMark : C(RootTorus S.tree, Stage unary 5) := by
  refine S.intoTower.comp ⟨S.defining.closedAttaching, ?_⟩
  have he : S.defining.closedAttaching = finiteInKR4 S.defining 5 ∘ rootMark S.tree 5 :=
    funext (fun a => (congrArg S.defining.q (S.defining.finite_root 5 a)).symm)
  rw [he]
  exact (finiteInKR4 S.defining 5).continuous.comp (rootMark S.tree 5).continuous

include hS in
theorem placedMark_embedding : IsEmbedding (placedMark S) :=
  S.embedding.comp (canonical_closedAttaching_embedding S.defining hS)

theorem placedMark_range : range (placedMark S) = range (rootMark unary 5) := by
  change range (S.intoTower ∘ S.defining.closedAttaching) = _
  rw [range_comp, S.negative_eq]

/-- The canonical source determines the full parameterization by its negative
mark. The base and disk coordinate laws remain explicit. -/
def inducedSiblingMark : RootTorus unary ≃ₜ RootTorus S.tree :=
  compareEmbeddings (rootMark_embedding unary 5) (placedMark_embedding S hS)
    (placedMark_range S).symm

theorem firstSibling_marking_of_source (a : RootTorus unary) :
    S.intoTower (S.defining.closedAttaching (inducedSiblingMark S hS a)) = rootMark unary 5 a :=
  (comparison_reads (rootMark_embedding unary 5) (placedMark_embedding S hS)
    (placedMark_range S).symm a).symm

theorem firstSibling_marking_unique (r : RootTorus unary → RootTorus S.tree)
    (h : ∀ a, S.intoTower (S.defining.closedAttaching (r a)) = rootMark unary 5 a) :
    r = inducedSiblingMark S hS := by
  funext a
  apply (placedMark_embedding S hS).injective
  exact (h a).trans (firstSibling_marking_of_source S hS a).symm

theorem firstSibling_normalized_iff (r : PlacementContract.RootCoordinates unary S.tree) :
    (∀ a, S.intoTower (S.defining.closedAttaching (r.full a)) = rootMark unary 5 a) ↔
      (∀ a, (inducedSiblingMark S hS a).1 = (r.full a).1 ∧
        (inducedSiblingMark S hS a).2 = (r.full a).2) := by
  constructor
  · intro h a
    have he := congrFun (firstSibling_marking_unique S hS r.full h) a
    exact ⟨congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
  · intro h a
    have he : inducedSiblingMark S hS a = r.full a := Prod.ext (h a).1 (h a).2
    exact (congrArg (fun b => S.intoTower (S.defining.closedAttaching b)) he).symm.trans
      (firstSibling_marking_of_source S hS a)

end Read

theorem selectedSource_marked {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) (F : FrontierControlLeaf I) (H : RegularChartLeaf I)
    (a : RootTorus Q) :
    let S := sourceFromSelectedPlacements I C F H
    S.source.intoTower (S.source.defining.closedAttaching (I.root.full a)) = rootMark Q 5 a :=
  I.negative_read C a

end Poincare4D.R10F.R41
