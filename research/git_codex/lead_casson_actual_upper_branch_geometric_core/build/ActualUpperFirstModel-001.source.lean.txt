import ActualUpperFirstPhysical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkParentReplacement (inclusion projection pinchedMark)
open FiniteKinkCoreGraph (PinchedInterval)
open FiniteChildrenCollarAbsorption (outerMap)
open FiniteChildTraceHomotopy (componentConstants)
open GlobalSelfPlumbing
open Thm51Rows34 (InternalTower)
open PlacementContractR3 (Spines)
open AdjunctionGroupGeneration (KillsPi1)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstGraphSpan :=
  Span (outerMap (FirstSign T v)) (firstGraphMark T v)

private theorem moved_projection :
    pinchedMark (T.sign 6 v) ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) =
      firstGraphMark T v :=
  ContinuousMap.ext fun a =>
    FiniteParentTraceHomotopy.projection_inclusion (T.sign 6 v) (firstGraphMark T v a)

private def firstGraphSpanOfEq (g : C(FirstTrace T v,PinchedInterval (T.kinkCount 6 v)))
    (hg : pinchedMark (T.sign 6 v) ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) = g) :
    FirstMovedSpan T v ≃ₕ Span (outerMap (FirstSign T v)) g := by
  cases hg
  exact FiniteKinkParentReplacement.spanEquiv (T.sign 6 v) (outerMap (FirstSign T v))
    ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))

def firstGraphSpanEquiv : FirstMovedSpan T v ≃ₕ FirstGraphSpan T v :=
  firstGraphSpanOfEq T v (firstGraphMark T v) (moved_projection T v)

abbrev FirstNormalizedSpan :=
  Span (componentConstants (FirstSign T v)) (firstGraphMark T v)

/-- Homotopy comparison of the actual first successor with both literal normalized legs. -/
def firstNormalizedEquiv : Branch T v 1 ≃ₕ FirstNormalizedSpan T v :=
  ((firstMarkEquiv T v).trans (firstGraphSpanEquiv T v)).trans
    (HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v))

theorem firstGraphSpanEquiv_parent (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
    firstGraphSpanEquiv T v (lower (outerMap (FirstSign T v))
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) p) =
      lower (outerMap (FirstSign T v)) (firstGraphMark T v) (projection (T.sign 6 v) p) := by
  let i := outerMap (FirstSign T v)
  let f := (inclusion (T.sign 6 v)).comp (firstGraphMark T v)
  have h (g : C(FirstTrace T v,PinchedInterval (T.kinkCount 6 v)))
      (hg : pinchedMark (T.sign 6 v) f = g) :
      firstGraphSpanOfEq T v g hg (lower i f p) = lower i g (projection (T.sign 6 v) p) := by
    cases hg
    exact FiniteKinkParentReplacement.spanEquiv_parent _ _ _ _
  exact h _ (moved_projection T v)

theorem firstNormalizedEquiv_parent (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
    firstNormalizedEquiv T v (branchStep T v 0 (branchRootHomeomorph T v p)) =
      lower (componentConstants (FirstSign T v)) (firstGraphMark T v) (projection (T.sign 6 v) p) := by
  rw [← firstSpanHomeomorph_parent T v p]
  change (HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v))
    (firstGraphSpanEquiv T v
      ((HomotopicParentAttachment.spanEquiv (outerMap (FirstSign T v)) (firstParentMotion T v))
        ((firstSpanHomeomorph T v).symm
          (firstSpanHomeomorph T v (lower (outerMap (FirstSign T v)) (firstParentMark T v) p))))) = _
  rw [Homeomorph.symm_apply_apply]
  exact congrArg (HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v))
    (firstGraphSpanEquiv_parent T v p)

theorem firstGraphSpanEquiv_child (b : FirstChildren T v) :
    firstGraphSpanEquiv T v (cell (outerMap (FirstSign T v))
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))
      (mappingCylinderOriginal (outerMap (FirstSign T v)) b)) =
      cell (outerMap (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderOriginal (outerMap (FirstSign T v)) b) := by
  let i := outerMap (FirstSign T v)
  let f := (inclusion (T.sign 6 v)).comp (firstGraphMark T v)
  have h (g : C(FirstTrace T v,PinchedInterval (T.kinkCount 6 v)))
      (hg : pinchedMark (T.sign 6 v) f = g) :
      firstGraphSpanOfEq T v g hg (cell i f (mappingCylinderOriginal i b)) =
        cell i g (mappingCylinderOriginal i b) := by
    cases hg
    exact FiniteKinkParentReplacement.spanEquiv_child _ _ _ _
  exact h _ (moved_projection T v)

theorem firstNormalizedEquiv_child (b : FirstChildren T v) :
    firstNormalizedEquiv T v (firstInnerChild T v b) =
      cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
        (mappingCylinderOriginal (componentConstants (FirstSign T v)) b) := by
  let z : FirstSpan T v := cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (mappingCylinderOriginal (outerMap (FirstSign T v)) b)
  let e := firstSpanHomeomorph T v
  change (HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v))
    (firstGraphSpanEquiv T v ((HomotopicParentAttachment.spanEquiv (outerMap (FirstSign T v))
      (firstParentMotion T v)) (e.symm (e z)))) = _
  rw [Homeomorph.symm_apply_apply]
  exact congrArg (HomotopicChildAttachment.traceSpanEquiv (FirstSign T v) (firstGraphMark T v))
    (firstGraphSpanEquiv_child T v b)

/-- The physical homotopy supplied by the normalization. Its codomain is the actual branch. -/
def firstNormalizedReturn :
    ((firstNormalizedEquiv T v).invFun.comp (firstNormalizedEquiv T v).toFun).Homotopy
      (ContinuousMap.id (Branch T v 1)) :=
  (firstNormalizedEquiv T v).left_inv.some

/-- Each selected block graph also embeds in the reviewed original placed upper-six component. -/
def placedLayerGraphs {Q : LevelTree} (J : InternalTower Q 5 T 12) {j : ℕ} (h : j ≤ 5) :
    C((Σ w : BranchVertex T v j, PinchedInterval (T.kinkCount (6+j) w.val)),placedUpperSix J v) :=
  (placedBranchHomeomorph J v : C(Branch T v 5,placedUpperSix J v)).comp (branchLayerGraphs h)

theorem isClosedEmbedding_placedLayerGraphs {Q : LevelTree} (J : InternalTower Q 5 T 12)
    {j : ℕ} (h : j ≤ 5) : IsClosedEmbedding (placedLayerGraphs T v J h) :=
  (placedBranchHomeomorph J v).isClosedEmbedding.comp (isClosedEmbedding_branchLayerGraphs h)

theorem placedLayerGraphs_killsPi1 {Q : LevelTree} (J : InternalTower Q 5 T 12)
    (S : Spines Q 5) (D : Spines T 12) (hA : J.Agreement S D 3 (by decide) (by decide))
    {j : ℕ} (h : j ≤ 5) :
    KillsPi1 ((placedUpperSixInclusion J S D hA v).comp (placedLayerGraphs T v J h)) :=
  (placedUpperSix_killsPi1 J S D hA v).precomp (placedLayerGraphs T v J h)

end Poincare4D.ActualMitosis
