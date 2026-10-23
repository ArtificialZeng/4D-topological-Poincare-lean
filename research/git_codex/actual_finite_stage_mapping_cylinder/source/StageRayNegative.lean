import StageRayCover
import StageNegativeCorner

/-! Whole ORIGINAL root negative face, including its central circle, under the
actual Stage ray. Both zero-height and positive-height cases are covered. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
open ActualGlobalPortRay ActualStageConnectingSpine ActualKinkyBlockMappingCylinder
variable (T : LevelTree) (N : ℕ)

def rootEdgeLocal (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) :
    LocalBoundary T N 0 (rootVertex T) := by
  classical
  exact if h : 0 < N then
    cutToLocal T N 0 (rootVertex T) h ⟨b,
      ActualGlobalPortNegativeProof.negative_mem_cut _ (radii _).W (radii _).R
        (radii _).scope (radii _).inner (radii _).outer b hb⟩
  else positiveToLocal T N 0 (rootVertex T) h b

theorem rootEdgeLocal_val (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) :
    (rootEdgeLocal T N b hb).val = b.val := by
  classical
  unfold rootEdgeLocal
  split_ifs <;> rfl

def rootEdgeIn (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) : PositiveBoundary T N :=
  localIn T N 0 (rootVertex T) (Nat.zero_le N) (rootEdgeLocal T N b hb)

theorem rootEdgeIn_val (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) :
    (rootEdgeIn T N b hb).val = stageBlock T N 0 (Nat.zero_le N) (rootVertex T) b.val := by
  change stageBlock T N 0 _ _ (rootEdgeLocal T N b hb).val = _
  rw [rootEdgeLocal_val]

theorem root_negative_mem (x : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)))
    (hx : x ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) :
    stageBlock T N 0 (Nat.zero_le N) (rootVertex T) x ∈ negativeFace T N := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,rfl⟩

theorem root_coreBoundary_mem (x : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)))
    (hx : x ∈ ActualReembeddingContract.coreBoundary (T.sign 0 (rootVertex T))) :
    stageBlock T N 0 (Nat.zero_le N) (rootVertex T) x ∈ coreBoundary T N := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,rfl⟩

theorem actualRay_rootEdge (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) (t : I) :
    actualRay T N (rootEdgeIn T N b hb,t) =
      stageBlock T N 0 (Nat.zero_le N) (rootVertex T) (blockRay _ (b,t)) := by
  classical
  let i : BlockIndex T N := ⟨⟨0,Nat.zero_lt_succ N⟩,rootVertex T⟩
  change actualRay T N (indexIn T N i (rootEdgeLocal T N b hb),t) = _
  rw [actualRay_local]
  change stageBlock T N 0 _ _ (localRay T N 0 _ (rootEdgeLocal T N b hb,t)) = _
  by_cases h : 0 < N
  · simp only [rootEdgeLocal,dite_eq_left h,localRay_cut]
    rw [globalRay_negative _ _ _ _ _ _ _ hb]
  · simp only [rootEdgeLocal,dite_eq_right h,localRay_positive]

theorem rootEdgeIn_mem (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
    (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))) :
    rootEdgeIn T N b hb ∈ edge T N := by
  change (rootEdgeIn T N b hb).val ∈ negativeFace T N
  rw [rootEdgeIn_val]
  exact root_negative_mem T N b.val hb

theorem edge_lift (a : PositiveBoundary T N) (ha : a ∈ edge T N) :
    ∃ (b : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)))
      (hb : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T))),
      rootEdgeIn T N b hb = a := by
  obtain ⟨u,hu⟩ := ha
  have hpos : stageRootMark T N u ∈ positiveBoundary T N := hu.symm ▸ a.property
  have hrim := (ActualStageNegativeCornerProof.rootMark_mem_positiveBoundary_iff T N u).mp hpos
  obtain ⟨b,hb,_⟩ := ActualParametricPortSeamProof.child_block_seam (T.sign 0 (rootVertex T)) u hrim
  have hn : b.val ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) := ⟨u,hb.symm⟩
  refine ⟨b,hn,Subtype.ext ?_⟩
  rw [rootEdgeIn_val,hb]
  exact hu

theorem actualProjection_edge : MapsTo (actualProjection T N) (edge T N) (coreEdge T N) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := edge_lift T N a ha
  change actualRay T N (rootEdgeIn T N b hb,0) ∈ coreBoundary T N
  rw [actualRay_rootEdge,blockRay_zero]
  exact root_coreBoundary_mem T N _ (blockProjection_edge _ hb)

theorem actualRay_negative_range :
    actualRay T N '' (edge T N ×ˢ (univ : Set I)) ∪ coreBoundary T N = negativeFace T N := by
  apply Subset.antisymm
  · rintro x (⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨u,rfl⟩)
    · obtain ⟨b,hb,rfl⟩ := edge_lift T N a ha
      rw [actualRay_rootEdge]
      exact root_negative_mem T N _ (blockRay_edge _ b hb t)
    · exact ⟨(u,GlobalPlumbingCore.normalZero),rfl⟩
  · rintro x ⟨a,rfl⟩
    have hn : FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a ∈
        ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) := ⟨a,rfl⟩
    obtain ⟨m,hm,he⟩ := blockRealization_negative_surjective _ hn
    rcases hm with ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩ | ⟨c,hc,rfl⟩
    · apply Or.inl
      refine ⟨(rootEdgeIn T N b hb,t),⟨rootEdgeIn_mem T N b hb,mem_univ _⟩,?_⟩
      rw [actualRay_rootEdge]
      exact congrArg (stageBlock T N 0 (Nat.zero_le N) (rootVertex T)) he
    · apply Or.inr
      have hc' := root_coreBoundary_mem T N c.val hc
      exact congrArg (stageBlock T N 0 (Nat.zero_le N) (rootVertex T)) he ▸ hc'

end Poincare4D.ActualFiniteStageRays

#print axioms Poincare4D.ActualFiniteStageRays.actualProjection_edge
#print axioms Poincare4D.ActualFiniteStageRays.actualRay_negative_range
