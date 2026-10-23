import StageConnectorEmbedding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract ActualCorrectedInfiniteCasson
open CoreFramedTubeBridge FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- The SAME original adjacent seam is the entire intersection with the child core.
The zero-normal restriction is derived from membership in the actual child core. -/
theorem stage_core_connector_intersection (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) (c : ActualCore (T.sign (d+1) w)) (x : EdgeConnector T d w)
    (h : stageChildCore T N d hd w c = stageConnector T N d hd w x) :
    ∃ z : CoreCircle (T.kinkCount (d+1) w),
      childCoreBoundary (T.sign (d+1) w) z = c ∧
      MappingCylinderHomotopy.freeEnd (edgeProjection T d w) z = x := by
  have he := congrArg (fun y : Stage T N =>
    (InfiniteCorrected.homeomorph T (inclusion T N y)).val) h
  change nodeBlock T (d+1) w c.val =
    nodeBlock T d (T.children d w).1
      (connectorIn (T.sign d (T.children d w).1) (T.kinkCount (d+1) w) (T.children d w).2 x) at he
  obtain ⟨a,hparent,hchild⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w _ _).mp he.symm
  have ha : a.2 = GlobalPlumbingCore.normalZero :=
    (correctedMark_mem_core_iff (T.sign (d+1) w) a).mp (hchild ▸ c.property)
  have ha' : a = (a.1,GlobalPlumbingCore.normalZero) := Prod.ext rfl ha
  refine ⟨a.1,Subtype.ext ?_,?_⟩
  · change FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w)
      (a.1,GlobalPlumbingCore.normalZero) = c.val
    rw [←ha']
    exact hchild.symm
  · apply connectorIn_injective (T.sign d (T.children d w).1)
      (T.kinkCount (d+1) w) (T.children d w).2
    rw [connectorIn_freeEnd]
    rw [ha'] at hparent
    exact hparent.symm

theorem injective_stageTwoCoreIn (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : Injective (stageTwoCoreIn T N d hd w) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with x | x <;> rcases y with y | y
  · change stageChildCore T N d hd w x = stageChildCore T N d hd w y at h
    exact congrArg (adjunctionCell (childCoreBoundary (T.sign (d+1) w))
      (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)))
      ((isClosedEmbedding_stageChildCore T N d hd w).injective h)
  · change stageChildCore T N d hd w x = stageConnector T N d hd w y at h
    obtain ⟨z,hz,hy⟩ := stage_core_connector_intersection T N d hd w x y h
    rw [←hz,←hy]
    exact adjunction_coherence _ _ z
  · change stageConnector T N d hd w x = stageChildCore T N d hd w y at h
    obtain ⟨z,hz,hx⟩ := stage_core_connector_intersection T N d hd w y x h.symm
    rw [←hz,←hx]
    exact (adjunction_coherence _ _ z).symm
  · change stageConnector T N d hd w x = stageConnector T N d hd w y at h
    exact congrArg (adjunctionLower (i := childCoreBoundary (T.sign (d+1) w))
      (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)))
      ((isClosedEmbedding_stageConnector T N d hd w).injective h)

instance compactTwoCoreSpine (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) :
    CompactSpace (TwoCoreSpine T d w) :=
  (isQuotientMap_adjunctionMk (childCoreBoundary (T.sign (d+1) w))
    (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))).surjective.compactSpace
      (continuous_adjunctionMk _ _)

theorem isClosedEmbedding_stageTwoCoreIn (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : IsClosedEmbedding (stageTwoCoreIn T N d hd w) :=
  (stageTwoCoreIn T N d hd w).continuous.isClosedEmbedding (injective_stageTwoCoreIn T N d hd w)

theorem range_stageTwoCoreIn (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) :
    range (stageTwoCoreIn T N d hd w) =
      range (stageConnector T N d hd w) ∪ range (stageChildCore T N d hd w) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Quot.exists_rep x
    rcases x with x | x
    · exact Or.inr ⟨x,rfl⟩
    · exact Or.inl ⟨x,rfl⟩
  · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨adjunctionLower (i := childCoreBoundary (T.sign (d+1) w))
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)) x,rfl⟩
    · exact ⟨adjunctionCell (childCoreBoundary (T.sign (d+1) w))
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)) x,rfl⟩

theorem stageTwoCoreIn_mem_spine (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : range (stageTwoCoreIn T N d hd w) ⊆ connectingSpine T N := by
  rw [range_stageTwoCoreIn]
  rintro z (hz | ⟨c,rfl⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd,mem_iUnion.mpr ⟨w,hz⟩⟩⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨d+1,mem_iUnion.mpr ⟨hd,mem_iUnion.mpr
      ⟨w,⟨c.val,c.property,rfl⟩⟩⟩⟩)

/-- Canonical homeomorphism onto the actual two-core-and-connecting-cylinder subset. -/
def twoCoreImageHomeomorph (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) :
    TwoCoreSpine T d w ≃ₜ range (stageTwoCoreIn T N d hd w) :=
  (isClosedEmbedding_stageTwoCoreIn T N d hd w).isEmbedding.toHomeomorph

end Poincare4D.ActualStageConnectingSpine
