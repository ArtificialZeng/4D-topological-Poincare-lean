import StageMappingCylinderTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary ActualStageConnectingSpine

/-- A finite union on the original Stage; no replacement core or new spine. -/
theorem connectingSpine_eq_finite_union (T : LevelTree) (N : ℕ) :
    connectingSpine T N =
      (⋃ d : Fin (N+1), ⋃ v : Vertex T d,
        stageBlock T N d (Nat.le_of_lt_succ d.isLt) v ''
          range (FiniteKinkCore.coreDisk (T.sign d v))) ∪
      (⋃ d : Fin N, ⋃ w : Vertex T (d+1),
        range (stageConnector T N d (Nat.succ_le_of_lt d.isLt) w)) := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
      obtain ⟨v,hx⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_iUnion.mpr ⟨v,hx⟩⟩)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
      obtain ⟨w,hx⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨d,Nat.lt_of_succ_le hd⟩,mem_iUnion.mpr ⟨w,hx⟩⟩)
  · rintro (hx | hx)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨v,hx⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨Nat.le_of_lt_succ d.isLt,
        mem_iUnion.mpr ⟨v,hx⟩⟩⟩)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨w,hx⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨Nat.succ_le_of_lt d.isLt,
        mem_iUnion.mpr ⟨w,hx⟩⟩⟩)

theorem isCompact_connectingSpine (T : LevelTree) (N : ℕ) :
    IsCompact (connectingSpine T N) := by
  rw [connectingSpine_eq_finite_union]
  apply IsCompact.union
  · exact isCompact_iUnion fun d => isCompact_iUnion fun v =>
      (isCompact_range (FiniteKinkCore.coreDisk (T.sign d v)).continuous).image
        (stageBlock T N d (Nat.le_of_lt_succ d.isLt) v).continuous
  · exact isCompact_iUnion fun d => isCompact_iUnion fun w =>
      isCompact_range (stageConnector T N d (Nat.succ_le_of_lt d.isLt) w).continuous

theorem isClosed_connectingSpine (T : LevelTree) (N : ℕ) :
    IsClosed (connectingSpine T N) := (isCompact_connectingSpine T N).isClosed

instance compactSpine (T : LevelTree) (N : ℕ) : CompactSpace (Spine T N) :=
  isCompact_iff_compactSpace.mp (isCompact_connectingSpine T N)

theorem isClosed_negativeFace (T : LevelTree) (N : ℕ) : IsClosed (negativeFace T N) :=
  (isClosedEmbedding_stageRootMark T N).isClosed_range

theorem isCompact_positiveBoundary (T : LevelTree) (N : ℕ) :
    IsCompact (positiveBoundary T N) := isClosed_closure.isCompact

instance compactPositiveBoundary (T : LevelTree) (N : ℕ) : CompactSpace (PositiveBoundary T N) :=
  isCompact_iff_compactSpace.mp (isCompact_positiveBoundary T N)

/-- The distinguished original root core boundary lies on the actual finite spine. -/
theorem coreBoundary_subset_spine (T : LevelTree) (N : ℕ) :
    coreBoundary T N ⊆ connectingSpine T N := by
  rintro _ ⟨z,rfl⟩
  apply Or.inl
  apply mem_iUnion.mpr
  refine ⟨0,mem_iUnion.mpr ⟨Nat.zero_le N,mem_iUnion.mpr ⟨rootVertex T,?_⟩⟩⟩
  exact ⟨FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T))
    (z,GlobalPlumbingCore.normalZero),
    (childCoreBoundary (T.sign 0 (rootVertex T)) z).property,rfl⟩

/-- Height zero has exactly the original kinked core, without a connector. -/
theorem zero_connectingSpine (T : LevelTree) :
    connectingSpine T 0 = rootStageHomeomorph T ''
      range (FiniteKinkCore.coreDisk (T.sign 0 (rootVertex T))) := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
      obtain ⟨v,hx⟩ := mem_iUnion.mp hx
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
      subst d
      have hv : v = rootVertex T := rootVertex_unique T v
      subst v
      exact hx
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,_⟩ := mem_iUnion.mp hx
      omega
  · intro hx
    exact Or.inl (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨le_rfl,
      mem_iUnion.mpr ⟨rootVertex T,hx⟩⟩⟩)

end Poincare4D.ActualFiniteStageMappingCylinder
