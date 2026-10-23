import StageRetainedBoundaryLocal

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageRetainedBoundary
open Set Metric Topology Function GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

theorem edge_kept_iff {T : LevelTree} {N : ℕ} {x y : PrefixBlocks T N}
    (h : PrefixEdge T N x y) : x ∈ keptPrefix T N ↔ y ∈ keptPrefix T N := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change InfiniteCorrected.Edge T x y at h
  cases h with
  | seam d w a =>
    exact (outgoing_seam_kept_iff T N d (by exact Nat.lt_of_succ_le hy) w a).trans
      (incoming_seam_kept_iff T N d w a).symm

/-- Saturation is derived from the ACTUAL corrected seam relation, not put
into the retained-set definition as a quotient-invariance assumption. -/
theorem generated_kept_iff {T : LevelTree} {N : ℕ} {x y : PrefixBlocks T N}
    (h : PrefixGenerated T N x y) : x ∈ keptPrefix T N ↔ y ∈ keptPrefix T N := by
  induction h with
  | rel _ _ h => exact edge_kept_iff h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem preimage_retainedStageBoundary (T : LevelTree) (N : ℕ) :
    stageQuotient T N ⁻¹' retainedStageBoundary T N = keptPrefix T N := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact (generated_kept_iff (Quotient.exact he)).mp hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem retainedStageBoundary_eq_union (T : LevelTree) (N : ℕ) :
    retainedStageBoundary T N =
      ⋃ d : Fin (N+1), ⋃ v : Vertex T d,
        stageBlock T N d (Nat.le_of_lt_succ d.isLt) v '' keptBlock T N d v := by
  ext z
  constructor
  · rintro ⟨⟨⟨⟨d,v⟩,p⟩,hd⟩,hp,rfl⟩
    exact mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_iUnion.mpr ⟨v,p,hp,rfl⟩⟩
  · intro hz
    obtain ⟨d,hv⟩ := mem_iUnion.mp hz
    obtain ⟨v,p,hp,rfl⟩ := mem_iUnion.mp hv
    exact ⟨prefixPoint T N d (Nat.le_of_lt_succ d.isLt) v p,hp,rfl⟩

theorem isCompact_retainedStageBoundary (T : LevelTree) (N : ℕ) :
    IsCompact (retainedStageBoundary T N) := by
  rw [retainedStageBoundary_eq_union]
  exact isCompact_iUnion fun d => isCompact_iUnion fun v =>
    (isClosed_keptBlock T N d v).isCompact.image
      (stageBlock T N d (Nat.le_of_lt_succ d.isLt) v).continuous

theorem isClosed_retainedStageBoundary (T : LevelTree) (N : ℕ) :
    IsClosed (retainedStageBoundary T N) :=
  (isCompact_retainedStageBoundary T N).isClosed

theorem stageBlock_mem_iff (T : LevelTree) (N d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageBlock T N d hd v p ∈ retainedStageBoundary T N ↔ p ∈ keptBlock T N d v := by
  exact congrArg (fun S : Set (PrefixBlocks T N) => prefixPoint T N d hd v p ∈ S)
    (preimage_retainedStageBoundary T N) |>.to_iff

theorem seam_mem_iff (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    stageBlock T N (d+1) hd w (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)
      ∈ retainedStageBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius := by
  rw [stageBlock_mem_iff]
  exact incoming_seam_kept_iff T N d w a

theorem zeroStage_boundary_iff (T : LevelTree) (v : Vertex T 0)
    (p : FiniteKinkPlumbing.Space (T.sign 0 v)) :
    stageBlock T 0 0 le_rfl v p ∈ retainedStageBoundary T 0 ↔
      p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 v) := by
  rw [stageBlock_mem_iff]
  simp [keptBlock]

end Poincare4D.ActualStageRetainedBoundary
