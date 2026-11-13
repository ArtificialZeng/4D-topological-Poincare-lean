import PlacementProjectionR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR2
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract
variable {Q : LevelTree} {G : GeometricTower Q 5}

/-- Every retained point is interior in the topology of the STAGE. -/
theorem SourcePlacement.retained_interior (S : SourcePlacement G) (x : S.defining.Retained) :
    S.intoTower x.val ∈ interior (range S.intoTower) := by
  classical
  by_contra hi
  have hf : S.intoTower x.val ∈ frontier (range S.intoTower) := by
    rw [frontier, S.closedEmbedding.isClosed_range.closure_eq]
    exact ⟨mem_range_self _,hi⟩
  rw [S.stage_frontier] at hf
  obtain ⟨z,hz,he⟩ := hf
  exact x.property (S.embedding.injective he ▸ hz)

/-- Requested relative-open negative-face sanity, with no ambient-frontier convention. -/
theorem SourcePlacement.openAttaching_interior (S : SourcePlacement G)
    (a : CoreCassonTarget.OpenAttachingRegion S.tree) :
    S.intoTower (S.defining.openAttaching a) ∈ interior (range S.intoTower) :=
  S.retained_interior ⟨_,S.retainedGeometry.openAttaching_mem a⟩

/-- This is the negation of the reviewer's stage-analogue root-frontier attempt.
It does not assert that the root is off an ambient boundaryless frontier. -/
theorem SourcePlacement.root_not_stage_frontier (S : SourcePlacement G)
    (a : CoreCassonTarget.OpenAttachingRegion S.tree) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) := by
  intro hf
  exact hf.2 (S.openAttaching_interior a)

def SourcePlacement.retainedStageMap (S : SourcePlacement G) : C(S.defining.Retained,Stage Q 5) :=
  S.intoTower.comp ⟨Subtype.val,continuous_subtype_val⟩

theorem SourcePlacement.retained_range_eq_interior (S : SourcePlacement G) :
    range S.retainedStageMap = interior (range S.intoTower) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact S.retained_interior x
  · intro hy
    obtain ⟨z,rfl⟩ := interior_subset hy
    have hz : z ∉ S.defining.positiveFrontier := by
      intro hp
      have hf : S.intoTower z ∈ frontier (range S.intoTower) := by
        rw [S.stage_frontier]; exact ⟨z,hp,rfl⟩
      exact hf.2 hy
    exact ⟨⟨z,hz⟩,rfl⟩

theorem SourcePlacement.retainedStage_openEmbedding (S : SourcePlacement G) :
    IsOpenEmbedding S.retainedStageMap := by
  refine ⟨S.embedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [S.retained_range_eq_interior]
  exact isOpen_interior

/-- Exact missing openness hypothesis: the collar must have open image in the
retained pair. An embedding alone is not promoted to an open collar chart. -/
theorem collar_stage_open_iff {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {F : FramedTower N Q}
    {C : SixStageGeometry F} (P : ControlledSBPlacement C) :
    IsOpen (range (fun x => P.source.intoTower (P.lift.collar x).val)) ↔
      IsOpen (range P.lift.collar) := by
  have h := P.source.retainedStage_openEmbedding.isOpen_iff_image_isOpen
    (s := range P.lift.collar)
  rw [← range_comp] at h
  exact h.symm

/-- Exact Q-root version of the rejected R1 stage-frontier conclusion. -/
theorem rootOpenIn_interior {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {F : FramedTower N Q}
    {C : SixStageGeometry F} (P : ControlledSBPlacement C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    rootOpenIn Q a ∈ interior (range P.source.intoTower) := by
  have h := P.source.retained_interior
    (P.lift.collar (PlacementContract.rootInCollar F a))
  rw [P.lift.collar_root a (PlacementContract.rootInCollar F a) rfl] at h
  exact h

theorem root_frontier_attempt_rejected {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {F : FramedTower N Q}
    {C : SixStageGeometry F} (P : ControlledSBPlacement C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    rootOpenIn Q a ∉ frontier (range P.source.intoTower) := by
  intro h
  exact h.2 (rootOpenIn_interior P a)

/-- Ambient convenience only. The whole tower is closed; away from its physical
boundary its restriction is explicitly assumed to be an open map into N. -/
theorem SourcePlacement.ambient_frontier_subset {N : Type} [TopologicalSpace N]
    (S : SourcePlacement G) (E : TowerIn N Q 5)
    (tower_open_away : IsOpenMap (fun x : PhysicalInterior Q 5 => E.e x.val)) :
    frontier (range (E.e ∘ S.intoTower)) ⊆
      E.e '' (S.intoTower '' S.defining.positiveFrontier ∪ physicalBoundary Q 5) := by
  intro y hy
  have hclosed := (E.isClosedEmbedding.comp S.closedEmbedding).isClosed_range
  have hyRange : y ∈ range (E.e ∘ S.intoTower) := by
    rw [← hclosed.closure_eq]
    exact frontier_subset_closure hy
  obtain ⟨z,rfl⟩ := hyRange
  by_cases hb : S.intoTower z ∈ physicalBoundary Q 5
  · exact ⟨S.intoTower z,Or.inr hb,rfl⟩
  by_cases hp : z ∈ S.defining.positiveFrontier
  · exact ⟨S.intoTower z,Or.inl ⟨z,hp,rfl⟩,rfl⟩
  exfalso
  let U : Set (PhysicalInterior Q 5) := {x | x.val ∈ interior (range S.intoTower)}
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hsub : (fun x : PhysicalInterior Q 5 => E.e x.val) '' U ⊆
      range (E.e ∘ S.intoTower) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := interior_subset hx
    exact ⟨w,congrArg E.e hw⟩
  have hi : E.e (S.intoTower z) ∈ interior (range (E.e ∘ S.intoTower)) :=
    interior_maximal hsub (tower_open_away U hU)
      ⟨⟨S.intoTower z,hb⟩,S.retained_interior ⟨z,hp⟩,rfl⟩
  exact hy.2 hi
end Poincare4D.PlacementContractR2
end
