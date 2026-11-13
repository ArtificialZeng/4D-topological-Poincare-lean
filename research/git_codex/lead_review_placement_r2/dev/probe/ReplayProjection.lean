import Theorem51DecompositionR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR2
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract

/-- Choice bookkeeping only, on the same selected source output. -/
theorem assemblePlacement {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    {Q : LevelTree} {F : FramedTower N Q} (C : SixStageGeometry F)
    (hs : Nonempty (SourcePlacement C.geometric))
    (hr : ∀ S : SourcePlacement C.geometric, rawModelComparisonTarget S)
    (hc : ∀ S : SourcePlacement C.geometric, collarLiftTarget C S) :
    Nonempty (ControlledSBPlacement C) := by
  obtain ⟨S⟩ := hs
  obtain ⟨r⟩ := hr S
  obtain ⟨c⟩ := hc S
  exact ⟨⟨S,r,c⟩⟩

/-- Explicit adapter quantifiers; no geometric target is proved unconditionally. -/
theorem controlledSBPlacement_of_three (hs : sourceTheorem51Target)
    (hr : ∀ (Q : LevelTree) (G : GeometricTower Q 5) (S : SourcePlacement G), rawModelComparisonTarget S)
    (hc : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanHalfSpace 4) N] [IsManifold (𝓡∂ 4) ∞ N]
      (Q : LevelTree) (F : FramedTower N Q) (C : SixStageGeometry F)
      (S : SourcePlacement C.geometric), collarLiftTarget C S) : controlledSBPlacementTargetR2 := by
  intro N _ _ _ _ Q F C
  exact assemblePlacement C (hs Q C.geometric) (hr Q C.geometric) (hc N Q F C)

variable {Q : LevelTree} {G : GeometricTower Q 5}

theorem SourcePlacement.closedEmbedding (S : SourcePlacement G) : IsClosedEmbedding S.intoTower :=
  S.intoTower.continuous.isClosedEmbedding S.embedding.injective

theorem SourcePlacement.retained_not_compact (S : SourcePlacement G) :
    ¬ CompactSpace S.defining.Retained := by
  intro h
  let _ := h
  let _ := S.retainedGeometry.hausdorff
  have hc : IsCompact (range (Subtype.val : S.defining.Retained → S.defining.K)) :=
    isCompact_range continuous_subtype_val
  have hr : range (Subtype.val : S.defining.Retained → S.defining.K) = univ :=
    hc.isClosed.closure_eq.symm.trans S.retainedGeometry.retained_dense.closure_range
  have hm : S.defining.q S.retainedGeometry.endPoint.val ∈
      range (Subtype.val : S.defining.Retained → S.defining.K) := by rw [hr]; trivial
  obtain ⟨z,hz⟩ := hm
  exact (hz ▸ z.property) ⟨S.retainedGeometry.endPoint.val,
    Or.inr S.retainedGeometry.endPoint.property,rfl⟩

section Projection
variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  {F : FramedTower N Q} {C : SixStageGeometry F}

def ControlledSBPlacement.toPlacement (P : ControlledSBPlacement C) :
    OpenCassonPlacement F P.source.defining.Retained where
  intoTower := P.source.intoTower.comp ⟨Subtype.val,continuous_subtype_val⟩
  embedding := P.source.embedding.comp IsEmbedding.subtypeVal
  attaching := P.lift.collar.comp (PlacementContract.rootInCollar F)
  attaching_embedding := P.lift.collar_embedding.comp (PlacementContract.rootInCollar_embedding F)
  collar := P.lift.collar
  collar_embedding := P.lift.collar_embedding
  collar_root := by
    intro a x hx
    have he : x = PlacementContract.rootInCollar F a := Subtype.ext hx
    rw [he]
    rfl
  frame_eq := P.lift.collar_frame

theorem ControlledSBPlacement.toPlacement_intoTower (P : ControlledSBPlacement C)
    (x : P.source.defining.Retained) :
    P.toPlacement.intoTower x = P.source.intoTower x.val := rfl

theorem ControlledSBPlacement.toPlacement_attaching_model (P : ControlledSBPlacement C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) : P.toPlacement.attaching a =
    P.raw.model (CoreCassonTarget.attachingMap P.source.tree (P.raw.root.openMap a)) := by
  apply Subtype.ext
  apply P.source.embedding.injective
  have h₁ := P.lift.collar_root a (PlacementContract.rootInCollar F a) rfl
  change P.source.intoTower (P.lift.collar (PlacementContract.rootInCollar F a)).val = _
  refine h₁.trans ?_
  rw [P.raw.model_root]
  change rootOpenIn Q a = P.source.intoTower (P.source.defining.closedAttaching
    ((P.raw.root.openMap a).1,⟨(P.raw.root.openMap a).2.val,
      ball_subset_closedBall (P.raw.root.openMap a).2.property⟩))
  rw [← P.raw.root.full_open a]
  exact (P.raw.negative_marking (a.1,⟨a.2.val,ball_subset_closedBall a.2.property⟩)).symm

theorem ControlledSBPlacement.no_finiteStage_retained (P : ControlledSBPlacement C)
    (e : Stage Q 5 ≃ₜ P.source.defining.Retained) : False :=
  P.source.retained_not_compact e.compactSpace

theorem ControlledSBPlacement.no_compactHandle_substitute (P : ControlledSBPlacement C)
    (_h : ModelTowerStandard Q 5)
    (e : PlacementContract.FullHandle Q ≃ₜ P.source.defining.Retained) : False :=
  P.source.retained_not_compact e.compactSpace

theorem modelTowerStandard_not_record_cast (_h : ModelTowerStandard Q 5) : True := by
  fail_if_success
    have _p : Nonempty (ControlledSBPlacement C) := _h
  trivial
end Projection
end Poincare4D.PlacementContractR2
end
