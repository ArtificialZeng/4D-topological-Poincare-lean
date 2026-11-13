import PlacementSuppliersR3
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower ThreadingContract
variable {Q : LevelTree} {G : GeometricTower Q 5}

theorem SourcePlacement.closedEmbedding (S : SourcePlacement G) : IsClosedEmbedding S.intoTower :=
  S.intoTower.continuous.isClosedEmbedding S.embedding.injective

theorem SourcePlacement.retained_not_compact (S : SourcePlacement G) : ¬ CompactSpace S.defining.Retained := by
  intro h
  let _ := h
  let _ := S.geometry.hausdorff
  have hc : IsCompact (range (Subtype.val : S.defining.Retained → S.defining.K)) := isCompact_range continuous_subtype_val
  have hr : range (Subtype.val : S.defining.Retained → S.defining.K) = univ :=
    hc.isClosed.closure_eq.symm.trans S.geometry.dense.closure_range
  have hm : S.defining.q S.geometry.endPoint.val ∈ range (Subtype.val : S.defining.Retained → S.defining.K) := by
    rw [hr]; trivial
  obtain ⟨x,hx⟩ := hm
  exact (hx ▸ x.property) ⟨S.geometry.endPoint.val,Or.inr S.geometry.endPoint.property,rfl⟩

section RawProjection
variable {N : Type} [TopologicalSpace N] {F : FramedTower N Q}
  {C : AdmissibleCollar Q F.cut}

def ControlledSBPlacement.toPlacement (P : ControlledSBPlacement G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C) :
    OpenCassonPlacement F P.source.defining.Retained where
  intoTower := (⟨B.e,B.e.continuous⟩ : C(_, _)).comp (P.source.intoTower.comp ⟨Subtype.val,continuous_subtype_val⟩)
  embedding := B.e.isEmbedding.comp (P.source.embedding.comp IsEmbedding.subtypeVal)
  attaching := P.lift.collar.comp (PlacementContract.rootInCollar F)
  attaching_embedding := P.lift.embedding.comp (PlacementContract.rootInCollar_embedding F)
  collar := P.lift.collar
  collar_embedding := P.lift.embedding
  collar_root := by
    intro a x hx
    have he : x = PlacementContract.rootInCollar F a := Subtype.ext hx
    rw [he]
    rfl
  frame_eq := by
    intro x
    change F.tower.e (B.e (P.source.intoTower (P.lift.collar x).val)) = F.frame x
    rw [P.lift.restrict_eq,P.lift.closed_eq]
    exact hf x

theorem ControlledSBPlacement.projection_root (P : ControlledSBPlacement G C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    (P.toPlacement B hf).intoTower ((P.toPlacement B hf).attaching a) = rootOpenIn Q a := by
  change B.e (P.source.intoTower (P.lift.collar (PlacementContract.rootInCollar F a)).val) = _
  rw [P.lift.root_eq a (PlacementContract.rootInCollar F a) rfl]
  exact B.root_eq (fullParameter _ a)
end RawProjection
end Poincare4D.PlacementContractR3
