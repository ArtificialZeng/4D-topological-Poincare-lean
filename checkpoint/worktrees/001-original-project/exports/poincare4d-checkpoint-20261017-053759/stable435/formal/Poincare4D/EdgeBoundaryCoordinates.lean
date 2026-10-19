import Poincare4D.PolarBoundaryCoordinates

/-! The actual attaching-edge neighborhood has precisely the unglued
physical boundary detected by the proved four-dimensional edge model. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing
open ActualAttachmentEdge PlumbingCorner
open DifferentialGeometry.Topology

theorem edgeToActual_boundary_iff (p c : Bool) (u v : ℝ) (q : PolarAdjunction p u v) :
    (AttachmentEdgeAtlas.edgeModel (toModel p u v q)).val 0=0 ↔
      toActual p c u v q∈physicalBoundary p c := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change Real.sqrt (q.2.1:ℝ)=0 ↔
        ActualPlumbingAttachment.childInclusion p c (outerCornerMap c u v q)∈physicalBoundary p c
      rw [childInclusion_mem_iff,outerCorner_mem_kept_iff]
      exact Real.sqrt_eq_zero q.2.1.2.1
    | inr q =>
      change (AttachmentManifoldRoute.parentModel (parentModelCoordinates p u v q).1).val.2=0 ↔
        ActualPlumbingAttachment.parentInclusion p c (smallParentCoordinates p u v q)∈physicalBoundary p c
      rw [parentInclusion_mem_iff,smallParent_mem_kept_iff]
      exact AttachmentEdgeAtlas.parentModel_normal_zero_iff (parentModelCoordinates p u v q).1

theorem edgeChart_boundary_iff (p c : Bool) (u v : ℝ) (z : modelDomain p u v) :
    (AttachmentEdgeAtlas.edgeModel z.val).val 0=0 ↔
      edgeChart p c u v z∈physicalBoundary p c := by
  obtain ⟨q,rfl⟩ := (modelRangeHomeomorph p u v).surjective z
  rw [edgeChart_model]
  exact edgeToActual_boundary_iff p c u v q
end Poincare4D.ActualAttachmentBoundary
