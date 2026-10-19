import Poincare4D.CollarBoundaryCoordinates

/-! The full Cartesian attaching-interior neighborhood, including the
normal disk center, has no retained physical boundary points. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualAttachmentInterior
open DifferentialGeometry.Topology
open LocalPlumbingInwardCollar (zeroTime)

theorem interiorChild_not_kept (c : Bool) (u : ℝ) (q : CollarSource) :
    childCoordinates c u q ∉ keptChild c := by
  change ActualAttachmentEdge.childCoordinates c (mark u q.1,q.2) ∉ keptChild c
  rw [childCoordinates_mem_kept_iff]
  exact ne_of_lt (mem_ball_zero_iff.mp q.1.2.2)

theorem interiorParent_not_kept (p : Bool) (u : ℝ) (q : CollarSource) :
    parentCoordinates p u q ∉ keptParent p := by
  rintro ⟨hb,hn⟩
  have ht : (q.2:ℝ)=0 := (parentCoordinates_mem_boundary_iff p _).mp hb
  have hq : trace q.1=q := Prod.ext rfl (Subtype.ext ht.symm)
  apply hn
  refine ⟨mark u q.1,mem_ball_zero_iff.mp q.1.2.2,?_⟩
  exact (parentCoordinates_trace p u q.1).symm.trans (congrArg (parentCoordinates p u) hq)

theorem interiorToActual_not_boundary (p c : Bool) (u : ℝ) (q : CartesianAdjunction) :
    toActual p c u q ∉ physicalBoundary p c := by
  induction q using Quot.ind with
  | mk q =>
    cases q with
    | inl q =>
      change ActualPlumbingAttachment.childInclusion p c (childCoordinates c u q) ∉ physicalBoundary p c
      rw [childInclusion_mem_iff]
      exact interiorChild_not_kept c u q
    | inr q =>
      change ActualPlumbingAttachment.parentInclusion p c (parentCoordinates p u q) ∉ physicalBoundary p c
      rw [parentInclusion_mem_iff]
      exact interiorParent_not_kept p u q

theorem interiorChart_not_boundary (p c : Bool) (u : ℝ) (z : euclideanDomain) :
    interiorChart p c u z ∉ physicalBoundary p c := by
  obtain ⟨q,rfl⟩ := euclideanRangeHomeomorph.surjective z
  rw [interiorChart_model]
  exact interiorToActual_not_boundary p c u q
end Poincare4D.ActualAttachmentBoundary
