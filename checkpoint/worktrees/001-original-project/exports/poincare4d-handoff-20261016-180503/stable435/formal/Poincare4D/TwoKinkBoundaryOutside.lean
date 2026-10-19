import Poincare4D.TwoKinkBoundaryLocal

/-! The exact outside window formulas preserve physical-boundary membership
on their entire domains, including the old and new outer corners. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction

theorem inner_window_boundary_iff (sign:Bool→Bool) (q:Plane) (z:TwoKinkAtlas.InnerWindow q):
    TwoKinkAtlas.lowerWindow (localPorts false) outsidePorts (TwoKinkAtlas.innerOld q) z∈
      GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkAtlas.lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
      (TwoKinkAtlas.innerNew q) z∈boundarySet sign:=by
  change GlobalSelfPlumbing.outsideInclusion false (TwoKinkAtlas.innerOld q z)∈
    GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkPlumbing.outsideInclusion sign (TwoKinkAtlas.innerNew q z)∈boundarySet sign
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff]
  have ho:‖((TwoKinkAtlas.innerOld q z).1:Plane)‖<3:=by
    have hs:‖(z.1:Plane)-q‖<1/2:=by simpa [mem_ball,dist_eq_norm] using z.1.2.2
    change ‖(z.1:Plane)-q‖<3
    linarith
  rw [old_boundary_of_base_lt _ ho,
    outside_boundary_of_base_lt _ z.1.2.1.1]
  rfl

theorem exists_compatible_chart_outside_inner (sign:Bool→Bool) (p:TwoKinkPorts.Outside)
    (hn:‖(p.1:Plane)‖<3) (hp:p∉range TwoKinkPorts.outsidePort):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      TwoKinkPlumbing.outsideInclusion sign p∈e.source ∧ Compatible e (boundarySet sign):=by
  let q:Plane:=p.1
  let z:TwoKinkAtlas.InnerWindow q:=(⟨p.1,TwoKinkAtlas.freeBase_of_away p hn hp,by simp [q]⟩,p.2)
  let :Nonempty (TwoKinkAtlas.InnerWindow q):=⟨z⟩
  have ho:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (TwoKinkAtlas.innerOld q)
    (TwoKinkAtlas.isOpenEmbedding_innerOld q) (TwoKinkAtlas.innerOld_misses q)
  have ht:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
    (TwoKinkPlumbing.injective_localPorts sign) TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range
    (TwoKinkAtlas.innerNew q) (TwoKinkAtlas.isOpenEmbedding_innerNew q) (TwoKinkAtlas.innerNew_misses q)
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart false
    (TwoKinkAtlas.lowerWindow _ _ (TwoKinkAtlas.innerOld q) z)
  refine ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (inner_window_boundary_iff sign q y)

theorem outer_window_boundary_iff (sign:Bool→Bool) (z:TwoKinkAtlas.OuterWindow):
    TwoKinkAtlas.lowerWindow (localPorts false) outsidePorts TwoKinkAtlas.outerOld z∈
      GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkAtlas.lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
      TwoKinkAtlas.outerNew z∈boundarySet sign:=by
  change GlobalSelfPlumbing.outsideInclusion false (TwoKinkAtlas.outerOld z)∈
    GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkPlumbing.outsideInclusion sign (TwoKinkAtlas.outerNew z)∈boundarySet sign
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff]
  rfl

theorem exists_compatible_chart_outside_outer (sign:Bool→Bool) (p:TwoKinkPorts.Outside)
    (hn:2<‖(p.1:Plane)‖):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      TwoKinkPlumbing.outsideInclusion sign p∈e.source ∧ Compatible e (boundarySet sign):=by
  let z:TwoKinkAtlas.OuterWindow:=(⟨p.1,mem_closedBall_zero_iff.mp p.1.2.1,hn⟩,p.2)
  let :Nonempty TwoKinkAtlas.OuterWindow:=⟨z⟩
  have ho:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range TwoKinkAtlas.outerOld
    TwoKinkAtlas.isOpenEmbedding_outerOld TwoKinkAtlas.outerOld_misses
  have ht:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
    (TwoKinkPlumbing.injective_localPorts sign) TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range
    TwoKinkAtlas.outerNew TwoKinkAtlas.isOpenEmbedding_outerNew TwoKinkAtlas.outerNew_misses
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart false
    (TwoKinkAtlas.lowerWindow _ _ TwoKinkAtlas.outerOld z)
  refine ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (outer_window_boundary_iff sign y)
end Poincare4D.TwoKinkBoundary
