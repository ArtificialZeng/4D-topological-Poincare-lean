import Poincare4D.FiniteKinkBoundaryLocal

/-! The exact outside window formulas preserve physical-boundary membership
on their entire domains, including the old and new outer corners. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction
variable {n:ℕ}

theorem inner_window_boundary_iff (sign:Fin n→Bool) (q:Plane) (z:FiniteKinkAtlas.InnerWindow n q):
    TwoKinkAtlas.lowerWindow (localPorts false) outsidePorts (FiniteKinkAtlas.innerOld (n:=n) q) z∈
      GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkAtlas.lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
      (FiniteKinkAtlas.innerNew q) z∈boundarySet sign:=by
  change GlobalSelfPlumbing.outsideInclusion false (FiniteKinkAtlas.innerOld (n:=n) q z)∈
    GlobalPlumbingBoundaryDefs.boundarySet false ↔
    FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkAtlas.innerNew q z)∈boundarySet sign
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff]
  have ho:‖((FiniteKinkAtlas.innerOld (n:=n) q z).1:Plane)‖<3:=by
    have hs:‖(z.1:Plane)-q‖<1/2:=by simpa [mem_ball,dist_eq_norm] using z.1.2.2
    change ‖(z.1:Plane)-q‖<3
    linarith
  rw [old_boundary_of_base_lt _ ho,
    outside_boundary_of_base_lt _ z.1.2.1.1]
  rfl

theorem exists_compatible_chart_outside_inner (sign:Fin n→Bool) (p:FiniteKinkPorts.Outside n)
    (hn:‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n) (hp:p∉range FiniteKinkPorts.outsidePort):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.outsideInclusion sign p∈e.source ∧ Compatible e (boundarySet sign):=by
  let q:Plane:=p.1
  let z:FiniteKinkAtlas.InnerWindow n q:=(⟨p.1,FiniteKinkAtlas.freeBase_of_away p hn hp,by simp [q]⟩,p.2)
  let :Nonempty (FiniteKinkAtlas.InnerWindow n q):=⟨z⟩
  have ho:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (FiniteKinkAtlas.innerOld (n:=n) q)
    (FiniteKinkAtlas.isOpenEmbedding_innerOld (n:=n) q) (FiniteKinkAtlas.innerOld_misses (n:=n) q)
  have ht:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    (FiniteKinkAtlas.innerNew q) (FiniteKinkAtlas.isOpenEmbedding_innerNew q) (FiniteKinkAtlas.innerNew_misses q)
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart false
    (TwoKinkAtlas.lowerWindow _ _ (FiniteKinkAtlas.innerOld (n:=n) q) z)
  refine ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (inner_window_boundary_iff sign q y)

theorem old_outsideBoundary_iff (p:Outside):
    p∈GlobalPlumbingBoundaryDefs.outsideBoundary ↔
      ‖(p.1:Plane)‖=3 ∨ ‖(p.2:Plane)‖=normalRadius:=by
  have hb:=mem_closedBall_zero_iff.mp p.1.2.1
  have hn:=mem_closedBall_zero_iff.mp p.2.2
  change ¬(‖(p.1:Plane)‖<3 ∧ ‖(p.2:Plane)‖<normalRadius) ↔ _
  constructor
  · intro h
    by_cases hbase:‖(p.1:Plane)‖=3
    · exact Or.inl hbase
    · exact Or.inr (le_antisymm hn (le_of_not_gt (fun hnormal=>h ⟨lt_of_le_of_ne hb hbase,hnormal⟩)))
  · rintro (h|h) ⟨hbase,hnormal⟩
    · exact (ne_of_lt hbase) h
    · exact (ne_of_lt hnormal) h

theorem outer_scaled_face_iff (z:FiniteKinkAtlas.OuterWindow n):
    ‖((FiniteKinkAtlas.outerOld z).1:Plane)‖=3 ↔
      ‖((FiniteKinkAtlas.outerNew z).1:Plane)‖=FiniteKinkPorts.outerRadius n:=by
  change ‖FiniteKinkAtlas.scale n • (z.1:Plane)‖=3 ↔ ‖(z.1:Plane)‖=FiniteKinkPorts.outerRadius n
  rw [FiniteKinkAtlas.norm_scale]
  constructor
  · intro h
    exact mul_left_cancel₀ (FiniteKinkAtlas.scale_pos n).ne'
      (h.trans (FiniteKinkAtlas.scale_mul_radius n).symm)
  · intro h
    rw [h,FiniteKinkAtlas.scale_mul_radius]

theorem outer_window_boundary_iff (sign:Fin n→Bool) (z:FiniteKinkAtlas.OuterWindow n):
    TwoKinkAtlas.lowerWindow (localPorts false) outsidePorts (FiniteKinkAtlas.outerOld (n:=n)) z∈
      GlobalPlumbingBoundaryDefs.boundarySet false ↔
    TwoKinkAtlas.lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
      FiniteKinkAtlas.outerNew z∈boundarySet sign:=by
  change GlobalSelfPlumbing.outsideInclusion false (FiniteKinkAtlas.outerOld z)∈
    GlobalPlumbingBoundaryDefs.boundarySet false ↔
    FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkAtlas.outerNew z)∈boundarySet sign
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,outsideInclusion_mem_iff,
    old_outsideBoundary_iff,outsideBoundary_iff]
  exact or_congr (outer_scaled_face_iff z) Iff.rfl

theorem exists_compatible_chart_outside_outer (sign:Fin n→Bool) (p:FiniteKinkPorts.Outside n)
    (hn:FiniteKinkPorts.bandRadius n<‖(p.1:Plane)‖):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.outsideInclusion sign p∈e.source ∧ Compatible e (boundarySet sign):=by
  let z:FiniteKinkAtlas.OuterWindow n:=(⟨p.1,mem_closedBall_zero_iff.mp p.1.2.1,hn⟩,p.2)
  let :Nonempty (FiniteKinkAtlas.OuterWindow n):=⟨z⟩
  have ho:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (FiniteKinkAtlas.outerOld (n:=n))
    (FiniteKinkAtlas.isOpenEmbedding_outerOld (n:=n)) (FiniteKinkAtlas.outerOld_misses (n:=n))
  have ht:=TwoKinkAtlas.isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    FiniteKinkAtlas.outerNew FiniteKinkAtlas.isOpenEmbedding_outerNew FiniteKinkAtlas.outerNew_misses
  obtain ⟨e,he,hcomp⟩:=BoundaryCompatibleAtlas.exists_chart false
    (TwoKinkAtlas.lowerWindow _ _ (FiniteKinkAtlas.outerOld (n:=n)) z)
  refine ⟨ActualAttachmentAtlas.transportChart _ ho _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ ho _ ht e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp _ hy).trans (outer_window_boundary_iff sign y)
end Poincare4D.FiniteKinkBoundary
