import Poincare4D.PhysicalBoundaryQuotient

/-! Actual collar parameters detect the retained boundary, including zero time. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open LocalPlumbingInwardCollar (Time zeroTime)

theorem childCoordinates_mem_boundary_iff (c : Bool) (q : ActualAttachmentEdge.ChildSource) :
    ActualAttachmentEdge.childCoordinates c q ∈ boundarySet c ↔
      (q.2:ℝ)=0 ∨ ‖(q.1.2:Plane)‖=normalRadius := by
  rw [ActualAttachmentEdge.childCoordinates,GlobalPlumbingCollar.collar,Function.comp_apply,outsideInclusion_mem_iff]
  change ¬(‖GlobalPlumbingCollar.collarBase q.1.1 (LocalPlumbingInwardCollar.timeToInterval q.2)‖<3 ∧
    ‖(q.1.2:Plane)‖<normalRadius) ↔ _
  rw [GlobalPlumbingCollar.norm_collarBase]
  have ht := q.2.2.1
  have hn := mem_closedBall_zero_iff.mp q.1.2.2
  change 0 ≤ (q.2:ℝ) at ht
  change ¬(3-(q.2:ℝ)<3 ∧ _) ↔ _
  constructor
  · intro h
    by_cases hz : (q.2:ℝ)=0
    · exact Or.inl hz
    · have hp : 0<(q.2:ℝ) := lt_of_le_of_ne ht (Ne.symm hz)
      exact Or.inr (le_antisymm hn (le_of_not_gt (fun hlt => h ⟨by linarith,hlt⟩)))
  · rintro (ht | hn)
    · rw [ht]; simp
    · rw [hn]; simp

theorem childCoordinates_mem_removed_iff (c : Bool) (q : ActualAttachmentEdge.ChildSource) :
    ActualAttachmentEdge.childCoordinates c q ∈ removedChild c ↔
      (q.2:ℝ)=0 ∧ ‖(q.1.2:Plane)‖<normalRadius := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h := (ActualAttachmentEdge.isOpenEmbedding_childCoordinates c).injective
      ((ActualAttachmentEdge.childCoordinates_mark c a).trans he)
    have ht := congrArg (fun q : ActualAttachmentEdge.ChildSource => (q.2:ℝ)) h
    have hm := congrArg Prod.fst h
    exact ⟨ht.symm,hm ▸ ha⟩
  · rintro ⟨ht,hn⟩
    refine ⟨q.1,hn,?_⟩
    have hq : ActualAttachmentEdge.childMark q.1 = q := Prod.ext rfl (Subtype.ext ht.symm)
    exact (ActualAttachmentEdge.childCoordinates_mark c q.1).symm.trans
      (congrArg (ActualAttachmentEdge.childCoordinates c) hq)

theorem childCoordinates_mem_kept_iff (c : Bool) (q : ActualAttachmentEdge.ChildSource) :
    ActualAttachmentEdge.childCoordinates c q ∈ keptChild c ↔ ‖(q.1.2:Plane)‖=normalRadius := by
  rw [keptChild,mem_sdiff,childCoordinates_mem_boundary_iff,childCoordinates_mem_removed_iff]
  have hn := mem_closedBall_zero_iff.mp q.1.2.2
  constructor
  · rintro ⟨ht|he,h⟩
    · exact le_antisymm hn (le_of_not_gt (fun hlt => h ⟨ht,hlt⟩))
    · exact he
  · intro he
    exact ⟨Or.inr he,fun h => by simpa [he] using h.2⟩

theorem inwardCollar_mem_boundary_iff (p : Bool)
    (q : GlobalPlumbingInwardCollar.Source p) :
    GlobalPlumbingInwardCollar.collarToSpace p q ∈ boundarySet p ↔ (q.2:ℝ)=0 := by
  constructor
  · intro hb
    have hoff := (GlobalPlumbingInwardCollar.collar p q).2
    have hn : GlobalPlumbingInwardCollar.collarToSpace p q ∉ range (GlobalPlumbingCollar.collar p) :=
      fun h => hoff (Or.inr h)
    let b : GlobalPlumbingInwardCollar.Side p := ⟨GlobalPlumbingInwardCollar.collarToSpace p q,hb,hn⟩
    have he : GlobalPlumbingInwardCollar.collarToSpace p q =
        GlobalPlumbingInwardCollar.collarToSpace p (b,zeroTime) :=
      (GlobalPlumbingInwardCollar.collarToSpace_zero p b).symm
    exact congrArg (fun q : GlobalPlumbingInwardCollar.Source p => (q.2:ℝ))
      ((GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace p).injective he)
  · intro ht
    have he : q.2=zeroTime := Subtype.ext ht
    have hq : q=(q.1,zeroTime) := Prod.ext rfl he
    rw [hq,GlobalPlumbingInwardCollar.collarToSpace_zero]
    exact q.1.2.1

theorem parentCoordinates_mem_boundary_iff (p : Bool) (q : ActualAttachmentEdge.ParentSource p) :
    ActualAttachmentEdge.parentCoordinates p q ∈ boundarySet p ↔ (q.2:ℝ)=0 :=
  inwardCollar_mem_boundary_iff p _
end Poincare4D.ActualAttachmentBoundary
