import R10FStatementsR41

/-! Marked collar and lift on the corrected stage with the original cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open ThreadingContract (OpenHandle OpenCollar)
open R10F.Corrected (FramedTower ClosedFrame Placement)
open LocalCollar (collarRestriction_embedding)

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}

variable (A : ClosedFrame F) {G : GeometricTower Q 5} (S : SourcePlacement G)

/-- Exact geometric obligations on the original closed collar inside the same corrected stage. -/
structure LiftConditions : Prop where
  closed_range : range A.map ⊆ range S.intoTower
  open_avoids_frontier : ∀ x : OpenCollar Q F.cut,
    A.map (A.restrict x) ∉ frontier (range S.intoTower)

theorem conditions_of_closed_range_open_image
    (hc : range A.map ⊆ range S.intoTower)
    (ho : IsOpen (range (A.map.comp A.restrict))) : LiftConditions A S := by
  refine ⟨hc, fun x hx => ?_⟩
  have hsub : range (A.map.comp A.restrict) ⊆ range S.intoTower := by
    rintro y ⟨z, rfl⟩
    exact hc (mem_range_self _)
  have hin : A.map (A.restrict x) ∈ interior (range S.intoTower) :=
    interior_maximal hsub ho (mem_range_self x)
  exact hx.2 hin

/-- Same-tower containment expressed entirely in the caller's frame. -/
def FrameInRetained : Prop :=
  range F.frame ⊆ range (fun z : S.defining.Retained =>
    F.intoLevel (S.intoTower z.val))

theorem open_avoids_frontier_iff_frameInRetained
    (hc : range A.map ⊆ range S.intoTower) :
    (∀ x : OpenCollar Q F.cut, A.map (A.restrict x) ∉ frontier (range S.intoTower)) ↔
      FrameInRetained (F := F) S := by
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hc (mem_range_self (A.restrict x))
    have hret : z ∈ S.defining.positiveFrontierᶜ := by
      intro hp
      apply h x
      rw [← hz, S.stage_frontier]
      exact ⟨z, hp, rfl⟩
    exact ⟨⟨z, hret⟩, (congrArg F.intoLevel hz).trans (A.frame_eq x)⟩
  · intro h x hx
    obtain ⟨z, hz⟩ := h (mem_range_self x)
    have he : S.intoTower z.val = A.map (A.restrict x) := F.tower_embedding.injective (hz.trans (A.frame_eq x).symm)
    rw [← he, S.stage_frontier] at hx
    obtain ⟨v, hv, he'⟩ := hx
    exact z.property (S.embedding.injective he' ▸ hv)

def admissibleOfClosedRange (h : range A.map ⊆ range S.intoTower) :
    AdmissibleCollar Q F.cut where
  cut_pos := F.cut_pos
  cut_lt := F.cut_lt
  closedCut := A.closedCut
  closedCut_pos := A.closedCut_pos
  closedCut_lt := A.closedCut_lt
  closedFrame := A.map
  embedding := A.embedding
  root_eq := A.root_eq
  boundary_contact := fun z hz => by
    have hm : A.map z ∈ range S.intoTower ∩ physicalBoundary Q 5 :=
      ⟨h (mem_range_self z), hz⟩
    rwa [S.boundary_meet] at hm

def markedStage (h : range A.map ⊆ range S.intoTower) : Corrected.MarkedStageChoice F where
  collar := admissibleOfClosedRange A S h
  frame_agreement := A.frame_eq

variable (h : LiftConditions A S)

def closedLift : C(ClosedCollar Q A.closedCut, S.defining.K) :=
  ⟨fun z => S.embedding.toHomeomorph.symm ⟨A.map z, h.closed_range (mem_range_self z)⟩,
    S.embedding.toHomeomorph.symm.continuous.comp (A.map.continuous.subtype_mk _)⟩

theorem closedLift_reads (z : ClosedCollar Q A.closedCut) :
    S.intoTower (closedLift A S h z) = A.map z := by
  exact congrArg Subtype.val (S.embedding.toHomeomorph.apply_symm_apply
    ⟨A.map z, h.closed_range (mem_range_self z)⟩)

private theorem closedLift_embedding : IsEmbedding (closedLift A S h) := by
  apply IsEmbedding.of_comp (closedLift A S h).continuous S.intoTower.continuous
  have he : S.intoTower ∘ closedLift A S h = A.map := funext (closedLift_reads A S h)
  rw [he]
  exact A.embedding

private theorem openLift_retained (x : OpenCollar Q F.cut) :
    closedLift A S h (A.restrict x) ∈ S.defining.positiveFrontierᶜ := by
  intro hp
  apply h.open_avoids_frontier x
  rw [S.stage_frontier, ← closedLift_reads A S h]
  exact ⟨_, hp, rfl⟩

def collarLiftOfConditions : CollarLift (markedStage A S h.closed_range).collar S where
  collar := ⟨fun x => ⟨closedLift A S h (A.restrict x), openLift_retained A S h x⟩,
    ((closedLift A S h).continuous.comp A.restrict.continuous).subtype_mk _⟩
  embedding :=
    ((closedLift_embedding A S h).comp
      (collarRestriction_embedding Q A.closedCut F.cut A.closedCut_lt)).codRestrict _ _
  root_eq := by
    intro a x hx
    change S.intoTower (closedLift A S h (A.restrict x)) = rootOpen Q 5 a
    rw [closedLift_reads]
    apply A.root_eq (fullParameter _ a)
    apply Prod.ext
    · exact congrArg (fun z : OpenHandle Q => z.1) hx
    · apply Subtype.ext
      exact congrArg (fun z : OpenHandle Q => (z.2 : ℂ)) hx
  closedCollar := closedLift A S h
  closed_embedding := closedLift_embedding A S h
  closed_eq := closedLift_reads A S h
  restrict_eq := fun _ => rfl


def closedFrameOfMarked (P : Corrected.MarkedStageChoice F) : ClosedFrame F :=
  ⟨P.collar.closedCut, P.collar.closedCut_pos, P.collar.closedCut_lt, P.collar.closedFrame,
    P.collar.embedding, P.collar.root_eq, P.frame_agreement⟩

theorem conditionsOfMarked (P : Corrected.MarkedStageChoice F) (L : CollarLift P.collar S) :
    LiftConditions (closedFrameOfMarked P) S := by
  constructor
  · rintro _ ⟨z, rfl⟩
    exact ⟨L.closedCollar z, L.closed_eq z⟩
  · intro x hx
    change P.collar.closedFrame (collarRestriction Q P.collar.closedCut F.cut P.collar.closedCut_lt x)
      ∈ frontier (range S.intoTower) at hx
    rw [← L.closed_eq, ← L.restrict_eq, S.stage_frontier] at hx
    obtain ⟨z, hz, he⟩ := hx
    exact (L.collar x).property (S.embedding.injective he ▸ hz)

theorem hasMarkedLift_iff :
    (∃ P : Corrected.MarkedStageChoice F, Nonempty (CollarLift P.collar S)) ↔
      ∃ A : ClosedFrame F, LiftConditions A S := by
  constructor
  · rintro ⟨P, ⟨L⟩⟩
    exact ⟨closedFrameOfMarked P, conditionsOfMarked S P L⟩
  · rintro ⟨A, h⟩
    exact ⟨markedStage A S h.closed_range, ⟨collarLiftOfConditions A S h⟩⟩

section Placement

def placementOf (A : Corrected.MarkedStageChoice F) (S : SourcePlacement G)
    (L : CollarLift A.collar S) : Placement F S.defining.Retained where
  intoTower := S.intoTower.comp ⟨Subtype.val, continuous_subtype_val⟩
  embedding := S.embedding.comp IsEmbedding.subtypeVal
  attaching := L.collar.comp F.rootInCollar
  attaching_embedding := L.embedding.comp F.rootInCollar_embedding
  collar := L.collar
  collar_embedding := L.embedding
  collar_root := fun a x hx => congrArg L.collar (Subtype.ext hx :
    x = F.rootInCollar a)
  frame_eq := by
    intro x
    change F.intoLevel (S.intoTower (L.collar x).val) = F.frame x
    rw [L.restrict_eq, L.closed_eq]
    exact A.frame_agreement x

end Placement

end Poincare4D.R10F.R41
