import R10FH4Port
import R10FRawStages
import LocalAdmissibleCollar

/-! Fixed-cut marked placement. The closed frame is pulled through the chosen
bridge, then through the embedding of the very same R4 source. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.FixedLift

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4 ThreadingContract
open LocalCollar (collarRestriction_embedding)

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}

/-- The original frame extended to a marked closed collar in the raw stage.
The open cut is the prescribed cut of F. -/
structure RawClosedFrame (F : FramedTower N Q) where
  closedCut : ℝ
  closedCut_pos : 0 < closedCut
  closedCut_lt : closedCut < F.cut
  map : C(ClosedCollar Q closedCut, FiniteBranchingPlumbingTower.Stage Q 5)
  embedding : IsEmbedding map
  root_eq : ∀ a (z : ClosedCollar Q closedCut), z.val = standardMark _ a →
    map z = Consumers.rootAttaching Q 5 a
  frame_eq : ∀ x : OpenCollar Q F.cut,
    F.tower.e (map (collarRestriction Q closedCut F.cut closedCut_lt x)) = F.frame x

def rawClosedFrame_of_sixStage [ChartedSpace (EuclideanHalfSpace 4) N]
    (G : PlacementContract.SixStageGeometry F) : RawClosedFrame F :=
  ⟨G.collarCut, G.collarCut_pos, G.collarCut_lt, G.closedFrame,
    G.closedFrame_embedding, G.closed_root, G.frame_eq⟩

variable (A : RawClosedFrame F) (B : RawStageComparison Q)
  {G : GeometricTower Q 5} (S : SourcePlacementR4 G)

def RawClosedFrame.restrict : C(OpenCollar Q F.cut, ClosedCollar Q A.closedCut) :=
  collarRestriction Q A.closedCut F.cut A.closedCut_lt

def RawClosedFrame.pullback : C(ClosedCollar Q A.closedCut, Stage Q 5) :=
  (⟨B.e.symm, B.e.symm.continuous⟩ : C(_, _)).comp A.map

theorem RawClosedFrame.pullback_embedding : IsEmbedding (A.pullback B) :=
  B.e.symm.isEmbedding.comp A.embedding

theorem RawClosedFrame.root_read (a : RootTorus Q) (z : ClosedCollar Q A.closedCut)
    (hz : z.val = standardMark _ a) : A.pullback B z = rootMark Q 5 a := by
  apply B.e.injective
  change B.e (B.e.symm (A.map z)) = B.e (rootMark Q 5 a)
  rw [Homeomorph.apply_symm_apply, A.root_eq a z hz, B.root_eq]

/-- Exact geometric obligations on the original closed collar after using B. -/
structure Conditions : Prop where
  closed_range : range (A.pullback B) ⊆ range S.intoTower
  open_avoids_frontier : ∀ x : OpenCollar Q F.cut,
    A.pullback B (A.restrict x) ∉ frontier (range S.intoTower)

theorem conditions_of_closed_range_open_image
    (hc : range (A.pullback B) ⊆ range S.intoTower)
    (ho : IsOpen (range ((A.pullback B).comp A.restrict))) : Conditions A B S := by
  refine ⟨hc, fun x hx => ?_⟩
  have hsub : range ((A.pullback B).comp A.restrict) ⊆ range S.intoTower := by
    rintro y ⟨z, rfl⟩
    exact hc (mem_range_self _)
  have hin : A.pullback B (A.restrict x) ∈ interior (range S.intoTower) :=
    interior_maximal hsub ho (mem_range_self x)
  exact hx.2 hin

/-- Same-tower containment expressed entirely in the caller's raw frame. -/
def FrameInRetained : Prop :=
  range F.frame ⊆ range (fun z : S.defining.Retained =>
    F.tower.e (B.e (S.intoTower z.val)))

theorem open_avoids_frontier_iff_frameInRetained
    (hc : range (A.pullback B) ⊆ range S.intoTower) :
    (∀ x : OpenCollar Q F.cut, A.pullback B (A.restrict x) ∉ frontier (range S.intoTower)) ↔
      FrameInRetained (F := F) B S := by
  have hw (x : OpenCollar Q F.cut) :
      F.tower.e (B.e (A.pullback B (A.restrict x))) = F.frame x := by
    change F.tower.e (B.e (B.e.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact A.frame_eq x
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hc (mem_range_self (A.restrict x))
    have hret : z ∈ S.defining.positiveFrontierᶜ := by
      intro hp
      apply h x
      rw [← hz, S.stage_frontier]
      exact ⟨z, hp, rfl⟩
    exact ⟨⟨z, hret⟩, (congrArg (F.tower.e ∘ B.e) hz).trans (hw x)⟩
  · intro h x hx
    obtain ⟨z, hz⟩ := h (mem_range_self x)
    have he := B.e.injective (F.tower.isClosedEmbedding.injective (hz.trans (hw x).symm))
    rw [← he, S.stage_frontier] at hx
    obtain ⟨v, hv, he'⟩ := hx
    exact z.property (S.embedding.injective he' ▸ hv)

def admissibleOfClosedRange (h : range (A.pullback B) ⊆ range S.intoTower) :
    AdmissibleCollar Q F.cut where
  cut_pos := F.cut_pos
  cut_lt := F.cut_lt
  closedCut := A.closedCut
  closedCut_pos := A.closedCut_pos
  closedCut_lt := A.closedCut_lt
  closedFrame := A.pullback B
  embedding := A.pullback_embedding B
  root_eq := A.root_read B
  boundary_contact := fun z hz => by
    have hm : A.pullback B z ∈ range S.intoTower ∩ physicalBoundary Q 5 :=
      ⟨h (mem_range_self z), hz⟩
    rwa [S.boundary_meet] at hm

def markedStage (h : range (A.pullback B) ⊆ range S.intoTower) : MarkedStageChoice F where
  raw := B
  collar := admissibleOfClosedRange A B S h
  frame_agreement := by
    intro x
    change F.tower.e (B.e (B.e.symm (A.map (A.restrict x)))) = F.frame x
    rw [Homeomorph.apply_symm_apply]
    exact A.frame_eq x

variable (h : Conditions A B S)

def closedLift : C(ClosedCollar Q A.closedCut, S.defining.K) :=
  ⟨fun z => S.embedding.toHomeomorph.symm ⟨A.pullback B z, h.closed_range (mem_range_self z)⟩,
    S.embedding.toHomeomorph.symm.continuous.comp ((A.pullback B).continuous.subtype_mk _)⟩

theorem closedLift_reads (z : ClosedCollar Q A.closedCut) :
    S.intoTower (closedLift A B S h z) = A.pullback B z := by
  exact congrArg Subtype.val (S.embedding.toHomeomorph.apply_symm_apply
    ⟨A.pullback B z, h.closed_range (mem_range_self z)⟩)

private theorem closedLift_embedding : IsEmbedding (closedLift A B S h) := by
  apply IsEmbedding.of_comp (closedLift A B S h).continuous S.intoTower.continuous
  have he : S.intoTower ∘ closedLift A B S h = A.pullback B := funext (closedLift_reads A B S h)
  rw [he]
  exact A.pullback_embedding B

private theorem openLift_retained (x : OpenCollar Q F.cut) :
    closedLift A B S h (A.restrict x) ∈ S.defining.positiveFrontierᶜ := by
  intro hp
  apply h.open_avoids_frontier x
  rw [S.stage_frontier, ← closedLift_reads A B S h]
  exact ⟨_, hp, rfl⟩

def collarLiftOfConditions : CollarLiftR4 (markedStage A B S h.closed_range).collar S where
  collar := ⟨fun x => ⟨closedLift A B S h (A.restrict x), openLift_retained A B S h x⟩,
    ((closedLift A B S h).continuous.comp A.restrict.continuous).subtype_mk _⟩
  embedding :=
    ((closedLift_embedding A B S h).comp
      (collarRestriction_embedding Q A.closedCut F.cut A.closedCut_lt)).codRestrict _ _
  root_eq := by
    intro a x hx
    change S.intoTower (closedLift A B S h (A.restrict x)) = rootOpen Q 5 a
    rw [closedLift_reads]
    apply A.root_read B (fullParameter _ a)
    apply Prod.ext
    · exact congrArg (fun z : OpenHandle Q => z.1) hx
    · apply Subtype.ext
      exact congrArg (fun z : OpenHandle Q => (z.2 : ℂ)) hx
  closedCollar := closedLift A B S h
  closed_embedding := closedLift_embedding A B S h
  closed_eq := closedLift_reads A B S h
  restrict_eq := fun _ => rfl

/-- Conversely, a lift supplies precisely the closed coverage and open
avoidance condition on the same original marked frame it presents. -/
def rawClosedFrameOfMarked (P : MarkedStageChoice F) : RawClosedFrame F where
  closedCut := P.collar.closedCut
  closedCut_pos := P.collar.closedCut_pos
  closedCut_lt := P.collar.closedCut_lt
  map := (⟨P.raw.e, P.raw.e.continuous⟩ : C(_, _)).comp P.collar.closedFrame
  embedding := P.raw.e.isEmbedding.comp P.collar.embedding
  root_eq := fun a z hz =>
    (congrArg P.raw.e (P.collar.root_eq a z hz)).trans (P.raw.root_eq a)
  frame_eq := P.frame_agreement

theorem conditionsOfMarked (P : MarkedStageChoice F) (L : CollarLiftR4 P.collar S) :
    Conditions (rawClosedFrameOfMarked P) P.raw S := by
  have hmap (z : ClosedCollar Q P.collar.closedCut) :
      (rawClosedFrameOfMarked P).pullback P.raw z = P.collar.closedFrame z :=
    P.raw.e.symm_apply_apply _
  constructor
  · rintro _ ⟨z, rfl⟩
    rw [hmap]
    exact ⟨L.closedCollar z, L.closed_eq z⟩
  · intro x hx
    have hs : S.intoTower (L.collar x).val =
        (rawClosedFrameOfMarked P).pullback P.raw ((rawClosedFrameOfMarked P).restrict x) := by
      rw [L.restrict_eq, L.closed_eq, hmap]
      rfl
    rw [← hs, S.stage_frontier] at hx
    obtain ⟨z, hz, he⟩ := hx
    exact (L.collar x).property (S.embedding.injective he ▸ hz)

theorem hasMarkedLift_iff :
    (∃ P : MarkedStageChoice F, Nonempty (CollarLiftR4 P.collar S)) ↔
      ∃ (B : RawStageComparison Q) (A : RawClosedFrame F), Conditions A B S := by
  constructor
  · rintro ⟨P, ⟨L⟩⟩
    exact ⟨P.raw, rawClosedFrameOfMarked P, conditionsOfMarked S P L⟩
  · rintro ⟨B, A, h⟩
    exact ⟨markedStage A B S h.closed_range, ⟨collarLiftOfConditions A B S h⟩⟩

end Poincare4D.R10F.FixedLift
