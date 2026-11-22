import R10FTorusInteriorR42
import R10FFrameR41
import RGCConsumerTheorems

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower Placement)
open ThreadingContract (OpenHandle OpenCollar)
open CoreCassonTarget (OpenAttachingRegion standardAttachingMap rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)

section FullRoot

variable {Q : LevelTree} {G : GeometricTower Q 5} (S : R41.SourcePlacement G)

def placedClosedMark : C(RootTorus S.tree, Stage Q 5) := by
  refine S.intoTower.comp ⟨S.defining.closedAttaching, ?_⟩
  have he : S.defining.closedAttaching = finiteInKR4 S.defining 5 ∘ rootMark S.tree 5 :=
    funext (fun a => (congrArg S.defining.q (S.defining.finite_root 5 a)).symm)
  rw [he]
  exact (finiteInKR4 S.defining 5).continuous.comp (rootMark S.tree 5).continuous

theorem placedClosedMark_range : range (placedClosedMark S) = range (rootMark Q 5) := by
  change range (S.intoTower ∘ S.defining.closedAttaching) = _
  rw [range_comp, S.negative_eq]

theorem placedClosedMark_embedding (hS : R10F.DefinesActual S.defining) :
    IsEmbedding (placedClosedMark S) := by
  change IsEmbedding (S.intoTower ∘ S.defining.closedAttaching)
  exact S.embedding.comp (R41.canonical_closedAttaching_embedding _ hS)

def inducedFullMark (hS : R10F.DefinesActual S.defining) : RootTorus Q ≃ₜ RootTorus S.tree :=
  R41.compareEmbeddings (R41.rootMark_embedding Q 5)
    (placedClosedMark_embedding S hS) (placedClosedMark_range S).symm

theorem inducedFullMark_reads (hS : R10F.DefinesActual S.defining) (a : RootTorus Q) :
    S.intoTower (S.defining.closedAttaching (inducedFullMark S hS a)) = rootMark Q 5 a :=
  (R41.comparison_reads (R41.rootMark_embedding Q 5)
    (placedClosedMark_embedding S hS) (placedClosedMark_range S).symm a).symm

theorem inducedFullMark_open_iff (hS : R10F.DefinesActual S.defining) (a : RootTorus Q) :
    ‖(inducedFullMark S hS a).2.val‖ < normalRadius ↔ ‖a.2.val‖ < normalRadius :=
  solidTorus_open_disk_iff (outerRadius_pos _) (outerRadius_pos _)
    (by norm_num [normalRadius]) (inducedFullMark S hS) a

end FullRoot

section PlacementReads

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
  {G : GeometricTower Q 5} (A : Corrected.MarkedStageChoice F) (S : R41.SourcePlacement G)
  (L : R41.CollarLift A.collar S)

theorem attaching_range_eq_negative (hS : R10F.DefinesActual S.defining) (B : BetaPresentationR4 S.defining) :
    range (R41.placementOf A S L).attaching = B.negativeFace := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    rw [negative_eq_closed_r4]
    change (L.collar (F.rootInCollar a)).val ∈ range S.defining.closedAttaching
    have h : S.intoTower (L.collar (F.rootInCollar a)).val ∈ range (rootMark Q 5) :=
      ⟨fullParameter _ a, L.root_eq a (F.rootInCollar a) rfl |>.symm⟩
    rw [← S.negative_eq] at h
    obtain ⟨p,hp,he⟩ := h
    exact S.embedding.injective he ▸ hp
  · intro hx
    obtain ⟨a,ha⟩ := hx
    let c : RootTorus S.tree := fullParameter _ a
    let b := (inducedFullMark S hS).symm c
    have hb : inducedFullMark S hS b = c := (inducedFullMark S hS).apply_symm_apply c
    have hb' : ‖b.2.val‖ < normalRadius := by
      rw [← inducedFullMark_open_iff S hS b, hb]
      exact mem_ball_zero_iff.mp a.2.property
    let u : OpenAttachingRegion Q := (b.1, ⟨b.2.val, mem_ball_zero_iff.mpr hb'⟩)
    have hu : fullParameter _ u = b := rfl
    refine ⟨u, Subtype.ext ?_⟩
    apply S.embedding.injective
    change S.intoTower (L.collar (F.rootInCollar u)).val = S.intoTower x.val
    rw [L.root_eq u (F.rootInCollar u) rfl]
    change rootMark Q 5 (fullParameter _ u) = S.intoTower x.val
    rw [hu, ← inducedFullMark_reads S hS b, hb]
    exact congrArg S.intoTower ha

end PlacementReads

section AlphaReads

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
  {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) {P : Placement F D.Retained}
  (C : R41.FullCollarBinding M P)

def alignedAlpha : OpenHandle Q ≃ₜ Y :=
  (R41.FullCollarBinding.alpha_relative M C (fun _ => 1) continuous_const (fun _ => zero_lt_one)).choose

theorem alignedAlpha_reads (u : OpenCollar Q F.cut) :
    alignedAlpha M C u.val = M.r (M.B.q (P.collar u)) := by
  have ha :=
    (R41.FullCollarBinding.alpha_relative M C (fun _ => 1) continuous_const (fun _ => zero_lt_one)).choose_spec.2
  exact (ha u.val (mem_range_self u)).trans (R41.FullCollarBinding.collar_commutes M C u)

def alphaToBeta : OpenHandle Q ≃ₜ M.B.Space :=
  (alignedAlpha M C).trans M.r.symm

theorem alphaToBeta_negative (hneg : range P.attaching = M.B.negativeFace) :
    alphaToBeta M C '' range (standardAttachingMap Q) = M.B.q '' M.B.negativeFace := by
  rw [← hneg, ← range_comp, ← range_comp]
  have he : alphaToBeta M C ∘ standardAttachingMap Q = M.B.q ∘ P.attaching := by
    funext a
    have h := alignedAlpha_reads M C (F.rootInCollar a)
    change M.r.symm (alignedAlpha M C (F.rootInCollar a).val) = M.B.q (P.attaching a)
    rw [h, Homeomorph.symm_apply_apply, P.collar_root a (F.rootInCollar a) rfl]
  rw [he]

end AlphaReads
end Poincare4D.R10F.R42
