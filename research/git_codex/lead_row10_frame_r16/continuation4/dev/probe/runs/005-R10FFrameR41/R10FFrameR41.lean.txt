import R10FLiftR41
import R10FAssociationR41

/-! Row 10 assembly on the corrected-stage request. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open ThreadingContract (OpenHandle OpenCollar)
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open R10F (MeetingChoice SphereChoice negativeFace_subset_collar betaRecognitionR4_of_sphereControl)
open R10F.Corrected (FramedTower Placement RelativeOpenStandard)
open CollarEndpoint (RelativeMajorantApproximation)

/-- Full collar compatibility with the same β presentation. The base normalization
is pinned on the root. Inside the collar it may stretch radially to reach the
protected α locus. The normal-disk coordinate and both pointwise comparison
equations are retained. -/
structure FullCollarBinding {N : Type} [TopologicalSpace N] {Q T : LevelTree}
    {F : FramedTower N Q} {D : SBDefiningData T} {O : OrderedAssociation T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)
    (P : Placement F D.Retained) where
  nu : OpenHandle Q ≃ₜ IdealHandleModel.Handle
  nu_root : ∀ a : CoreCassonTarget.OpenAttachingRegion Q,
    (nu (CoreCassonTarget.standardAttachingMap Q a)).val.1 =
      ((4 / FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) : ℝ) : ℂ) * a.1.val
  nu_normal : ∀ z, (nu z).val.2 = ((4 / GlobalSelfPlumbing.normalRadius : ℝ) : ℂ) * z.2.val
  delta : C(OpenCollar Q F.cut, OpenCollar T M.B.cut)
  collar_model : ∀ u, P.collar u = M.B.collar (delta u)
  collar_coordinates : ∀ u, (M.designLift (delta u)).val = nu u.val

/-- The geometric leaf tuple. All later leaves refer to the selected outputs
of earlier leaves. There is no uniform geometric claim about arbitrary
BetaPresentationR4, SourcePlacementR4 or MeetingR4 inputs. -/
structure Leaves {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  source : SourceChoice Q hQ
  markedStage : Corrected.MarkedStageChoice F
  lift : CollarLift markedStage.collar source.source
  association : AssociationChoice source.source
  design : MeetingChoice association.order source.source.defining
  branchFrontier : letI := design.metric; BranchBinding association.geometry design.meeting
  upperDiagonal : letI := design.metric; design.meeting.upperDiagonalControlTarget
  fullCollar : letI := design.metric; FullCollarBinding design.meeting
    (placementOf markedStage source.source lift)
  betaSeparation : letI := design.metric; betaCollarSeparationTargetR4 design.meeting.B
  betaProper : letI := design.metric; IsProperMap design.meeting.B.q
  sphere : letI := design.metric; SphereChoice design.meeting.B

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
  {hQ : CoreCassonTarget.NoTerminalVertices Q}

/-- Exact placement on the framed request, with the original collar and ambient tower. -/
def Leaves.placement (L : Leaves F hQ) : Placement F L.source.source.defining.Retained :=
  placementOf L.markedStage L.source.source L.lift

/-- The row's output type is the literal full-collar type consumed by threading. -/
def row10Target (F : FramedTower N Q) (hQ : CoreCassonTarget.NoTerminalVertices Q) : Prop :=
  ∃ (S : SourceChoice Q hQ) (A : Corrected.MarkedStageChoice F) (L : CollarLift A.collar S.source),
    Nonempty (RelativeOpenStandard
      (placementOf A S.source L))


section Common

variable {N : Type} [TopologicalSpace N] {Q T : LevelTree}
  {F : FramedTower N Q} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) {P : Placement F D.Retained}

def FullCollarBinding.qAlpha (C : FullCollarBinding M P) : C(OpenHandle Q, Y) :=
  M.qA.comp ⟨C.nu, C.nu.continuous⟩

theorem FullCollarBinding.collar_commutes (C : FullCollarBinding M P)
    (u : OpenCollar Q F.cut) :
    C.qAlpha M u.val = realizedBetaMapR4 M.B M.r (P.collar u) := by
  change M.qA (C.nu u.val) = M.r (M.B.q (P.collar u))
  rw [C.collar_model, ← M.collar_lift, M.representative, M.f_rep, C.collar_coordinates]

theorem FullCollarBinding.alpha_relative (C : FullCollarBinding M P) :
    RelativeMajorantApproximation (C.qAlpha M)
      (range (Subtype.val : OpenCollar Q F.cut → OpenHandle Q)) := by
  have h := (ActualAlphaDesign.actualAlphaRecognition_holds T O.base_infinite
    O.readout O.readout_valid M.θ M.admissible).2.2 M.qA M.alpha_exact
  intro η hη hpos
  obtain ⟨a, hclose, hfix⟩ := h.2.1 (η ∘ C.nu.symm)
    (hη.comp C.nu.symm.continuous) (fun z => hpos (C.nu.symm z))
  refine ⟨C.nu.trans a, fun z => ?_, ?_⟩
  · simpa [FullCollarBinding.qAlpha] using hclose (C.nu z)
  · rintro _ ⟨u, rfl⟩
    apply hfix
    change C.nu u.val ∈ IdealHandleModel.protectedCollar
    rw [← C.collar_coordinates]
    exact M.collar_protected (C.delta u)

end Common

theorem retainedMetricModel {Q : LevelTree} (hQ : CoreCassonTarget.NoTerminalVertices Q)
    (S : SourceChoice Q hQ) :
    ∃ (X : Type) (metric : MetricSpace X),
      letI := metric
      Nonempty (X ≃ₜ S.source.defining.Retained) := by
  let j := (ActualStableStage.definingData Q hQ).finiteModel 5
  have hj : IsEmbedding (j ∘ S.source.intoTower) :=
    j.isEmbedding.comp S.source.embedding
  exact ⟨_, inferInstance, ⟨(hj.homeomorphImage S.source.defining.positiveFrontierᶜ).symm⟩⟩

/-- Exact full-collar standardness on the corrected placement chosen by the leaves. -/
theorem relativeStandard_on_leaves {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : Leaves F hQ) : Nonempty (RelativeOpenStandard L.placement) := by
  letI := L.design.metric
  let M := L.design.meeting
  let C := L.fullCollar
  obtain ⟨X, metric, ⟨m⟩⟩ := retainedMetricModel hQ L.source
  letI := metric
  have hs : betaSphereControlTargetR4 M.B :=
    ⟨L.sphere.source, L.sphere.target, L.sphere.control⟩
  have geom : BetaInteriorGeometryR4 M.B :=
    geometry_of_support_separation_r4 M.B L.betaProper
      (L.betaSeparation.mono_left (negativeFace_subset_collar M.B))
  have hβ := betaRecognitionR4_of_sphereControl M.B M.r X m geom hs
  obtain ⟨a, _, ha⟩ := FullCollarBinding.alpha_relative M C (fun _ => 1)
    continuous_const (fun _ => zero_lt_one)
  obtain ⟨b, _, hb⟩ := hβ.2 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  refine ⟨⟨b.trans a.symm, fun u => ?_⟩⟩
  change a.symm (b (L.placement.collar u)) = u.val
  apply a.injective
  rw [Homeomorph.apply_symm_apply, ha _ (mem_range_self u)]
  have hmem : L.placement.collar u ∈ range M.B.collar :=
    ⟨C.delta u, (C.collar_model u).symm⟩
  exact (hb _ hmem).trans ((FullCollarBinding.collar_commutes M C u).symm)

theorem row10Target_of_leaves {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : Leaves F hQ) : row10Target F hQ :=
  ⟨L.source, L.markedStage, L.lift, relativeStandard_on_leaves L⟩

end Poincare4D.R10F.R41
