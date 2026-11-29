import R10FJointR45

/-!
# Independent Attack of R4.5: Uncoupled `M → Bind` Emptiness (`Poincare4D.R10X`)

Proves `bind_empty_on_restricted_meeting` and `bind_empty_in_r45_telescope`:
for EVERY valid `(F, CF, P, U, J, O)` and EVERY valid `M : MeetingChoice O S₅₁.source.defining`,
there exists a valid `M' : MeetingChoice O S₅₁.source.defining` (identical except for a thinner
collar cut on `B.cut` and corresponding collar/designLift restriction) for which
`R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)` is EMPTY.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower MarkedStageChoice)
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

def shrinkBetaPresentation {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (c : ℝ) (hc_gt : B.cut < c)
    (hc_lt : c < outerRadius (rootKinks T)) : BetaPresentationR4 D where
  design := B.design
  design_closed := B.design_closed
  frontier_in_design := B.frontier_in_design
  negative_in_design := B.negative_in_design
  disk := B.disk
  disk_embedding := B.disk_embedding
  disk_flat := B.disk_flat
  disk_disjoint := B.disk_disjoint
  disk_in_design := B.disk_in_design
  cut := c
  cut_pos := B.cut_pos.trans hc_gt
  cut_lt := hc_lt
  collar := B.collar.comp ⟨fun u => ⟨u.val, hc_gt.trans u.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  collar_embedding := B.collar_embedding.comp
    (IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal)
  collar_root := fun a x hx => B.collar_root a ⟨x.val, hc_gt.trans x.property⟩ hx
  collar_in_design := fun x => B.collar_in_design ⟨x.val, hc_gt.trans x.property⟩

def shrinkMeetingR4 {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) (c : ℝ) (hc_gt : M.B.cut < c)
    (hc_lt : c < outerRadius (rootKinks T)) : MeetingR4 O D Y where
  θ := M.θ
  admissible := M.admissible
  B := shrinkBetaPresentation M.B c hc_gt hc_lt
  qA := M.qA
  alpha_exact := M.alpha_exact
  f := M.f
  f_rep := M.f_rep
  g := M.g
  g_embedding := M.g_embedding
  g_range := M.g_range
  r := M.r
  representative := M.representative
  designLift := M.designLift.comp ⟨fun u => ⟨u.val, hc_gt.trans u.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  collar_protected := fun v => M.collar_protected ⟨v.val, hc_gt.trans v.property⟩
  collar_lift := fun v => M.collar_lift ⟨v.val, hc_gt.trans v.property⟩
  diskIndex := M.diskIndex
  disk_carrier := M.disk_carrier
  diskParam := M.diskParam
  diskParam_range := M.diskParam_range
  disk_transport := M.disk_transport
  gapIndex := M.gapIndex
  hole_frontier_carrier := M.hole_frontier_carrier
  gap_frontier := M.gap_frontier

/-- REFUTATION OF UNCOUPLED `M → Bind`: for any `(F, S, A, L, O)` and any `M : MeetingChoice O S.source.defining`,
there exists a valid `M' : MeetingChoice O S.source.defining` (identical except for a thinner collar cut)
for which `R41.FullCollarBinding M'.meeting (placementOf A S.source L)` is EMPTY. -/
theorem bind_empty_on_restricted_meeting {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : FramedTower N Q)
    (S : R10F.R41.SourceChoice Q hQ) (A : MarkedStageChoice F) (L : R10F.R41.CollarLift A.collar S.source)
    (O : OrderedAssociation S.source.tree) (M : R10F.MeetingChoice O S.source.defining) :
    ∃ M' : R10F.MeetingChoice O S.source.defining,
      IsEmpty (letI := M'.metric; R10F.R41.FullCollarBinding M'.meeting (R10F.R41.placementOf A S.source L)) := by
  letI := M.metric
  let p := R10F.R41.placementOf A S.source L
  by_cases h : Nonempty (R10F.R41.FullCollarBinding M.meeting p)
  · obtain ⟨Bind⟩ := h
    let RQ := outerRadius (rootKinks Q)
    let RT := outerRadius (rootKinks S.source.tree)
    have hmid_gt : F.cut < (F.cut + RQ) / 2 := by linarith [F.cut_lt]
    have hmid_lt : (F.cut + RQ) / 2 < RQ := by linarith [F.cut_lt]
    have hmid_pos : 0 < (F.cut + RQ) / 2 := F.cut_pos.trans hmid_gt
    have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    let x0 : OpenCollar Q F.cut :=
      ⟨(⟨(((F.cut + RQ) / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le]; exact hmid_lt.le)⟩,
        ⟨0, mem_ball_self hnr⟩),
       by change F.cut < ‖(((F.cut + RQ) / 2 : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le]; exact hmid_gt⟩
    let v0 := Bind.delta x0
    have hv0_gt : M.meeting.B.cut < ‖v0.val.1.val‖ := v0.property
    have hv0_lt : ‖v0.val.1.val‖ < RT := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v0.val.1.property) ?_
      intro heq
      let a' : OpenAttachingRegion S.source.tree := (⟨v0.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, v0.val.2)
      have hmem : p.collar x0 ∈ M.meeting.B.negativeFace := by
        rw [Bind.collar_model x0]; exact ⟨a', (M.meeting.B.collar_root a' v0 (Prod.ext rfl rfl)).symm⟩
      rw [← attaching_range_eq_negative A S.source L S.defining_actual M.meeting.B] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hnorm : ‖x0.val.1.val‖ = RQ := by
        rw [p.collar_embedding.injective ha.symm]; exact mem_sphere_zero_iff_norm.mp a.1.property
      change ‖(((F.cut + RQ) / 2 : ℝ) : ℂ)‖ = RQ at hnorm
      rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le] at hnorm; linarith
    let c : ℝ := (‖v0.val.1.val‖ + RT) / 2
    have hc_gt : M.meeting.B.cut < c := by dsimp [c]; linarith
    have hc_lt : c < RT := by dsimp [c]; linarith
    refine ⟨⟨M.space, M.metric, shrinkMeetingR4 M.meeting c hc_gt hc_lt⟩, ⟨fun Bind' => ?_⟩⟩
    have heq_v : v0.val = (Bind'.delta x0).val :=
      congrArg Subtype.val (M.meeting.B.collar_embedding.injective
        ((Bind.collar_model x0).symm.trans (Bind'.collar_model x0)))
    have hgt : c < ‖v0.val.1.val‖ := by rw [heq_v]; exact (Bind'.delta x0).property
    dsimp [c] at hgt; linarith
  · exact ⟨M, not_nonempty_iff.mp h⟩

/-- Exact R4.5 telescope specialization of `bind_empty_on_restricted_meeting`. -/
theorem bind_empty_in_r45_telescope {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : RepairedFramedTower N Q)
    (CF : ClosedFrameLeafR45 F) (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ∃ M' : R10F.MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      IsEmpty (letI := M'.metric;
        R10F.R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J)) :=
  bind_empty_on_restricted_meeting F.base (sourceOfRepairedIterationR45 U J)
    (MarkedLiftLeaf.mark _ (markedLift_of_repaired_iteration_R45 U CF J))
    (MarkedLiftLeaf.lift _ (markedLift_of_repaired_iteration_R45 U CF J)) O M

end Poincare4D.R10X
