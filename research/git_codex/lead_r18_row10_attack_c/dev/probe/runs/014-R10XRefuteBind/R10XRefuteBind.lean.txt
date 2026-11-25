import R10FNonVacuityR45

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology Filter Function
open scoped ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (SBDefiningData)
open JointAssociation (OrderedAssociation)
open ActualBetaDesignR4 (BetaPresentationR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

attribute [local instance] MeetingChoice.metric

private theorem norm_ofReal_nonneg'' {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.ofReal x‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

def openCollarRestrict (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    C(OpenCollar T c₂, OpenCollar T c₁) :=
  ⟨fun v => ⟨v.val, lt_of_le_of_lt hle v.property⟩,
   continuous_subtype_val.subtype_mk _⟩

theorem openCollarRestrict_embedding (T : LevelTree) {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    IsEmbedding (openCollarRestrict T hle) := by
  apply IsEmbedding.of_comp (openCollarRestrict T hle).continuous continuous_subtype_val
  exact IsEmbedding.subtypeVal

/-- Restricting the β open collar of any `BetaPresentationR4 D` to a narrower cut `c' ∈ (B.cut, R)`
leaves `design`, `disk`, `Unexplored`, `bareGap`, `support`, `Space`, and `q` definitionally unchanged. -/
def narrowBetaPresentation {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (c' : ℝ) (hc_gt : B.cut < c')
    (hc_lt : c' < outerRadius (rootKinks T)) : BetaPresentationR4 D where
  design := B.design
  design_closed := B.design_closed
  frontier_in_design := B.frontier_in_design
  negative_in_design := B.negative_in_design
  disk := B.disk
  disk_embedding := B.disk_embedding
  disk_flat := B.disk_flat
  disk_disjoint := B.disk_disjoint
  disk_in_design := B.disk_in_design
  cut := c'
  cut_pos := B.cut_pos.trans hc_gt
  cut_lt := hc_lt
  collar := B.collar.comp (openCollarRestrict T hc_gt.le)
  collar_embedding := B.collar_embedding.comp (openCollarRestrict_embedding T hc_gt.le)
  collar_root := fun a x hx => B.collar_root a (openCollarRestrict T hc_gt.le x) hx
  collar_in_design := fun x => B.collar_in_design (openCollarRestrict T hc_gt.le x)

/-- Restricting the β collar cut inside any `MeetingChoice O D` produces another valid
`MeetingChoice O D` because `M` is chosen without reference to the placement `p`. -/
def narrowMeetingChoice {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    (M : MeetingChoice O D) (c' : ℝ) (hc_gt : M.meeting.B.cut < c')
    (hc_lt : c' < outerRadius (rootKinks T)) : MeetingChoice O D :=
  letI := M.metric
  let inc := openCollarRestrict T hc_gt.le
  { space := M.space
    metric := M.metric
    meeting :=
      { θ := M.meeting.θ
        admissible := M.meeting.admissible
        B := narrowBetaPresentation M.meeting.B c' hc_gt hc_lt
        qA := M.meeting.qA
        alpha_exact := M.meeting.alpha_exact
        f := M.meeting.f
        f_rep := M.meeting.f_rep
        g := M.meeting.g
        g_embedding := M.meeting.g_embedding
        g_range := M.meeting.g_range
        r := M.meeting.r
        representative := M.meeting.representative
        designLift := M.meeting.designLift.comp inc
        collar_protected := fun v => M.meeting.collar_protected (inc v)
        collar_lift := fun v => M.meeting.collar_lift (inc v)
        diskIndex := M.meeting.diskIndex
        disk_carrier := M.meeting.disk_carrier
        diskParam := M.meeting.diskParam
        diskParam_range := M.meeting.diskParam_range
        disk_transport := M.meeting.disk_transport
        gapIndex := M.meeting.gapIndex
        hole_frontier_carrier := M.meeting.hole_frontier_carrier
        gap_frontier := M.meeting.gap_frontier } }

/-- REFUTATION OF LEAF `Bind`: because `M : MeetingChoice O D` does not depend on `p`,
whenever `MeetingChoice O D` is inhabited there exists a valid `M' : MeetingChoice O D`
whose `FullCollarBinding M'.meeting p` type is EMPTY. -/
theorem exists_narrowed_meeting_fullCollarBinding_empty
    {N : Type} [TopologicalSpace N] {Q T : LevelTree}
    {F : Corrected.FramedTower N Q} {D : SBDefiningData T}
    (p : Corrected.Placement F D.Retained)
    (hneg : {x : D.Retained | x.val ∈ range D.openAttaching} ⊆ range p.attaching)
    {O : OrderedAssociation T} (M : MeetingChoice O D) :
    ∃ M' : MeetingChoice O D,
      (letI := M'.metric; IsEmpty (R41.FullCollarBinding M'.meeting p)) := by
  let RQ := outerRadius (rootKinks Q)
  let rmid := (F.cut + RQ) / 2
  have hrmid_gt : F.cut < rmid := by dsimp [rmid]; linarith [F.cut_lt]
  have hrmid_lt : rmid < RQ := by dsimp [rmid]; linarith [F.cut_lt]
  have hrmid_pos : 0 < rmid := F.cut_pos.trans hrmid_gt
  have hnr : 0 < normalRadius := by norm_num [normalRadius]
  let u₀ : OpenCollar Q F.cut :=
    ⟨(⟨Complex.ofReal rmid, by
        rw [mem_closedBall_zero_iff, norm_ofReal_nonneg'' hrmid_pos.le]
        exact hrmid_lt.le⟩,
      ⟨0, mem_ball_self hnr⟩),
     by
       change F.cut < ‖Complex.ofReal rmid‖
       rw [norm_ofReal_nonneg'' hrmid_pos.le]
       exact hrmid_gt⟩
  have hu₀_not_att : p.collar u₀ ∉ range p.attaching := by
    rintro ⟨a, ha⟩
    have hroot : p.collar (F.rootInCollar a) = p.attaching a :=
      p.collar_root a (F.rootInCollar a) rfl
    have heq : F.rootInCollar a = u₀ :=
      p.collar_embedding.injective (hroot.trans ha)
    have hn : ‖((F.rootInCollar a).val.1.val : ℂ)‖ = ‖(u₀.val.1.val : ℂ)‖ :=
      congrArg (fun z : OpenCollar Q F.cut => ‖(z.val.1.val : ℂ)‖) heq
    have ha_norm : ‖((F.rootInCollar a).val.1.val : ℂ)‖ = RQ :=
      mem_sphere_zero_iff_norm.mp a.1.property
    have hu_norm : ‖(u₀.val.1.val : ℂ)‖ = rmid := norm_ofReal_nonneg'' hrmid_pos.le
    linarith
  by_cases hmem : p.collar u₀ ∈ range M.meeting.B.collar
  · obtain ⟨v₀, hv₀⟩ := hmem
    let RT := outerRadius (rootKinks T)
    have hv₀_le : ‖(v₀.val.1.val : ℂ)‖ ≤ RT := mem_closedBall_zero_iff.mp v₀.val.1.property
    have hv₀_lt : ‖(v₀.val.1.val : ℂ)‖ < RT := by
      refine lt_of_le_of_ne hv₀_le ?_
      intro heq
      let aT : OpenAttachingRegion T :=
        (⟨v₀.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, v₀.val.2)
      have hcr : (M.meeting.B.collar v₀).val = D.openAttaching aT :=
        M.meeting.B.collar_root aT v₀ rfl
      have hneg_mem : p.collar u₀ ∈ {x : D.Retained | x.val ∈ range D.openAttaching} := by
        rw [← hv₀]
        exact ⟨aT, hcr.symm⟩
      exact hu₀_not_att (hneg hneg_mem)
    let c' := (‖(v₀.val.1.val : ℂ)‖ + RT) / 2
    have hc'_gt_v : ‖(v₀.val.1.val : ℂ)‖ < c' := by dsimp [c']; linarith
    have hc'_gt : M.meeting.B.cut < c' := v₀.property.trans hc'_gt_v
    have hc'_lt : c' < RT := by dsimp [c']; linarith
    refine ⟨narrowMeetingChoice M c' hc'_gt hc'_lt, ?_⟩
    letI := M.metric
    refine ⟨fun b => ?_⟩
    have hcm : p.collar u₀ = M.meeting.B.collar (openCollarRestrict T hc'_gt.le (b.delta u₀)) :=
      b.collar_model u₀
    have hv_eq : openCollarRestrict T hc'_gt.le (b.delta u₀) = v₀ :=
      M.meeting.B.collar_embedding.injective (hcm.symm.trans hv₀.symm)
    have hval_eq : ‖((b.delta u₀).val.1.val : ℂ)‖ = ‖(v₀.val.1.val : ℂ)‖ :=
      congrArg (fun z : OpenCollar T M.meeting.B.cut => ‖(z.val.1.val : ℂ)‖) hv_eq
    have hprop : c' < ‖((b.delta u₀).val.1.val : ℂ)‖ := (b.delta u₀).property
    linarith
  · refine ⟨M, ?_⟩
    letI := M.metric
    exact ⟨fun b => hmem ⟨b.delta u₀, (b.collar_model u₀).symm⟩⟩

/-- Specialization of the `Bind` refutation to the exact R4.5 telescope placement
`placementOfRepairedIterationR45 U CF J`. -/
theorem exists_narrowed_meeting_on_repairedPlacement_empty
    {N : Type} [TopologicalSpace N] {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {F : RepairedFramedTower N Q} {P : PlacementFamilyLeaf}
    (U : ProtectedUpperChartLeaf P) (CF : ClosedFrameLeafR45 F)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)
    (O : OrderedAssociation (sourceOfRepairedIterationR45 U J).source.tree)
    (M : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining) :
    ∃ M' : MeetingChoice O (sourceOfRepairedIterationR45 U J).source.defining,
      (letI := M'.metric;
       IsEmpty (R41.FullCollarBinding M'.meeting (placementOfRepairedIterationR45 U CF J))) := by
  let S₅₁ := sourceOfRepairedIterationR45 U J
  let L := markedLift_of_repaired_iteration_R45 U CF J
  have hneg : range (placementOfRepairedIterationR45 U CF J).attaching = M.meeting.B.negativeFace :=
    attaching_range_eq_negative (MarkedLiftLeaf.mark S₅₁ L) S₅₁.source
      (MarkedLiftLeaf.lift S₅₁ L) S₅₁.defining_actual M.meeting.B
  exact exists_narrowed_meeting_fullCollarBinding_empty
    (placementOfRepairedIterationR45 U CF J) hneg.symm.subset M

end Poincare4D.R10X
