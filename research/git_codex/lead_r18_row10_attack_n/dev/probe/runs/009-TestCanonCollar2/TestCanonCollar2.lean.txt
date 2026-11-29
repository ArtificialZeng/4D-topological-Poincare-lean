import R10FJointR45
import Lean

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for pref in #["Poincare4D.FiniteKinkPlumbing.", "Poincare4D.FiniteKinkPorts."] do
    let mut names : Array Name := #[]
    for (n, _) in env.constants.map₁ do
      if n.toString.startsWith pref && !n.isInternal then
        names := names.push n
    logInfo m!"=== {pref} ({names.size}) ==="
    for n in names.qsort (fun a b => a.toString < b.toString) do
      if let some ci := env.find? n then
        logInfo m!"  {n} : {ci.type}"

#print Poincare4D.CoreFramedTubeBridge.explicitAttachMap
#print Poincare4D.FiniteKinkPlumbing.outerOpenMap
#print Poincare4D.FiniteKinkPlumbing.outerOpen

namespace Poincare4D.R10X.Probe5

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open R10F.Corrected (FramedTower ClosedFrame MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

-- Verify fixed exists_meeting_empty_fullCollarBinding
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

theorem exists_meeting_empty_fullCollarBinding {N : Type} [TopologicalSpace N]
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
    have hRQ : 0 < RQ := outerRadius_pos _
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
      let a' : OpenAttachingRegion S.source.tree :=
        (⟨v0.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, v0.val.2)
      have hcol : (M.meeting.B.collar v0).val = S.source.defining.openAttaching a' :=
        M.meeting.B.collar_root a' v0 (Prod.ext rfl rfl)
      have hmem : p.collar x0 ∈ M.meeting.B.negativeFace := by
        rw [Bind.collar_model x0]
        exact ⟨a', hcol.symm⟩
      rw [← attaching_range_eq_negative A S.source L S.defining_actual M.meeting.B] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hx_eq : x0 = F.rootInCollar a := p.collar_embedding.injective ha.symm
      have hnorm : ‖x0.val.1.val‖ = RQ := by
        rw [hx_eq]
        exact mem_sphere_zero_iff_norm.mp a.1.property
      change ‖(((F.cut + RQ) / 2 : ℝ) : ℂ)‖ = RQ at hnorm
      rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le] at hnorm
      linarith
    let c : ℝ := (‖v0.val.1.val‖ + RT) / 2
    have hc_gt : M.meeting.B.cut < c := by dsimp [c]; linarith
    have hc_v0 : ‖v0.val.1.val‖ < c := by dsimp [c]; linarith
    have hc_lt : c < RT := by dsimp [c]; linarith
    let M' : R10F.MeetingChoice O S.source.defining :=
      ⟨M.space, M.metric, shrinkMeetingR4 M.meeting c hc_gt hc_lt⟩
    refine ⟨M', ⟨fun Bind' => ?_⟩⟩
    have heq_col : M.meeting.B.collar v0 =
        M.meeting.B.collar ⟨(Bind'.delta x0).val, hc_gt.trans (Bind'.delta x0).property⟩ :=
      (Bind.collar_model x0).symm.trans (Bind'.collar_model x0)
    have heq_v : v0.val = (Bind'.delta x0).val :=
      congrArg Subtype.val (M.meeting.B.collar_embedding.injective heq_col)
    have hgt : c < ‖v0.val.1.val‖ := by
      rw [heq_v]; exact (Bind'.delta x0).property
    linarith
  · exact ⟨M, not_nonempty_iff.mp h⟩

-- Degenerate/mixed test tree: root has 2 children; at every depth d ≥ 1,
-- vertex 0 has 1 child (sign false), vertex 1 has 2 children (signs false, true),
-- wait: even simpler: depth 0 has 2 children (width 1 -> 2), depth ≥ 1: vertex 0 has 1 child, vertex 1.. has 1 child!
-- Width: d=0 -> 1, d≥1 -> 2! So root has 2 children (signs false, true) and every depth≥1 vertex has 1 child (alternating sign)!
def mixedOneChildTree : LevelTree where
  width d := Nat.casesOn d 1 (fun _ => 2)
  width_zero := rfl
  kinkCount d := Nat.casesOn d (fun _ => 2) (fun _ _ => 1)
  sign d := Nat.casesOn d (fun _ k => decide (k.val = 1)) (fun d' v _ => decide (d' % 2 = v.val % 2))
  children d := Nat.casesOn (motive := fun d => Fin (Nat.casesOn (d + 1) 1 (fun _ => 2)) ≃
      Σ v : Fin (Nat.casesOn d 1 (fun _ => 2)), Fin (Nat.casesOn d (fun _ => 2) (fun _ _ => 1) v)) d
    { toFun := fun x => ⟨(0 : Fin 1), x⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨v, k⟩ => by
        have hv : v = (0 : Fin 1) := Fin.eq_zero v
        subst hv; rfl }
    (fun _ =>
      { toFun := fun x => ⟨x, (0 : Fin 1)⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by
          have hk : k = (0 : Fin 1) := Fin.eq_zero k
          subst hk; rfl })

theorem mixedOneChild_nonterminal : NoTerminalVertices mixedOneChildTree := by
  intro d v
  cases d with
  | zero => exact Nat.zero_lt_succ 1
  | succ _ => exact Nat.zero_lt_succ 0

theorem mixedOneChild_has_branch_and_one_child :
    mixedOneChildTree.kinkCount 0 (0 : Fin 1) = 2 ∧
    mixedOneChildTree.kinkCount 1 (0 : Fin 2) = 1 ∧
    mixedOneChildTree.sign 0 (0 : Fin 1) (0 : Fin 2) = false ∧
    mixedOneChildTree.sign 0 (0 : Fin 1) (1 : Fin 2) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Probe P and U inputs on mixedOneChildTree as well as unary/unaryPos/binaryMixed
theorem probe_P_U_inputs_mixed :
    Nonempty (GeometricTower mixedOneChildTree 5) ∧
    Thm51Rows34.R2.BlockPin (sourceHost mixedOneChildTree mixedOneChild_nonterminal) ∧
    R10F.DefinesActual (ActualStableStage.definingData mixedOneChildTree mixedOneChild_nonterminal) :=
  ⟨⟨sourceHost mixedOneChildTree mixedOneChild_nonterminal⟩,
   sourceHostPin mixedOneChildTree mixedOneChild_nonterminal, rfl⟩

end Poincare4D.R10X.Probe5
