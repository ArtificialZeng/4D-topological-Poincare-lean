import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_HighBandFingerNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Literal partner-framing arm envelope for wide shell gluing

A guide box with base coordinate in OpenD2 and normal radius at most
one is contained in the actual unthinned partner framing, not merely an
ambient open room around it. A glued neck inside that box therefore has
the exact T_arm containment needed in Extra05ESub25PuncturedBody.
Its full shell meets the partner framing at the unchanged matched
center. The selected cross hit supplies source/partner framing overlap.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)

/-- A guide point with open base coordinate and unit-bounded normal
coordinate belongs to the literal partner open framing. -/
theorem cdxUltra25_planPsi_mem_partner_openFraming
    (p : S2BPuncIdx Sel) {w : Euc4}
    (hn : ‖(euc4ToEuc2Prod w).1‖ ≤ 1)
    (hb : Plan.H_y (Sel.partner p.1 p.2).1
      (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2)
        (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM w)) ∈ OpenD2) :
    s2bPlanΨ Plan p w ∈
      (G.C (Sel.partner p.1 p.2).1).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
  let y := (Sel.partner p.1 p.2).1
  let u := Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2)
    (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM w))
  let q : StandardHandle :=
    (⟨u, Metric.ball_subset_closedBall hb⟩, ⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr hn⟩)
  exact ⟨q,hb,((G.C y).disc.extMap_eq q).symm⟩

/-- A glued neck in the actual guide box is contained in the partner
open framing. The target shell and the neck's global geometry need not
be the old unbumped shell. -/
theorem cdxUltra25_glued_neck_subset_partner_openFraming
    (p : S2BPuncIdx Sel) {T_end : Bool → Euc4 → M}
    {L R_cap ε_cap r_H : ℝ}
    (N : SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ Plan p) (s2bPlanFStart G p)
      T_end L R_cap ε_cap r_H)
    (hR : R_cap ≤ 1)
    (hBox : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ R_cap →
      (euc4ToEuc2Prod w).2 0 ∈ Icc (-ε_cap) (L+ε_cap) →
      |(euc4ToEuc2Prod w).2 1| ≤ ε_cap →
      Plan.H_y (Sel.partner p.1 p.2).1
        (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2)
          (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM w)) ∈ OpenD2) :
    N.K_neck ⊆ (G.C (Sel.partner p.1 p.2).1).disc.framing ''
      {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
  intro z hz
  obtain ⟨w, ⟨_, hn, ht, hφ⟩, rfl⟩ := N.hK_sub_box hz
  exact cdxUltra25_planPsi_mem_partner_openFraming Plan p (hn.trans hR) (hBox w hn ht hφ)

/-- In particular the glued neck lies in the whole unthinned partner
framing, as required in the literal arm envelope. -/
theorem cdxUltra25_glued_neck_subset_partner_framing
    (p : S2BPuncIdx Sel) {T_end : Bool → Euc4 → M}
    {L R_cap ε_cap r_H : ℝ}
    (N : SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ Plan p) (s2bPlanFStart G p)
      T_end L R_cap ε_cap r_H)
    (hR : R_cap ≤ 1)
    (hBox : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ R_cap →
      (euc4ToEuc2Prod w).2 0 ∈ Icc (-ε_cap) (L+ε_cap) →
      |(euc4ToEuc2Prod w).2 1| ≤ ε_cap →
      Plan.H_y (Sel.partner p.1 p.2).1
        (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2)
          (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM w)) ∈ OpenD2) :
    N.K_neck ⊆ Set.range (G.C (Sel.partner p.1 p.2).1).disc.framing :=
  (cdxUltra25_glued_neck_subset_partner_openFraming Plan p N hR hBox).trans
    (Set.image_subset_range _ _)

/-- The original matched shell center lies in the literal partner
framing (indeed in its core). -/
theorem cdxUltra25_oldPlanTEnd_center_mem_partnerCore
    (p : S2BPuncIdx Sel) (sgn : Bool) :
    s2bPlanTEnd Plan p sgn (torusChordMap 0) ∈
      Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
  let y := (Sel.partner p.1 p.2).1
  have hr1 : Plan.r_1 y < Plan.r_col_hit p := Plan.hr1_rcol p
  have hrhit : 0 ≤ Plan.r_hit p := by
    linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, hr1, Plan.hrcol_rhit p]
  have hu_mem : ‖Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrhit, norm_rotAngle2D,norm_torusAntiE0,mul_one]
    exact (Plan.hrhit_lt1 p).le
  let u_hit : ClosedD2 := ⟨Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0,
    mem_closedBall_zero_iff.mpr hu_mem⟩
  refine ⟨u_hit, ?_⟩
  have hhit := Plan.hS_hit p sgn
  have hGH := (Plan.tr y).hGH _ (Plan.hRay_hit_W p)
  symm
  change (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
    (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusChordMap 0)) = _
  rw [hhit]
  exact hGH.trans ((G.C y).disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩))

/-- The wide Case-A replacement fixes the matched shell center for
every finger, hence preserves arm-shell overlap. -/
theorem cdxUltra25_widePlanTEnd_center_eq_old
    (p : S2BPuncIdx Sel) (sgn : Bool)
    (hA : (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    (S1.t t.1).torusMap t.2.1
      (cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn (torusChordMap 0)) =
      s2bPlanTEnd Plan p sgn (torusChordMap 0) := by
  intro t
  unfold s2bPlanTEnd
  dsimp only
  rw [hA, cdxUltra25_widePinchedA_fixes_chord_ball (Plan.hp_params p) sgn (by simp)]

/-- The selected crossing is in both the source and partner framings,
regardless of the shell construction. -/
theorem cdxUltra25_source_arm_meet (p : S2BPuncIdx Sel) :
    (Set.range (G.C p.1).disc.framing ∩
      Set.range (G.C (Sel.partner p.1 p.2).1).disc.framing).Nonempty :=
  ⟨(G.C p.1).disc.core p.2.1,
    (G.C p.1).disc.range_core_subset ⟨p.2.1,rfl⟩,
    (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset
      ⟨(Sel.partner p.1 p.2).2,(Sel.partner_hit p.1 p.2).symm⟩⟩

/-- Exact arm-shell envelope for a glued shell whose center agrees
with the Plan. The literal T_arm can be chosen as the entire original
partner framing. This proves the control-radius arm bound, source-arm
overlap, arm-shell overlap, and whole glued body containment. -/
theorem cdxUltra25_glued_arm_shell_envelope
    (p : S2BPuncIdx Sel) {T_end : Bool → Euc4 → M}
    {L R_cap ε_cap r_H : ℝ}
    (N : SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ Plan p) (s2bPlanFStart G p)
      T_end L R_cap ε_cap r_H)
    (hR : R_cap ≤ 1)
    (hCenter : T_end N.sgnV1 (torusChordMap 0) = s2bPlanTEnd Plan p N.sgnV1 (torusChordMap 0))
    (hBox : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ R_cap →
      (euc4ToEuc2Prod w).2 0 ∈ Icc (-ε_cap) (L+ε_cap) →
      |(euc4ToEuc2Prod w).2 1| ≤ ε_cap →
      Plan.H_y (Sel.partner p.1 p.2).1
        (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2)
          (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM w)) ∈ OpenD2) :
    let T_arm := Set.range (G.C (Sel.partner p.1 p.2).1).disc.framing
    let S_shell := T_end N.sgnV1 '' swarmFullThickTorus4D
    HasControlDiameter r η_sep T_arm ∧
    (Set.range (G.C p.1).disc.framing ∩ T_arm).Nonempty ∧
    (T_arm ∩ S_shell).Nonempty ∧
    (∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ N.ρ_max →
      N.torusMap ρ' '' modelPuncturedTorus4D ⊆ T_arm ∪ S_shell) := by
  intro T_arm S_shell
  have hSub := cdxUltra25_glued_neck_subset_partner_framing Plan p N hR hBox
  have hSmallAll (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r η_sep (Set.range (G.C y).disc.framing) := by
    rcases y with ⟨k,⟨j|j,h⟩⟩
    · exact (sep.hCpar_small k j h).1.mono (G.sub ⟨k,⟨Sum.inl j,h⟩⟩)
    · exact (sep.hCpar_small k j h).2.mono (G.sub ⟨k,⟨Sum.inr j,h⟩⟩)
  have hSmall : HasControlDiameter r η_sep T_arm := hSmallAll _
  refine ⟨hSmall, cdxUltra25_source_arm_meet (G:=G) p, ?_, ?_⟩
  · have hch0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
        ext i; fin_cases i <;> rfl
      rw [← h00]
      exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
    refine ⟨T_end N.sgnV1 (torusChordMap 0), ?_, ⟨torusChordMap 0,hch0,rfl⟩⟩
    rw [hCenter]
    exact (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset
      (cdxUltra25_oldPlanTEnd_center_mem_partnerCore Plan p N.sgnV1)
  · intro ρ' hρ0 hρle
    exact (N.himg_sub hρ0 hρle).trans (union_subset_union hSub subset_rfl)

#print axioms cdxUltra25_planPsi_mem_partner_openFraming
#print axioms cdxUltra25_glued_neck_subset_partner_openFraming
#print axioms cdxUltra25_glued_neck_subset_partner_framing
#print axioms cdxUltra25_oldPlanTEnd_center_mem_partnerCore
#print axioms cdxUltra25_widePlanTEnd_center_eq_old
#print axioms cdxUltra25_source_arm_meet
#print axioms cdxUltra25_glued_arm_shell_envelope

end Poincare4DModern.Core
