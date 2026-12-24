import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_37_LiteralBodySelectedLimit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_20_SelectedBodyLongitudeWitness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the very same selected wide body and literal longitude witness.
The child provider takes this selected witness, rather than a universal
literal body factory, and the final handoff uses only actual carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

def CdxUltra25BInitialBCores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
    x.2.1.isRight = true → y.2.1.isRight = true →
    (extra05E_sub25_initCap sep x).disc.core u =
      (extra05E_sub25_initCap sep y).disc.core v → (x,u) = (y,v)

def CdxUltra25BSelectedCaseA
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) : Prop :=
  ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
    ∃ Sel : Extra05EPunctureSelection G,
      ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false

theorem cdxUltra25B_selectedCaseA_of_initialBCores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hB : CdxUltra25BInitialBCores sep) : CdxUltra25BSelectedCaseA sep := by
  obtain ⟨G,Sel,hSel⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB
  exact ⟨G,Sel,fun p => hSel p.1 p.2⟩

variable {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

def CdxUltra25BTightLiteralMatch (B : CdxUltra25WideBodyData GN)
    (Body : Extra05ESub25BodyData G) : Prop :=
  IsClosed (⋃ x, (Body.branch x).bodyEnv) ∧
    ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv ∧
      ∃ h : (Body.branch x).genus = (B.branch x).g,
        ∀ j : Fin (Body.branch x).genus,
          (Body.branch x).bA j = (B.branch x).bA (j.cast h) ∧
          (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (j.cast h))).1

/-- Construct the tight body and preserve its exact literal ChildA
longitude and puncture target, not merely an equal carrier set. -/
theorem cdxUltra25B_exists_tight_matched_wideBody
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN) (Body : Extra05ESub25BodyData G),
      CdxUltra25BTightLiteralMatch B Body := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ,_,hρ_cl,hρ_disj⟩ := s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W,hOuter⟩ := cdxUltra25_exists_wideGlobalPlan_limitClear (Sel := Sel) (V := V) hFull hCr hClear hExt
    hGuard hCaseA hρ_cl hρ_disj
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr
    outCaps S1 hClear hExt sep G Sel V hρ_cl hρ_disj W GN hCaseA
  obtain ⟨Body,hClosed,hMatch⟩ := cdx25p1_literal_body_with_longitude hCaseA
    (fun p => (hOuter p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))) B
  exact ⟨ρ,V,W,GN,B,Body,hClosed,hMatch⟩

/-- Only the caps on the constructed body are input here. This provider
also receives the preserved literal longitude witness, so its cap
construction can use that witness without reselecting the body. -/
def CdxUltra25BMatchedChildProvider (Sel : Extra05EPunctureSelection G) : Prop :=
  ∀ (ρ : Qv.Q.S.κ → ℝ)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (W : CdxUltra25WideGlobalPlan Sel V ρ)
    (GN : CdxUltra25WideGluedNeckAndOuterData W)
    (B : CdxUltra25WideBodyData GN) (Body : Extra05ESub25BodyData G),
    CdxUltra25BTightLiteralMatch B Body → Nonempty (CdxUltra25WideDirectCaps B)

theorem cdxUltra25B_round1_of_tight_selected_children
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChild : CdxUltra25BMatchedChildProvider Sel) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨ρ,V,W,GN,B,Body,hMatch⟩ :=
    cdxUltra25B_exists_tight_matched_wideBody hFull subset_union_right hClear.1 hClear.2.1 hGuard hCaseA
  obtain ⟨D⟩ := hChild ρ V W GN B Body hMatch
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 B D

#print axioms CdxUltra25BInitialBCores
#print axioms CdxUltra25BSelectedCaseA
#print axioms cdxUltra25B_selectedCaseA_of_initialBCores
#print axioms CdxUltra25BTightLiteralMatch
#print axioms cdxUltra25B_exists_tight_matched_wideBody
#print axioms CdxUltra25BMatchedChildProvider
#print axioms cdxUltra25B_round1_of_tight_selected_children
end Poincare4DModern.Core
