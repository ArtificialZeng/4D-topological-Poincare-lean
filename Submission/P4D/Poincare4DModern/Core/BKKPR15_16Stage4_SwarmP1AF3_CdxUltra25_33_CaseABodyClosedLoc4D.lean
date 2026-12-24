import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_32_GuardedWideGlobalPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGN4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyData4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_30_LiteralWideBody4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A complete literal positive-genus body construction in the selected
all-Case-A regime, with the full closed-local-fill Stage-1 guard. Both
additional assumptions are explicit. This is not the universal P1 factory,
and does not construct the two families of top caps. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Literal body data, including the exact 4D gluing seams, all body
disjointness, full B-wall clearance of the open bodies, and the prescribed
arm/shell control envelopes. No child-cap construction is assumed here. -/
theorem cdxUltra25_fingerShellBodies_of_caseA_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (Extra05ESub25BodyData G) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B,_,hρB_cl,hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W,hOuter⟩ := cdxUltra25_exists_wideGlobalPlan_closedLoc (Sel := Sel) (V := V) hFull hCr hClear hExt
    hClosed hCaseA hρB_cl hρB_disj
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr
    outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  exact cdxUltra25_literal_body_of_wide hCaseA
    (fun p => (hOuter p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))) B

/-- Under initial B-core collective injectivity (mixed and A-side hits may
be arbitrary), a preferred generic family and literal positive-genus body
family exist when the Stage-1 closed-local-fill guard is also available. -/
theorem cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hB_core : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x,u) = (y,v)) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
        Nonempty (Extra05ESub25BodyData G) := by
  obtain ⟨G,Sel,hA⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA (p : S2BPuncIdx Sel) := hA p.1 p.2
  exact ⟨G,Sel,hCaseA,cdxUltra25_fingerShellBodies_of_caseA_closedLoc hFull subset_union_right
    hClear.1 hClear.2.1 hClosed G Sel hCaseA⟩

#print axioms cdxUltra25_fingerShellBodies_of_caseA_closedLoc
#print axioms cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc
end Poincare4DModern.Core
