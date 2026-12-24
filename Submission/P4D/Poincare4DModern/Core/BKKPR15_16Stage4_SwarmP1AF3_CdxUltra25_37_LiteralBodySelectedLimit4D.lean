import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D

set_option maxSynthPendingDepth 3

noncomputable section

/-! A complete literal positive-genus body construction in the selected
all-Case-A regime with only the selected compact unit-normal limit guard. This is not the universal P1 factory,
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
theorem cdxUltra25_fingerShellBodies_of_caseA_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (Extra05ESub25BodyData G) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B,_,hρB_cl,hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W,hOuter⟩ := cdxUltra25_exists_wideGlobalPlan_limitClear (Sel := Sel) (V := V) hFull hCr hClear hExt
    hGuard hCaseA hρB_cl hρB_disj
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr
    outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  exact cdxUltra25_literal_body_of_wide hCaseA
    (fun p => (hOuter p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))) B

#print axioms cdxUltra25_fingerShellBodies_of_caseA_limitClear
end Poincare4DModern.Core
