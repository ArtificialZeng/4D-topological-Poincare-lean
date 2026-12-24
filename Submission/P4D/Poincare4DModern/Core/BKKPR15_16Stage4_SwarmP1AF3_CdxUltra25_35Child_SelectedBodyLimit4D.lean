import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightLimitPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedLongitude4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_33_CaseABodyClosedLoc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual selected wide geometry, with the compact selected limit guard
and all the tight parameters needed for longitude entries. Unlike the
abstract universal child factory, this package preserves the exact map,
genus index, target, and carrier of the constructed shell family. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Generic
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

structure CdxUltra25SelectedWideBodyDataGen (η_tor η_branch η_arm η_body : ControlRadius)
    (Sel : Extra05EPunctureSelection G) where
  V : S2BParTorusVoronoiData η_tor Qv hLift S1
  ρ_B : Qv.Q.S.κ → ℝ
  W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B
  hTight : ∀ p, 0 < W.old.τ_star p ∧ |W.old.τ_star p| ≤ 1/32 ∧
    |W.old.φ_star p| ≤ 1/64 ∧ |W.old.s_star p| ≤ 1/64
  hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
    (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)
  GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W
  hOuterExt : ∀ p, Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)
  B : CdxUltra25WideBodyDataGen η_body GN
  Body : Extra05ESub25BodyData G
  hEnv : ∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv
  f : ∀ x, Fin (Body.branch x).genus ≃ Fin (B.branch x).g
  hSelected : ∀ x (j : Fin (Body.branch x).genus),
    (Body.branch x).bA j = (B.branch x).bA (f x j) ∧
    (Body.branch x).bB j = (B.branch x).bB (f x j) ∧
    (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (f x j))).1 ∧
    ((Body.branch x).target j).2.1.isRight = false ∧
    Set.range ((Body.branch x).bA j).map ⊆
      Set.range (sep.M_B1 (r2bChildATargetLabel sep ((Body.branch x).target j))).disc.framing

end Generic

section Canonical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

abbrev CdxUltra25SelectedWideBodyData (Sel : Extra05EPunctureSelection G) :=
  CdxUltra25SelectedWideBodyDataGen (stage4TwoRoundEta_v4 η_fill) (SwarmV5.swarmGuidePieceRadius η_fill)
    (extra05_r1WhitRadius η_fill) (extra05E_r1BodyRadius η_fill) Sel

theorem cdxUltra25_exists_selectedWideBodyData_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (CdxUltra25SelectedWideBodyData Sel) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B,_,hρB_cl,hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W,hOuter,hTight⟩ := cdxUltra25_exists_wideGlobalPlan_limitClear_tight
    (Sel := Sel) (V := V) hFull hCr hClear hExt hGuard hCaseA hρB_cl hρB_disj
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData
    Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  have hOuter' (p : S2BPuncIdx Sel) :
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOuter p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body,hEnv,f,hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuter' B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  exact ⟨{
    V := V
    ρ_B := ρ_B
    W := W
    hTight := hTight
    hOpenExt := hOuter
    GN := GN
    hOuterExt := hOuter'
    B := B
    Body := Body
    hEnv := hEnv
    f := f
    hSelected := hSel }⟩

/-- The actual selected literal body union is closed; this is needed by
the child's extension and positive clearance arguments. -/
theorem cdxUltra25_selectedWideBody_union_closed
    {Sel : Extra05EPunctureSelection G} (D : CdxUltra25SelectedWideBodyData Sel) :
    IsClosed (⋃ x, (D.Body.branch x).bodyEnv) := by
  simpa only [D.hEnv] using D.B.hBody_union_cl

/-- Direct selected-data round-1 bridge. Both cap families are for the
same constructed Body, not for every abstract Body or basis swap. -/
theorem cdxUltra25_round1_of_selectedLimit_and_selectedChildren
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChildren : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Extra05ESub25ChildAData D.Body × Extra05ESub25ChildBData D.Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hCaseA
  obtain ⟨chA,chB⟩ := hChildren D
  exact cdx25B_round1_of_joint_data probe hClear.1 D.Body chA chB

end Canonical

#print axioms cdxUltra25_exists_selectedWideBodyData_limitClear
#print axioms cdxUltra25_selectedWideBody_union_closed
#print axioms cdxUltra25_round1_of_selectedLimit_and_selectedChildren
end Poincare4DModern.Core
