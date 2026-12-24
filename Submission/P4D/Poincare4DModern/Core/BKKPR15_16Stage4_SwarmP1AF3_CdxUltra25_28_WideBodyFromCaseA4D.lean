import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGN4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyData4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D

set_option maxSynthPendingDepth 3

noncomputable section



/-! Actual positive-genus Case-A body construction with simultaneous
bounded end charts, genuine global glued-neck families and compact
pairwise-disjoint body carriers. No closed-local-fill shell guard or
child-cap existence premise is imposed on the internal body package.
The sole additional selection premise is that every partner is Case A.
This is not the literal full three-piece Sub2.5 closure. -/
set_option autoImplicit false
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

set_option maxHeartbeats 1500000 in
theorem cdxUltra25_exists_wideBody_from_caseA
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ ρ_B : Qv.Q.S.κ → ℝ,
      (∀ m, 0 < ρ_B m ∧ ρ_B m ≤ 1/2) ∧
      IsClosed (s2bThinCapBdyB Qv ρ_B) ∧
      (∀ k j, S1.isParTorus k j →
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) ∧
      ∃ (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
        (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
        (GN : CdxUltra25WideGluedNeckAndOuterData W),
        Nonempty (CdxUltra25WideBodyData GN) := by
  have hCorner := hFull.cornerChart_imgBall_pairwise_disjoint
  obtain ⟨ρ_B,hρ,hρcl,hρdisj⟩ := s2b_exists_bB_thin_rho Qv hLift hCorner hClear.1
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨W⟩ := cdxUltra25_exists_wideGlobalPlan (Sel:=Sel) (V:=V) (ρ_B:=ρ_B)
    hFull hCr hClear.1 hClear.2.1 hCaseA hρcl hρdisj
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  exact ⟨ρ_B,hρ,hρcl,hρdisj,V,W,GN,
    cdxUltra25_exists_wideBodyData Qv hLift hCorner hFull hCr outCaps S1 hClear.1 hClear.2.1 sep G Sel V
      hρcl hρdisj W GN hCaseA⟩

#print axioms cdxUltra25_exists_wideBody_from_caseA

end Poincare4DModern.Core
