import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_LiteralWideMetadata4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_WideMeridianExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The earlier geometric meridian exit theorem now applies to the
actual selected wide branch's framed basisB and simultaneously to the
entire fixed obstacle bundle and the selected source external guard. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}


/-- A genuine framed meridian exit on the actual wide branch. Its entire
positive-time collar stays outside the raw closed shell and all fixed
and external obstacles, within both control radii. No assertion is made
about foreign moved shells or a completed dual sphere. -/
theorem cdxUltra25_selected_wide_meridian_exit
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x)
    (j : Fin B.g)
    (hExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1/16) :
    let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    let Z := (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
      cdxUltra25_fixedShellObs sep t.1 t.2.1) ∪ SwarmV5Close.v5cStage1ExtObstacle S1 x.1
    ∃ H : C(unitInterval × attachingRegion,M),
      Function.Injective H ∧
      (∀ u, H u = F (cdxUltra25_wideExitRawFramed d u)) ∧
      (∀ q : attachingRegion, H (0,q) = (B.bB j).map q) ∧
      (∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
        H u ∉ F '' swarmFullThickTorus4D ∧ H u ∉ Z) ∧
      HasControlDiameter r η (Set.range H) ∧ HasControlDiameter r η_branch (Set.range H) := by
  dsimp only
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let Z := (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
      cdxUltra25_fixedShellObs sep t.1 t.2.1) ∪ SwarmV5Close.v5cStage1ExtObstacle S1 x.1
  have hR := W.regular p (GN.glued p).sgnV1
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = (B.bB j).map q := by
    rw [B.hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq B.hρx0 ((B.hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hZ : Disjoint (F '' swarmParTorusOpenDom) Z :=
    hR.2.2.2.1.union_right (hExt p (GN.glued p).sgnV1)
  exact cdxUltra25_lifted_wide_framed_exit F hR.1.continuousOn hR.2.2.1 hSeam Z hZ η η_branch
    hR.2.2.2.2.1 hR.2.2.2.2.2 hd0 hd

#print axioms cdxUltra25_selected_wide_meridian_exit
end Poincare4DModern.Core
