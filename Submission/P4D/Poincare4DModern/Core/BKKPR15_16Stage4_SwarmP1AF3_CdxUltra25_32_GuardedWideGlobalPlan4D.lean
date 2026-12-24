import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_31_ClosedLocalShellGuard4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual wide family under the stronger closed-local-fill input, selecting
all additional external-obstacle margins before choosing shell radii. -/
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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

theorem cdxUltra25_exists_wideGlobalPlan_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hGuard (t : T) := cdxUltra25_wideCaseA_clear_target_ext_of_closedLoc hClosed t.1 t.2.1 t.2.2
  choose a ha hSpec using hGuard
  obtain ⟨W,hsmall⟩ := cdxUltra25_exists_wideGlobalPlan_with_margin hFull hCr hClear hExt hCaseA
    hρB_cl hρB_disj a ha
  refine ⟨W,fun p s => ?_⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom
  have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
    hSpec t (W.old.hp_params p) s (W.tilt p) (hsmall p)
  have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
    (W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))
  have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
    by_cases hl : l = t.1
    · rw [hl]
      exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
    · exact hTarget.mono_right ((Set.image_subset_range _ _).trans (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
  exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1

#print axioms cdxUltra25_exists_wideGlobalPlan_closedLoc
end Poincare4DModern.Core
