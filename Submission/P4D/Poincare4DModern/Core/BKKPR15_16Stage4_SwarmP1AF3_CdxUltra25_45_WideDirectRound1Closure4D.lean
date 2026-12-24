import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_44_WideCarrierResolution4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Assemble the unchanged V3 witness from the actual wide body directly.
The full local-fill puncture-ball guard was an artefact of the old
intermediate body/branch factory. This route does not take that guard:
only the actual selected child caps remain geometric inputs. -/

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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

set_option maxHeartbeats 5000000 in
theorem cdxUltra25_round1_of_wide_direct_caps
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (B : CdxUltra25WideBodyData GN) (D : CdxUltra25WideDirectCaps B) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  let R := cdxUltra25_directWideCarrierResolution B D
  have hPush (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      cdxUltra25_carrierPush (sep := sep) R x = cdxUltra25_directWidePush B D x :=
    cdxUltra25_directWideCarrierResolution_push B D x
  have hBody (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv = (B.branch x).bodyEnv :=
    (congrArg (fun d => d.bodyEnv) (hPush x)).trans
      (cdxUltra25_directWidePush_bodyEnv B D x)
  refine cdxUltra25_round1_of_carrier_resolution (sep := sep) probe hClear R
    (fun x => (hBody x).symm ▸ (B.branch x).hBody_small)
    (fun x m => (hBody x).symm ▸ ((B.branch x).hBody_clear_MA1_exact m).mono_right subset_union_right)
    (fun x m => (hBody x).symm ▸ ((B.branch x).hBody_clear_crescent).mono_right
      (fun _ h => mem_iUnion.mpr ⟨m,h⟩)) ?_ ?_
  · intro x m
    rw [hBody x]
    exact cdxUltra25_wide_openBody_clear_full_bB (B.branch x) m
  · intro x G_br hCh hOpen
    rw [hPush x] at hCh hOpen
    let E := B.branch x
    by_cases hg : E.g = 0
    · have hCar := cdxUltra25_widePush_children_zero E (D.CA x) (D.CB x)
        (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x)
        hg G_br hCh
      have hEq := cdxUltra25_widePush_openCapsEnv_zero E (D.CA x) (D.CB x)
        (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x) hg
      exact cdxUltra25_wideBody_embedded_topGood E hg G_br hCar
        (hOpen.trans (le_of_eq hEq))
    · obtain ⟨hG, hA, hB⟩ := cdxUltra25_widePush_children_pos E (D.CA x) (D.CB x)
        (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x)
        hg G_br hCh
      exact ⟨fun i => cdxUltra25_topCapGood_congr (D.CA x (i.cast hG)) (G_br.childA i)
        (hA i).1 (hA i).2 (D.hGoodA x (i.cast hG)),
        fun i => cdxUltra25_topCapGood_congr (D.CB x (i.cast hG)) (G_br.childB i)
          (hB i).1 (hB i).2 (D.hGoodB x (i.cast hG))⟩

set_option maxHeartbeats 1500000 in
/-- All-Case-A body existence feeds the frozen target without the
closed local-fill ball guard of the older intermediate body interface.
A child provider is still required for the actual constructed geometry. -/
theorem cdxUltra25_round1_caseA_of_direct_child_provider
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChild : ∀ (ρ : Qv.Q.S.κ → ℝ)
      (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
      (W : CdxUltra25WideGlobalPlan Sel V ρ)
      (GN : CdxUltra25WideGluedNeckAndOuterData W)
      (B : CdxUltra25WideBodyData GN), Nonempty (CdxUltra25WideDirectCaps B)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨ρ,_,_,_,V,W,GN,⟨B⟩⟩ := cdxUltra25_exists_wideBody_from_caseA Qv hLift hFull
    subset_union_right outCaps S1 hClear sep G Sel hCaseA
  obtain ⟨D⟩ := hChild ρ V W GN B
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 B D

#print axioms cdxUltra25_round1_of_wide_direct_caps
#print axioms cdxUltra25_round1_caseA_of_direct_child_provider
end Poincare4DModern.Core
