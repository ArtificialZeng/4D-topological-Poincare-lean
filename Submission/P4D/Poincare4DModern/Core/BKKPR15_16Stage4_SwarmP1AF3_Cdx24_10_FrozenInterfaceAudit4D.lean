import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_09_ClosedLocNoParAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_07A_Sub24KeptBaseProbe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05B3_ClosePiece2_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Necessary condition for the literal Piece 1, rather than a modified no-UF oracle.
This statement is conditional and does not establish that any such bad center exists. -/
theorem cdx24_piece1_forces_localFill_center_off_shell
    (hP1 : Sub24Piece1_StepCOracle)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hnot : ¬ S1.isParTorus l j) :
    (Qv.Q.S.whitney l).core ⟨(S1.C l).u j, mem_closedBall_zero_iff.mpr
      (by linarith [(S1.C l).size_pos (S1.δ l) j, (S1.C l).size_in (S1.δ l) j])⟩ ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell := by
  intro hMem
  have hOr := hP1 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sph
  exact (r2b_sub24_hLoc_disj_parShell_obstructed_of_mem Qv hLift S1 l j hMem)
    (hOr.hLoc_disj_baseObs l j hnot)

/-- The original exact V3 leaf follows from the original exact Piece 1, without modifying Inv2. -/
theorem cdx24_sub24_v3_of_original_piece1
    (hP1 : Sub24Piece1_StepCOracle) : V0Sub2_4_Round1CapSeparation_V3 :=
  v0_sub24V3_of_sub24V2 (sub24_of_stepCOracle hP1)

/-- A kept-base probe is available jointly with the angular obstacle; it supplies the two
closed-local-fill chart and pairwise-disjointness clauses for arbitrary clear Stage-1 handoffs. -/
theorem cdx24_exists_ang_and_kept_probe
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    ∃ kp : R2BKeptBaseProbe Qv hLift,
      IsClosed (s24cAngZoneUnion Qv ∪ kp.Z_kept) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core)
        (s24cAngZoneUnion Qv ∪ kp.Z_kept)) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
        (s24cAngZoneUnion Qv ∪ kp.Z_kept)) := by
  obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
  exact ⟨kp, (s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf).union kp.hClosed,
    fun k => (s24cAngZoneUnion_disj_whitney Qv hLift k).union_right (kp.hDisj_whitney k),
    fun k => (s24cAngZoneUnion_disj_collar Qv hLift k).union_right (kp.hDisj_collar k)⟩

end
#print axioms cdx24_piece1_forces_localFill_center_off_shell
#print axioms cdx24_sub24_v3_of_original_piece1
#print axioms cdx24_exists_ang_and_kept_probe
end Poincare4DModern.Core
