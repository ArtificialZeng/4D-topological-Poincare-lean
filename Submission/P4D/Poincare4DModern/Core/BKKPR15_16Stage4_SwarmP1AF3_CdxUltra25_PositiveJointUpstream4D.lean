import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_Refutation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A closed upstream nonemptiness checkpoint for an actual Euclidean DET
instance with two transverse opposite-sign disc intersections. The
current (not deprecated) Frontier-2 constructor supplies the prepared
stage, and Sub2.1/2.2/2.3 plus the closed-local-fill Stage-1 constructor
supply the chosen Stage-1 handoff with positive genus (the chosen
puncture family always includes at least one puncture per label).
This stops *before* the open Sub2.4 separator and does not claim a
parallel branch or Stage-2 puncture. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Concrete input and a genuine paired Whitney label in the current
prepared stage, with literal Stage-1 clearance. In contrast to a toy
generic two-cap fixture, all preceding input and handoff data exist,
with no assumptions at all. -/
theorem cdxUltra25_positiveJoint_actual_nonempty_stage1 :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Nonempty Qv.Q.S.κ ∧
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 := by
  intro η_fill η P
  let A := a4WitnessCassonData (p1aPieceInputRadius η)
    (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨Qv,hF,_,hLift,hFull⟩ := swarmP1AExtra_exists_v5_and_extraFull η P A
  have hhit : (Qv.Q.S.F' (0 : Fin 2)).core xPosEuc4 =
      (Qv.Q.S.F' (1 : Fin 2)).core xPosEuc4 := by
    rw [hF 0,hF 1]
    exact (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr
      (Or.inl ⟨rfl,rfl⟩)
  have hne : ((0 : Fin 2),xPosEuc4) ≠ ((1 : Fin 2),xPosEuc4) :=
    fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
  obtain ⟨k,s,_⟩ := Qv.Q.S.whitneyPair_covers 0 1 xPosEuc4 xPosEuc4 hne hhit
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀,hε₀,_⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1/4 := fun ⟨l,c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨l,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos l)),
        (min_le_left _ _).trans (hε₀ ⟨l,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨l,Sum.inr j⟩
  have hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ_cl : IsClosed Z :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZ_whit : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney l).core) Z := fun l =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m l).symm
          (oc.toF3S2.clean.capB_disj_whitney m l).symm).union_right
      (probe.hDisj_whitney l)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift l)
  have hZ_col : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) Z := fun l =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m l).symm
          (oc.toF3S2.clean.capB_disj_collar m l).symm).union_right
      (probe.hDisj_collar l)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift l)
  obtain ⟨S1,hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift ε
    (fun i => (hε_bounds i).1) Z hZ_cl hZ_whit hZ_col
  obtain ⟨hg,_⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by
    rw [hg]
    exact (S1.C k).hg
  exact ⟨Qv,hLift,oc,probe,ε,S1,⟨k⟩,⟨k,hpos⟩,hFull,hε_bounds,hεA,hClear⟩

#print axioms cdxUltra25_positiveJoint_actual_nonempty_stage1
end Poincare4DModern.Core
