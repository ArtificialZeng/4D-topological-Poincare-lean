import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReserveBeforeStage14D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Assumption-free witness on the concrete A4 Euclidean input: the same
legal Stage-1 handoff is selected with a genuine positive-width
transverse donor reserved from all its thickenings. It carries the
actual outward caps, foreign-base probe, crescent clearance, and
positive Stage-1 genus, but not a constructed Stage-2 puncture. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_actual_upstream_with_reserved_transverse_donor :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (l : Qv.Q.S.κ)
      (α : ℝ) (ha : |α| ≤ 1/16) (hw : 0 < α/16) (hw' : α/16 ≤ 1/32)
      (T : SwarmV5.SwarmLiftedParallelTorus Qv l false α (α/16) ha hw hw')
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      let F := T.torusMap ∘ torusNormalScale (1/2)
      let D := F '' modelPuncturedTorus4D
      let Z := outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
      0 < (S1.T l).stage.toThickened.genus ∧
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ m, ε ⟨m,extra05_capAIdx Qv m⟩ ≤ outCaps.toF3S2.deltaInjA m / 2) ∧
      0 < α ∧ α ≤ 1/200 ∧
      V0Stage1ClearV3_ClosedLoc ε (Z ∪ D) S1 ∧
      V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
      Disjoint D (v0AllCapBdy Qv) ∧
      (∀ k, Disjoint D (S1.T k).stage.toThickened.thickening) ∧
      (∃ u : ClosedD2, ‖(u : Euc2)‖ < Qv.Q.bandStart l ∧
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u.1 - (S1.C l).u j‖) ∧
        (Qv.Q.S.whitney l).core u = T.torusMap (torusChordMap 0) ∧
        T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
        IsManifoldTransverseAt 4 (fun q : Euc2 =>
          T.torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney l)) 0 u.1) ∧
      ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
        (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
        InjOn F modelPuncturedTorus4D ∧
        HasControlDiameter (shellControlAt a4ShellRadius) (stage4PieceRadius_A3 η) D ∧
        ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) m,
          Disjoint D (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro η_fill η P
  obtain ⟨Qv,hLift,oc,probe,ε,_,⟨l⟩,_,hFull,hε,hεA,_⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  have hZ_cl : IsClosed Z :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)
  have hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z := fun k =>
    ((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)
  obtain ⟨a,ha,hw,hw',T,S1,ha0,ha200,hClear,hWall,hStage,hHit,U,hU,hDom,hCD,hBij,hInj,hSmall,hSep⟩ :=
    cdxUltra25_joint_select_stage1_with_transverse_donor hFull l ε (fun i => (hε i).1)
      Z hZ_cl hZ_whit hZ_col
  let E i := min (ε i) (2*a)
  obtain ⟨hg,_⟩ := S1.stage1_basis_props l
  have hpos : 0 < (S1.T l).stage.toThickened.genus := by rw [hg]; exact (S1.C l).hg
  refine ⟨Qv,hLift,oc,probe,E,l,a,ha,hw,hw',T,S1,hpos,hFull,
    fun i => ⟨lt_min (hε i).1 (by positivity),(min_le_left ..).trans (hε i).2⟩,
    fun k => (min_le_left ..).trans (hεA k),ha0,ha200,hClear,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear,
    hWall,hStage,hHit,U,hU,hDom,hCD,hBij,hInj,hSmall,?_⟩
  intro sep m
  exact hSep sep m

#print axioms cdxUltra25_actual_upstream_with_reserved_transverse_donor

end Poincare4DModern.Core
