import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PreparedParallels4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D

/-! Joint choice of clearance and the Stage-1 handoff for finitely many
collectively embedded prepared caps. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P} {L : SwarmCliffordModelLiftEq_v5 Q}

theorem cdxAstra25_select_embedded_parallel_stage1 [Finite Q.Q.S.κ]
    (full : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q L)
    (clean : CdxAstra25PreparedCapCores Q) (oc : Sub24OutwardCaps Q L) (probe : Sub24ForeignBaseProbe Q L) :
    ∃ (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S : SwarmV5.SwarmTorusStage1NeckHandoff Q L),
    (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
    (∀ k, ε ⟨k,extra05_capAIdx Q k⟩ ≤ oc.toF3S2.deltaInjA k / 2) ∧
    V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S ∧
    ∀ (hg : ∀ k, (S.T k).stage.toThickened.genus = (S.C k).g)
      (ha : ∀ k (j : Fin (S.C k).g) p,
        ((S.T k).stage.toThickened.basisA (j.cast (hg k).symm)).map p = (S.t k).torusMap j (torusBasisAMap p))
      (hb : ∀ k (j : Fin (S.C k).g) p,
        ((S.T k).stage.toThickened.basisB (j.cast (hg k).symm)).map p = (S.t k).torusMap j (torusBasisBMap p)),
    Injective (fun z : SwarmV5.SwarmCombinedCapIdx S × ClosedD2 =>
      Sum.elim (fun c => (sub24_parCap0 oc S hg ha hb c).disc.core)
        (fun s => (sub24_baseCap0 oc s).disc.core) z.1 z.2) := by
  obtain ⟨t,ht,regular⟩ := cdxAstra25_raw_combined_injection full clean oc
  let ε (i : SwarmV5.SwarmV4CapLabel Q) := min (1/4:ℝ) (min t (oc.toF3S2.deltaInjA i.1 / 2))
  have bounds i : 0 < ε i ∧ ε i ≤ 1/4 :=
    ⟨lt_min (by norm_num) (lt_min ht (half_pos (oc.toF3S2.deltaInjA_pos i.1))),min_le_left ..⟩
  have cap k : ε ⟨k,extra05_capAIdx Q k⟩ ≤ oc.toF3S2.deltaInjA k / 2 :=
    (min_le_right ..).trans (min_le_right ..)
  let Z := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q
  have cl : IsClosed Z := (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
    (extra05E_crescentUnion_isClosed Q L full)
  have wh (l : Q.Q.S.κ) : Disjoint (Set.range (Q.Q.S.whitney l).core) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
       (oc.toF3S2.clean.capA_disj_whitney m l).symm.union_right
       (oc.toF3S2.clean.capB_disj_whitney m l).symm).union_right
       (probe.hDisj_whitney l)).union_right (extra05E_crescentUnion_disj_whitney Q L l)
  have collar (l : Q.Q.S.κ) : Disjoint (Set.range (Q.Q.S.outerCollar l).collarMap) Z :=
    ((disjoint_iUnion_right.mpr fun m =>
       (oc.toF3S2.clean.capA_disj_collar m l).symm.union_right
       (oc.toF3S2.clean.capB_disj_collar m l).symm).union_right
       (probe.hDisj_collar l)).union_right (extra05E_crescentUnion_disj_collar Q L l)
  obtain ⟨S,clear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η Q L ε
    (fun i => (bounds i).1) Z cl wh collar
  exact ⟨ε,S,bounds,cap,clear,regular bounds (fun _ => (min_le_right ..).trans (min_le_left ..)) cap S
    (extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans Set.subset_union_left) clear.1.1)⟩

#print axioms cdxAstra25_select_embedded_parallel_stage1
end Poincare4DModern.Core
