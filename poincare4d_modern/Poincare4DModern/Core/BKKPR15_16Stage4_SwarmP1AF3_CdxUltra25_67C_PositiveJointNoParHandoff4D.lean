import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D

/-! A concrete selected NoPar handoff on the existing positive-genus upstream
instance, preserving the prepared Qv, outCaps and probe. Reserve the
Sub2.4 obstacle before choosing Stage 1 and run the actual paired-fill
constructor. NoPar means only that the globally quantified B-core
parallel-torus clearance is missing; it is not a statement of absence
of parallel branches. This endpoint does not establish a nonempty
Stage-2 puncture family or the literal exact separator. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Concrete positive Stage-1 genus with the actual unconditional
Sub2.4 NoPar separator. All upstream witnesses, including the required
closed-local-fill reserve and cap pairing, are selected together. -/
theorem cdxUltra25_positiveJoint_actual_noPar_separator :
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
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1) := by
  intro η_fill η P
  obtain ⟨Qv,hLift,oc,probe,_,_,hκ,_,hFull,_,_,_⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨Z_sub24,hZ24_cl,hZ24_whit,hZ24_col,h24_build⟩ :=
    s24c_06c3_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀,hε₀,hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1/4 := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k,Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z_core : Set Euc4 :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set Euc4 := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  obtain ⟨S1,hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
    η_fill Qv hLift ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClear.1.1.1 x).2.2.2.1,(hClear.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair,Z_slab,hZsl_cl,hZsl_disj,hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hεA S1 hClear pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨k⟩ := hκ
  obtain ⟨hg,_⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by
    rw [hg]
    exact (S1.C k).hg
  exact ⟨Qv,hLift,oc,probe,ε,S1,⟨k⟩,⟨k,hpos⟩,hFull,hε_bounds,hεA,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear,⟨sep⟩⟩

#print axioms cdxUltra25_positiveJoint_actual_noPar_separator
end Poincare4DModern.Core
