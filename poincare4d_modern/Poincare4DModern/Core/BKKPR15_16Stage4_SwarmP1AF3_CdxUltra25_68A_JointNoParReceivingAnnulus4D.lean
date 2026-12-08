import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D

/-! On the actual A4 prepared input, simultaneously reserve the physical
transverse donor and the actual Sub2.4 NoPar obstacle before making
Stage 1. The same S1 carries a concrete NoPar separator and the regular
full receiving annulus, with no hypothetical future donor or extra
clearance assumption. NoPar omits the global B-core clearance on ALL
parallel tori; it is not the frozen exact separator. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Concrete common handoff: positive Stage-1 genus, actual NoPar
separator, and one actual positive-width transverse donor with exact
regular attaching annulus, on the same chosen Stage-1 body. -/
theorem cdxUltra25_actual_joint_noPar_with_receiving_annulus :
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
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (_sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1)
      (c : ℝ) (A : Cdx25B2RegularAnnulus Euc4),
      let F := T.torusMap ∘ torusNormalScale (1/2)
      let B := F '' modelPuncturedTorus4D
      let H := F ∘ torusChordMap
      let E := B ∪ A.F '' cdx25B_annulus
      0 < (S1.T l).stage.toThickened.genus ∧
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ m, ε ⟨m,extra05_capAIdx Qv m⟩ ≤ outCaps.toF3S2.deltaInjA m / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      0 < α ∧ α ≤ 1/200 ∧
      0 < c ∧ c < 1/4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) B ∧
      (∀ k, Disjoint E (S1.T k).stage.toThickened.thickening) ∧
      Disjoint E (v0AllCapBdy Qv) ∧
      HasControlDiameter (shellControlAt a4ShellRadius) (stage4PieceRadius_A3 η) E ∧
      (∃ u : ClosedD2, ‖(u : Euc2)‖ < Qv.Q.bandStart l ∧
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u.1 - (S1.C l).u j‖) ∧
        (Qv.Q.S.whitney l).core u = T.torusMap (torusChordMap 0) ∧
        T.torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
        IsManifoldTransverseAt 4 (fun q : Euc2 =>
          T.torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney l)) 0 u.1) ∧
      ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) m,
        Disjoint E (SwarmV5.swarmRound2ExactDualCore Qv m (sep'.M_B1 m)) := by
  intro η_fill η P
  obtain ⟨Qv,hLift,oc,probe,_,_,hκ,_,hFull,_,_,_⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨Z_sub24,hZ24_cl,hZ24_whit,hZ24_col,h24_build⟩ :=
    s24c_06c3_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀,hε₀,hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε₁ : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε₁_bounds : ∀ i, 0 < ε₁ i ∧ ε₁ i ≤ 1/4 := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k,Sum.inr j⟩
  have hε₁_le_ε₀ : ∀ i, ε₁ i ≤ ε₀ i := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε₁A : ∀ l, ε₁ ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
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
  obtain ⟨l⟩ := hκ
  obtain ⟨a,ha,hw,hw',T,S1,ha0,ha200,hClearD,hWall,hStage,hHit,U,hU,hDom,hCD,hBij,hInj,hSmall,hSep⟩ :=
    cdxUltra25_joint_select_stage1_with_transverse_donor hFull l ε₁ (fun i => (hε₁_bounds i).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
  let ε i := min (ε₁ i) (2*a)
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1/4 := fun i =>
    ⟨lt_min (hε₁_bounds i).1 (by positivity),(min_le_left ..).trans (hε₁_bounds i).2⟩
  have hεA : ∀ m, ε ⟨m,extra05_capAIdx Qv m⟩ ≤ oc.toF3S2.deltaInjA m / 2 :=
    fun m => (min_le_left ..).trans (hε₁A m)
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun i => (min_le_left ..).trans (hε₁_le_ε₀ i)
  have hClear := v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClearD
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
  obtain ⟨hg,_⟩ := S1.stage1_basis_props l
  have hpos : 0 < (S1.T l).stage.toThickened.genus := by
    rw [hg]
    exact (S1.C l).hg
  obtain ⟨c,A,hc,hc',hIn,hOut,hRim,hOpen,hStage',hWall',hSmall',hSub⟩ :=
    cdxUltra25_actual_donor_regular_annulus T hStage hWall
  refine ⟨Qv,hLift,oc,probe,ε,l,a,ha,hw,hw',T,S1,sep,c,A,hpos,hFull,hε_bounds,hεA,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear,ha0,ha200,hc,hc',
    hIn,hOut,hRim,hOpen,hStage',hWall',hSmall',hHit,?_⟩
  intro sep' m
  exact (cdxAstra25_donor_clear_selected_exact_dual T ha0 ha200
    (show a/16 ≤ a/8 by linarith) sep' m).mono_left hSub

#print axioms cdxUltra25_actual_joint_noPar_with_receiving_annulus
end Poincare4DModern.Core
