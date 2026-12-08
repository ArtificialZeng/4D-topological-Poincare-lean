import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D

/-! Concrete upstream non-vacuity: the countable donor reserve and
an actual NoPar seam coexist on the explicit Euclidean positive
Stage-1 input. This is not a positive Stage-2 puncture witness. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25B_positive_stage1_noPar_countable_reserve :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      (E : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (_np : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
      (α w : Qv.Q.S.κ → ℕ → ℝ)
      (ha : ∀ l i, |α l i| ≤ 1/16) (hw : ∀ l i, 0 < w l i)
      (hw' : ∀ l i, w l i ≤ 1/32)
      (T : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l false (α l i) (w l i)
        (ha l i) (hw l i) (hw' l i)),
      let D := fun p : Qv.Q.S.κ × ℕ => ((T p.1 p.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      (∀ i, 0 < E i ∧ E i ≤ 1/4) ∧
      (∀ l, E ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc E
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Pairwise (Disjoint on D) ∧
      (∀ p k, Disjoint (D p) (S1.T k).stage.toThickened.thickening) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv)) ∧
      (∀ p : Qv.Q.S.κ × ℕ, ∃ u : ClosedD2,
        (Qv.Q.S.whitney p.1).core u = (T p.1 p.2).torusMap (torusChordMap 0) ∧
        (T p.1 p.2).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ p.1 ∧
        IsManifoldTransverseAt 4
          (fun q : Euc2 => (T p.1 p.2).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
          (discCoreMap4D (Qv.Q.S.whitney p.1)) 0 u.1) := by
  intro η_fill η P
  obtain ⟨Qv,hLift,oc,probe,_,S0,_,⟨k,hk⟩,hFull,_,_,_⟩ :=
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
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k,Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let Z_core : Set Euc4 := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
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
  obtain ⟨α,w,ha,hw,hw',T,E,hbound,_,_,_,hBodypw,_,_,hReg,⟨S1,hClear⟩,hAny⟩ :=
    cdxUltra25B_reserve_countable_before_stage1 hFull ε (fun i => (hε_bounds i).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
  have hClear' : V0Stage1ClearV3_ClosedLoc E Z_extra S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear
  have hE_bounds (i) : 0 < E i ∧ E i ≤ 1/4 :=
    ⟨(hbound i).1,(hbound i).2.trans (hε_bounds i).2⟩
  have hEA (l) : E ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    (hbound _).2.trans (hεA l)
  have hE_le_ε₀ (i : SwarmV5.SwarmV4CapLabel Qv) : E i ≤ ε₀ i :=
    (hbound i).2.trans (hε_le_ε₀ i)
  let F := extra05E_combinedCapFamily hE_bounds S1
    (fun x => ⟨(hClear'.1.1.1 x).2.2.2.1,(hClear'.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hE_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair,Z_slab,hZsl_cl,hZsl_disj,hZsl_disc⟩ := hSlabFill F₀
  have hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1) :=
    h24_build hE_bounds hEA S1 hClear' pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨np⟩ := hNoPar
  obtain ⟨hStage,hPole,_⟩ := hAny S1 hClear
  obtain ⟨h0,_⟩ := S0.stage1_basis_props k
  obtain ⟨h1,_⟩ := S1.stage1_basis_props k
  have hg : 0 < (S1.T k).stage.toThickened.genus := by rw [h1,← h0]; exact hk
  refine ⟨Qv,hLift,oc,probe,E,S1,np,α,w,ha,hw,hw',T,⟨k,hg⟩,hE_bounds,hEA,
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_left _ subset_union_left) hClear,
    hBodypw,hStage,fun p => (hReg p).1,?_⟩
  intro p
  obtain ⟨u,_,_,hHit,_,hRet,hTr⟩ := hPole p
  exact ⟨u,hHit,hRet,hTr⟩

#print axioms cdxUltra25B_positive_stage1_noPar_countable_reserve
end Poincare4DModern.Core
