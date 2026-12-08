import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D

/-! Select the closed-local Stage-1 surface and the actual NoPar separator
together, reserving the closed angular shell without committing to any
individual donor offset. The cutoff on the Stage-1 parameters is arbitrary
and positive. The same Stage-1 surface admits the normal-thin adaptive donor
construction when a full separator is restored. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

/-- On arbitrary legal prepared input, with an arbitrary positive Stage-1
cutoff, jointly choose the angularly protected closed-local Stage-1 handoff
and a literal NoPar separator on that very handoff. Additional admissible
closed obstacles may be retained as well. -/
theorem cdxUltra25B_exists_joint_angular_noPar
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (cutoff : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hcut : ∀ i, 0 < cutoff i)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZwhit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (E : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (_np : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1),
      (∀ i, 0 < E i ∧ E i ≤ 1/4 ∧ E i ≤ cutoff i) ∧
      (∀ l, E ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc E
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z ∪
          cdxUltra25B_angularReserveUnion Qv) S1 := by
  obtain ⟨Z_sub24,hZ24_cl,hZ24_whit,hZ24_col,h24_build⟩ :=
    s24c_06c3_sub24_v3_closedLoc_noPar_uncond η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀,hε₀,hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let e₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have he₀_bounds : ∀ i, 0 < e₀ i ∧ e₀ i ≤ 1/4 := fun ⟨k,c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k,Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k,Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k,Sum.inr j⟩
  have he₀_le_ε₀ : ∀ i, e₀ i ≤ ε₀ i := fun ⟨k,c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have he₀A : ∀ l, e₀ ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    fun l => min_le_right _ _
  let E (i : SwarmV5.SwarmV4CapLabel Qv) := min (e₀ i) (cutoff i)
  have hE_bounds (i) : 0 < E i ∧ E i ≤ 1/4 :=
    ⟨lt_min (he₀_bounds i).1 (hcut i),(min_le_left _ _).trans (he₀_bounds i).2⟩
  have hE_le_ε₀ (i : SwarmV5.SwarmV4CapLabel Qv) : E i ≤ ε₀ i :=
    (min_le_left _ _).trans (he₀_le_ε₀ i)
  have hEA (l) : E ⟨l,extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 :=
    (min_le_left _ _).trans (he₀A l)
  let Z_core : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  let Z_res : Set M := (Z_extra ∪ Z) ∪ cdxUltra25B_angularReserveUnion Qv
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
  obtain ⟨hRcl,hRw,hRc⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
  obtain ⟨S1,hClear⟩ := v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
    η_fill Qv hLift E (fun i => (hE_bounds i).1) Z_res
    ((hZextra_cl.union hZcl).union hRcl)
    (fun k => ((hZextra_whit k).union_right (hZwhit k)).union_right (hRw k))
    (fun k => ((hZextra_col k).union_right (hZcol k)).union_right (hRc k))
  have hClear' : V0Stage1ClearV3_ClosedLoc E Z_extra S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (subset_union_left.trans subset_union_left) hClear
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
    finite_fiber := F.finite_fiber }
  obtain ⟨pair,Z_slab,hZsl_cl,hZsl_disj,hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨np⟩ := h24_build hE_bounds hEA S1 hClear' pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  refine ⟨E,S1,np,fun i => ⟨(hE_bounds i).1,(hE_bounds i).2,min_le_right _ _⟩,hEA,?_⟩
  exact v0Stage1ClearV3_closedLoc_mono_Z
    (Set.union_subset_union_left _ (Set.union_subset_union_left _ subset_union_left)) hClear

#print axioms cdxUltra25B_exists_joint_angular_noPar
end Poincare4DModern.Core
