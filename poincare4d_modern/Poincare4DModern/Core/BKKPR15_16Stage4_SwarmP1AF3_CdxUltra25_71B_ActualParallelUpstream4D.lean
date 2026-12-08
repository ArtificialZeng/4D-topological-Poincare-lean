import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_71A_ActualWhitneyKinkRepack4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointStage1Collision4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D

/-! Construct the concrete legal Stage-1 handoff using an actual Whitney
self-hit on the existing A4 prepared input. Unlike the prior positive genus
checkpoint, the parallel index is genuinely inhabited independent of the
choice made by the exact-separator repair. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Actual selected data with a Whitney collision and an inhabited parallel
branch, separating the exact-separator success case from the remaining
B-hit guard repair. This does not decide the latter disjunction. -/
theorem cdxUltra25_actual_parallel_exact_sep_or_guard_hit :
    let η_fill : ControlRadius := constControlRadius 1 one_pos
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∃ k : Qv.Q.S.κ, ∃ u v : ClosedD2, u ≠ v ∧
        (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney k).core v) ∧
      (∃ k : Qv.Q.S.κ, ∃ j : Fin (S1.C k).g, S1.isParTorus k j) ∧
      (∃ k : Qv.Q.S.κ, 0 < (S1.T k).stage.toThickened.genus) ∧
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      (Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) ∨
        ∃ (Z_slab : Set Euc4) (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
          (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
          (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅)
          (i : B.Idx),
          IsClosed Z_slab ∧ Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) ∧
          S1.isParTorus (B.parIdx i).1.1 (B.parIdx i).1.2.1 ∧
          (cdx24WhitneyBHitParams D i).Nonempty ∧
          (cdx24WhitneyGuardContacts D i).Nonempty) := by
  intro η_fill η P
  obtain ⟨Q₀,hLift₀,_,_,_,_,hκ,_,hFull₀,_,_,_⟩ :=
    cdxUltra25_positiveJoint_actual_nonempty_stage1
  obtain ⟨k⟩ := hκ
  obtain ⟨R,u,v,huv,hHit⟩ := cdxUltra25_exists_actual_whitney_kink_replacement Q₀ hFull₀ k
  let Qv := R.prepared
  let hLift := R.lift hLift₀
  have hFull := R.full hFull₀
  have hWV : (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney k).core v :=
    R.core_hit k k u v hHit
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  let Z_sub24 : Set Euc4 := s24cAngZoneUnion Qv
  have hZ24_cl := s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf
  have hZ24_whit := s24cAngZoneUnion_disj_whitney Qv hLift
  have hZ24_col := s24cAngZoneUnion_disj_collar Qv hLift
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
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv ⊆ Z_extra := Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClear.1.1
  have hS1_f3s2 : F3S2Stage1ClearHyp oc.toF3S2.clean ε S1 := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.1.1.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    (extra05E_stage1Clear_mono_Z hAng_sub hClear.1.1).2.2.2.1
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv hLift hFull oc probe S1
    hS1_f3s2 hS1_probe hS1_ang (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨D_sub⟩ := cdx24_stepE1_innerHits_empty_of_parTorSweepStep Qv hLift hFull oc probe
    hCar_sub hProbe_sub hCresc_sub S1 hClear C0 B sph
    (cdx24_parTorSweepStep_of_wallPreclear cdx24_twoWallPreclear_uncond Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClear sph)
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨i,j,_,_,hPar⟩ := cdxUltra25_positiveJoint_stage1_collision_forces_parallel
    S1 (k := k) (l := k) (u := u) (v := v) (fun h => huv (congrArg Prod.snd h)) hWV
  have hParReal : ∃ l : Qv.Q.S.κ, ∃ j : Fin (S1.C l).g, S1.isParTorus l j := by
    rcases hPar with h | h
    · exact ⟨k,i,h⟩
    · exact ⟨k,j,h⟩
  obtain ⟨hg,_⟩ := S1.stage1_basis_props k
  have hpos : 0 < (S1.T k).stage.toThickened.genus := by
    rw [hg]
    exact (S1.C k).hg
  refine ⟨Qv,hLift,oc,probe,ε,S1,⟨k,u,v,huv,hWV⟩,hParReal,⟨k,hpos⟩,hFull,hε_bounds,hεA,
    v0Stage1ClearV3_closedLoc_mono_Z subset_union_left hClear,?_⟩
  by_cases hGood : ∀ i, (cdx24WhitneyBHitParams D i).Nonempty →
      Disjoint ((D.W i).wCore '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv)
  · left
    apply cdx24_exact_sep_of_Bhit_core_clear hFull hClear_car hZsl_cl hZsl_disj isClosed_empty D
    rintro i ⟨l,p,v,hp,he⟩
    exact hGood i ⟨p,l,v,hp,he⟩
  · right
    push Not at hGood
    obtain ⟨i,hHit,hCont⟩ := hGood
    obtain ⟨y,⟨p,hp,rfl⟩,hy⟩ := Set.not_disjoint_iff.mp hCont
    exact ⟨Z_slab,C0,B,D,i,hZsl_cl,hZsl_disj,(B.parIdx i).1.2.2,hHit,⟨p,hp,hy⟩⟩

#print axioms cdxUltra25_actual_parallel_exact_sep_or_guard_hit
end Poincare4DModern.Core
