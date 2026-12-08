import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_61_HitSupportStabilization4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D
import Batteries.Tactic.OpenPrivate

/-! Retain the support of each moved cap when assembling the exact Step F separator.
The unchanged base-cap and local obstacle proofs follow the selective Step F construction. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private sub24_p_capA0_core_disj_parTorus sub24_p_capBdy_subset_bodyPunc
  sub24_p_capBdy_subset_v0Stage4Obs sub24_p_crescent_subset_stage1Obs
  sub24_p_exactNeckAndSlab_subset_v0Stage4Obs sub24_p_v0Stage4Obs_subset_stage1Obs
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- Choose the exact separator and its generic cap family together. Every receiving stage
and its partner core fit inside the exact Whitney budget with positive ambient margin. -/
theorem cdxAstra25_choose_stepF_separator_with_control
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (hMB_clear : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (E2.M_1 (k, true)).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D)) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      (∀ k, sep.M_A1 k = E2.M_1 (k,false) ∧ sep.M_B1 k = E2.M_1 (k,true)) ∧
      sep.Z_fill_sep = E2.Z_fill_sep ∧
      (∀ x, HasControlDiameter r (extra05_r1SlabClearRadius η_fill)
        (Set.range (s2bInitCap sep x).disc.framing)) ∧
      ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
        Nonempty (Extra05EPunctureSelection G) ∧ ∀ y, ∃ d > (0 : ℝ),
          HasControlDiameter r (extra05_r1WhitRadius η_fill)
            (Metric.thickening d (Set.range (G.C y).disc.core ∪
              (S1.T y.1).stage.toThickened.thickening)) := by
  classical
  -- Move every Stage-1 parallel subcap `c : Sub24ParCapIdx S1` simultaneously (independently per `c`):
  have hPar_ex := fun c : Sub24ParCapIdx S1 =>
    cdxAstra25_stepF_move_with_support Qv hLift hFull outCaps S1 hClear_car C0 B hKpar_cl D E2 c
  choose C_new hCnew_col _ hCnew_slab hCnew_M1 hCnew_s1 hCnew_ext hCnew_v0 hCnew_cr hCnew_dp using hPar_ex
  have hCnew_sm (c : Sub24ParCapIdx S1) := hasControlDiameter_mono_radius
    (extra05_r1SlabClear_le_r1Whit η_fill) (hCnew_slab c)
  let M_A1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)) :=
    E2.M_1 (k, false)
  let M_B1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
    E2.M_1 (k, true)
  have hMB1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B1 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (E2.hM1_collar (k, true) p hp).trans (outCaps.toF3S2.validB.hCollar k p hp)
  -- Helper: any subset `Z ⊆ s24cStage1Obs Qv hLift S1 K_par` avoided by
  -- `M_0 α` at `u` is avoided by `E2.M_1 α` at `u`.
  have hM1_avoid_stage1 : ∀ (α : Sub24BaseCapIdx Qv) (Z : Set M),
      Z ⊆ s24cStage1Obs Qv hLift S1 K_par → ∀ (u : ClosedD2),
      (sub24_baseCap0 outCaps α).disc.core u ∉ Z → (E2.M_1 α).disc.core u ∉ Z := by
    intro α Z hZ u h0 huZ
    rcases E2.hM1_mov α u with hUnch | ⟨hNoS1, -, -, -⟩
    · exact h0 (hUnch ▸ huZ)
    · exact hNoS1 (hZ huZ)
  -- Valid `V0ValidCapBV2_NoPar` for `M_B1`:
  have hValidMB1 : V0ValidCapBV2 Qv hLift (extra05_r1WhitRadius η_fill) M_B1 := {
    hCollar := hMB1_collar
    hSmall := fun k => E2.hM1_small (k, true)
    hOuterCollarCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hOuterCollarCore k l) ⟨u, rfl⟩ h)
    hWhitneyCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, true) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hWhitneyCore k l)
          ⟨u, rfl⟩ (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hInner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ h)
    hCoreDisjPar := fun k l sgn _ _ ha0 ha hr0 hr => hMB_clear k l sgn ha0 ha hr0 hr
  }
  -- Initial `M_0` stage-1 torus clearance (both `capA` and `capB`):
  have hM0_clear_stage1Tor : ∀ (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (sub24_baseCap0 outCaps α).disc.core) := by
    intro α l j
    have hCoreSub : Set.range (sub24_baseCap0 outCaps α).disc.core ⊆ outCaps.toF3S2.clean.carrierUnion :=
      (sub24_baseCap0 outCaps α).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps α)
    have hEx := hClear_car.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear_car.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))) ?_)
      rcases α with ⟨k, b⟩
      cases b
      · exact (sub24_p_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  -- Helper for `C_parA / C_parB` boundary cast (`(j.cast h).cast h.symm = j` definitionally):
  let C_parA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, false)
  let C_parB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, true)
  let sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 := {
    hG_eq := C0.hG_eq
    M_A1 := M_A1
    M_B1 := M_B1
    validMB1 := hValidMB1
    hMA1_collar := fun k p hp => E2.hM1_collar (k, false) p hp
    hMA1_small := fun k => E2.hM1_small (k, false)
    hMA1_outerCollar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, false) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) h)
    hMA1_whitney := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, false) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_whitney k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hMA1_inner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, -, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.capA_core_disj_exactNeckAndSlab k m) ⟨u, rfl⟩ h)
    hMA1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hMA1_finDP := fun k => by
      obtain ⟨pair, -⟩ := E2.hM1_pair (k, false) (k, false)
      exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ =>
        ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
    hMB1_inner_clear_crescent := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (sub24_p_crescent_subset_stage1Obs Qv hLift S1 _ m) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (extra05E_crescent_sub_body_union_punc Qv hLift m h))
    hMB1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hM1_clear_stage1Tor := fun k l j => by
      have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩))
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
      refine Disjoint.union_right ?_ (Disjoint.union_right (hClear_car.2.1 k l j) ?_)
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, false) l j) h ⟨u, rfl⟩)
      · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, true) l j) h ⟨u, rfl⟩)
    hM1_clear_retBase := fun k l => by
      have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by rw [S1.stage1_thickening_eq l]; exact Or.inl hx⟩))
      refine Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, false)
              ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, true)
              ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))
    hM1_clear_localFill_closed := fun k l j hnot => by
      have hEx := hClear_car.2.2.2.1 l j
      cases hk : S1.kind l j with
      | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        have hLoc_sub : s24cPunctureClosedBall S1 l j ⊆
            s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
          Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hx⟩⟩)
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
          exact hM1_avoid_stage1 (k, false) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, false)
                ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))))
        · exact hEx.1.mono_right ((Set.subset_iUnion (fun m =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
            (Set.subset_union_right.trans Set.subset_union_left))
        · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
          exact hM1_avoid_stage1 (k, true) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, true)
                ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))))
    hM1_hit_inner := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_inner (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_inner (k, true) (m, true) u v hne hEq
    hM1_hit_transv := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_transv (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_transv (k, true) (m, true) u v hne hEq
    C_parA := C_parA
    C_parB := C_parB
    hCpar_collar := fun k j h p hp => by
      constructor
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, false))
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, true))
    hCpar_small := fun k j h =>
      ⟨hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_disj_M1 := fun m k j h =>
      ⟨hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    hCpar_open_disj_ownStage1 := fun k j h =>
      ⟨hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_clear_ext := fun k j h =>
      ⟨hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h =>
      ⟨hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_crescent := fun m k j h =>
      ⟨hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    Z_fill_sep := E2.Z_fill_sep
    hZfill_closed := E2.hZfill_closed
    hZfill_disj := E2.hZfill_disj
    hM1_pair := fun k m isB => by
      cases isB
      · exact E2.hM1_pair (k, false) (m, true)
      · exact E2.hM1_pair (k, true) (m, true)
  }
  have htight (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r (extra05_r1SlabClearRadius η_fill)
        (Set.range (s2bInitCap sep x).disc.framing) := by
    rcases x with ⟨k,⟨j|j,h⟩⟩
    · exact hCnew_slab (⟨k,j.cast (C0.hG_eq k),h⟩,false)
    · exact hCnew_slab (⟨k,j.cast (C0.hG_eq k),h⟩,true)
  obtain ⟨G,hs⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  refine ⟨sep,fun _ => ⟨rfl,rfl⟩,rfl,htight,G,hs,?_⟩
  intro y
  apply cdxAstra25_partner_guide_neighborhood_at_Whit (G := G) y
  apply hasControlDiameter_mono_radius _ ((htight y).mono ((G.C y).disc.range_core_subset.trans (G.sub y)))
  intro t
  change extra05_r1SlabClearRadius η_fill t ≤ 999 / 1001 * extra05_r1WhitRadius η_fill t
  have hs := chainControlRadius_le (extra05_r1WhitRadius η_fill) (N := 3) (by omega) t
  change extra05_r1SlabClearRadius η_fill t ≤ extra05_r1WhitRadius η_fill t / _ at hs
  linarith [(extra05_r1WhitRadius η_fill).pos t]

end
#print axioms cdxAstra25_choose_stepF_separator_with_control
end Poincare4DModern.Core
