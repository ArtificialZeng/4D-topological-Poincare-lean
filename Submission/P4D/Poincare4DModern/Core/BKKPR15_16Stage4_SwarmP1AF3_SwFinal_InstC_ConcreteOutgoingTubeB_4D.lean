/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeA_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_45_WideCarrierPatch4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part B): Catch #2 Post-`S1` Cylinder Clearance (`ε_post`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeB_4D`)

Strictly `≤ 30 KB` Part B of `SwFinal_InstC_ConcreteOutgoingTube4D`:
- `swFinalInstC_cylClear_epsPost`: produces `ε_post ∈ (0, 1/2)` via `swP1Wire03_strict_exterior_room`
  clearing `swFinalSlotObs` (modulo own `exactNeckAndSlab Qv l`), `AllCores`, `swFinalTopAll`,
  all `ThinDonor`, foreign `FullDonor`, and same-base `ReserveCollar`, while landing inside
  `interior (S1.B.N l)` and every owning `N_br`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private s2b_ownNeckSlab_isClosed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D
open private swFinalRoom01_isClosed_thinDonor from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Room01_BaseAndSlotRoomSkeleton4D
open private swOutEnv_isCompact_eucBox from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D

section Catch2CylClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "J_don" => Bool × S2BPuncIdx Sel

/-- **Catch #2 Post-`S1` Cylinder Clearance + Exterior Injectivity (`swFinalInstC_cylClear_epsPost_and_inj`)**:
Produces `ε_post ∈ (0, 1 / 2)` on `closedBall x₀.1 r_u` with both all 8 obstacle/room clearances AND
`Set.InjOn (Qv.Q.S.whitney l).extMap` on the exterior cylinder `{u ∈ closedBall x₀.1 r_u ∧ ρ_l < ‖v‖ ≤ (1 + ε_post) * ρ_l}`. -/
theorem swFinalInstC_cylClear_epsPost_and_inj
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) {r_u : ℝ} (ha : ‖(x₀ : Euc 2)‖ + r_u ≤ S1.B.a l)
    (hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + r_u < ‖(x₀ : Euc 2) - (S1.C l).u j‖) :
    ∃ ε_post : ℝ, 0 < ε_post ∧ ε_post < 1 / 2 ∧
      Set.InjOn (Qv.Q.S.whitney l).extMap
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall x₀.1 r_u ∧
          (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1} ∧
      ∀ u ∈ Metric.closedBall x₀.1 r_u, ∀ v : Euc 2, (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 →
        let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v))
        y ∈ interior (S1.B.N l) ∧
        (∀ i : J_don, swInstC_base (Sel := Sel) i = l → y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
        y ∉ swFinalTopAll CA_ext CB_ext ∧ y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧
        (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧
        (∀ j : J_don, swInstC_base (Sel := Sel) j ≠ l → y ∉ swFinalE1FullDonor R j) ∧
        (∀ j : J_don, swInstC_base (Sel := Sel) j = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
        (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn_cpt : IsCompact outerCollarAnnulus :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  have : Finite {i : J_don // swInstC_base (Sel := Sel) i = l} := swInstC_finite_sameBase (Sel := Sel) l
  let A : Set (Euc 2) := Metric.closedBall x₀.1 r_u; have ha12 : S1.B.a l < 1 / 2 := (S1.B.a_room l).2
  have hA_le_a : ∀ u ∈ A, ‖u‖ ≤ S1.B.a l := fun u hu => by
    have hdu : ‖u - x₀.1‖ ≤ r_u := by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hu
    have htri := norm_add_le x₀.1 (u - x₀.1); rw [add_sub_cancel] at htri; linarith
  have hA_strict : ∀ u ∈ A, ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖ := fun u hu => by
    have hdu : ‖u - x₀.1‖ ≤ r_u := by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hu
    refine ⟨(hA_le_a u hu).trans_lt (by linarith), fun j => ?_⟩
    have htri := norm_add_le (u - (S1.C l).u j) (x₀.1 - u)
    rw [show u - (S1.C l).u j + (x₀.1 - u) = x₀.1 - (S1.C l).u j by abel, norm_sub_rev x₀.1 u] at htri
    linarith [hstrict j]
  let K₀ : Set M := (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))
  have hK₀_eq : K₀ = swFinalOutEnv_retCyl Qv l x₀ r_u (S1.ρ l).1 := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
      rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l (hA_le_a u hu)]
      refine ⟨euc2ProdToEuc4 (u, (S1.ρ l).1 • w), ?_, rfl⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - x₀.1‖ ≤ r_u ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ (S1.ρ l).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hu, by
        rw [norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]; exact mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp hw)⟩
    · rintro ⟨z, ⟨hu, hv⟩, rfl⟩
      have huA : (euc4ToEuc2Prod z).1 ∈ A := by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hu
      let w : Euc 2 := ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2
      have hw : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (S1.ρ l).2.1.le)]
        exact (inv_mul_le_iff₀ (S1.ρ l).2.1).mpr (by linarith))
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w), ⟨((euc4ToEuc2Prod z).1, w), ⟨huA, hw⟩, rfl⟩, ?_⟩
      rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l (hA_le_a _ huA)]
      congr 1; dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (S1.ρ l).2.1.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  obtain ⟨hK₀_ret, _, hK₀_cores, _, hK₀_top, _, hK₀_N⟩ := swFinalOutEnv_retCyl_at_rho_clear_all hGood l x₀ ha hstrict
  rw [← hK₀_eq] at hK₀_ret hK₀_cores hK₀_top hK₀_N
  let N_l : Set M := ⋂ i : {i : J_don // swInstC_base (Sel := Sel) i = l}, swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i.1)
  let AllCol : Set M := ⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core
  let ForNS : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  let AllCores : Set M := ⋃ x : I_par, Set.range (G.C x).disc.core
  let AllThin : Set M := ⋃ j : J_don, swFinalThinDonor R j
  let ForFull : Set M := ⋃ j : {j : J_don // swInstC_base (Sel := Sel) j ≠ l}, swFinalE1FullDonor R j.1
  let SameRes : Set M := ⋃ j : {j : J_don // swInstC_base (Sel := Sel) j = l}, swGroupCReserveCollar ((R j.1.1).torus j.1.2) (r_res l)
  let Z_room : Set M := (interior (S1.B.N l))ᶜ ∪ N_lᶜ ∪ swFinalTopAll CA_ext CB_ext ∪ AllCores
  let Z_don : Set M := AllThin ∪ ForFull ∪ SameRes
  let Z_obs : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv ∪ s2bLocalFillGropeUnion S1 ∪
    AllCol ∪ Z_M1 ∪ ForNS ∪ extra05E_crescentUnion Qv
  let Z_cyl : Set M := Z_room ∪ Z_don ∪ Z_obs
  have hZ_cl : IsClosed Z_cyl := by
    have hNl_cl : IsClosed N_lᶜ := (isOpen_iInter_of_finite fun i => (swFinalRoom01_N_br_props Sel R).1 _).isClosed_compl
    have hTop_cl : IsClosed (swFinalTopAll CA_ext CB_ext) := (swV3BSub32_04B_topAll_isClosed_and_clear hGood.h04A).1
    have hCores_cl : IsClosed AllCores :=
      (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
    have hZroom_cl : IsClosed Z_room := ((isOpen_interior.isClosed_compl.union hNl_cl).union hTop_cl).union hCores_cl
    have hThin_cl : IsClosed AllThin :=
      (hGood.h04A.hR_lf.subset (swFinalRoom01_thinDonor_sub_full R)).isClosed_iUnion (swFinalRoom01_isClosed_thinDonor R)
    have hForFull_cl : IsClosed ForFull :=
      (hGood.h04A.hR_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
        (cdxSolUltra_fullDonor_controlledEnvelope (R j.1.1) j.1.2).1.isClosed
    have hSameRes_cl : IsClosed SameRes := isClosed_iUnion_of_finite fun j => by
      have hS_cpt : IsCompact {z : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
        (by simpa using swOutEnv_isCompact_eucBox 0 (1 / 4) 1 :
          IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}).of_isClosed_subset
          ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
            ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
          fun _ hz => ⟨hz.2.1, hz.2.2⟩
      exact (hS_cpt.image_of_continuousOn
        (((((R j.1.1).torus j.1.2).htor_cd.continuousOn.mono ((R j.1.1).torus j.1.2).htor_dom_full).comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun _ hx => (swarmFullThickTorus4D_subset_openDom hx).1)
          fun x hx => by
            rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩; rw [torusNormalScale_torusThickMap hθ hφ hv]
            exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith [norm_nonneg v], rfl⟩).comp
          (contDiffOn_torusChordMap.continuousOn.mono fun z hz => by show ‖(euc4ToEuc2Prod z).1‖ < 2; linarith [hz.2.1])
          fun z hz => by rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hz.2.1.trans (by norm_num)) hz.2.2)).isClosed
    have hZdon_cl : IsClosed Z_don := (hThin_cl.union hForFull_cl).union hSameRes_cl
    have hAllCol_cl : IsClosed AllCol :=
      Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m => (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
    have hZM1_cl : IsClosed Z_M1 := by
      dsimp only [Z_M1]; rw [Set.iUnion_union_distrib]
      exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    have hForNS_cl : IsClosed ForNS := by
      have hsub : ∀ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := fun m _ hm => by
        have hmk : ∀ z ∈ v0ModelNeckAndSlab, (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (Qv.Q.cornerChart m).chart.imgBall := fun z hz =>
          ⟨(Qv.Q.cornerChart m).chart.scaledAffine z, by
            rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
              norm_smul, Real.norm_of_nonneg (Qv.Q.cornerChart m).chart.scale_pos.le]
            nlinarith [mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz), (Qv.Q.cornerChart m).scale_four,
              (Qv.Q.cornerChart m).chart.scale_pos], rfl⟩
        rcases hm with ⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩; exact hmk _ (Or.inl ⟨q, hq, rfl⟩); exact hmk _ (Or.inr hz)
      exact ((hFull.cornerChart_lf.subset hsub).comp_injective Subtype.val_injective).isClosed_iUnion fun m => s2b_ownNeckSlab_isClosed Qv m.1
    have hZobs_cl : IsClosed Z_obs := by
      refine IsClosed.union ?_ (extra05E_crescentUnion_isClosed Qv hLift hFull)
      refine IsClosed.union ?_ hForNS_cl
      refine IsClosed.union ?_ hZM1_cl
      refine IsClosed.union ?_ hAllCol_cl
      refine IsClosed.union ?_ (s2bLocalFillGropeUnion_isClosed S1)
      exact Qv.Q.S.isClosed_obstacleW.union (bdyV2_v6StepDKbB_isClosed Qv)
    exact (hZroom_cl.union hZdon_cl).union hZobs_cl
  have hK₀_disj_Z : Disjoint K₀ Z_cyl := by
    have hRet_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
    have hK₀_S1 : K₀ ⊆ (S1.T l).stage.toThickened.thickening := hK₀_ret.trans hRet_S1
    have hK₀_stat : K₀ ⊆ swM1Donor_staticObs Qv S1 :=
      (hK₀_S1.trans (Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) l)).trans
        (subset_union_left.trans subset_union_left)
    have hRet_Zex : ∀ k : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) :=
      hGood.h04A.hClear.1.1.2.2.2.2.1
    have hK₀_intN : Disjoint K₀ (interior (S1.B.N l))ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr (hK₀_ret.trans (S1.B.base_sub l (S1.ρ l)))
    have hK₀_Nl : Disjoint K₀ N_lᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr fun y hy => Set.mem_iInter.mpr fun i => hK₀_N i.1 i.2 hy
    have hK₀_room : Disjoint K₀ Z_room := ((hK₀_intN.union_right hK₀_Nl).union_right hK₀_top).union_right hK₀_cores
    have hK₀_thin : Disjoint K₀ AllThin := Set.disjoint_iUnion_right.mpr fun j => by
      have hst : Disjoint (swFinalThinDonor R j) (swM1Donor_staticObs Qv S1) := (hGood.h04A.hDon j).2.2.2.2.2.1
      exact hst.symm.mono_left hK₀_stat
    have hK₀_forFull : Disjoint K₀ ForFull := Set.disjoint_iUnion_right.mpr fun j =>
      (hGood.hForRet_clear_car j.1 l (Ne.symm j.2)).symm.mono_left hK₀_ret
    have hK₀_sameRes : Disjoint K₀ SameRes := Set.disjoint_iUnion_right.mpr fun j =>
      (hGood.h04A.hRet l).mono hK₀_ret (swInstC_resCollar_sub_Zres hGood j.1 (by rw [j.2]))
    have hK₀_don : Disjoint K₀ Z_don := (hK₀_thin.union_right hK₀_forFull).union_right hK₀_sameRes
    have hK₀_AllCol : Disjoint K₀ AllCol := Set.disjoint_iUnion_right.mpr fun m => by
      by_cases hml : m = l
      · subst hml; rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨⟨u, w⟩, ⟨huA, hw⟩, rfl⟩, rfl⟩ ⟨q, hqEq⟩
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_strict u huA).1.le⟩, ⟨w, hw⟩)
        by_cases hq12 : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2
        · let p' := preparedInnerHandle q hq12
          have hp'_ge : (1 / 2 : ℝ) ≤ ‖(p'.1 : Euc 2)‖ := by
            have hq_ge : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
            change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
          have hp'_ret : ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖(p'.1 : Euc 2) - (S1.C m).u j‖ := fun j => by
            have htri := norm_add_le ((p'.1 : Euc 2) - (S1.C m).u j) ((S1.C m).u j); rw [sub_add_cancel] at htri
            linarith [(S1.C m).size_half (S1.δ m) j]
          have hp'_F : (S1.B.base m).F (S1.ρ m) (handleToEuc4 p') = (Qv.Q.S.outerCollar m).collarMap q := by
            rw [Qv.Q.inner_match m q hq12]
            change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m) (handleToEuc4 p')) = _
            rw [handleToEuc4, preparedThinMap_product_eq_v3,
              thinNormalScale_eq_one (by linarith : 2 * S1.B.a m < 1) (by linarith), one_smul]
            exact (Qv.Q.S.whitney m).extMap_eq p'
          have hEqp := ((S1.B.base m).chartOK (S1.ρ m)).2.2.2.2.1
            ⟨p, fun j => ((hA_strict u huA).2 j).le, rfl⟩ ⟨p', hp'_ret, rfl⟩ (hqEq.symm.trans hp'_F.symm)
          have hu_eq : u = p'.1.1 := by
            simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEqp
          have hu_lt : ‖u‖ < 1 / 2 := (hA_le_a u huA).trans_lt ha12; rw [hu_eq] at hu_lt; linarith
        · exact ((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p (hA_strict u huA).1 ⟨q, (not_le.mp hq12).le, hqEq⟩
      · exact (S1.B.swarmRetainedBase_foreign S1.ρ l m (Ne.symm hml)).mono_left hK₀_ret
    have hK₀_W : Disjoint K₀ (stage3WhitneyObstacle P Qv.Q.S.F') := (S1.B.swarmRetainedBase_clear S1.ρ l).mono_left hK₀_ret
    have hK₀_v6 : Disjoint K₀ (v6StepDKbB Qv) := by
      have hsub : v6StepDKbB Qv ⊆ (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv).trans
          ((cdx24P2_allCapBdy_sub_outCaps oc).trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      exact (hRet_Zex l).mono hK₀_ret hsub
    have hK₀_loc : Disjoint K₀ (s2bLocalFillGropeUnion S1) := (cdx25B_retained_clear_local_carriers (S1 := S1) l).mono_left hK₀_ret
    have hK₀_M1 : Disjoint K₀ Z_M1 := Set.disjoint_iUnion_right.mpr fun m => (sep.hM1_clear_retBase m l).mono_left hK₀_ret
    have hRet_probe : ∀ k : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ k) probe.Z_probe := fun k =>
      (hRet_Zex k).mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
    have hK₀_forNS : Disjoint K₀ ForNS := Set.disjoint_iUnion_right.mpr fun m =>
      (extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRet_probe m.1 l m.2).mono_left hK₀_ret
    have hK₀_cres : Disjoint K₀ (extra05E_crescentUnion Qv) :=
      (hRet_Zex l).mono hK₀_ret (subset_union_right.trans subset_union_left)
    have hK₀_obs : Disjoint K₀ Z_obs := by
      refine Disjoint.union_right ?_ hK₀_cres
      refine Disjoint.union_right ?_ hK₀_forNS
      refine Disjoint.union_right ?_ hK₀_M1
      refine Disjoint.union_right ?_ hK₀_AllCol
      refine Disjoint.union_right ?_ hK₀_loc
      exact hK₀_W.union_right hK₀_v6
    exact (hK₀_room.union_right hK₀_don).union_right hK₀_obs
  obtain ⟨ε_post, _, hε0, hε_le, _, _, _, hInj_w, hExt⟩ :=
    swP1Wire03_strict_exterior_room (S1 := S1) l (isCompact_closedBall _ _) hA_strict hZ_cl hK₀_disj_Z (b := 1 / 4) (by norm_num)
  have hInj_ext : Set.InjOn (Qv.Q.S.whitney l).extMap
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall x₀.1 r_u ∧
        (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    let toW : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2)
    have hmem : ∀ z, (euc4ToEuc2Prod z).1 ∈ Metric.closedBall x₀.1 r_u →
        (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ → ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 →
        toW z ∈ _ ∧ (S1.B.base l).F (S1.ρ l) (toW z) = (Qv.Q.S.whitney l).extMap z := fun z hu hgt hle => by
      have hw : ‖((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2‖ = ‖(euc4ToEuc2Prod z).2‖ / (S1.ρ l).1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), div_eq_inv_mul]
      refine ⟨(hExt _ hu _ (by rw [hw]; exact (one_lt_div hρ0).mpr hgt)
        (by rw [hw]; exact (div_le_iff₀ hρ0).mpr hle)).1, ?_⟩
      dsimp only [toW]
      rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l (hA_le_a _ hu), smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul,
        euc2ProdToEuc4_euc4ToEuc2Prod]
    have hm1 := hmem z₁ hz₁.1 hz₁.2.1 hz₁.2.2; have hm2 := hmem z₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have hEqW := hInj_w hm1.1 hm2.1 (hm1.2.trans (hEq.trans hm2.2.symm))
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      simpa [toW, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hEqW
    have h2 : ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z₁).2 = ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z₂).2 := by
      simpa [toW, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hEqW
    have h2' : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := smul_right_injective (Euc 2) (inv_ne_zero hρ0.ne') h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1 h2']
  refine ⟨ε_post, hε0, by linarith, hInj_ext, fun u hu v hv_gt hv_le => ?_⟩
  let w : Euc 2 := ((S1.ρ l).1)⁻¹ • v
  have hw_norm : ‖w‖ = ‖v‖ / (S1.ρ l).1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (S1.ρ l).2.1.le), div_eq_inv_mul]
  have hF_eq : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, w)) = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) := by
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l (hA_le_a u hu)]
    congr 2; dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (S1.ρ l).2.1.ne', one_smul]
  have hnot := (hExt u hu w (by rw [hw_norm]; exact (one_lt_div (S1.ρ l).2.1).mpr hv_gt)
    (by rw [hw_norm]; exact (div_le_iff₀ (S1.ρ l).2.1).mpr hv_le)).2
  rw [hF_eq] at hnot
  set y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v))
  have hRoom : y ∉ Z_room := fun h => hnot (Or.inl (Or.inl (Or.inl h)))
  have hDon : y ∉ Z_don := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
  have hObs : y ∉ Z_obs := fun h => hnot (Or.inl (Or.inr h))
  have hS1 : y ∉ ⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening := fun h => hnot (Or.inr h)
  refine ⟨by by_contra h; exact hRoom (Or.inl (Or.inl (Or.inl h))),
    fun i hi => by
      have hyN : y ∈ N_l := by by_contra h; exact hRoom (Or.inl (Or.inl (Or.inr h)))
      exact Set.mem_iInter.mp hyN ⟨i, hi⟩,
    fun h => hRoom (Or.inl (Or.inr h)), fun h => hRoom (Or.inr h),
    fun j hj => hDon (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩))),
    fun j hne hj => hDon (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hne⟩, hj⟩))),
    fun j heq hj => hDon (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, heq⟩, hj⟩)),
    fun hnotNS x hx => ?_⟩
  rcases hx with (((hP1 | hTx) | hW) | hKbB)
  · unfold swBBPush06ParBranchP1Obs at hP1
    rcases hP1 with (((((hTm | hLoc) | hColx) | hColm) | hExD) | hCres)
    · rcases Set.mem_iUnion.mp hTm with ⟨k, hk⟩; exact hS1 (Set.mem_iUnion.mpr ⟨k.1, hk⟩)
    · exact hObs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLoc)))))
    · exact hObs (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hColx⟩)))))
    · rcases Set.mem_iUnion.mp hColm with ⟨k, hk⟩
      exact hObs (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k.1, hk⟩)))))
    · rcases Set.mem_iUnion.mp hExD with ⟨m, hm⟩
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
      rcases hm with hNS | ⟨u_c, _, hEq⟩
      · by_cases hml : m = l
        · subst hml; exact hnotNS hNS
        · exact hObs (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hNS⟩)))
      · exact hObs (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨u_c, hEq⟩⟩))))
    · exact hObs (Or.inr hCres)
  · exact hS1 (Set.mem_iUnion.mpr ⟨x.1, hTx⟩)
  · exact hObs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
  · exact hObs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hKbB))))))

/-- **Catch #2 Post-`S1` Cylinder Clearance (`swFinalInstC_cylClear_epsPost`)**:
Produces `ε_post ∈ (0, 1 / 2)` on `closedBall x₀.1 r_u` clearing `swFinalSlotObs` (modulo own
`exactNeckAndSlab Qv l`), `AllCores`, `swFinalTopAll`, all `ThinDonor`, foreign `FullDonor`, and
same-base `ReserveCollar`, while landing in `interior (S1.B.N l)` and every owning `N_br`. -/
theorem swFinalInstC_cylClear_epsPost
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) {r_u : ℝ} (ha : ‖(x₀ : Euc 2)‖ + r_u ≤ S1.B.a l)
    (hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + r_u < ‖(x₀ : Euc 2) - (S1.C l).u j‖) :
    ∃ ε_post : ℝ, 0 < ε_post ∧ ε_post < 1 / 2 ∧
      ∀ u ∈ Metric.closedBall x₀.1 r_u, ∀ v : Euc 2, (S1.ρ l).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ l).1 →
        let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v))
        y ∈ interior (S1.B.N l) ∧
        (∀ i : J_don, swInstC_base (Sel := Sel) i = l → y ∈ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
        y ∉ swFinalTopAll CA_ext CB_ext ∧ y ∉ (⋃ x : I_par, Set.range (G.C x).disc.core) ∧
        (∀ j : J_don, y ∉ swFinalThinDonor R j) ∧
        (∀ j : J_don, swInstC_base (Sel := Sel) j ≠ l → y ∉ swFinalE1FullDonor R j) ∧
        (∀ j : J_don, swInstC_base (Sel := Sel) j = l → y ∉ swGroupCReserveCollar ((R j.1).torus j.2) (r_res l)) ∧
        (y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l → ∀ x : I_par, y ∉ swFinalSlotObs sep x) := by
  obtain ⟨ε_post, hε0, hε12, _, hClr⟩ := swFinalInstC_cylClear_epsPost_and_inj hFull hGood l x₀ ha hstrict
  exact ⟨ε_post, hε0, hε12, hClr⟩

end Catch2CylClear

#print axioms Poincare4DModern.Core.swFinalInstC_cylClear_epsPost_and_inj
#print axioms Poincare4DModern.Core.swFinalInstC_cylClear_epsPost

end Poincare4DModern.Core
