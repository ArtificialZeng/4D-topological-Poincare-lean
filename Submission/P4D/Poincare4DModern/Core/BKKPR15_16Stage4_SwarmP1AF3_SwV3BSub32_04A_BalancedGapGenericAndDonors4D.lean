/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04A1_StepFMoveOneNarrow4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03I_UniformOriginalCoreDonorClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Unconditional Balanced-Locus Gap, Canonical `(S1, sep, G, Sel)` & Literal `d = 1/2` Two-Bank Capped Donors (`SwV3BSub32_04A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04A_BalancedGapGenericAndDonors4D`)

Discharges `CdxSolUltra_03I`'s balanced-locus gap `hGap` **UNCONDITIONALLY at literal `d = 1 / 2`**
(ZERO `hGap` hypothesis, ZERO `d → 0` distortion, 100% compatible with `SwRSplice_02/03`, `SwPosGenus_03`,
`Sub24Prot_04D`, `SwP1Wire_02/03`, `Sub24_08D`, and `CdxSolUltra_04B`!):

1. **`swV3BSub32BalancedLocus Qv`**: closed union across all corners `l` of the balanced locus
   `{z ∈ sub24ModelNarrowClosedShellC (1 / 5120) | ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖}`.
2. **`swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond`**: upgrades `SwP1MidJ_01B`
   (supporting arbitrary `r_res l ∈ (0, 1/4]` extended angular reserve AND arbitrary `(S1.ρ k).1 ≤ ρ_user k`)
   via `SwV3BSub32_04A1` to additionally prove
   `∀ x, Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)`.
3. **`swV3BSub32_04A_exists_balancedClear_generic_and_selection`**: invokes `extra05E_exists_generic_capFamily`
   with `Z_core' x := s2bZcore sep x ∪ swV3BSub32BalancedLocus Qv` and forgets back to canonical
   `(G, Sel)` carrying **unconditional `hGap`**!
4. **`swV3BSub32_04A_twoBank_cappedDonors_clear_allCores_and_staticObs`**: applies `CdxSolUltra_03I`
   + `SwPosGenus_01` + `SwM1Donor_03` (`swM1Donor_staticObs`) at literal **`d = 1 / 2`** below ANY
   extra per-corner cutoff `cut_extra l > 0` to deliver two mutually disjoint donor banks `R` and
   both thinned top caps `(CA_ext, CB_ext)` clearing **ALL original cores `⋃ x, Set.range (G.C x).disc.core`**
   (both empty and positive!), ALL `swM1Donor_staticObs Qv S1` (Stage-1, `.localFill`, own/foreign `outerCollar`),
   ALL `v6StepDKbB Qv`, and ALL other donors `R j` (`j ≠ i`)!
5. **`swV3BSub32_04A_canonical_stage1_generic_and_donors_uncond`**: single-call unconditional canonical
   instance for `SwV3BSub32_04B` and final `Poincare4DModern.Core.hP1A_v3` closure!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private sub24_p_capA0_core_disj_parTorus sub24_p_capBdy_subset_bodyPunc
  sub24_p_capBdy_subset_v0Stage4Obs sub24_p_crescent_subset_stage1Obs
  sub24_p_exactNeckAndSlab_subset_v0Stage4Obs sub24_p_v0Stage4Obs_subset_stage1Obs
  sub24_p_torusBasisCore_mem_punctured from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private full_clear basis_sub from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D

/-! ## Section 1: Closed Balanced Locus & Parallel-Torus Avoidance -/

section BalancedLocus

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Model balanced locus `{z ∈ sub24ModelNarrowClosedShellC (1 / 5120) | ‖fst z‖ = ‖snd z‖}`. -/
def swV3BSub32ModelBalancedLocus : Set Euc4 :=
  {z : Euc4 | z ∈ sub24ModelNarrowClosedShellC (1 / 5120) ∧ ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖}

/-- Global balanced locus across all corners `l : Qv.Q.S.κ`. -/
def swV3BSub32BalancedLocus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' swV3BSub32ModelBalancedLocus

lemma swV3BSub32BalancedLocus_sub_narrow512
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    swV3BSub32BalancedLocus Qv ⊆ sub24NarrowClosedShellUnionC Qv (1 / 512) := by
  rintro _ ⟨_, ⟨l, rfl⟩, z, ⟨hz, _⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, ⟨hz.1, hz.2.trans (by norm_num)⟩, rfl⟩

lemma swV3BSub32BalancedLocus_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (swV3BSub32BalancedLocus Qv) := by
  have hCpt : IsCompact swV3BSub32ModelBalancedLocus :=
    (isCompact_sub24ModelNarrowClosedShellC (1 / 5120)).inter_right
      (isClosed_eq euc4FstCLM.continuous.norm euc4SndCLM.continuous.norm)
  have hBall : swV3BSub32ModelBalancedLocus ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1.1))
  refine (hCorner_lf.subset fun l => ?_).isClosed_iUnion fun l => ?_
  · exact (Set.image_mono hBall).trans
      ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le)
  · exact (hCpt.image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        hBall)).isClosed

lemma swV3BSub32BalancedLocus_disj_parTorus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32} :
    Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap '' swarmFullThickTorus4D)
      (swV3BSub32BalancedLocus Qv) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hBal
  rcases Set.mem_iUnion.mp hBal with ⟨m, z, ⟨hzNar, hzEqNorm⟩, hzImg⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap_eq w] at hzImg
  have hw4 : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα16 hρ0 hρ32 hw)
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hzNar.1))
  have hml : m = l := by
    by_contra hne
    exact Set.disjoint_left.mp (hCorner_pw hne)
      ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨z, hz4, rfl⟩)
      ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, hw4, hzImg.symm⟩)
  subst hml
  have hzw : z = swarmParTorusMap sgn α ρ w :=
    (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hz4 hw4 hzImg
  have hlt := (swarmParTorusMap_norm_bounds sgn hα0 hα200 hρ0 hρ8 hw).2.2.2.1
  rw [← hzw] at hlt
  linarith

end BalancedLocus

/-! ## Section 2: Enriched Step-F + `SwP1MidJ_01B` Supply with Balanced-Locus-Clear `s2bInitCap` -/

section BalancedClearStepFAndSupply

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact twin of `SwM1Donor_01A.swM1Donor_stepF_exact_with_extra` additionally certifying
`∀ x, Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)`! -/
theorem swV3BSub32_04A_stepF_exact_with_extra_and_balanced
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
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnionC Qv (1 / 512)))
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      SwM1DonorSepExtra sep ∧
      ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv) := by
  classical
  let K_par : Set M := sub24NarrowClosedShellUnionC Qv (1 / 512)
  have hKpar_cl : IsClosed K_par := sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hKpar_sub_shell : K_par ⊆ s24cParTorusShellUnion Qv := sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 512)
  have hCover : Cdx24FullTorProtected S1 K_par :=
    sub24_fullTorProtected_narrowClosedShellC Qv hLift S1 (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512)
  have hPar_ex := fun c : Sub24ParCapIdx S1 =>
    swV3BSub32_04A1_move_one_parCap_with_Kpar Qv hLift hFull outCaps S1 hClear_car C0 B
      hKpar_cl hKpar_sub_shell D E2 c
  choose C_new hCnew_col hCnew_sm hCnew_M1 hCnew_s1 hCnew_ext hCnew_v0 hCnew_cr _ hCnew_Kpar using hPar_ex
  let M_A1 (k : Qv.Q.S.κ) := E2.M_1 (k, false)
  let M_B1 (k : Qv.Q.S.κ) := E2.M_1 (k, true)
  have hMB1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B1 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (E2.hM1_collar (k, true) p hp).trans (outCaps.toF3S2.validB.hCollar k p hp)
  have hM1_avoid_stage1 : ∀ (α : Sub24BaseCapIdx Qv) (Z : Set M),
      Z ⊆ s24cStage1Obs Qv hLift S1 K_par → ∀ (u : ClosedD2),
      (sub24_baseCap0 outCaps α).disc.core u ∉ Z → (E2.M_1 α).disc.core u ∉ Z := by
    intro α Z hZ u h0 huZ
    rcases E2.hM1_mov α u with hUnch | ⟨hNoS1, -, -, -⟩
    · exact h0 (hUnch ▸ huZ)
    · exact hNoS1 (hZ huZ)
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
      · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hWhitneyCore k l) ⟨u, rfl⟩ (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hInner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ h)
    hCoreDisjPar := fun k l sgn α ρ hα0 hα hρ0 hρ => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huT
      exact hM1_avoid_stage1 (k, true) _ (hCover l sgn hα0 hα hρ0 hρ) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ) ⟨u, rfl⟩ h) huT
  }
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
      rcases α with ⟨k, b⟩; cases b
      · exact (sub24_p_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  let C_parA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) := C_new (⟨k, j.cast (C0.hG_eq k), h⟩, false)
  let C_parB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) := C_new (⟨k, j.cast (C0.hG_eq k), h⟩, true)
  let sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 := {
    hG_eq := C0.hG_eq, M_A1 := M_A1, M_B1 := M_B1, validMB1 := hValidMB1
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
      exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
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
      have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cStage1Obs Qv hLift S1 K_par :=
        fun x hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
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
      have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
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
      | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        have hLoc_sub : s24cPunctureClosedBall S1 l j ⊆ s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
          Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hx⟩⟩)
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
          exact hM1_avoid_stage1 (k, false) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl (s24c_baseCap0_sub_carrier outCaps (k, false)
              ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))))
        · exact hEx.1.mono_right ((Set.subset_iUnion (fun m =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans (Set.subset_union_right.trans Set.subset_union_left))
        · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
          exact hM1_avoid_stage1 (k, true) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl (s24c_baseCap0_sub_carrier outCaps (k, true)
              ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))))
    hM1_hit_inner := fun k m isB u v hne hEq => by cases isB <;> exact E2.hM1_hit_inner (k, _) (m, true) u v hne hEq
    hM1_hit_transv := fun k m isB u v hne hEq => by cases isB <;> exact E2.hM1_hit_transv (k, _) (m, true) u v hne hEq
    C_parA := C_parA, C_parB := C_parB
    hCpar_collar := fun k j h p hp =>
      ⟨(hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans
         ((C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans
           (congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
             (⟨k, j.cast (C0.hG_eq k), h⟩, false)))),
       (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans
         ((C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans
           (congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
             (⟨k, j.cast (C0.hG_eq k), h⟩, true))))⟩
    hCpar_small := fun k j h => ⟨hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, false), hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_disj_M1 := fun m k j h => ⟨hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, false) m, hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    hCpar_open_disj_ownStage1 := fun k j h => ⟨hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, false), hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_clear_ext := fun k j h => ⟨hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, false), hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h => ⟨hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, false), hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_crescent := fun m k j h => ⟨hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, false) m, hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    Z_fill_sep := E2.Z_fill_sep, hZfill_closed := E2.hZfill_closed, hZfill_disj := E2.hZfill_disj
    hM1_pair := fun k m isB => by cases isB <;> exact E2.hM1_pair (k, _) (m, true)
  }
  have hKpar_sub_obs : K_par ⊆ s24cStage1Obs Qv hLift S1 K_par := fun _ hx => Or.inl (Or.inl (Or.inr hx))
  have hInner_clear (α : Sub24BaseCapIdx Qv) :
      Disjoint ((E2.M_1 α).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2}) K_par := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    refine hM1_avoid_stage1 α K_par hKpar_sub_obs u fun h0 => ?_
    rcases Set.mem_iUnion.mp h0 with ⟨m, z, hz, hzEq⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps α m)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩
      (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hzEq⟩)
  have hExtra : SwM1DonorSepExtra sep := {
    hM1_inner_clear_narrow512_global := fun k => ⟨hInner_clear (k, false), hInner_clear (k, true)⟩
    hMA1_clear_parTorus := fun k l sgn α ρ hα0 hα hρ0 hρ => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huT
      exact hM1_avoid_stage1 (k, false) _ (hCover l sgn hα0 hα hρ0 hρ) u
        (fun h => Set.disjoint_left.mp (sub24_p_capA0_core_disj_parTorus outCaps k l sgn hα0 hα hρ0 hρ) ⟨u, rfl⟩ h) huT
    hMA1_dp_inner := fun l u v hne hEq => E2.hM1_hit_inner (l, false) (l, false) u v (fun h => hne (congrArg Prod.snd h)) hEq
    hMA1_self_transv := fun l u v hne hEq => E2.hM1_hit_transv (l, false) (l, false) u v (fun h => hne (congrArg Prod.snd h)) hEq
  }
  refine ⟨sep, hExtra, fun x => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ hBal
  by_cases hu : (u : Euc 2) ∈ OpenD2
  · rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact Set.disjoint_left.mp (hCnew_Kpar (⟨k, j.cast (C0.hG_eq k), h⟩, false)) ⟨u, hu, rfl⟩
        (swV3BSub32BalancedLocus_sub_narrow512 Qv hBal)
    · exact Set.disjoint_left.mp (hCnew_Kpar (⟨k, j.cast (C0.hG_eq k), h⟩, true)) ⟨u, hu, rfl⟩
        (swV3BSub32BalancedLocus_sub_narrow512 Qv hBal)
  · have hu1 : ‖(u : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
    let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · let j' := j.cast (C0.hG_eq k)
      have hCore_bdy : (sep.C_parA k j h).disc.core u = (S1.t k).torusMap j' (torusBasisAMap pa) := by
        have h1 : (sep.C_parA k j h).disc.core u = ((S1.T k).stage.toThickened.basisA j).map pa :=
          (sep.C_parA k j h).disc.agrees_boundary pa
        have hcast : j'.cast (C0.hG_eq k).symm = j := by ext; rfl
        rw [h1, ← hcast]; exact C0.hB_A k j' pa
      cases hk : S1.kind k j' with
      | localFill =>
        have h' : S1.isParTorus k j' := h
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at h'
      | parallelTorus l sgn α' ρ' hα' hρ0' hρ' hA _ =>
        have hpb := hClear_car.1 ⟨k, j', h⟩
        obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind k j' hk h
        have hα0 : 0 < α' := hα_eq ▸ hpb.1
        have hα200 : α' ≤ 1 / 200 := hα_eq ▸ hpb.2.1
        have hρ8 : ρ' ≤ α' / 8 := hρ_eq ▸ hα_eq ▸ hpb.2.2.1
        have hEq_tor : (s2bInitCap sep ⟨k, ⟨.inl j, h⟩⟩).disc.core u =
            (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').torusMap (torusBasisAMap pa) :=
          (hCore_bdy.trans (hA pa)).trans
            ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').basisA_eq pa).symm
        rw [hEq_tor] at hBal
        exact Set.disjoint_left.mp
          (swV3BSub32BalancedLocus_disj_parTorus Qv hLift hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
            l sgn hα0 hα200 hρ0' hρ8)
          ⟨torusBasisAMap pa, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (sub24_p_torusBasisCore_mem_punctured u hu1).1, rfl⟩ hBal
    · let j' := j.cast (C0.hG_eq k)
      have hCore_bdy : (sep.C_parB k j h).disc.core u = (S1.t k).torusMap j' (torusBasisBMap pa) := by
        have h1 : (sep.C_parB k j h).disc.core u = ((S1.T k).stage.toThickened.basisB j).map pa :=
          (sep.C_parB k j h).disc.agrees_boundary pa
        have hcast : j'.cast (C0.hG_eq k).symm = j := by ext; rfl
        rw [h1, ← hcast]; exact C0.hB_B k j' pa
      cases hk : S1.kind k j' with
      | localFill =>
        have h' : S1.isParTorus k j' := h
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at h'
      | parallelTorus l sgn α' ρ' hα' hρ0' hρ' _ hB =>
        have hpb := hClear_car.1 ⟨k, j', h⟩
        obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind k j' hk h
        have hα0 : 0 < α' := hα_eq ▸ hpb.1
        have hα200 : α' ≤ 1 / 200 := hα_eq ▸ hpb.2.1
        have hρ8 : ρ' ≤ α' / 8 := hρ_eq ▸ hα_eq ▸ hpb.2.2.1
        have hEq_tor : (s2bInitCap sep ⟨k, ⟨.inr j, h⟩⟩).disc.core u =
            (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').torusMap (torusBasisBMap pa) :=
          (hCore_bdy.trans (hB pa)).trans
            ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα' hρ0' hρ').basisB_eq pa).symm
        rw [hEq_tor] at hBal
        exact Set.disjoint_left.mp
          (swV3BSub32BalancedLocus_disj_parTorus Qv hLift hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
            l sgn hα0 hα200 hρ0' hρ8)
          ⟨torusBasisBMap pa, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (sub24_p_torusBasisCore_mem_punctured u hu1).2, rfl⟩ hBal

/-- **Unconditional `ρ_user`-Capped + Extended Angular-Reserve + Balanced-Locus-Clear Stage-1 Supply**:
Exact upgrade of `SwP1MidJ_01B.swP1MidJ_monotoneExtAngularSupply_with_rhoCap_uncond` also proving
`∀ x, Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)`! -/
theorem swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M),
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res) ∧
      (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨Z_res, hZcl, hZsub, hZwhit, hZcol, hZcont⟩ :=
    swP1MidJ_exists_extAngularReserveUnion Qv hLift hFull r_res hr_pos hr_le
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by cases c <;> [exact min_le_left _ _; exact le_rfl]
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun _ => min_le_right _ _
  let Z_core : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_res
  have hZextra_cl : IsClosed Z_extra :=
    ((oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union hZcl
  have hZcar_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) oc.toF3S2.clean.carrierUnion :=
    fun k => disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((hZcar_whit k).union_right (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZwhit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    ((((disjoint_iUnion_right.mpr fun m => Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
        (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZcol k))
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  have hSphUnion_cl := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  obtain ⟨bundle⟩ := sub24_exists_preS1_narrowBundle Qv hLift hEx
    oc.toF3S2.carrierUnion_closed (fun k => (hZcar_whit k).symm) sph₀ hSphUnion_cl
  let ρ_eff : Qv.Q.S.κ → ℝ := fun k => min (bundle.ρ_cap k) (ρ_user k)
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le_eff, hδ_le, hZfor_disj⟩ :=
    sub24Prot_exists_monotone_stage1_handoff_V3 η_fill Qv hLift hEx oc sph₀
      ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
      bundle.Z_for bundle.hZfor_cl bundle.hZfor_whit bundle.hZfor_col
      ρ_eff (fun k => lt_min (bundle.hρ_cap k) (hρ_user k)) bundle.δ_cap bundle.hδ_cap
  have hρ_le : ∀ k, (S1.ρ k).1 ≤ bundle.ρ_cap k := fun k => (hρ_le_eff k).trans (min_le_left _ _)
  have hρ_user_le : ∀ k, (S1.ρ k).1 ≤ ρ_user k := fun k => (hρ_le_eff k).trans (min_le_right _ _)
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width,
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le,
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a)),
    finite_fiber := F.finite_fiber }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra := Set.subset_union_right.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA
    S1 hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass012A_rawFamily_narrowShell_256 Qv hLift hEx oc probe sph₀ bundle
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2
      hSphTor hSphForRet hSphLoc hρ_le hδ_le hZfor_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all := fun l : Qv.Q.S.κ => sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) :=
    fun k j hpar => sub24_guardData_nar_disj_notCar hEx bundle S1 hρ_le hδ_le hZfor_disj k j
      (hHalfway.parTorus_not_mem_carrier k j hpar)
  obtain ⟨SC⟩ := sub24Prot_pass2B_stepC_of_pass2A Qv hLift hFull oc probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
    hHalfway sph G_all hPar_disj_Dnar C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  have hKcl : IsClosed (sub24NarrowClosedShellUnionC Qv (1 / 512)) :=
    sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hKsub : sub24NarrowClosedShellUnionC Qv (1 / 512) ⊆ s24cParTorusShellUnion Qv :=
    sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 512)
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull oc S1 C0 B hKcl SC
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull oc S1 hClear_car C0 B hKcl hKsub SD
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull oc S1 Z_slab
    hZsl_cl hZsl_disj C0 B hKcl D
  obtain ⟨sep, hExtra, hBal⟩ :=
    swV3BSub32_04A_stepF_exact_with_extra_and_balanced Qv hLift hFull oc S1 hClear_car C0 B D E2
  have hRetClear : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res := fun m =>
    (hClearV3_CL.1.1.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, Z_res, hZsub, hClearV3_CL, hHalfway, hExtra,
    hρ_user_le, hRetClear, hZcont, hBal⟩

end BalancedClearStepFAndSupply

/-! ## Section 3: Unconditional `hGap` Generic Family & Literal `d = 1/2` Two-Bank Capped Donors -/

section BalancedGapGenericAndDonors

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Unconditional Balanced-Locus-Clear Generic Cap Family `(G, Sel)`**:
Produces a canonical `G : Extra05EGenericCapFamily (s2bParBdry) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)`
and `Sel : Extra05EPunctureSelection G` satisfying `CdxSolUltra_03I`'s `hGap` unconditionally! -/
theorem swV3BSub32_04A_exists_balancedClear_generic_and_selection
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (hBalInit : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)) :
    ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (_Sel : Extra05EPunctureSelection G),
      ∀ l : Qv.Q.S.κ,
        Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed ''
          {z : Euc4 | z ∈ sub24ModelNarrowClosedShellC (1 / 5120) ∧ ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖})
          (⋃ x, Set.range (G.C x).disc.core) := by
  classical
  have hStage1_lf := extra05E_stage1_thickening_lf S1
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    ((hStage1_lf.isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hBal_cl : IsClosed (swV3BSub32BalancedLocus Qv) :=
    swV3BSub32BalancedLocus_isClosed Qv hFull.cornerChart_lf
  let Zcore' (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
    s2bZcore sep x ∪ swV3BSub32BalancedLocus Qv
  have hZcore'_cl : ∀ x, IsClosed (Zcore' x) := fun x =>
    ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (extra05E_isClosed_iUnion_MA1_exactDualCore sep)).union hBal_cl
  have hBdy_sub_Zopen : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map ⊆ s2bZopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hBdy_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map)
        (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
      cases i₁ <;> cases i₂ <;> exact hdisj
    · refine (S1.stage1_pw hk).mono ?_ ?_
      · cases i₁ with
        | inl j₁ => exact (S1.T k₁).stage.toThickened.basisA_subset j₁
        | inr j₁ => exact (S1.T k₁).stage.toThickened.basisB_subset j₁
      · cases i₂ with
        | inl j₂ => exact (S1.T k₂).stage.toThickened.basisA_subset j₂
        | inr j₂ => exact (S1.T k₂).stage.toThickened.basisB_subset j₂
  have hInit_lf : LocallyFinite fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Set.range (s2bInitCap sep x).disc.framing := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine extra05E_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill)
      P.continuous_r P.proper_r (fun x => x.1) (fun k => ?_) hStage1_lf (fun x => ?_) (fun x => ?_)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
          SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisA j).map a₀,
          ⟨a₀.1, (sep.C_parA k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisB j).map a₀,
          ⟨a₀.1, (sep.C_parB k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
  have hInit_open : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (u : Euc 2) ∈ OpenD2 → (s2bInitCap sep x).disc.core u ∉ s2bZopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩ u hu ((hT | hObs) | hCresc)
    · rcases mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = k
      · rw [hlk] at hl; exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1 ⟨u, hu, rfl⟩ hl
      · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u, rfl⟩
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
    · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u, hu, rfl⟩ hObs
    · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u, hu, rfl⟩ hm
    · rcases mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = k
      · rw [hlk] at hl; exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu, rfl⟩ hl
      · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
    · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hObs
    · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  have hInit_core' : ∀ x, Disjoint (Set.range (s2bInitCap sep x).disc.core) (Zcore' x) := fun x => by
    refine Disjoint.union_right ?_ (hBalInit x)
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).1
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).1)
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).2
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).2)
  obtain ⟨G'⟩ := extra05E_exists_generic_capFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient
    (s2bZopen Qv S1) Zcore' hZopen_cl hZcore'_cl hBdy_sub_Zopen hBdy_pw hInit_lf hInit_open hInit_core'
  let G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep) := {
    C := G'.C, r_col := G'.r_col, hr_col := G'.hr_col, sub := G'.sub, collar := G'.collar,
    open_disj := G'.open_disj, core_disj := fun x => (G'.core_disj x).mono_right subset_union_left,
    self_tr := G'.self_tr, pair_tr := G'.pair_tr, no_triple := G'.no_triple,
    self_fin := G'.self_fin, pair_fin := G'.pair_fin,
    hit_lt_rcol_self := G'.hit_lt_rcol_self, hit_lt_rcol_pair := G'.hit_lt_rcol_pair,
    lf := G'.lf, enum := G'.enum, enum_inj := G'.enum_inj }
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
  refine ⟨G, Sel, fun l => ?_⟩
  refine disjoint_iUnion_right.mpr fun x => ?_
  exact ((G'.core_disj x).mono_right
    ((Set.subset_iUnion (fun m : Qv.Q.S.κ =>
      (Qv.Q.cornerChart m).chart.scaledEmbed '' swV3BSub32ModelBalancedLocus) l).trans
      subset_union_right)).symm

/-- **Literal `d = 1/2` Two-Bank Capped Donors Clearing ALL Original Cores + ALL `swM1Donor_staticObs Qv S1`**:
Upgrades `CdxSolUltra_03I.cdxSolUltra_cap_selected_donors_off_original_cores` to additionally clear
ALL of `swM1Donor_staticObs Qv S1` (Stage-1 thickenings, `s24cLocalFillUnion S1 ⊇ s2bLocalFillGropeUnion S1`,
and ALL own/foreign `outerCollar`) and honor ANY extra per-corner cutoff `cut_extra l > 0`! -/
theorem swV3BSub32_04A_twoBank_cappedDonors_clear_allCores_and_staticObs
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hGap : ∀ l : Qv.Q.S.κ,
      Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed ''
        {z : Euc4 | z ∈ sub24ModelNarrowClosedShellC (1 / 5120) ∧ ‖euc4FstCLM z‖ = ‖euc4SndCLM z‖})
        (⋃ x, Set.range (G.C x).disc.core))
    (cut_extra : Qv.Q.S.κ → ℝ) (hcut : ∀ l, 0 < cut_extra l) :
    let J := Bool × S2BPuncIdx Sel
    let AllCores := ⋃ x, Set.range (G.C x).disc.core
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)),
      let D_thin (i : J) : Set M :=
        (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
      let TopFull (i : J) : Set M :=
        Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
      (∀ i : J, (R i.1).num.offset i.2 ≤ cut_extra (cdxAstra25_partnerBase Sel i.2)) ∧
      Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite TopFull ∧
      (∀ i : J,
        CdxUltra25TopCapGood (sep := sep) (CA_ext i) ∧
        CdxUltra25TopCapGood (sep := sep) (CB_ext i) ∧
        (CA_ext i).disc.doublePoints.Finite ∧
        (CB_ext i).disc.doublePoints.Finite ∧
        Disjoint (D_thin i) (v6StepDKbB Qv) ∧
        Disjoint (D_thin i) (swM1Donor_staticObs Qv S1) ∧
        Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) AllCores ∧
        Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint (TopFull i) (swM1Donor_staticObs Qv S1 ∪ AllCores) ∧
        (∀ j : J, j ≠ i →
          Disjoint (TopFull i) (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D))) := by
  classical
  intro J AllCores
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hCoreCl : IsClosed AllCores :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  let O : Set M := swM1Donor_staticObs Qv S1 ∪ AllCores
  have hOCl : IsClosed O := (swM1Donor_staticObs_isClosed Qv S1).union hCoreCl
  have hM (l : Qv.Q.S.κ) : Disjoint (Set.range (sep.M_A1 l).disc.core) O ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) O := by
    have hst := swM1Donor_M1_clear_staticObs sep l
    have hcore : Disjoint AllCores (Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) :=
      disjoint_iUnion_left.mpr fun x => (G.core_disj x).mono_right fun _ hm =>
        Or.inr (Set.mem_iUnion.mpr ⟨l, hm.imp_right Or.inr⟩)
    exact ⟨hst.1.union_right (hcore.symm.mono_left subset_union_left),
      hst.2.union_right (hcore.symm.mono_left subset_union_right)⟩
  obtain ⟨α_top, hαtop, build⟩ := swPosGenus_family_reservedDonor_topCaps_clear_all (sep := sep)
    hFull (c := 1 / 512) (by norm_num) hExtra.hM1_inner_clear_narrow512_global
    hExtra.hMA1_dp_inner hExtra.hMA1_self_transv hOCl hM
  choose b_gap hbgap hmiss using fun l => cdxSolUltra_fullDonors_below_closed_balanced_gap
    (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four.le hCoreCl (hGap l)
  let c_cut (l : Qv.Q.S.κ) : ℝ := min (min (α_top l) (b_gap l) / 2) (cut_extra l)
  have hc_pos (l : Qv.Q.S.κ) : 0 < c_cut l :=
    lt_min (half_pos (lt_min (hαtop l).1 (hbgap l))) (hcut l)
  obtain ⟨D, E, hD, hE, hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear c_cut hc_pos
  let R (b : Bool) : CdxAstraV3BDonorFamily Sel := if b then E else D
  let lOf (i : J) : Qv.Q.S.κ := cdxAstra25_partnerBase Sel i.2
  have hOff_le_cut (i : J) : (R i.1).num.offset i.2 ≤ c_cut (lOf i) := by
    rcases i with ⟨b, p⟩; cases b; exact hD p; exact hE p
  have hOff_lt_min (i : J) : (R i.1).num.offset i.2 < min (α_top (lOf i)) (b_gap (lOf i)) :=
    ((hOff_le_cut i).trans (min_le_left _ _)).trans_lt (half_lt_self (lt_min (hαtop _).1 (hbgap _)))
  have hBox (i : J) : ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart (lOf i)).chart.imgBall := by
    let D' := R i.1; rintro _ ⟨z, hz, rfl⟩; rw [(D'.torus i.2).torusMap_eq]
    exact (Qv.Q.cornerChart (lOf i)).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart (lOf i)).scale_four.le
      ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (D'.num.offset_bd i.2)
        (D'.num.width_pos i.2) (D'.num.width_bd i.2) hz), rfl⟩
  have hDonorMissCore (i : J) :
      Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) AllCores := by
    let D' := R i.1
    refine (hmiss (lOf i) false (D'.num.offset i.2) (D'.num.width i.2) (D'.num.offset_pos i.2)
      (D'.num.offset_le i.2) (D'.num.width_pos i.2) (D'.num.width_le i.2)
      ((hOff_lt_min i).trans_le (min_le_right _ _))).mono_left ?_
    rintro _ ⟨z, hz, rfl⟩; rw [(D'.torus i.2).torusMap_eq]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hDonorClearStatic (i : J) :
      Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) (swM1Donor_staticObs Qv S1) :=
    swM1Donor_donor_disj_staticObs hFull hClear ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).torus i.2)
      ((R i.1).properties.2.2.1 i.2)
  have hTClearO (i : J) : Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) O :=
    (hDonorClearStatic i).union_right
      ((hDonorMissCore i).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  have hPW : Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨s, p⟩ ⟨t, q⟩ hn; cases s <;> cases t
    · exact D.properties.1 (fun e => hn (congrArg (Prod.mk false) e))
    · exact hDE p q
    · exact (hDE q p).symm
    · exact E.properties.1 (fun e => hn (congrArg (Prod.mk true) e))
  have hLF : LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := fun x => by
    obtain ⟨U1, hU1, hF1⟩ := D.properties.2.1 x; obtain ⟨U2, hU2, hF2⟩ := E.properties.2.1 x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.image (Prod.mk false)).union (hF2.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b, p⟩ ⟨y, hyT, hy1, hy2⟩; cases b
    · exact Or.inl ⟨p, ⟨y, hyT, hy1⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨y, hyT, hy2⟩, rfl⟩
  have allCaps := build lOf (fun _ => false) (fun i => (R i.1).num.offset i.2)
    (fun i => (R i.1).num.width i.2) (fun _ => 1 / 2)
    (fun i => (R i.1).num.offset_pos i.2) (fun i => (hOff_lt_min i).trans_le (min_le_left _ _))
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun i => (R i.1).torus i.2) hPW hLF hTClearO
  choose C hGood hOwn hExt hFor hFin using allCaps
  have hFib (k : Qv.Q.S.κ) : {i : J | lOf i = k}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel k)).subset
      fun _ h => ⟨Set.mem_univ _, h⟩
  have hCapLF (s : Bool) : LocallyFinite (fun i : J => Set.range (C i s).disc.framing) :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η_fill)
      P.continuous_r P.proper_r lOf hFib Qv.swarm_corner_balls_lf
      (fun i => ⟨(cdxAstra25_donorBasis (R i.1) i.2 s).map extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1, (C i s).disc.agrees_boundary extra05E_baseAttPt⟩,
        hBox i (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (basis_sub (R i.1) i.2 s ⟨extra05E_baseAttPt, rfl⟩))⟩)
      (fun i => (hGood i s).1)
  have hTopLF : LocallyFinite (fun i : J => Set.range (C i false).disc.framing ∪ Set.range (C i true).disc.framing) :=
    fun x => by
      obtain ⟨U1, hU1, hF1⟩ := hCapLF false x; obtain ⟨U2, hU2, hF2⟩ := hCapLF true x
      refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
      rintro i ⟨y, hy | hy, hy1, hy2⟩
      · exact Or.inl ⟨y, hy, hy1⟩
      · exact Or.inr ⟨y, hy, hy2⟩
  refine ⟨R, fun i => C i false, fun i => C i true,
    fun i => (hOff_le_cut i).trans (min_le_right _ _), hPW, hLF, hTopLF, fun i => ?_⟩
  have hDsub : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
      ((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, torusNormalScale_mem_torus (by norm_num) (by norm_num) hz, rfl⟩
  refine ⟨hGood i false, hGood i true, hFin i false, hFin i true,
    ((R i.1).properties.2.2.2.2.1 i.2).mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy,
    (hDonorClearStatic i).mono_left hDsub, hDonorMissCore i, hOwn i false, hOwn i true,
    Disjoint.union_left (full_clear (R i.1) i.2 false _ (hTClearO i) (hExt i false))
      (full_clear (R i.1) i.2 true _ (hTClearO i) (hExt i true)),
    fun j hji => Disjoint.union_left
      (full_clear (R i.1) i.2 false _
        ((hPW hji.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
        (hFor i false j hji))
      (full_clear (R i.1) i.2 true _
        ((hPW hji.symm).mono_left (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
        (hFor i true j hji))⟩

/-- **1-Call Canonical Unconditional Stage-1 + Balanced-Clear `(G, Sel)` + Literal `d = 1/2` Two-Bank Donors**:
Provides the SINGLE canonical `(oc, probe, ε, S1, sep, Z_res, hClear, hHalfway, hExtra, G, Sel, hGap, R, CA_ext, CB_ext)`
instance directly from `Sub24ProtStage3Extra` (ZERO `∀ S1, sep, G, Sel` overhead, ZERO `hGap` assumption!). -/
theorem swV3BSub32_04A_canonical_stage1_generic_and_donors_uncond
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k)
    (cut_extra : Qv.Q.S.κ → ℝ) (hcut : ∀ l, 0 < cut_extra l) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G),
      let J := Bool × S2BPuncIdx Sel
      let AllCores := ⋃ x, Set.range (G.C x).disc.core
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res) ∧
      (∀ l : Qv.Q.S.κ,
        Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed '' swV3BSub32ModelBalancedLocus) AllCores) ∧
      ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
        (CA_ext : ∀ i : J,
          SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
        (CB_ext : ∀ i : J,
          SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)),
        let D_thin (i : J) : Set M :=
          (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
        let TopFull (i : J) : Set M :=
          Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
        (∀ i : J, (R i.1).num.offset i.2 ≤ cut_extra (cdxAstra25_partnerBase Sel i.2)) ∧
        Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
        LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
        LocallyFinite TopFull ∧
        (∀ i : J,
          CdxUltra25TopCapGood (sep := sep) (CA_ext i) ∧
          CdxUltra25TopCapGood (sep := sep) (CB_ext i) ∧
          (CA_ext i).disc.doublePoints.Finite ∧
          (CB_ext i).disc.doublePoints.Finite ∧
          Disjoint (D_thin i) (v6StepDKbB Qv) ∧
          Disjoint (D_thin i) (swM1Donor_staticObs Qv S1) ∧
          Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) AllCores ∧
          Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
          Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
          Disjoint (TopFull i) (swM1Donor_staticObs Qv S1 ∪ AllCores) ∧
          (∀ j : J, j ≠ i →
            Disjoint (TopFull i) (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D))) := by
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, hZsub, hClear, hHalf, hExtra, hρ, hRet, hCont, hBalInit⟩ :=
    swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond η_fill Qv hLift hEx
      r_res hr_pos hr_le ρ_user hρ_user
  obtain ⟨G, Sel, hGap⟩ :=
    swV3BSub32_04A_exists_balancedClear_generic_and_selection hEx.toFull sep hBalInit
  have hClearAng : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_right _ hZsub) hClear
  have hDon := swV3BSub32_04A_twoBank_cappedDonors_clear_allCores_and_staticObs
    Sel hEx.toFull hExtra hClearAng hGap cut_extra hcut
  exact ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, G, Sel,
    hZsub, hClear, hHalf, hExtra, hρ, hRet, hCont, hGap, hDon⟩

end BalancedGapGenericAndDonors

#print axioms Poincare4DModern.Core.swV3BSub32BalancedLocus_isClosed
#print axioms Poincare4DModern.Core.swV3BSub32BalancedLocus_disj_parTorus
#print axioms Poincare4DModern.Core.swV3BSub32_04A_stepF_exact_with_extra_and_balanced
#print axioms Poincare4DModern.Core.swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond
#print axioms Poincare4DModern.Core.swV3BSub32_04A_exists_balancedClear_generic_and_selection
#print axioms Poincare4DModern.Core.swV3BSub32_04A_twoBank_cappedDonors_clear_allCores_and_staticObs
#print axioms Poincare4DModern.Core.swV3BSub32_04A_canonical_stage1_generic_and_donors_uncond

end Poincare4DModern.Core
