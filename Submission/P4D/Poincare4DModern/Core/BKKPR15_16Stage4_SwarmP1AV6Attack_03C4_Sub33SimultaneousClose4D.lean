import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C4A_Sub33ParametricEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` Unconditional Closure (`P1AExtraSub3_3_SimultaneousPushOffAndMoveV2`)
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03C4_Sub33SimultaneousClose4D`)

Instantiates the parametric engine `v6attack_sub33_round2SeparatedCores_gen` (`03C4A`) against
`V0_01B`'s `V0Round2TubedWhitneyFamily` (using `v0Stage4Obs_noCapBdy Qv` and
`hDisc_open_slope_off_capBdy`), unconditionally proving:
- `v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond (Extra : P1AStage3ExtraPred) :
    P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra`
(covering BOTH `SwarmP1AStage3ExtraCorePred` and `SwarmP1AStage3ExtraFullPred`, independent of
`Inv2`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- **UNCONDITIONAL CLOSURE OF F3 `Sub3.3` (`v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond`)**:
Proves `P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra` unconditionally for EVERY
`Extra : P1AStage3ExtraPred` (both `ExtraCore` and `ExtraFull`). -/
theorem v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond
    (Extra : P1AStage3ExtraPred) :
    P1AExtraSub3_3_SimultaneousPushOffAndMoveV2 Extra := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift _ S1 S2_r1 D
  exact v6attack_sub33_round2SeparatedCores_gen
    (extra05_r1Cap_le_r2Whit η_fill) (fun _ => le_rfl) Qv hLift S1 S2_r1
    (subset_union_left.trans subset_union_left)
    (fun k => (Set.subset_iUnion _ k).trans subset_union_right)
    D.M_B0 D.hMB0_collar D.hMB0_small D.hMB0_outerCollar D.hMB0_whitney D.hMB0_tor D.hMB0_s2Body
    D.topCap0 D.hTop0_finDP D.hTop0_small D.hTop0_ownBranch D.hTop0_otherOwn D.hTop0_foreignBody
    D.hTop0_ownCollar D.hTop0_foreignCollar D.hTop0_clear_neckSlab
    D.topIdx D.capBIdx D.uPos D.uNeg D.vPos D.vNeg D.hCoverHits
    D.ρ_c D.hρc0 D.hρc1 D.Φ_col D.hΦ_sm D.hΦ_inj D.hΦ_bij
    D.φ_F D.φ_G D.hφG_cd D.hφG_inv D.δ_strip D.hδs0 D.hδs_lt
    D.hφF_pts D.hφG_pts D.hφF_ball D.hφG_ball D.hΦ_sheetF D.hΦ_sheetG
    D.hF_strip_clean D.hG_strip_clean
    D.disc D.hCol_lf D.hCol_bdry_pw D.hDisj_stage1 D.hDisj_s2Body D.hDisj_collar D.hDisj_whitney
    D.hDisc_open_slope_off_capBdy
    D.hDisc_fin_MB D.hDisc_fin_top D.hDisc_fin_cross D.hDisc_cross_int
    D.hDisc_transv_MB D.hDisc_transv_top D.hDisc_transv_cross
    D.hDisc_MB_no_dp_W D.hDisc_MB_no_dp_MB D.hDisc_MB_no_cross D.hDisc_MB_no_top
    D.hDisc_int_disj_Fstrip D.hDisc_int_disj_Garc_self D.hDisc_int_disj_Gstrip_ne
    D.hDisc_top_no_dp_top D.hDisc_top_no_cross D.hDisc_cross_uniq

#print axioms v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond

end Poincare4DModern.Core
