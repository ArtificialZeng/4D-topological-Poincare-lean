/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1OfV3BBaseWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5_ConcreteNeckCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Unconditional Closer (`SwFinal_99B_Step1Uncond4D`, `CLAUDE-CMD-54`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Uncond4D`)

Assembles `Step1PreSlideSeam4D` (`swFinal99B_step1_preSlideSeam_stage1Bundle`) +
`GroupA0B5_ConcreteNeckCap4D` (`swFinalInstA_v3bBaseWall_of_stage1Bundle`) +
`Step1OfV3BBaseWall4D` (`swFinal99B_step1_forall08F2_of_v3bBaseWall`) into unconditional
**`swFinal99B_step1_uncond`**, matching FINAL FROZEN `SwFinal_99B.hStep1` verbatim with zero
extra hypotheses and zero adapter lemmas, plus the direct `SwFinal_99C` kernel type-check
`swFinal99B_step1_direct_99C_check`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Unconditional Step 1 Closer (`swFinal99B_step1_uncond`)**:
Matches FINAL FROZEN `SwFinal_99B.swFinal99B_hP1A_v3_of_staticEnv_4step_DAG`'s `hStep1` slot
verbatim with zero extra hypotheses and zero adapter lemmas. -/
theorem swFinal99B_step1_uncond :
    SwFinal99BForall08F2 fun _ _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z},
        SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab,
          SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab := by
  refine swFinal99B_step1_forall08F2_of_v3bBaseWall ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
    rr ρu ce αc rp Rc ru δW df cz Lφ Lα bq0 bwb x₀ δ₀ ρg ak fc _hQv
    oc probe ε S1 sep Z_res G Sel R CA CB bc hGood
    r_u εp Φ dt re ρc Ks Ke Z hEnv
  have hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z (Set.range (G.C y).disc.core) :=
    Set.disjoint_iUnion_right.mp hEnv.hAllCores
  have hZout_parBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map) := by
    intro y; rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> exact hEnv.hParBdry ⟨k, ⟨_, h⟩⟩
  have hZout_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z :=
    fun k j => (hEnv.hStage1Tori k j).symm
  obtain ⟨R_src, a, k_exp, t_p, lam, c_tot, W_cross, Φ_sub, Φ_ch, Z_flank, D_1, τ_u, σ_n, scale_1,
    B1, hD1_away, hD1_ramp⟩ :=
    swFinal99B_step1_preSlideSeam_stage1Bundle hEx.toFull hGood.h04A
      hEnv.hClosed hZout_allCores hZout_tori
  exact swFinalInstA_v3bBaseWall_of_stage1Bundle hEx.toFull hGood.h04A
    hEx.toFull.cornerChart_imgBall_pairwise_disjoint hGood.h04A.hClear.1.1.2.2.1
    hEnv.hClosed hZout_allCores hZout_parBdry B1 hD1_away hD1_ramp

section Direct99CTypecheck

/-- Kernel type-check that `swFinal99B_step1_uncond` plugs directly into FINAL FROZEN
`SwFinal_99B.swFinal99B_hP1A_v3_of_staticEnv_4step_DAG`'s `hStep1` slot verbatim. -/
private theorem swFinal99B_step1_uncond_direct_99C_check
    (hStep0 :
      ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∃ (r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ)
          (b_q b_w_base : Qv.Q.S.κ → Bool) (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ ρ_graph : Qv.Q.S.κ → ℝ)
          (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2),
          SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
            δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut ∧
          ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
            {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
            {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
            {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
            {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
            {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ},
            SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif →
            ∃ r_u εp Φ dt re ρc Ks Ke Z,
              SwFinal99BStep0Env R CA CB r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut r_u εp Φ dt re ρc Ks Ke Z)
    (hStep2 : SwFinal99BForall08F2 fun S1 _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
          ∃ f bp bu ρ0 R0 ruc δc Ai, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai)
    (hStep3 : SwFinal99BForall08F2 fun _ sep _ Sel R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          ∀ {f bp bu ρ0 R0 ruc δc Ai}, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai →
            ∃ bq bw Ai' Ao, SwFinal99AStep3OutAndCrossPack sep Sel R CA CB Z C u δ bq bw Ai' Ao) :
    Poincare4DModern.Core.hP1A_v3 :=
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG hStep0 swFinal99B_step1_uncond hStep2 hStep3

end Direct99CTypecheck

#print axioms Poincare4DModern.Core.swFinal99B_step1_uncond

end Poincare4DModern.Core
