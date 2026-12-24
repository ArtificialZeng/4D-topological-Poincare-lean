/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 3 Unconditional Closer (`SwFinal_99B_Step3Uncond4D`, `CLAUDE-CMD-45`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step3Uncond4D`)

Proves `Poincare4DModern.Core.swFinal99B_step3_uncond` matching final `SwFinal_99B.hStep3`
verbatim with zero extra assumptions and zero adapter lemmas, directly plugging into
`swFinal99B_hP1A_v3_of_staticEnv_4step_DAG`.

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

/-- **Unconditional Step 3 Closer (`swFinal99B_step3_uncond`)**:
Matches `SwFinal_99B.swFinal99B_hP1A_v3_of_staticEnv_4step_DAG`'s `hStep3` verbatim with zero
additional assumptions and zero adapter lemmas. -/
theorem swFinal99B_step3_uncond :
    SwFinal99BForall08F2 fun _ sep _ Sel R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          ∀ {f bp bu ρ0 R0 ruc δc Ai}, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai →
            ∃ bq bw Ai' Ao, SwFinal99AStep3OutAndCrossPack sep Sel R CA CB Z C u δ bq bw Ai' Ao := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
    r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv
    b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut hQv
    oc probe ε S1 sep Z_res G Sel R CA CB b_clif hGood
    r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env hEnv
    C R_src u δ ε_b t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend hP1
    flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀ hP2
  let Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4 :=
    fun l => swFinalInstC01_Φ_str (x₀ l) (a_k l) (hQv.hS2B l).2.2.2.2.2.2.1
  exact swFinalInstC_step3Pack_of_99BData (Φ_str := Φ_str)
    hEx.toFull hGood hQv.hP
    (fun l => (hQv.hS2B l).2.2.2.2.1)
    (fun l j => (hQv.hS2B l).2.2.2.2.2.1 j)
    (fun l => ⟨(hQv.hClamp l).1, (hQv.hClamp l).2.1⟩)
    (fun l => (hQv.hClamp l).2.2.2.2.1)
    (fun l => (hQv.hClamp l).2.2.2.2.2.1)
    (fun l => (hQv.hClamp l).2.2.2.2.2.2)
    hQv.hcz_sep hQv.hz_near
    (fun l => hQv.hRetBase_clear l S1 (hGood.h04A.hρ l))
    hQv.hRetCyl_clear
    (fun l z => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, euc4SndCLM z))).2 = (euc4ToEuc2Prod z).2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl)
    (fun l u' v _ _ => by
      change euc2ProdToEuc4
        (euc4FstCLM (euc2ProdToEuc4 (u', v)) + (a_k l (euc4SndCLM (euc2ProdToEuc4 (u', v))) - (x₀ l).1),
          euc4SndCLM (euc2ProdToEuc4 (u', v))) = euc2ProdToEuc4 (u' + (a_k l v - (x₀ l).1), v)
      have h1 : euc4FstCLM (euc2ProdToEuc4 (u', v)) = u' := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', v))).1 = u'; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (u', v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2])
    hQv.hBuild_02D
    hEnv.hStage1Tori hEnv.hK_sub_Z hEnv.hKslot_sub_Kenv hEnv.hKslot_pw
    (fun i y hy => by
      rw [hEnv.hKslot_eq i, (hEnv.hCornerParams (cdxAstra25_partnerBase Sel i.2)).2.2.2.2.1]
      rcases hy with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr (subset_closure h2)))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4)
    (fun i y hy => by rw [hEnv.hKenv_eq i]; exact Or.inl (Or.inr hy))
    (fun l => let h := hEnv.hCornerParams l
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun i => let h := hEnv.hSlotParams i
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
    (fun l u' hu' v hv1 hv2 =>
      hEnv.hCyl_clear l u' (by rwa [(hEnv.hCornerParams l).2.2.2.2.1]) v hv1 hv2)
    hP1.hInstA.hBase_lf hP1.hBase_clear_Zout
    hP2.hInstB_raw hP2.hρ0_pos (fun i => (hP2.hρ0_le i).1) (fun i => (hP2.hρ0_le i).2)
    hP2.hR0_gt1 hP2.hR0_lt_eps hP2.hδc_pos
    hP2.hIn₀_poleRim hP2.hIn₀_cylCeiling hP2.hIn₀_disj_otherKslot hP2.hIn₀_disj_ownAbove

section Direct99CTypecheck
private theorem swFinal99B_step3_direct_99C_check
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
    (hStep1 : SwFinal99BForall08F2 fun _ _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab)
    (hStep2 : SwFinal99BForall08F2 fun S1 _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z}, SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∀ {C Rs u δ εb tp lam ct sc dv σ Φs Ab}, SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab →
          SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
          ∃ f bp bu ρ0 R0 ruc δc Ai, SwFinal99BStep2RawInPack R CA CB x₀ δ₀ εp Φ ρc Ks C u δ f bp bu ρ0 R0 ruc δc Ai) :
    Poincare4DModern.Core.hP1A_v3 :=
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG hStep0 hStep1 hStep2 swFinal99B_step3_uncond
end Direct99CTypecheck

#print axioms Poincare4DModern.Core.swFinal99B_step3_uncond

end Poincare4DModern.Core
