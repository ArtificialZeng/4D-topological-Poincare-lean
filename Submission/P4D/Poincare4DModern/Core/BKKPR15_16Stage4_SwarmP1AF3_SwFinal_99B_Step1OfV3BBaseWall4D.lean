/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5D_SharedStep1BaseBundle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Bends4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Final Glue (`SwFinal_99B_Step1OfV3BBaseWall4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1OfV3BBaseWall4D`)

Connects the shared `rfl`-aligned `SwFinalStep1BaseWallSpec` (from
`SwFinal_GroupA0B5D_SharedStep1BaseBundle4D`) directly to `SwFinal_99B_Step1Bends4D` and
verbatim `SwFinal_99B.SwFinal99BStep1InstAPack` (matching `SwFinal_99B.hStep1` with zero
adapter lemmas).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step1OfV3BBaseWall

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Step 1 Assembly from Shared `SwFinalStep1BaseWallSpec` (`swFinal99B_step1_of_v3bBaseWall`)**:
Direct `rfl`-aligned bridge from `SwFinalStep1BaseWallSpec` + `SwFinal_99B_Step1Bends4D`
to verbatim `SwFinal99BStep1InstAPack` (exact `SwFinal_99B.hStep1` target). -/
theorem swFinal99B_step1_of_v3bBaseWall
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {Z_out_env : Set M}
    (hSpecEx : ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (R_src : SwFinalGroupFPosIdx Sel → ℝ) (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
      (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
      (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n : S2BPuncIdx Sel → Bool)
      (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub : S2BPuncIdx Sel → Euc4 → M),
      SwFinalStep1BaseWallSpec (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env C R_src u δ ε_p t_p lam c_tot scale dv_fac σ_n W_cross Φ_sub) :
    ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab,
      SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C Rs u δ εb tp lam ct sc dv σ Φs Ab := by
  obtain ⟨C, R_src, u, δ, ε_p, t_p, lam, c_tot, scale, dv_fac, σ_n, W_cross, Φ_sub, hSpec⟩ := hSpecEx
  obtain ⟨A_bend, hBend_in, hBend_out, hBend_pw, hBend_lf, hBend_slot, hBend_disj, hBend_geom⟩ :=
    swFinal99B_step1_allSlots_bends_of_flankDocks (sep := sep)
      hSpec.hcd hSpec.hbij hSpec.hinj hSpec.hpw hSpec.hlf hSpec.hFlankSlot
      σ_n scale dv_fac
      (fun p => (hSpec.hParams p).2.2.2.2.1) (fun p => (hSpec.hParams p).2.2.2.2.2.1)
      (fun p => (hSpec.hParams p).2.2.2.2.2.2.1) (fun p => (hSpec.hParams p).2.2.2.2.2.2.2)
  have hDock_subN (p : S2BPuncIdx Sel) : Φ_sub p '' swFinalGroupA4Usub ⊆
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)) :=
    (hSpec.hΦW p).trans ((hSpec.hW_base p).trans Set.inter_subset_left)
  have hDock_disj (p : S2BPuncIdx Sel) : Disjoint (Φ_sub p '' swFinalGroupA4Usub)
      (swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_out_env) := by
    rw [Set.disjoint_left]; intro y hy hObs
    have hBR : y ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p :=
      hSpec.hW_base p (hSpec.hΦW p hy)
    have hZ : y ∉ swFinalGroupA6ZDockFull sep G Sel R CA_ext CB_ext Z_out_env p := hBR.2
    rcases hObs with ((hT | hD) | hW) | hZout
    · exact hZ (Or.inl (Or.inl (Or.inl (Or.inl hT))))
    · exact hZ (Or.inl (Or.inl (Or.inl (Or.inr hD))))
    · exact hZ (Or.inl (Or.inl (Or.inr (Or.inr hW))))
    · exact hZ (Or.inl (Or.inl (Or.inr (Or.inl hZout))))
  exact ⟨C, R_src, u, δ, ε_p, t_p, lam, c_tot, scale, dv_fac, σ_n, Φ_sub, A_bend,
    { hInstA := hSpec.hInstA98B
      hBase_clear_Zout := hSpec.hBase_clear_Zout
      hDock_A4 :=
        ⟨hSpec.hParams, hSpec.htp, hSpec.hcd, hSpec.hbij, hSpec.hinj, hSpec.hpw, hSpec.hlf,
         hDock_subN, hDock_disj, hSpec.hFlankZero,
         fun i w hw hlo hhi hgt1 => (hSpec.hFlankSlot i w hw hlo hhi hgt1).1,
         hSpec.hMod, hSpec.hWall, hSpec.hEval⟩
      hRim_bend := fun x j q => by
        have hr := hSpec.hRim_A0B x j q
        rcases hslot : swFinalGroupF_slot Sel x j with ⟨b, p⟩
        simp only [hslot] at hr ⊢
        cases b
        · exact (hBend_in p q).2.trans (by simpa using hr.symm)
        · exact (hBend_in p q).1.trans (by simpa using hr.symm)
      hBend_outerRim := hBend_out
      hBend_geom := ⟨hBend_pw, hBend_lf, hBend_slot, hBend_disj, hBend_geom⟩
      hBase_dockStripClear := hSpec.hBase_dockStripClear }⟩

end Step1OfV3BBaseWall

section Step1Forall08F2Closer

/-- **Universal `SwFinal99B.hStep1` Closer (`swFinal99B_step1_forall08F2_of_v3bBaseWall`)**:
Lifts any provider of `SwFinalStep1BaseWallSpec` directly into the verbatim `SwFinal_99B.hStep1`
slot of `swFinal99B_hP1A_v3_of_staticEnv_4step_DAG` with zero adapter lemmas. -/
theorem swFinal99B_step1_forall08F2_of_v3bBaseWall
    (hSpecAll : SwFinal99BForall08F2 fun _ sep _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z},
        SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ W Φs,
          SwFinalStep1BaseWallSpec (sep := sep) (R := R) (CA_ext := CA) (CB_ext := CB)
            Z C Rs u δ εb tp lam ct sc dv σ W Φs) :
    SwFinal99BForall08F2 fun _ _ _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z},
        SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ Φs Ab,
          SwFinal99BStep1InstAPack R CA CB Z C Rs u δ εb tp lam ct sc dv σ Φs Ab := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
    rr ρu ce αc rp Rc ru δW df cz Lφ Lα bq0 bwb x₀ δ₀ ρg ak fc hQv
    oc probe ε S1 sep Z_res G Sel R CA CB bc hGood
    r_u εp Φ dt re ρc Ks Ke Z hEnv
  exact swFinal99B_step1_of_v3bBaseWall (hSpecAll η_fill Qv hLift hEx hQv hGood hEnv)

/-- Kernel type-check that `swFinal99B_step1_forall08F2_of_v3bBaseWall` plugs directly into
frozen `SwFinal_99B.swFinal99B_hP1A_v3_of_staticEnv_4step_DAG`'s `hStep1` slot verbatim. -/
private theorem swFinal99B_step1_direct_99C_check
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
    (hSpecAll : SwFinal99BForall08F2 fun _ sep _ _ R CA CB rr ru df bc x₀ δ₀ ρg ak fc =>
      ∀ {r_u εp Φ dt re ρc Ks Ke Z},
        SwFinal99BStep0Env R CA CB rr ru df bc x₀ δ₀ ρg ak fc r_u εp Φ dt re ρc Ks Ke Z →
        ∃ C Rs u δ εb tp lam ct sc dv σ W Φs,
          SwFinalStep1BaseWallSpec (sep := sep) (R := R) (CA_ext := CA) (CB_ext := CB)
            Z C Rs u δ εb tp lam ct sc dv σ W Φs)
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
  swFinal99B_hP1A_v3_of_staticEnv_4step_DAG hStep0
    (swFinal99B_step1_forall08F2_of_v3bBaseWall hSpecAll) hStep2 hStep3

end Step1Forall08F2Closer

#print axioms Poincare4DModern.Core.swFinal99B_step1_of_v3bBaseWall
#print axioms Poincare4DModern.Core.swFinal99B_step1_forall08F2_of_v3bBaseWall

end Poincare4DModern.Core
