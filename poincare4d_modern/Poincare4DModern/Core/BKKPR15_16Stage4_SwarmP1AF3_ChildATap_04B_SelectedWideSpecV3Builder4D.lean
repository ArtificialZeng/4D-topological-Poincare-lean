import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04B1_ReservedTapPlanSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 04B: Inhabiting `ChildATapBumpedPathSpecV3` on a Selected Wide Body
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04B_SelectedWideSpecV3Builder4D`)

Lifts `ChildATapReservedTapPlanSetup` (`04B1`) into a concrete `D : CdxUltra25SelectedWideBodyData Sel`
inhabiting our Obstruction-20/21-free zero-vertical-slab `ChildATapBumpedPathSpecV3 D.Body` (ZERO
vertical `τ`-slab in the spec, ZERO `R2BChildAEntryBundle`, ZERO Obstruction 20/21).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SelectedWideSpecV3Builder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private def childATap_04b_trOpp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (S : ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext) :
    ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition
        ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (S.V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight)
  | ⟨k, ⟨.inl j, h⟩⟩ => (S.TG ⟨k, ⟨.inl j, h⟩⟩ rfl).tr_opp
  | ⟨k, ⟨.inr j, h⟩⟩ => S.W.old.tr (s2bOppBranch ⟨k, ⟨.inr j, h⟩⟩)

private def childATap_04b_cbSpec
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (S : ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext) :
    ∀ (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), y.2.1.isRight = false →
      ChildATapCollarBounds (childATap_fixedBandOppTransition (childATap_04b_trOpp S) y)
  | ⟨k, ⟨.inl j, h⟩⟩, _ => S.cb_A ⟨k, ⟨.inl j, h⟩⟩ rfl
  | ⟨_, ⟨.inr _, _⟩⟩, hyA => Bool.noConfusion hyA

private lemma childATap_04b_cbSpec_fields
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (S : ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext)
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hyA : y.2.1.isRight = false) :
    (childATap_04b_cbSpec S y hyA).δ_H = (S.cb_A y hyA).δ_H ∧
    (childATap_04b_cbSpec S y hyA).a_min = (S.cb_A y hyA).a_min ∧
    (childATap_04b_cbSpec S y hyA).M_H = (S.cb_A y hyA).M_H := by
  rcases y with ⟨k, ⟨j | j, h⟩⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact Bool.noConfusion hyA

private lemma childATap_04b_actualQOut_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (S : ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext)
    (p : S2BPuncIdx Sel) (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hyA : y.2.1.isRight = false) (hyeq : y = (Sel.partner p.1 p.2).1)
    {z : Euc4} {σ_tiny : ℝ} (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hz1 : 29 / 32 < ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ < 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    (G.C (s2bOppBranch y)).disc.extMap
      (childATap_Q_out (childATap_04b_trOpp S y) (S.W.old.τ_star p) (S.W.old.φ_star p) (S.W.old.s_star p)
        (S.W.old.ε_s p) (S.W.old.ε_t0 p) (S.W.old.ε_t1 p) (S.GN.glued p).sgnV1 σ_tiny
        (S.c_Lam_tap y hyA) z) ∉
      ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (S.B.branch w).bodyEnv := by
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩
  · set y : Idx := ⟨ky, ⟨.inl jy, hy⟩⟩
    set T := S.TG y rfl
    set tr_fb := cdx25p1_fixedBandTransition T.tr_opp
    set cb := S.cb_A y rfl
    set rg := S.rg_A y rfl
    set cL := S.c_Lam_tap y rfl
    set q := childATap_Q_out (isB := false) tr_fb (S.W.old.τ_star p) (S.W.old.φ_star p) (S.W.old.s_star p)
      (S.W.old.ε_s p) (S.W.old.ε_t0 p) (S.W.old.ε_t1 p) (S.GN.glued p).sgnV1 σ_tiny cL z
    have hq_eq : childATap_Q_out (childATap_04b_trOpp S y) (S.W.old.τ_star p) (S.W.old.φ_star p)
        (S.W.old.s_star p) (S.W.old.ε_s p) (S.W.old.ε_t0 p) (S.W.old.ε_t1 p)
        (S.GN.glued p).sgnV1 σ_tiny cL z = q := rfl
    rw [hq_eq]
    have hTap_p : S.W.old.ε_s p + 4 * S.W.old.ε_t0 p ≤ cb.δ_H ∧
        cb.M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ cL / 64 ∧
        cb.M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ rg.δ_rad ∧
        rg.L_rad * (cb.M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p)) ≤ rg.c_rad * (cL / 32) ∧
        cb.M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) < sub25ChildAGlue_tauMin Sel y / 4 := by
      have h0 := S.hEps_tap p
      have hsub : ∀ {a b : Idx} (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p ≤ (S.cb_A a ha).δ_H ∧
           (S.cb_A a ha).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ S.c_Lam_tap a ha / 64 ∧
           (S.cb_A a ha).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ (S.rg_A a ha).δ_rad ∧
           (S.rg_A a ha).L_rad * ((S.cb_A a ha).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p)) ≤
             (S.rg_A a ha).c_rad * (S.c_Lam_tap a ha / 32) ∧
           (S.cb_A a ha).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) < sub25ChildAGlue_tauMin Sel a / 4) →
          (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p ≤ (S.cb_A b hb).δ_H ∧
           (S.cb_A b hb).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ S.c_Lam_tap b hb / 64 ∧
           (S.cb_A b hb).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) ≤ (S.rg_A b hb).δ_rad ∧
           (S.rg_A b hb).L_rad * ((S.cb_A b hb).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p)) ≤
             (S.rg_A b hb).c_rad * (S.c_Lam_tap b hb / 32) ∧
           (S.cb_A b hb).M_H * (S.W.old.ε_s p + 4 * S.W.old.ε_t0 p) < sub25ChildAGlue_tauMin Sel b / 4) := by
        rintro a _ ha hb rfl h'; exact h'
      exact hsub (hCaseA p) rfl hyeq.symm h0
    have hQb := childATap_Q_out_bounds (sgn := (S.GN.glued p).sgnV1) cb (S.W.old.hp_params p)
      (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p) hσ0 hσ1 (S.hcLam_pos y rfl) (S.hcLam_half y rfl)
      (S.hcLam_rn y rfl) hTap_p.1 hTap_p.2.1 hz1.le hz2.le hz3
    have hq_snd_lt : ‖euc4SndCLM q‖ < 15 / 16 := by
      have hws := childATap_wShrink_norm_lt_13_16 (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p)
        (S.W.old.hp_params p).hεt1_pos (by linarith [(S.W.old.hp_params p).hεt1_le, (S.W.old.hp_params p).hεs_le])
        (S.GN.glued p).sgnV1 hσ0 hσ1 ‖euc4FstCLM z‖ hz3
      have htri : ‖euc4SndCLM q‖ ≤
          ‖euc4SndCLM q - childATap_wShrink (S.W.old.τ_star p) (S.W.old.s_star p) (S.W.old.ε_t1 p)
            (S.GN.glued p).sgnV1 σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ +
          ‖childATap_wShrink (S.W.old.τ_star p) (S.W.old.s_star p) (S.W.old.ε_t1 p)
            (S.GN.glued p).sgnV1 σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ := by
        have := norm_add_le
          (euc4SndCLM q - childATap_wShrink (S.W.old.τ_star p) (S.W.old.s_star p) (S.W.old.ε_t1 p)
            (S.GN.glued p).sgnV1 σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))
          (childATap_wShrink (S.W.old.τ_star p) (S.W.old.s_star p) (S.W.old.ε_t1 p)
            (S.GN.glued p).sgnV1 σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))
        rwa [sub_add_cancel] at this
      linarith only [htri, hQb.2.2.2, hws, hTap_p.2.1, S.hcLam_half y rfl]
    have hq_fst_le : ‖euc4FstCLM q‖ ≤ S.r_hi_W y rfl := by
      have h1 := childATap_Q_out_uniform_fst_le (sgn := (S.GN.glued p).sgnV1) cb (S.W.old.hp_params p)
        (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p) hσ0 hσ1 (S.hcLam_pos y rfl) (S.hcLam_half y rfl)
        (S.hcLam_rn y rfl) hTap_p.1 hTap_p.2.1 hz1.le hz2.le hz3
      have hrm : max (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * S.W.old.ε_s p)) (1 - cL / 32) ≤ S.r_hi_W y rfl := by
        have hsub : ∀ {a b : Idx} (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
            max (1 - ((S.cb_A a ha).a_min / 2) * ((15 / 16 : ℝ) * S.W.old.ε_s p)) (1 - S.c_Lam_tap a ha / 32) ≤
              S.r_hi_W a ha →
            max (1 - ((S.cb_A b hb).a_min / 2) * ((15 / 16 : ℝ) * S.W.old.ε_s p)) (1 - S.c_Lam_tap b hb / 32) ≤
              S.r_hi_W b hb := by rintro a _ ha hb rfl h'; exact h'
        exact hsub (hCaseA p) rfl hyeq.symm (S.hrMax_le p)
      exact h1.trans hrm
    have hq_tau : |(euc4SndCLM q) 0 - 8 * S.W.old.τ_star p| < sub25ChildAGlue_tauMin Sel y := by
      have h1 := childATap_Q_out_snd0_close_8tau (sgn := (S.GN.glued p).sgnV1) cb (S.W.old.hp_params p)
        (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p) hσ0 hσ1 (S.hcLam_pos y rfl) (S.hcLam_half y rfl)
        (S.hcLam_rn y rfl) hTap_p.1 hTap_p.2.1 hz1.le hz2.le hz3
      have hεt1_lt : 8 * S.W.old.ε_t1 p < sub25ChildAGlue_tauMin Sel y / 4 := by
        have h := S.hEps_tau p; rw [← hyeq] at h
        linarith [(S.W.old.hp_params p).hεt1_le, h]
      linarith [h1, hTap_p.2.2.2.2, hεt1_lt, (sub25ChildAGlue_tauMin_bounds Sel y).1]
    have hq_ge4 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0 := by
      have hlo := S.hSlab.hτ_lower p; rw [← hyeq] at hlo
      linarith [(abs_lt.mp hq_tau).1, hlo, (sub25ChildAGlue_tauMin_bounds Sel y).1]
    have hInObs : (G.C (s2bOppBranch y)).disc.extMap q ∈ S.Z_obs :=
      S.hKSlab_sub_Zobs y rfl ⟨q, ⟨hQb.1.le, hq_fst_le, hq_snd_lt.le, hq_ge4⟩, rfl⟩
    have hNotOwn : T.tr_opp.H q ∉
        s2bShellPinched false (S.W.old.τ_star p) (S.W.old.φ_star p) (S.W.old.s_star p)
          (S.W.old.ε_s p) (S.W.old.ε_t0 p) (S.W.old.ε_t1 p) (S.GN.glued p).sgnV1 '' swarmFullThickTorus4D :=
      childATap_Q_out_fullBlend_shell_disj (isB := false) cb rg (S.W.old.hp_params p)
        (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p) hσ0 hσ1 (S.hcLam_pos y rfl) (S.hcLam_rad y rfl)
        hTap_p.1 hTap_p.2.2.1 hTap_p.2.2.2.1 hz1.le hz2 hz3
    have hNotShell : ∀ p' : S2BPuncIdx Sel, (G.C (s2bOppBranch y)).disc.extMap q ∉ S.GN.outerShell p' := by
      intro p' hOut
      have hInWide := S.GN.hOuter_sub_shell p' hOut
      have hProx := T.hTheta_prox q hQb.1 hQb.2.1.le (by linarith)
      have hClearSh : ∀ {a b : Idx}, a = b →
          ∀ (T_a : S2BCollarTransition
            ((S1.t (s2bParBranchTorusIdx a).1).torusMap (s2bParBranchTorusIdx a).2.1)
            (S.V.V_inj (s2bParBranchTorusIdx a)) (G.C (s2bOppBranch a)) true),
          q ∈ T_a.W_col → |torusThickInvV (T_a.H q) 1| ≤ 1 / 4 →
          |(torusThickInvTheta (T_a.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
            sub25ChildAGlue_tauMin Sel a / 32 →
          |(euc4SndCLM q) 0 - 8 * S.W.old.τ_star p| < sub25ChildAGlue_tauMin Sel a →
          T_a.H q ∉ s2bShellPinched false (S.W.old.τ_star p) (S.W.old.φ_star p) (S.W.old.s_star p)
            (S.W.old.ε_s p) (S.W.old.ε_t0 p) (S.W.old.ε_t1 p) (S.GN.glued p).sgnV1 '' swarmFullThickTorus4D →
          (G.C (s2bOppBranch a)).disc.extMap q ∉
            cdxUltra25_widePlanTEnd S.W.old p' (S.GN.glued p').sgnV1 '' swarmFullThickTorus4D := by
        rintro a _ rfl T_a hW hfb hθ hτs hNO
        exact sub25ChildAGlue_verticalSlab_clear_shell S.hSlab hCaseA S.hEps_tau S.hWideV
          p (S.GN.glued p).sgnV1 T_a q hW hfb hθ hq_snd_lt hτs hNO p' (S.GN.glued p').sgnV1
          (fun heq => by subst heq; rfl)
      exact hClearSh hyeq T.tr_opp hProx.1 hProx.2.1.le hProx.2.2 hq_tau hNotOwn hInWide
    exact sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell S.B S.hZobs_sub_WZ S.hBase_obs hInObs hNotShell
  · exact Bool.noConfusion hyA

private lemma childATap_04b_corridor_align
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (S : ChildATapReservedTapPlanSetup Qv hLift S1 sep G Sel hCaseA b_ext)
    (p : S2BPuncIdx Sel) (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hA : y.2.1.isRight = false) (hyeq : y = (Sel.partner p.1 p.2).1)
    {δ_t : ℝ} (hδt0 : 0 < δ_t) (hδt_lt : δ_t < (S.TG y hA).δ_t_max) :
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if y.2.1.isRight then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * S.W.old.τ_star p)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)
    ∃ r_cor_hi δ_cor : ℝ,
      1 - S.c_Lam_tap y hA / 32 ≤ r_cor_hi ∧ r_cor_hi < 1 ∧ 0 < δ_cor ∧
      Disjoint
        ((r2bChildAMOppCap sep l_y y.2.1.isRight).disc.framing '' {q : StandardHandle |
          (S.TG y hA).r_near < ‖(q.1 : Euc 2)‖ ∧ ‖(q.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (q.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D y.2.1.isRight v0_s v1_s (3 / 8) δ_t)})
        (⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (S.B.branch w).bodyEnv) := by
  dsimp only
  set T := S.TG y hA; set t_y := s2bParBranchTorusIdx y
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1; have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hv0_pos : 0 < ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) :=
    mul_pos hρ0 (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)
  have hv0_le : ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) ≤ ρ_y * (8 * S.W.old.τ_star p) := by
    have hlo := S.hSlab.hτ_lower p; rw [← hyeq] at hlo
    nlinarith [hρ0, hlo, (sub25ChildAGlue_tauMin_bounds Sel y).1]
  have hy1_b : -(8 * α_y) - ρ_y / 8 ≤ -(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p) ∧
      -(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p) ≤ -(8 * α_y) + ρ_y / 8 := by
    have h1 : |(if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)| ≤ ρ_y / 8 := by
      have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
      rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [S.hSlab.hs_tight p, hρ0]
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  obtain ⟨δ_cor, hδcor0, hDisj⟩ := sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
    (sep.M_B1 (r2bChildATargetLabel sep y)) S.B.hBody_union_cl
    hv0_pos hv0_le (by linarith) hy1_b.1 hy1_b.2 (by linarith) hδt0 hδt_lt T.hδtmax4 (S.hKC_disj_body y hA)
  refine ⟨S.r_cor_tap y hA, δ_cor, S.hrcor_ge y hA, S.hrcor_lt1 y hA, hδcor0, ?_⟩
  have hM : ∀ b : Bool, b = false →
      Disjoint
        ((r2bChildAMOppCap sep (r2bChildATargetLabel sep y) b).disc.framing ''
          {q : StandardHandle | T.r_near < ‖(q.1 : Euc 2)‖ ∧ ‖(q.1 : Euc 2)‖ ≤ S.r_cor_tap y hA ∧
            (q.2 : Euc 2) ∈ Metric.thickening δ_cor
              (r2bChildACCurve2D b (ρ_y * (8 * S.W.old.τ_star p))
                ((if b then 8 * α_y else -(8 * α_y)) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p))
                (3 / 8) δ_t)})
        (⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (S.B.branch w).bodyEnv) := by
    rintro _ rfl; exact hDisj
  exact hM _ hA

/-- **Genuine Habitability of `ChildATapBumpedPathSpecV3` on a Selected Wide Case-A Body**:
Under `cdxUltra25_selectedLimitClear Sel` and `hCaseA`, constructs `D : CdxUltra25SelectedWideBodyData Sel`
inhabiting `ChildATapBumpedPathSpecV3 D.Body` (ZERO Obstruction 20, ZERO Obstruction 21, ZERO vertical
`τ`-slab in the spec, ZERO `R2BChildAEntryBundle`). -/
theorem childATap_exists_selectedWideBody_and_bumpedPathSpecV3
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (ChildATapBumpedPathSpecV3 D.Body) := by
  obtain ⟨a_lim, ha_lim0, hA_lim⟩ := cdx25p1_selected_limit_ext_margin hGuard
  obtain ⟨S⟩ := childATap_exists_reservedTapPlanSetup Qv hLift hFull outCaps probe S1
    hClear.1 hClear.2.1 sep G Sel hCaseA a_lim ha_lim0
  have hOuter (p : S2BPuncIdx Sel) (s : Bool) :
      Disjoint (cdxUltra25_widePlanTEnd S.W.old p s '' swarmParTorusOpenDom)
        (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd S.W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hA_lim p (S.W.old.hp_params p) s (S.W.tilt p) (S.hSmall_ext p)
    have hS (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (S.W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
    have hCollar (l : Qv.Q.S.κ) : Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hS hCollar p.1.1
  have hOuter' (p : S2BPuncIdx Sel) :
      Disjoint (S.GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOuter p (S.GN.glued p).sgnV1).mono_left
      ((S.GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  have hTight : ∀ p, 0 < S.W.old.τ_star p ∧ |S.W.old.τ_star p| ≤ 1 / 32 ∧
      |S.W.old.φ_star p| ≤ 1 / 64 ∧ |S.W.old.s_star p| ≤ 1 / 64 :=
    fun p => ⟨S.hSlab.hτ_pos p, S.hSlab.hτ_tight p, S.hSlab.hφ_tight p, S.hSlab.hs_tight p⟩
  obtain ⟨Body, hEnv, f, hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuter' S.B
    (fun p => (hTight p).2.1) (fun p => (hTight p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := S.V, ρ_B := S.ρ_B, W := S.W, hTight := hTight, hOpenExt := hOuter
    GN := S.GN, hOuterExt := hOuter', B := S.B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel }
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let pOf (x : Idx) (j : Fin (D.Body.branch x).genus) : S2BPuncIdx Sel :=
    ⟨x, (S.B.branch x).puncEquiv (f x j)⟩
  have hEnvEq : (⋃ w : Idx, (D.Body.branch w).bodyEnv) = ⋃ w : Idx, (S.B.branch w).bodyEnv := by
    congr 1; funext w; exact hEnv w
  refine ⟨D, ⟨{
    hCaseA := fun x j => (hSel x j).2.2.2.1
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := S.V.V_inj, hVinj_open := S.V.hVinj_open, hMod_Vinj := S.V.hMod_Vinj
    hVinj_dom := S.V.hVinj_dom, hVinj_inj := S.V.hVinj_inj
    tr_opp := childATap_04b_trOpp S
    useWide := fun _ _ => true
    τ_star := fun x j => S.W.old.τ_star (pOf x j)
    φ_star := fun x j => S.W.old.φ_star (pOf x j)
    s_star := fun x j => S.W.old.s_star (pOf x j)
    ε_s := fun x j => S.W.old.ε_s (pOf x j)
    ε_t0 := fun x j => S.W.old.ε_t0 (pOf x j)
    ε_t1 := fun x j => S.W.old.ε_t1 (pOf x j)
    sgn := fun x j => (S.GN.glued (pOf x j)).sgnV1
    hp_params := fun x j => S.W.old.hp_params (pOf x j)
    hτ_pos := fun x j => S.hSlab.hτ_pos (pOf x j)
    hτ_tight := fun x j => S.hSlab.hτ_tight (pOf x j)
    hφ_tight := fun x j => S.hSlab.hφ_tight (pOf x j)
    hs_tight := fun x j => S.hSlab.hs_tight (pOf x j)
    hbA_bumped_shell := fun x j q => by
      have hEq := cdx25p1_selectedWide_old_longitude_eq D x j q
      have hA := (hSel x j).2.2.2.1
      dsimp only at hEq ⊢; rw [hA] at hEq
      exact hEq.trans (congrArg _
        (cdxUltra25_widePinchedA_basisA_eq (S.W.old.hp_params (pOf x j)) (S.GN.glued (pOf x j)).sgnV1 q).symm)
    r_near := fun x j => (S.TG ((D.Body.branch x).target j) (hSel x j).2.2.2.1).r_near
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 3 / 8
    δ_t_max := fun x j => (S.TG ((D.Body.branch x).target j) (hSel x j).2.2.2.1).δ_t_max
    hr_near_bounds := fun x j =>
      let T := S.TG ((D.Body.branch x).target j) (hSel x j).2.2.2.1
      ⟨T.hrn_ge, T.hrn_lt_cor.trans T.hrcor_lt1⟩
    hc_bounds := fun x j =>
      let T := S.TG ((D.Body.branch x).target j) (hSel x j).2.2.2.1
      ⟨by norm_num, by norm_num, le_rfl, T.hδtmax0, T.hδtmax4⟩
    hNear_clear_inner := fun x j => by
      dsimp only
      have hA := (hSel x j).2.2.2.1
      set T := S.TG ((D.Body.branch x).target j) hA
      have hM : ∀ b : Bool, b = false →
          (∀ m : Qv.Q.S.κ,
            Disjoint
              ((r2bChildAMOppCap sep (r2bChildATargetLabel sep ((D.Body.branch x).target j)) b).disc.framing ''
                {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
              ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
          ∃ δ_in : ℝ, 0 < δ_in ∧
            Disjoint
              ((r2bChildAMOppCap sep (r2bChildATargetLabel sep ((D.Body.branch x).target j)) b).disc.framing ''
                {p : StandardHandle | T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
              ((r2bChildAMOppCap sep (r2bChildATargetLabel sep ((D.Body.branch x).target j)) b).disc.framing ''
                {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) := by
        rintro _ rfl; exact ⟨T.hNear_MB1, T.δ_in, T.hδin0, T.hNear_self⟩
      exact hM _ hA
    hV0_lt_c0 := fun x j => by
      dsimp only
      set t_y := s2bParBranchTorusIdx ((D.Body.branch x).target j)
      have hS1_ty := hClear.1.1 t_y
      have hρ0 : 0 < S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      exact (sub25ChildAGlue_caseA_Apar_bounds (S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2)
        hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1 (S.hSlab.hτ_tight (pOf x j)) (S.hSlab.hs_tight (pOf x j))).2.2.2.2
    cb := fun x j => childATap_04b_cbSpec S ((D.Body.branch x).target j) (hSel x j).2.2.2.1
    c_Lam := fun x j => S.c_Lam_tap ((D.Body.branch x).target j) (hSel x j).2.2.2.1
    hcLam_pos := fun x j => S.hcLam_pos _ (hSel x j).2.2.2.1
    hcLam_inj := fun x j => by
      have hEq := childATap_04b_cbSpec_fields S (hSel x j).2.2.2.1
      rw [hEq.2.1, hEq.2.2]; exact S.hcLam_inj _ (hSel x j).2.2.2.1
    hcLam_rn := fun x j => S.hcLam_rn _ (hSel x j).2.2.2.1
    hCollarSmall := fun x j => by
      have hEq := childATap_04b_cbSpec_fields S (hSel x j).2.2.2.1
      rw [hEq.1, hEq.2.2]
      have h := S.hEps_tap (pOf x j)
      have hcongr : ∀ {a b : Idx} (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (S.W.old.ε_s (pOf x j) + 4 * S.W.old.ε_t0 (pOf x j) ≤ (S.cb_A a ha).δ_H ∧
           (S.cb_A a ha).M_H * (S.W.old.ε_s (pOf x j) + 4 * S.W.old.ε_t0 (pOf x j)) ≤ S.c_Lam_tap a ha / 64) →
          (S.W.old.ε_s (pOf x j) + 4 * S.W.old.ε_t0 (pOf x j) ≤ (S.cb_A b hb).δ_H ∧
           (S.cb_A b hb).M_H * (S.W.old.ε_s (pOf x j) + 4 * S.W.old.ε_t0 (pOf x j)) ≤ S.c_Lam_tap b hb / 64) := by
        rintro a _ ha hb rfl h0; exact h0
      exact hcongr (hCaseA (pOf x j)) (hSel x j).2.2.2.1 (hSel x j).2.2.1.symm ⟨h.1, h.2.1⟩
    σ_max := fun _ _ => 1
    hσmax_pos := fun _ _ => zero_lt_one
    hActualQOut_clear_body := fun x j z σ_tiny hσ0 hσ1 hz1 hz2 hz3 => by
      dsimp only; rw [hEnvEq]
      exact childATap_04b_actualQOut_clear S (pOf x j) ((D.Body.branch x).target j)
        (hSel x j).2.2.2.1 (hSel x j).2.2.1 hσ0 hσ1 hz1 hz2 hz3
    hCorridorAlign := fun x j δ_t hδt0 hδt_lt => by
      dsimp only; rw [hEnvEq]
      exact childATap_04b_corridor_align hClear.1 S (pOf x j) ((D.Body.branch x).target j)
        (hSel x j).2.2.2.1 (hSel x j).2.2.1 hδt0 hδt_lt
    hParRoom := fun x j => by
      dsimp only
      set p := pOf x j; set y := (D.Body.branch x).target j
      have hA : y.2.1.isRight = false := (hSel x j).2.2.2.1
      set t_y := s2bParBranchTorusIdx y
      set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
      set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
      have hS1_ty := hClear.1.1 t_y
      have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
      have hApar := sub25ChildAGlue_caseA_Apar_bounds sgn_y hS1_ty.1 hS1_ty.2.1 hρ0 hS1_ty.2.2.1
        (S.hSlab.hτ_tight p) (S.hSlab.hs_tight p)
      rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hApar.1, fun _ => hApar.2.1, ?_⟩
      have hδ4 : (S.TG y hA).δ_t_max ≤ 1 / 4 := (S.TG y hA).hδtmax4
      have hδ0 : 0 < (S.TG y hA).δ_t_max := (S.TG y hA).hδtmax0
      have hv1_abs : |-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)| ≤ 1 / 8 := by
        linarith [hApar.2.2.1, hS1_ty.2.1, hS1_ty.2.2.1]
      have hv1_sq : (-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        nlinarith [sq_abs (-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)), hv1_abs,
          abs_nonneg (-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p))]
      have hδ_sq : (S.TG y hA).δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have hmax : max ((-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * S.W.old.s_star p)) ^ 2)
          ((S.TG y hA).δ_t_max ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le (hv1_sq.trans (by norm_num)) hδ_sq
      nlinarith }⟩⟩

end SelectedWideSpecV3Builder

#print axioms Poincare4DModern.Core.childATap_exists_selectedWideBody_and_bumpedPathSpecV3

end Poincare4DModern.Core
