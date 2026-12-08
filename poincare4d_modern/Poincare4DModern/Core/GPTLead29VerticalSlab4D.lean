import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D2_SharpWidePlanAndAvoidBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D

import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

theorem gpt29_verticalSlab_clear_shell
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
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    (hSharp : R2BSharpShellBounds W.old)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (hWideV : ∀ (q : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
        (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1))
    (p : S2BPuncIdx Sel) (sgn_p : Bool)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1)
      (V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)) true)
    (q : Euc4) (hq_W : q ∈ tr.W_col)
    (hq_fb : |torusThickInvV (tr.H q) 1| ≤ 1 / 4)
    (hq_θ : |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      r2bTauMin Sel (Sel.partner p.1 p.2).1 / 32)
    (hq_snd : ‖euc4SndCLM q‖ < 15 / 16)
    (hq_slab : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p| < r2bTauMin Sel (Sel.partner p.1 p.2).1)
    (hq_notOwn : tr.H q ∉
      s2bShellPinched false (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn_p '' swarmFullThickTorus4D)
    (p' : S2BPuncIdx Sel) (sgn' : Bool) (hOwn : p' = p → sgn' = sgn_p) :
    (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)).disc.extMap q ∉
      cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D := by
  let y := (Sel.partner p.1 p.2).1
  let y' := (Sel.partner p'.1 p'.2).1
  let t_y := s2bParBranchTorusIdx y
  let t' := s2bParBranchTorusIdx y'
  rintro ⟨u, hu, hEq⟩
  have hGH : (G.C (s2bOppBranch y)).disc.extMap q = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) :=
    (tr.hGH q hq_W).symm
  rw [hGH] at hEq
  let v' : Euc4 := cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
    (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' u
  have hv'_V : v' ∈ V.V_inj t' := hWideV p' sgn' ⟨u, hu, rfl⟩
  have htr_V : tr.H q ∈ V.V_inj t_y := tr.hV_sub_inj (tr.hH_mapsTo hq_W)
  by_cases ht : t' = t_y
  · have hv'_Vy : v' ∈ V.V_inj t_y := ht ▸ hv'_V
    have hEq_tor : (S1.t t_y.1).torusMap t_y.2.1 v' = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) := by
      have hcongr : ∀ a b : SwarmV5.SwarmStage1ParPunctureIdx S1, a = b →
          (S1.t a.1).torusMap a.2.1 v' = (S1.t b.1).torusMap b.2.1 v' := fun _ _ h => by subst h; rfl
      exact (hcongr t' t_y ht).symm.trans hEq
    have hEq_z : tr.H q = v' := (V.hVinj_inj t_y hv'_Vy htr_V hEq_tor).symm
    have hInWide : tr.H q ∈
        cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ⟨u, hu, hEq_z.symm⟩
    have hInOld : tr.H q ∈
        s2bShellPinched false (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ((cdx25p1_bumped_image_mem_iff_of_fixedBand _ _ _ _ _ _ _ _ _ hq_fb).2).mp hInWide
    by_cases hp' : p' = p
    · subst hp'
      rw [hOwn rfl] at hInOld
      exact hq_notOwn hInOld
    · have hy_eq : y' = y := by
        have h1 := s2b_eq_branchOfTor_of_torusIdx (y := y') (t := t_y) ht
        have h2 := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t_y) rfl
        rw [hCaseA p'] at h1; rw [hCaseA p] at h2
        exact h1.trans h2.symm
      rw [s2bShellPinched_image_fullThick] at hInOld
      obtain ⟨w, hw, hwEq⟩ := hInOld
      have hw_open := s2b_fullThick_sub_openDom hw
      set ang' : ℝ := W.old.τ_star p' + W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1
      have hΘ_tr : torusThickInvTheta (tr.H q) = rotAngle2D ang' torusAntiE0 := by
        rw [← hwEq]
        unfold s2bShellMid
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hvb := s2b_shellMid_v_bounds (W.old.hp_params p') sgn' hw_open
        set r' := 1 + W.old.ε_s p' + W.old.ε_t0 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 0
        have hr'_pos : 0 < r' := by linarith [hvb.1]
        have hv_norm : ‖r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)‖ = r' := by
          rw [norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_rotAngle2D,
            (s2b_torusThickInv_unit hw_open.1).2, mul_one]
        have hv0 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 0| < 2 := by
          have h1 := PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (0 : Fin 2)
          rw [Real.norm_eq_abs, hv_norm] at h1; linarith [hvb.2.2.1]
        have hv1 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 1| < 2 := by
          have h1 := PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (1 : Fin 2)
          rw [Real.norm_eq_abs, hv_norm] at h1; linarith [hvb.2.2.1]
        exact (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (by rw [norm_rotAngle2D, norm_neg, (s2b_torusThickInv_unit hw_open.1).1]) hv0 hv1).1
      rw [hΘ_tr, rotAngle2D_torusAntiE0] at hq_θ
      change |(-Real.sin ang') + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < r2bTauMin Sel y / 32 at hq_θ
      rw [show -Real.sin ang' + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) =
          Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) - Real.sin ang' by ring] at hq_θ
      have ha_bd : |(1 / 8 : ℝ) * (euc4SndCLM q) 0| ≤ 1 / 4 := by
        have h0 : |(euc4SndCLM q) 0| ≤ 15 / 16 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM q) 0).trans hq_snd.le
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      have hw1_le : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| ≤ 1 := by
        have : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| = |(torusThickInvV w) 1| := by
          cases sgn' <;> simp [tgReflY2D]
        rw [this]; exact (s2b_fullThick_v_le_one hw).2
      have hb_bd : |ang'| ≤ 1 / 4 := by
        have hhp := W.old.hp_params p'
        have h1 := abs_add_le (W.old.τ_star p') (W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1)
        rw [abs_mul, abs_of_pos hhp.hεt1_pos] at h1
        have hτ' := hSharp.toTight.hτ_tight p'
        have hε1 : W.old.ε_t1 p' ≤ 1 / 1024 := by linarith [hhp.hεt1_le, hhp.hεs_le]
        nlinarith [h1, hτ', hε1, hw1_le, hhp.hεt1_pos]
      have hmvt := sub25ChildAGlue_abs_sub_le_two_abs_sin_sub ha_bd hb_bd
      have hang_lt : |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang'| < r2bTauMin Sel y / 16 := by
        linarith only [hmvt, hq_θ]
      have hεt1'_le : W.old.ε_t1 p' ≤ r2bTauMin Sel y / 16 := by
        have h := hSharp.hεt1_le16 p'
        rw [hSharp.hτ_min_eq] at h
        exact (congrArg (fun z => r2bTauMin Sel z) hy_eq) ▸ h
      have hdiff_p' : |ang' - W.old.τ_star p'| ≤ r2bTauMin Sel y / 16 := by
        have heq : ang' - W.old.τ_star p' = W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1 := by
          dsimp only [ang']; ring
        rw [heq, abs_mul, abs_of_pos (W.old.hp_params p').hεt1_pos]
        nlinarith [hw1_le, hεt1'_le, (W.old.hp_params p').hεt1_pos]
      have hdiff_p : |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p| < r2bTauMin Sel y / 8 := by
        have heq : (euc4SndCLM q) 0 - 8 * W.old.τ_star p = 8 * ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hq_slab
        linarith only [hq_slab]
      have hstar_lt : |W.old.τ_star p - W.old.τ_star p'| < r2bTauMin Sel y / 4 := by
        have h1 : |W.old.τ_star p - W.old.τ_star p'| ≤
            |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p| +
            |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang'| + |ang' - W.old.τ_star p'| := by
          have ha := abs_add_le (W.old.τ_star p - (1 / 8 : ℝ) * (euc4SndCLM q) 0)
            ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p')
          have hb := abs_add_le ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang') (ang' - W.old.τ_star p')
          rw [sub_add_sub_cancel] at ha hb
          rw [abs_sub_comm (W.old.τ_star p) ((1 / 8 : ℝ) * (euc4SndCLM q) 0)] at ha
          linarith only [ha, hb]
        linarith only [h1, hdiff_p, hang_lt, hdiff_p']
      have hsep : r2bTauMin Sel y ≤ |W.old.τ_p p - W.old.τ_p p'| := by
        have h := hSharp.hτ_sep p p' hy_eq.symm (Ne.symm hp')
        rwa [hSharp.hτ_min_eq] at h
      have hcl_p : |W.old.τ_star p - W.old.τ_p p| < r2bTauMin Sel y / 4 := by
        have h := hSharp.hτ_close p; rwa [hSharp.hτ_min_eq] at h
      have hcl_p' : |W.old.τ_star p' - W.old.τ_p p'| < r2bTauMin Sel y / 4 := by
        have h := hSharp.hτ_close p'
        rw [hSharp.hτ_min_eq] at h
        exact (congrArg (fun z => r2bTauMin Sel z) hy_eq) ▸ h
      have hstar_gt : r2bTauMin Sel y / 2 < |W.old.τ_star p - W.old.τ_star p'| := by
        have htri : |W.old.τ_p p - W.old.τ_p p'| ≤
            |W.old.τ_p p - W.old.τ_star p| + |W.old.τ_star p - W.old.τ_star p'| + |W.old.τ_star p' - W.old.τ_p p'| := by
          have ha := abs_add_le (W.old.τ_p p - W.old.τ_star p) (W.old.τ_star p - W.old.τ_p p')
          have hb := abs_add_le (W.old.τ_star p - W.old.τ_star p') (W.old.τ_star p' - W.old.τ_p p')
          rw [sub_add_sub_cancel] at ha hb; linarith only [ha, hb]
        rw [abs_sub_comm (W.old.τ_p p) (W.old.τ_star p)] at htri
        linarith only [htri, hsep, hcl_p, hcl_p']
      linarith only [hstar_lt, hstar_gt, (r2bTauMin_bounds Sel y).1]
  · have h1 : (S1.t t'.1).torusMap t'.2.1 v' ∈ V.U_tor t' := V.hVinj_Utor t' ⟨v', hv'_V, rfl⟩
    have h2 : (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) ∈ V.U_tor t_y := V.hVinj_Utor t_y ⟨tr.H q, htr_V, rfl⟩
    rw [← hEq] at h2
    exact Set.disjoint_left.mp (V.hUtor_pw ht) h1 h2

#print axioms gpt29_verticalSlab_clear_shell
end Poincare4DModern.Core
