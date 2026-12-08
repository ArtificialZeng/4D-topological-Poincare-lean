/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB2_4D

/-!
# Endgame Step 1 Slice B: Unified Stage-2 `GroupA0B4` Push & Exact `#235` Rims (`SwFinal_99B_Step1BaseCapPushB_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB_4D`)

Unified 2-Stage Step 1 engine (strictly `≤ 30 KiB`, zero `SwFinal_99B` dependency, zero `∀ Φ_all`
universal quantifier — compliant with `CLAUDE-CMD-45` §4 Rulings A/B):
- **`swFinal99B_step1_stage2_groupA0B4_push_allPosBranches`**: takes Stage-1 `D_1` (`‖u_loc‖ ≤ 3/80`
  at `z₂₀ = 5/4`) and arbitrary R1-D parameters `(u₁_star, R_s, ε_y)`, applies `SwFinal_GroupA0B4`
  via `s1bp_stage2_corePush` on small balls `a_2 := k_exp * (3/80)`, exporting `D, h_y, Φ_push, scale,
  dv_fac (= 1/512)`, `SwFinalGroupA3CollarFields`, `hD_inj`, `hD_col_fib`, exact `#235` `s = 1` rims
  and `P_keep` collar `17/16 ≤ ‖snd4 w‖` in original `Φ_sub` coords, plus exact `GroupA0B4` wall-box
  evaluation for R1-D (`GroupA0B5` + `GroupA0C`).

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

section Stage2GroupA0B4Push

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

/-- **Master Stage-2 `GroupA0B4` Push (`swFinal99B_step1_stage2_groupA0B4_push_allPosBranches`)**:
Applies `SwFinal_GroupA0B4` to Stage-1 `D_1` on small balls `a_2 := k_exp * (3/80)` across ALL positive
branches (shared verbatim by `Step1OfV3BBaseWall4D` and `GroupA0B5`), with zero `∀ Φ_all` quantifier. -/
theorem swFinal99B_step1_stage2_groupA0B4_push_allPosBranches
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub))
    (hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦch_eq_flank : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → Φ_ch p w = Φ_sub p w)
    (hBdy_ch : ∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_ch p w ∈ Set.range (extra05E_sub25_parBdry p.1).map → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1)
    (u₁_star R_s ε_y : S2BPuncIdx Sel → ℝ)
    (hu_lo : ∀ p, 1 / 256 < u₁_star p) (hu_hi : ∀ p, u₁_star p < 3 / 256)
    (hRs0 : ∀ p, 0 < R_s p) (hRs_hi : ∀ p, R_s p < 1 / 256)
    (hε0 : ∀ p, 0 < ε_y p) (hε1 : ∀ p, ε_y p ≤ 1)
    (hlo_in : ∀ p, 1 / 256 < u₁_star p - ε_y p * R_s p) (hhi_in : ∀ p, u₁_star p + ε_y p * R_s p < 3 / 256)
    (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (τ_u σ_n : S2BPuncIdx Sel → Bool) (scale_1 : S2BPuncIdx Sel → ℝ)
    (hk_bd : ∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2)
    (hscale1_bd : ∀ p, 0 < scale_1 p ∧ scale_1 p ≤ 1 / 8192)
    (hD1_fr_col : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h)
    (hD1_germ : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let s_u : ℝ := if τ_u p then -1 else 1
      let s_sig : ℝ := if σ_n p then 1 else -1
      (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
        Φ_ch p (WithLp.toLp 2 ![scale_1 p * v.1 0,
          swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
          5 / 4 - s_sig * ((1 / 512 : ℝ) * scale_1 p) * v.1 1, u_loc 1]))
    (hD1_inj_out : ∀ x, Set.InjOn (D_1 x).disc.core
      {u' : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
        k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖})
    (hD1_away_disj_push : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      (∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 0| < 1 / 8 → |w 2| < 43 / 32 →
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) →
        (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
        (D_1 x).disc.core u' ≠ Φ_ch p w) :
    ∃ (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (h_y : S2BPuncIdx Sel → ℝ → ℝ) (Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (scale dv_fac : S2BPuncIdx Sel → ℝ),
      let u := swFinalGroupA3_germCenter Sel k_exp
      let δ := swFinalGroupA3_germRadius Sel k_exp
      let ε_p := swFinalGroupA3_eps Sel
      (∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192 ∧ dv_fac p = 1 / 512) ∧
      SwFinalGroupA3CollarFields Sel R_src u δ ε_p ∧
      (∀ x, Set.InjOn (D x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∃ v' : ClosedD2, (D x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      (∀ x (u' : ClosedD2), (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D x).disc.core u' = (D_1 x).disc.core u') ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ < 3 / 80 →
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let s_u : ℝ := if τ_u p then -1 else 1
        let s_sig : ℝ := if σ_n p then 1 else -1
        (D x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
          Φ_push p (Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0,
            swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
            5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1]))) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        let sl := swFinalGroupF_slot Sel x j
        let s_sig : ℝ := if σ_n sl.2 then 1 else -1
        let δ_r : ℝ := dv_fac sl.2 * (scale sl.2 / 9)
        (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          Φ_sub sl.2 (euc2ProdToEuc4
            (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
              if xor sl.1 (τ_u sl.2) then 1 / 2 + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1],
             (17 / 16 : ℝ) • tgReflX2D sl.1 q.1.1.1))) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
        p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
        δ x j ≤ ‖p_h.1.1 - u x j‖ →
        let sl := swFinalGroupF_slot Sel x j
        ∃ w ∈ swFinalGroupA4Usub, (D x).disc.framing p_h = Φ_sub sl.2 w ∧
          3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          (‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j → ‖euc4SndCLM w‖ = (1 + 1 / 512) * (17 / 16))) ∧
      (∀ p,
        let c₁ := swFinalGroupA4CenterZ1 Sel p
        let ρ_s : ℝ := 1 / 4096
        let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
        let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
        ContDiff ℝ ∞ (h_y p) ∧ (∀ y, h_y p (-y) = -h_y p y) ∧
        (∀ y, (|y| ≤ 1 / 256 ∨ 3 / 256 ≤ |y|) → h_y p y = y) ∧
        (∀ y ∈ Icc (1 / 128 - R_s p) (1 / 128 + R_s p), h_y p y = u₁_star p + ε_y p * (y - 1 / 128)) ∧
        (∀ y ∈ Ioo (1 / 256) (3 / 256), h_y p y ∈ Ioo (1 / 256) (3 / 256)) ∧
        (∀ (s₁ z₂ : ℝ) (u_loc : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u_loc‖ →
          WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1] ∈ swFinalGroupA4Usub →
          Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) =
            Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) ∧
        (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → ‖u_loc‖ ≤ 1 / 64 →
          (17 / 16) * ρ_s ≤ ‖u_loc - cP‖ → (17 / 16) * ρ_s ≤ ‖u_loc - cM‖ →
          ∃ w ∈ swFinalGroupA4Usub, Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) = Φ_ch p w ∧
            w 0 = s₁ ∧
            ((17 / 16) * ρ_s < ‖u_loc - cP‖ → (17 / 16) * ρ_s < ‖u_loc - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
            (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧ ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) ∧
            ((3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) ∨
              (|u_loc 0| < 9 * ρ_s * (3 / 8) ∧ |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) ∧
                swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Ioo (147 / 128) (148 / 128) ∧
                w = WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
                  h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))] ∧
                1 / 2 < |w 3| ∧ |w 3| ≤ w 2))) ∧
        (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → |u_loc 0| ≤ 9 * ρ_s * (5 / 8) →
          |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) →
          swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Icc (147 / 128) (149 / 128) →
          |h_y p (u_loc 1)| ≤ (5 / 4) * swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1))) →
          Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) =
            Φ_ch p (WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
              h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))]))) := by
  classical
  have hc1_38 (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hPushEx (p : S2BPuncIdx Sel) :=
    swFinalGroupA0B4_cartesian_slowDrop_torPush (Φ_ch p) (hc1_38 p) (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
      (hu_lo p) (hu_hi p) (hRs0 p) (hRs_hi p) (hε0 p) (hε1 p) (hlo_in p) (hhi_in p)
  choose h_y Φ_push hhy_cd hhy_odd hhy_id hhy_mid hhy_Ioo _ hPush_out hPush_maps
    hPush_idHi hPush_pos hPush_neg hPush_kept hPush_box using hPushEx
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let ε_p := swFinalGroupA3_eps Sel
  have hColRes := swFinalGroupA3_multiGlue05_germScaled_collarFields Sel
    (fun x => (hR x).1) (fun x => (hR x).2.2) ha0 ha_R ha_sep (fun x i => (hk_bd x i).1)
    (fun x i => by nlinarith [(hk_bd x i).1, (hk_bd x i).2.2])
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    s1bp_stage2_corePush h04A hR ha0 ha_R ha_sep hΦch_cd hΦch_inj hΦch_pw hΦch_cleanK hBdy_ch
      hPush_out hPush_maps hPush_idHi hPush_pos hPush_neg
      (fun p s₁ ul hs1 hul hP hM =>
        let ⟨w, hwU, hwE, hw0, _, hw17, hwSig, _⟩ := hPush_kept p s₁ ul hs1 hul hP hM
        ⟨w, hwU, hwE, hw0, hw17, hwSig⟩)
      hk_bd hD1_fr_col hD1_germ hD1_inj_out
      (fun x i u' hE hOut w hwU hw0_eq hw0 hw2 hw17 hwSig hnotHi _ =>
        hD1_away_disj_push x i u' hE hOut w hwU hw0_eq hw0 hw2 hw17 hwSig hnotHi) x
  choose D ρ_2 hρ2 hD_fr_in hD_core_out hD_col_fib hD_inj using hOne
  let scale (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    ρ_2 x ((swFinalGroupF_puncEquiv Sel x).symm p.2) * scale_1 p
  have hscale_bd (p : S2BPuncIdx Sel) : 0 < scale p ∧ scale p ≤ 1 / 8192 := by
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let i := (swFinalGroupF_puncEquiv Sel x).symm p.2
    exact ⟨mul_pos (hρ2 x i).1 (hscale1_bd p).1,
      (mul_le_of_le_one_left (hscale1_bd p).1.le (hρ2 x i).2).trans (hscale1_bd p).2⟩
  have hGerm (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x))
      (u_loc : Euc 2) (v : ClosedD2) (hu_loc : ‖u_loc‖ < 3 / 80) :
      let p : S2BPuncIdx Sel := pOf x i; let s_u : ℝ := if τ_u p then -1 else 1; let s_sig : ℝ := if σ_n p then 1 else -1
      (D x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
        Φ_push p (Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0,
          swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0, 5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])) := by
    intro p s_u s_sig; have hk0 : 0 < k_exp x i := (hk_bd x i).1
    have hu_in : (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; have htri := norm_add_le (swFinalGroupF_puncEquiv Sel x i).1.1 (k_exp x i • u_loc)
      rw [norm_smul, Real.norm_of_nonneg hk0.le] at htri; nlinarith [ha_R x i, (hR x).2.2, (hk_bd x i).2.2, ha0 x i, hu_loc, hk0]
    let pH : StandardHandle := (⟨(swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, hu_in⟩, v)
    have hdist : ‖pH.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) := by
      dsimp only [pH]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le]; exact mul_lt_mul_of_pos_left hu_loc hk0
    change (D x).disc.extMap (handleToEuc4 pH) = _; rw [(D x).disc.extMap_eq, hD_fr_in x i pH hdist]
    have hv_in : ρ_2 x i • v.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ2 x i).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ2 x i).2).trans (mem_closedBall_zero_iff.mp v.2)
    have hg := hD1_germ x i u_loc ⟨ρ_2 x i • v.1, hv_in⟩ hu_loc.le
    change Φ_push p ((D_1 x).disc.extMap (euc2ProdToEuc4 (_, ρ_2 x i • v.1))) = _
    rw [hg]; congr 2; ext k; fin_cases k
    · change scale_1 p * (ρ_2 x i * v.1 0) = scale p * v.1 0
      have hsc : scale p = ρ_2 x i * scale_1 p := by dsimp only [scale, p, pOf]; simp
      rw [hsc]; ring
    · rfl
    · change 5 / 4 - s_sig * ((1 / 512 : ℝ) * scale_1 p) * (ρ_2 x i * v.1 1) =
        5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1
      have hsc : scale p = ρ_2 x i * scale_1 p := by dsimp only [scale, p, pOf]; simp
      rw [hsc]; ring
    · rfl
  have hsdv_bd (p : S2BPuncIdx Sel) (v : ClosedD2) :
      let s_sig : ℝ := if σ_n p then 1 else -1
      |scale p * v.1 0| ≤ 1 / 16 ∧ |-(s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1)| ≤ 1 / 8192 := by
    intro s_sig
    have h0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
    have h1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
    have habs : |s_sig| = 1 := by dsimp only [s_sig]; split_ifs <;> norm_num
    refine ⟨by rw [abs_mul, abs_of_pos (hscale_bd p).1]; nlinarith [(hscale_bd p).2, abs_nonneg (v.1 0)], ?_⟩
    rw [abs_neg, abs_mul, abs_mul, habs, one_mul, abs_of_pos (mul_pos (by norm_num) (hscale_bd p).1)]
    nlinarith [(hscale_bd p).1, (hscale_bd p).2, abs_nonneg (v.1 1)]
  refine ⟨D, h_y, Φ_push, scale, fun _ => 1 / 512,
    fun p => ⟨(hscale_bd p).1, (hscale_bd p).2, rfl⟩, hColRes.1, hD_inj, hD_col_fib, hD_core_out, hGerm, ?_, ?_,
    fun p => ⟨hhy_cd p, hhy_odd p, hhy_id p, hhy_mid p, hhy_Ioo p, hPush_idHi p, hPush_kept p, hPush_box p⟩⟩
  · intro x j q
    let i := swFinalGroupF_parent Sel x j; let isPos := swFinalGroupF_isPos Sel x j; let p := pOf x i
    let u_loc : Euc 2 := swFinalGroupA3_flankOffset isPos + ((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu_loc_lt : ‖u_loc‖ < 3 / 80 := by
      have htri : ‖u_loc‖ ≤ ‖swFinalGroupA3_flankOffset isPos‖ + ‖((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1‖ := norm_add_le _ _
      rw [s1bp_flankOffset_norm, norm_smul, Real.norm_of_nonneg (by positivity), hu1, mul_one] at htri; linarith
    have hpt_eq : u x j + δ x j • q.1.1.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc := by
      dsimp only [u, δ, swFinalGroupA3_germCenter, swFinalGroupA3_germRadius, u_loc, i, isPos]; rw [smul_add, smul_smul, add_assoc]
    rw [hpt_eq, hGerm x i u_loc q.1.2 hu_loc_lt]
    let s_u : ℝ := if τ_u p then -1 else 1
    let s_sig : ℝ := if σ_n p then 1 else -1; let dv : ℝ := -(s_sig * ((1 / 512 : ℝ) * scale p) * q.1.2.1 1)
    let u_ch : Euc 2 := WithLp.toLp 2 ![s_u * u_loc 0, u_loc 1]
    obtain ⟨hs1_le, hdv_le⟩ := hsdv_bd p q.1.2
    rw [show 5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * q.1.2.1 1 = 5 / 4 + dv by dsimp only [dv]; ring,
      show swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0 = swFinalGroupA4CenterZ1 Sel p + u_ch 0 by rfl,
      show u_loc 1 = u_ch 1 by rfl]
    let b_eff : Bool := xor (swFinalGroupF_isPos Sel x j) (τ_u p)
    let rimTgt : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![scale p * q.1.2.1 0,
      if b_eff then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale p / 9)) * q.1.2.1 1
      else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale p / 9)) * q.1.2.1 1],
      (17 / 16 : ℝ) • tgReflX2D (swFinalGroupF_isPos Sel x j) q.1.1.1)
    let rimTgtB : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![scale p * q.1.2.1 0,
      if b_eff then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale p / 9)) * q.1.2.1 1
      else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale p / 9)) * q.1.2.1 1],
      (17 / 16 : ℝ) • tgReflX2D b_eff q.1.1.1)
    have hrf := s1bp_stage2_rimTgt_flank (isPos := b_eff) hs1_le hdv_le
    have hrf_u : rimTgt ∈ swFinalGroupA4Usub ∧ 3 / 8 ≤ |rimTgt 1| ∧ |rimTgt 1| ≤ 5 / 8 := by
      have hsnd : ‖euc4SndCLM rimTgt‖ = ‖euc4SndCLM rimTgtB‖ := by
        have hsq : ‖euc4SndCLM rimTgt‖ ^ 2 = ‖euc4SndCLM rimTgtB‖ ^ 2 := by
          rw [s1bp_snd_norm_sq, s1bp_snd_norm_sq]
          cases swFinalGroupF_isPos Sel x j <;> cases b_eff <;> simp [rimTgt, rimTgtB, euc2ProdToEuc4, tgReflX2D]
        nlinarith [norm_nonneg (euc4SndCLM rimTgt), norm_nonneg (euc4SndCLM rimTgtB)]
      exact ⟨⟨hrf.1.1, hrf.1.2.1, hsnd ▸ hrf.1.2.2⟩, hrf.2.1, hrf.2.2⟩
    change _ = Φ_sub p rimTgt; rw [← hΦch_eq_flank p rimTgt hrf_u.1 hrf_u.2.1 hrf_u.2.2]
    have hdist_eff : ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) := by
      have hsq : ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ ^ 2 = ‖((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        cases hτ : τ_u p <;> cases his : swFinalGroupF_isPos Sel x j <;>
          simp [u_ch, s_u, u_loc, isPos, b_eff, swFinalGroupA3_flankOffset, hτ, his, Real.norm_eq_abs]
      have hn : ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ = (17 / 16 : ℝ) * (1 / 4096) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hu1, mul_one] at hsq
        nlinarith [norm_nonneg (u_ch - swFinalGroupA3_flankOffset b_eff)]
      linarith
    cases hτ : τ_u p <;> cases his : swFinalGroupF_isPos Sel x j
    · rw [hPush_neg p u_ch (scale p * q.1.2.1 0) dv (by simpa [b_eff, hτ, his, swFinalGroupA3_flankOffset] using hdist_eff) hs1_le hdv_le]
      congr 1; ext k; fin_cases k
      · rfl
      · simp [rimTgt, b_eff, hτ, his, dv, euc2ProdToEuc4]; ring
      · simp [u_ch, s_u, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, hτ, his]; ring
      · simp [u_ch, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, his]; ring
    · rw [hPush_pos p u_ch (scale p * q.1.2.1 0) dv (by simpa [b_eff, hτ, his, swFinalGroupA3_flankOffset] using hdist_eff) hs1_le hdv_le]
      congr 1; ext k; fin_cases k
      · rfl
      · simp [rimTgt, b_eff, hτ, his, dv, euc2ProdToEuc4]; ring
      · simp [u_ch, s_u, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, hτ, his]; ring
      · simp [u_ch, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, his]; ring
    · rw [hPush_pos p u_ch (scale p * q.1.2.1 0) dv (by simpa [b_eff, hτ, his, swFinalGroupA3_flankOffset] using hdist_eff) hs1_le hdv_le]
      congr 1; ext k; fin_cases k
      · rfl
      · simp [rimTgt, b_eff, hτ, his, dv, euc2ProdToEuc4]; ring
      · simp [u_ch, s_u, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, hτ, his]; ring
      · simp [u_ch, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, his]; ring
    · rw [hPush_neg p u_ch (scale p * q.1.2.1 0) dv (by simpa [b_eff, hτ, his, swFinalGroupA3_flankOffset] using hdist_eff) hs1_le hdv_le]
      congr 1; ext k; fin_cases k
      · rfl
      · simp [rimTgt, b_eff, hτ, his, dv, euc2ProdToEuc4]; ring
      · simp [u_ch, s_u, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, hτ, his]; ring
      · simp [u_ch, u_loc, isPos, swFinalGroupA3_flankOffset, rimTgt, euc2ProdToEuc4, tgReflX2D, his]; ring
  · intro x j p_h hp_in hp_ge
    let i := swFinalGroupF_parent Sel x j; let isPos := swFinalGroupF_isPos Sel x j; let p := pOf x i
    have hk0 : 0 < k_exp x i := (hk_bd x i).1
    let u_loc : Euc 2 := (k_exp x i)⁻¹ • (p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)
    have hp_eq : p_h.1.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc := by
      dsimp only [u_loc]; rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
    have hndiff : ‖u_loc - swFinalGroupA3_flankOffset isPos‖ = (k_exp x i)⁻¹ * ‖p_h.1.1 - u x j‖ := by
      have hdiff : u_loc - swFinalGroupA3_flankOffset isPos = (k_exp x i)⁻¹ • (p_h.1.1 - u x j) := by
        dsimp only [u_loc, u, swFinalGroupA3_germCenter, i, isPos]; rw [sub_add_eq_sub_sub]
        rw [smul_sub (k_exp x i)⁻¹ (p_h.1.1 - _) (k_exp x i • swFinalGroupA3_flankOffset _), inv_smul_smul₀ hk0.ne']
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le)]
    have hhi_u : ‖u_loc - swFinalGroupA3_flankOffset isPos‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) := by
      rw [hndiff, inv_mul_le_iff₀ hk0]
      have h1 : ‖p_h.1.1 - u x j‖ ≤ (1 + 1 / 512) * (k_exp x i * ((17 / 16 : ℝ) * (1 / 4096))) := by
        simpa [Metric.mem_closedBall, dist_eq_norm, ε_p, δ, swFinalGroupA3_eps, swFinalGroupA3_germRadius, i] using hp_in
      linarith
    have hlo_u : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - swFinalGroupA3_flankOffset isPos‖ := by
      rw [hndiff, le_inv_mul_iff₀ hk0]
      have h1 : k_exp x i * ((17 / 16 : ℝ) * (1 / 4096)) ≤ ‖p_h.1.1 - u x j‖ := by
        simpa [δ, swFinalGroupA3_germRadius, i] using hp_ge
      linarith
    have hu_loc_lt : ‖u_loc‖ < 3 / 80 := by
      have htri := norm_add_le (u_loc - swFinalGroupA3_flankOffset isPos) (swFinalGroupA3_flankOffset isPos)
      rw [sub_add_cancel, s1bp_flankOffset_norm] at htri; linarith
    rw [show (D x).disc.framing p_h = (D x).disc.extMap (euc2ProdToEuc4
        ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, p_h.2.1)) by
      rw [← hp_eq, ← (D x).disc.extMap_eq]; rfl, hGerm x i u_loc p_h.2 hu_loc_lt]
    let s_u : ℝ := if τ_u p then -1 else 1
    let s_sig : ℝ := if σ_n p then 1 else -1; let dv : ℝ := -(s_sig * ((1 / 512 : ℝ) * scale p) * p_h.2.1 1)
    let u_ch : Euc 2 := WithLp.toLp 2 ![s_u * u_loc 0, u_loc 1]
    obtain ⟨hs1_le, hdv_le⟩ := hsdv_bd p p_h.2
    rw [show 5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * p_h.2.1 1 = 5 / 4 + dv by dsimp only [dv]; ring,
      show swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0 = swFinalGroupA4CenterZ1 Sel p + u_ch 0 by rfl,
      show u_loc 1 = u_ch 1 by rfl]
    let b_eff : Bool := xor isPos (τ_u p)
    have hch_eq : ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ = ‖u_loc - swFinalGroupA3_flankOffset isPos‖ := by
      have hsq : ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ ^ 2 = ‖u_loc - swFinalGroupA3_flankOffset isPos‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        cases hτ : τ_u p <;> cases his : isPos <;> simp [u_ch, s_u, b_eff, swFinalGroupA3_flankOffset, hτ, his, Real.norm_eq_abs] <;> ring
      nlinarith [norm_nonneg (u_ch - swFinalGroupA3_flankOffset b_eff), norm_nonneg (u_loc - swFinalGroupA3_flankOffset isPos)]
    have houter (heq : ‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j) :
        ‖u_ch - swFinalGroupA3_flankOffset b_eff‖ / (1 / 4096) = (1 + 1 / 512) * (17 / 16) := by
      rw [hch_eq, hndiff, heq]
      change (k_exp x i)⁻¹ * ((1 + 1 / 512) * (k_exp x i * (17 / 16 * (1 / 4096)))) / (1 / 4096) = _; field_simp [hk0.ne']
    cases hbe : b_eff
    · have hbd := s1bp_pkeep_w_bounds (isPos := false) hs1_le hdv_le
        (by rw [← hbe, hch_eq]; exact hlo_u) (by rw [← hbe, hch_eq]; exact hhi_u)
      have hfl : swFinalGroupA3_flankOffset b_eff = WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0] := by
        simp [hbe, swFinalGroupA3_flankOffset]
      rw [hPush_neg p u_ch (scale p * p_h.2.1 0) dv (hfl ▸ hch_eq.trans_le hhi_u) hs1_le hdv_le]
      exact ⟨_, hbd.1, hΦch_eq_flank p _ hbd.1 hbd.2.1.le hbd.2.2.1.le, hbd.2.1, hbd.2.2.1, hbd.2.2.2.2, fun heq => by
        rw [hbd.2.2.2.1, ← hbe]; exact houter heq⟩
    · have hbd := s1bp_pkeep_w_bounds (isPos := true) hs1_le hdv_le
        (by rw [← hbe, hch_eq]; exact hlo_u) (by rw [← hbe, hch_eq]; exact hhi_u)
      have hfl : swFinalGroupA3_flankOffset b_eff = WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0] := by
        simp [hbe, swFinalGroupA3_flankOffset]
      rw [hPush_pos p u_ch (scale p * p_h.2.1 0) dv (hfl ▸ hch_eq.trans_le hhi_u) hs1_le hdv_le]
      exact ⟨_, hbd.1, hΦch_eq_flank p _ hbd.1 hbd.2.1.le hbd.2.2.1.le, hbd.2.1, hbd.2.2.1, hbd.2.2.2.2, fun heq => by
        rw [hbd.2.2.2.1, ← hbe]; exact houter heq⟩

end Stage2GroupA0B4Push

#print axioms Poincare4DModern.Core.swFinal99B_step1_stage2_groupA0B4_push_allPosBranches

end Poincare4DModern.Core
