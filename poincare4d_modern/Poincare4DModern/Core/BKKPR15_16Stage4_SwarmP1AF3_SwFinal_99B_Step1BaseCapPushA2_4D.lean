/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA2A_4D

/-!
# Endgame Step 1 Slice A2: `z₂₀ = 11/8` Hi-Expand + Vertical Drop Stage-1 Engine (`SwFinal_99B_Step1BaseCapPushA2_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA2_4D`)

Compact (`≤ 26 KiB`), zero-`SwFinal_99B`-dependency Stage-1 bridge (`CLAUDE-CMD-47`, `#648` §A #2):
- **`swFinal99B_step1_stage1_hiExpand_then_drop_allPosBranches`**: expands radially at `z₂₀ = 11/8`
  (`> 43/32`, strictly above `GroupA0B4`'s `B_push`) and drops via fiber-preserving `Φ_drop` down to
  the exact `z₂₀ = 5/4` germ on `‖u_loc‖ ≤ 3/80` (compatible verbatim with `PushB2_4D` / `PushB_4D` /
  `GroupA0B5`), re-exporting `Step1BaseCapPushA2A_4D` (`pencil_disj_keptPush`, `verticalDrop_diffeo`,
  `stage1_D1_clear_set`).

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

section Stage1HiExpandDrop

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

/-- **Master Stage-1 Hi-Expand + Vertical Drop (`swFinal99B_step1_stage1_hiExpand_then_drop_allPosBranches`)**:
Expands radially at `z₂₀ = 11/8` (`> 43/32`, strictly above `B_push`) and drops via fiber-preserving
`Φ_drop` to exact `z₂₀ = 5/4` germ on `‖u_loc‖ ≤ 3/80`. -/
theorem swFinal99B_step1_stage1_hiExpand_then_drop_allPosBranches
    {Sel : Extra05EPunctureSelection G}
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (Φ_pre Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M) (S_pre : S2BPuncIdx Sel → Set M)
    (σ_n : S2BPuncIdx Sel → Bool) (d_germ : S2BPuncIdx Sel → ℝ)
    (hSpre_cl : ∀ p, IsClosed (S_pre p))
    (hSpre_cleanK : ∀ p, Disjoint (S_pre p) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hSpre_fix : ∀ p y, y ∉ S_pre p → Φ_pre p y = y)
    (hd0 : ∀ p, 0 < d_germ p)
    (hFlat_out : ∀ p y,
      let L_hi : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
      y ∉ (Φ_ch p ∘ L_hi) '' Metric.ball (0 : Euc4) (3 / 64) → Φ_flat p y = y)
    (hFlat_germ : ∀ p, ∀ z ∈ Metric.ball (0 : Euc4) (d_germ p),
      let L_hi : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
      ((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z)) =
        (Φ_ch p ∘ L_hi) (cdxAstraV3B_normalFlip (σ_n p) z))
    (hAnn_1 : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let L_hi : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
      let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
      a x i / 2 ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
      (G.C x.1).disc.core u' ∉ S_pre p ∪ ((Φ_ch p ∘ L_hi) '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_ch p '' K_drop))
    (hSpre_bdy : ∀ p, Disjoint (S_pre p) (Set.range (extra05E_sub25_parBdry p.1).map))
    (hCh_bdy : ∀ p,
      let L_hi : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
      let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
      Disjoint ((Φ_ch p ∘ L_hi) '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_ch p '' K_drop)
        (Set.range (extra05E_sub25_parBdry p.1).map)) :
    let L_hi (p : S2BPuncIdx Sel) : Euc4 → Euc4 :=
      fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
    let K_drop (p : S2BPuncIdx Sel) : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
      ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
    ∃ (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (Φ_exp Φ_drop : S2BPuncIdx Sel → SmoothDiffeo4D M) (scale : S2BPuncIdx Sel → ℝ),
      (∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2) ∧
      (∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192) ∧
      (∀ p, ∀ z ∈ Metric.closedBall (0 : Euc4) (3 / 64), ∃ c : ℝ, 0 < c ∧ Φ_exp p (Φ_ch p (L_hi p z)) = Φ_ch p (L_hi p (c • z))) ∧
      (∀ p y, y ∉ (Φ_ch p ∘ L_hi p) '' Metric.ball (0 : Euc4) (3 / 64) → Φ_exp p y = y) ∧
      (∀ p y, y ∉ Φ_ch p '' K_drop p → Φ_drop p y = y) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_drop p (Φ_ch p w) = Φ_ch p w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w' 3 = w 3) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
        (D_1 x).disc.core u' = Φ_drop p (Φ_exp p (Φ_flat p (Φ_pre p ((G.C x.1).disc.core u'))))) ∧
      (∀ x (u' : ClosedD2), (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D_1 x).disc.core u' = (G.C x.1).disc.core u') ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let s_sig : ℝ := if σ_n p then 1 else -1
        (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
          Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0,
            swFinalGroupA4CenterZ1 Sel p + u_loc 0,
            5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])) := by
  classical
  intro L_hi K_drop
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let U_fr : Set Euc4 := Metric.ball (0 : Euc4) (1 / 16)
  let F_hi (p : S2BPuncIdx Sel) : Euc4 → M := Φ_ch p ∘ L_hi p
  have hFhi_props (p : S2BPuncIdx Sel) :
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_hi p) U_fr ∧
      (∀ z ∈ U_fr, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_hi p z) ∘ F_hi p) z)) ∧
      Set.InjOn (F_hi p) U_fr ∧ MapsTo (L_hi p) U_fr swFinalGroupA4Usub := by
    let c₁ := swFinalGroupA4CenterZ1 Sel p
    let Linv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 1 - c₁, w 3, w 0, 512 * (w 2 - 11 / 8)]
    have hLcd : ContDiff ℝ ∞ (L_hi p) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
        · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
    have hIcd : ContDiff ℝ ∞ Linv :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
    have hleft (z : Euc4) : Linv (L_hi p z) = z := by ext k; fin_cases k <;> simp [L_hi, Linv, c₁]
    have hLbij (z : Euc4) : Function.Bijective (fderiv ℝ (L_hi p) z) := by
      have hcomp : fderiv ℝ Linv (L_hi p z) ∘L fderiv ℝ (L_hi p) z = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z (hIcd.differentiable (by simp) _) (hLcd.differentiable (by simp) z),
          show Linv ∘ L_hi p = id from funext hleft, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ (L_hi p) z) := fun v₁ v₂ hv => by
        have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
        have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
        simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans ((congrArg _ hv).trans h2)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hLmap : MapsTo (L_hi p) U_fr swFinalGroupA4Usub := fun z hz => by
      have hc (k : Fin 4) : |z k| < 1 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hz)
      refine ⟨by change |z 2| < 3 / 16; linarith [hc 2],
        by change |c₁ + z 0| < 11 / 16; exact (abs_add_le c₁ (z 0)).trans_lt (by linarith [hc1_bd p, hc 0]), ?_⟩
      have hsq := s1bp_snd_norm_sq (L_hi p z)
      change ‖euc4SndCLM (L_hi p z)‖ ^ 2 = (11 / 8 + (1 / 512 : ℝ) * z 3) ^ 2 + (z 1) ^ 2 at hsq
      have h1s : (z 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hc 1]
      have h3b := abs_lt.mp (hc 3)
      nlinarith [norm_nonneg (euc4SndCLM (L_hi p z)), h3b.1, h3b.2]
    refine ⟨(hΦch_cd p).comp hLcd.contMDiff.contMDiffOn hLmap, fun z hz => ?_,
      fun z₁ hz₁ z₂ hz₂ hEq => Function.LeftInverse.injective hleft (hΦch_inj p (hLmap hz₁) (hLmap hz₂) hEq), hLmap⟩
    let e := chartAt Euc4 (F_hi p z)
    have hD1 : DifferentiableAt ℝ (e ∘ Φ_ch p) (L_hi p z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_hi p z)
          ((hΦch_cd p).contMDiffAt (hU_open.mem_nhds (hLmap hz))))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ Φ_ch p) ∘ L_hi p) z)
    rw [fderiv_comp z hD1 (hLcd.differentiable (by simp) z)]
    exact (hΦch_bij p (L_hi p z) (hLmap hz)).comp (hLbij z)
  have hRoom_fr : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ U_fr := Metric.closedBall_subset_ball (by norm_num)
  let aP (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    a x ((swFinalGroupF_puncEquiv Sel x).symm p.2)
  have haP0 (p : S2BPuncIdx Sel) : 0 < aP p :=
    ha0 ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩ ((swFinalGroupF_puncEquiv Sel ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩).symm p.2)
  have hExpEx (p : S2BPuncIdx Sel) :=
    swFinal99B_step1_expand_regular_dock_radial Metric.isOpen_ball (hFhi_props p).1 (hFhi_props p).2.1
      (hFhi_props p).2.2.1 (by norm_num : (0 : ℝ) < 3 / 80 + 1 / 8192)
      (by norm_num : (3 / 80 + 1 / 8192 : ℝ) < 3 / 64) (lt_min (hd0 p) (half_pos (haP0 p))) hRoom_fr
  choose k_p Φ_exp hkp0 hkp1 hkp_sm hExp_eq hExp_out _ hExp_rad using hExpEx
  have hDropEx (p : S2BPuncIdx Sel) :=
    swFinal99B_step1_verticalDrop_diffeo (hc1_bd p) (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
  choose Φ_drop hKd_cpt hKd_sub hDrop_out _ hDrop_fib hDrop_shift using hDropEx
  let Φ_1P (p : S2BPuncIdx Sel) : SmoothDiffeo4D M :=
    (Φ_pre p).trans ((Φ_flat p).trans ((Φ_exp p).trans (Φ_drop p)))
  let S_1P (p : S2BPuncIdx Sel) : Set M :=
    S_pre p ∪ (F_hi p '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_ch p '' K_drop p)
  have hS1_cl (p : S2BPuncIdx Sel) : IsClosed (S_1P p) :=
    (hSpre_cl p).union ((((isCompact_closedBall (0 : Euc4) (3 / 64)).image_of_continuousOn
      ((hFhi_props p).1.continuousOn.mono hRoom_fr)).isClosed).union
      (((hKd_cpt p).image_of_continuousOn ((hΦch_cd p).continuousOn.mono (hKd_sub p))).isClosed))
  have hS1_clean (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hSpre_cleanK p).union_left (((hΦch_cleanK p).mono_left (by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨L_hi p z, (hFhi_props p).2.2.2 (hRoom_fr hz), rfl⟩)).union_left
      ((hΦch_cleanK p).mono_left (Set.image_mono (hKd_sub p))))
  have hS1_bdy (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (Set.range (extra05E_sub25_parBdry p.1).map) :=
    (hSpre_bdy p).union_left (hCh_bdy p)
  have hS1_fix (p : S2BPuncIdx Sel) (y : M) (hy : y ∉ S_1P p) : Φ_1P p y = y := by
    change Φ_drop p (Φ_exp p (Φ_flat p (Φ_pre p y))) = y
    rw [hSpre_fix p y (fun h => hy (Or.inl h)),
      hFlat_out p y (fun h => hy (Or.inr (Or.inl (Set.image_mono Metric.ball_subset_closedBall h)))),
      hExp_out p y (fun h => hy (Or.inr (Or.inl (Set.image_mono Metric.ball_subset_closedBall h)))),
      hDrop_out p y (fun h => hy (Or.inr (Or.inr h)))]
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let k_exp (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : ℝ := k_p (pOf x i)
  have hk_sm (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      k_exp x i * (3 / 80 : ℝ) < a x i / 2 := by
    have h1 := (hkp_sm (pOf x i)).trans_le (min_le_right _ _)
    have hEq : aP (pOf x i) = a x i := by dsimp only [aP, pOf]; simp
    change k_p (pOf x i) * (3 / 80 + 1 / 8192 : ℝ) < aP (pOf x i) / 2 at h1
    rw [hEq] at h1; nlinarith [hkp0 (pOf x i)]
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA0_source_local_fullFrame_push_selfHitSafe (G.C x.1)
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1) (a x) (ha0 x)
      (fun i u' hu => mem_ball_zero_iff.mpr (by
        have htri := norm_add_le (u' - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
        rw [sub_add_cancel] at htri; rw [Metric.mem_ball, dist_eq_norm] at hu; linarith [ha_R x i, (hR x).2.2]))
      (ha_sep x) (fun i => S_1P (pOf x i)) (fun i => Φ_1P (pOf x i))
      (fun i => hS1_cl (pOf x i)) (fun i => hS1_clean (pOf x i))
      (fun i => hS1_fix (pOf x i)) (hAnn_1 x)
      (fun i u' hu hmem => by
        have hlt1 : ‖u'.1‖ < 1 := by
          have htri := norm_add_le (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
          rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.2, ha0 x i]
        have hfix_b : Φ_1P (pOf x i) (Φ_1P (pOf x i) ((G.C x.1).disc.core u')) =
            Φ_1P (pOf x i) ((G.C x.1).disc.core u') :=
          hS1_fix (pOf x i) _ (Set.disjoint_right.mp (hS1_bdy (pOf x i)) hmem)
        exact Set.disjoint_left.mp (G.C x.1).open_disj_bdy
          ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, rfl⟩
          ((Φ_1P (pOf x i)).toHomeomorph.injective hfix_b ▸ hmem))
      (fun i => k_exp x i / 8192) (fun i => div_pos (hkp0 (pOf x i)) (by norm_num))
  choose D_1 ρ_1 _ hρ1 _ hD1_fr_in _ hD1_core_in hD1_core_out hD1_fr_far _ using hOne
  let scale (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    ρ_1 x ((swFinalGroupF_puncEquiv Sel x).symm p.2) / k_exp x ((swFinalGroupF_puncEquiv Sel x).symm p.2)
  have hscale_bd (p : S2BPuncIdx Sel) : 0 < scale p ∧ scale p ≤ 1 / 8192 := by
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let i := (swFinalGroupF_puncEquiv Sel x).symm p.2
    exact ⟨div_pos (hρ1 x i).1 (hkp0 (pOf x i)), (div_le_iff₀ (hkp0 (pOf x i))).mpr (by linarith [(hρ1 x i).2.2])⟩
  refine ⟨D_1, k_exp, Φ_exp, Φ_drop, scale,
    fun x i => ⟨hkp0 (pOf x i), hkp1 (pOf x i), hk_sm x i⟩,
    hscale_bd, hExp_rad, hExp_out, hDrop_out, hDrop_fib, hD1_core_in, hD1_core_out, ?_, ?_⟩
  · intro x p_h hcol
    refine hD1_fr_far x p_h fun i => ?_
    have htri := norm_add_le (p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
    rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.1]
  · intro x i u_loc v hu_loc p s_sig
    have hk0 : 0 < k_exp x i := hkp0 p
    have hdist : ‖((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc) -
        (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le]; nlinarith [hk_sm x i, ha0 x i]
    have hu_in : (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (swFinalGroupF_puncEquiv Sel x i).1.1 (k_exp x i • u_loc)
      rw [norm_smul, Real.norm_of_nonneg hk0.le] at htri; nlinarith [ha_R x i, (hR x).2.2, hk_sm x i, ha0 x i, hu_loc, hk0]
    let pH : StandardHandle := (⟨(swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, hu_in⟩, v)
    change (D_1 x).disc.extMap (handleToEuc4 pH) = _
    rw [(D_1 x).disc.extMap_eq, hD1_fr_in x i pH hdist]
    have hρ_eq : ρ_1 x i = k_exp x i * scale p := by
      have hsc : scale p = ρ_1 x i / k_exp x i := by dsimp only [scale, p, pOf]; simp
      rw [hsc]; field_simp [hk0.ne']
    let w_loc : Euc4 := euc2ProdToEuc4 (u_loc, scale p • v.1)
    have hw_norm : ‖w_loc‖ ≤ 3 / 80 + 1 / 8192 := by
      have hsq : ‖w_loc‖ ^ 2 = ‖u_loc‖ ^ 2 + ‖scale p • v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]; simp [w_loc, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hv1 : ‖scale p • v.1‖ ≤ 1 / 8192 := by
        rw [norm_smul, Real.norm_of_nonneg (hscale_bd p).1.le]
        exact (mul_le_of_le_one_right (hscale_bd p).1.le (mem_closedBall_zero_iff.mp v.2)).trans (hscale_bd p).2
      nlinarith [norm_nonneg w_loc, norm_nonneg u_loc, norm_nonneg (scale p • v.1)]
    have hkw_lt : ‖k_exp x i • w_loc‖ < d_germ p := by
      rw [norm_smul, Real.norm_of_nonneg hk0.le]
      exact (mul_le_mul_of_nonneg_left hw_norm hk0.le).trans_lt ((hkp_sm p).trans_le (min_le_left _ _))
    have harg : euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1) = euc2ProdToEuc4 (p.2.1.1, 0) + k_exp x i • w_loc := by
      ext k; fin_cases k <;> simp [pH, p, w_loc, hρ_eq, euc2ProdToEuc4, mul_assoc]
    have hflip_smul : cdxAstraV3B_normalFlip (σ_n p) (k_exp x i • w_loc) =
        k_exp x i • cdxAstraV3B_normalFlip (σ_n p) w_loc := by
      ext k; fin_cases k <;> cases σ_n p <;> simp [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip]
    have hflip_norm : ‖cdxAstraV3B_normalFlip (σ_n p) w_loc‖ = ‖w_loc‖ := by
      have hsq : ‖cdxAstraV3B_normalFlip (σ_n p) w_loc‖ ^ 2 = ‖w_loc‖ ^ 2 := by
        rw [show cdxAstraV3B_normalFlip (σ_n p) w_loc = euc2ProdToEuc4 (u_loc, swRSpliceReflY2D (!σ_n p) (scale p • v.1)) from
          s1bp_normalFlip_euc2Prod (σ_n p) u_loc (scale p • v.1)]
        have hr := swRSpliceReflY2D_apply (!σ_n p) v.1
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [w_loc, euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs, hr.1, hr.2, mul_pow]
      nlinarith [norm_nonneg (cdxAstraV3B_normalFlip (σ_n p) w_loc), norm_nonneg w_loc]
    change Φ_drop p (Φ_exp p (((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1))))) = _
    rw [harg, hFlat_germ p (k_exp x i • w_loc) (mem_ball_zero_iff.mpr hkw_lt), hflip_smul]
    change Φ_drop p (Φ_exp p (F_hi p (k_p p • cdxAstraV3B_normalFlip (σ_n p) w_loc))) = _
    rw [hExp_eq p (cdxAstraV3B_normalFlip (σ_n p) w_loc) (mem_closedBall_zero_iff.mpr (hflip_norm.trans_le hw_norm))]
    let w_hi : Euc4 := L_hi p (cdxAstraV3B_normalFlip (σ_n p) w_loc)
    have hwhi_eq : w_hi = WithLp.toLp 2 ![scale p * v.1 0, swFinalGroupA4CenterZ1 Sel p + u_loc 0,
        11 / 8 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1] := by
      dsimp only [w_hi, L_hi]
      rw [show cdxAstraV3B_normalFlip (σ_n p) w_loc = euc2ProdToEuc4 (u_loc, swRSpliceReflY2D (!σ_n p) (scale p • v.1)) from
        s1bp_normalFlip_euc2Prod (σ_n p) u_loc (scale p • v.1)]
      have hr := swRSpliceReflY2D_apply (!σ_n p) v.1
      ext k; fin_cases k
      · simp [euc2ProdToEuc4, mkEuc4, hr.1]
      · simp [euc2ProdToEuc4, mkEuc4]
      · simp only [WithLp.ofLp_toLp, Matrix.cons_val, euc2ProdToEuc4, mkEuc4, map_smul, PiLp.smul_apply, smul_eq_mul, hr.2]
        cases hσ : σ_n p <;> simp [s_sig, hσ] <;> ring
      · simp [euc2ProdToEuc4, mkEuc4]
    have hv0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
    have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
    have hs_abs : |s_sig| = 1 := by dsimp only [s_sig]; split_ifs <;> norm_num
    change Φ_drop p (Φ_ch p w_hi) = _
    rw [hwhi_eq, hDrop_shift p _ (by
        change |scale p * v.1 0| ≤ 1 / 64; rw [abs_mul, abs_of_pos (hscale_bd p).1]; nlinarith [(hscale_bd p).2, abs_nonneg (v.1 0)])
      (by have hve : WithLp.toLp 2 ![swFinalGroupA4CenterZ1 Sel p + u_loc 0 - swFinalGroupA4CenterZ1 Sel p, u_loc 1] = u_loc := by
            ext k; fin_cases k <;> simp
          change ‖WithLp.toLp 2 ![_, _]‖ ≤ 3 / 80; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]; rw [hve]; exact hu_loc)
      (by change |11 / 8 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1 - 11 / 8| ≤ 1 / 256
          rw [show 11 / 8 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1 - 11 / 8 = -(s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1) by ring,
            abs_neg, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (mul_pos (by norm_num) (hscale_bd p).1)]
          nlinarith [(hscale_bd p).1, (hscale_bd p).2, abs_nonneg (v.1 1)])]
    congr 1; ext k; fin_cases k <;> (simp; try ring)

end Stage1HiExpandDrop

#print axioms Poincare4DModern.Core.swFinal99B_step1_stage1_hiExpand_then_drop_allPosBranches

end Poincare4DModern.Core
