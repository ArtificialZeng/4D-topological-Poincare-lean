/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C5A_BPartnerEvalAndRetarget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D

/-! # Group A0C5: Multi-Crossing Branch Combiner & `SwFinal98BV3BBaseWall` Closer -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BranchCombinerToV3BBaseWall

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Branch Combiner + Fiber-Shrink + Real-Wall Alignment → `SwFinal98BV3BBaseWall`**:
Given ANY pushed cap family `C_pre` built on `z₂₀ = 5/4` using `GroupA0B4` with per-crossing
B-partner contexts `C_ctx`, upgrades `C_pre` into `C'` unconditionally satisfying
`SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p` while preserving `core`, `#235` rims,
outer collar, `hC_inj`, `hC_punc_lower`, and `hC_Zcl`. -/
theorem swFinalA0C5_v3bBaseWall_of_cartesianNeckPushedCaps
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (C_pre : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src
      (swFinalGroupA3_germCenter Sel k_exp) (swFinalGroupA3_germRadius Sel k_exp) (swFinalGroupA3_eps Sel))
    (hRsrc_col : ∀ x, R_src x ≤ G.r_col x.1)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (hk_pos : ∀ x i, 0 < k_exp x i ∧ k_exp x i * (1 / 64 : ℝ) < a x i / 2)
    (hC_inj : ∀ x, Set.InjOn (C_pre x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C_pre x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x),
          swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (Z_cl : SwFinalGroupFPosIdx Sel → Set M) (hZcl : ∀ x, IsClosed (Z_cl x))
    (hC_Zcl : ∀ x, Disjoint (swFinalBasePunc C_pre (swFinalGroupA3_germCenter Sel k_exp)
      (swFinalGroupA3_germRadius Sel k_exp) x) (Z_cl x))
    (hOuter_col_wall : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 →
      (C_pre x).disc.framing p ∉ v6StepDKbB Qv)
    (hPunc_col_wall : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (swFinalGroupA3_germCenter Sel k_exp x j)
        ((1 + swFinalGroupA3_eps Sel x j) * swFinalGroupA3_germRadius Sel k_exp x j) →
      swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖p.1.1 - swFinalGroupA3_germCenter Sel k_exp x j‖ →
      (C_pre x).disc.framing p ∉ v6StepDKbB Qv)
    -- Per-crossing B-partner 2-patch data & core wall clearance outside B-patches:
    (D_cross : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hD_cross : ∀ (x : SwFinalGroupFPosIdx Sel) (b : Fin (swFinalGroupF_n Sel x)),
      (∀ i, 0 < (D_cross x b).r_bad i ∧ (D_cross x b).r_bad i < (D_cross x b).R_mid i ∧
        (D_cross x b).R_mid i < (D_cross x b).R_out i ∧ (D_cross x b).R_out i < (D_cross x b).R_bad i) ∧
      (∀ i, ‖(D_cross x b).w i - (swFinalGroupF_puncEquiv Sel x b).1.1‖ + (D_cross x b).R_bad i < k_exp x b * (1 / 64)) ∧
      (Pairwise fun i₁ i₂ : Fin (D_cross x b).m => (D_cross x b).R_bad i₁ + (D_cross x b).R_bad i₂ <
        ‖(D_cross x b).w i₁ - (D_cross x b).w i₂‖) ∧
      (∀ i (c_pm : Euc 2), c_pm 1 = 0 →
        (D_cross x b).R_bad i + k_exp x b * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) <
          ‖(D_cross x b).w i - ((swFinalGroupF_puncEquiv Sel x b).1.1 + k_exp x b • c_pm)‖) ∧
      (∀ i, |(D_cross x b).θ_of i| ≤ 3 / 4 ∧ (D_cross x b).e_of i ≠ 0 ∧ |(D_cross x b).e_of i| ≤ 1 / 4 ∧
        0 < (D_cross x b).ε_n i ∧ 0 < (D_cross x b).r_n i) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![(D_cross x b).ru_of i u', (D_cross x b).ww_of i u'] : Euc 2))
        (Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i))) ∧
      (∀ i, ∀ u' ∈ Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i),
        Function.Bijective (fderiv ℝ (fun u' : Euc 2 => (WithLp.toLp 2 ![(D_cross x b).ru_of i u', (D_cross x b).ww_of i u'] : Euc 2)) u')) ∧
      (∀ i, Set.InjOn (fun u' : Euc 2 => (WithLp.toLp 2 ![(D_cross x b).ru_of i u', (D_cross x b).ww_of i u'] : Euc 2))
        (Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i))) ∧
      (∀ i, ContDiffOn ℝ ∞ ((D_cross x b).g₀_of i) (Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i))) ∧
      (∀ i, ContDiffOn ℝ ∞ ((D_cross x b).g₁_of i) (Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i))) ∧
      (∀ i, ∀ u' ∈ Metric.ball ((D_cross x b).w i) ((D_cross x b).R_out i),
        0 < (D_cross x b).ru_of i u' ∧ (D_cross x b).ru_of i u' < 3 / 2 ∧ |(D_cross x b).ww_of i u'| < 2 ∧
        |(D_cross x b).g₀_of i u'| + (D_cross x b).ε_n i * (D_cross x b).r_n i < 3 / 2 ∧
        |(D_cross x b).g₁_of i u'| + (D_cross x b).ε_n i * (D_cross x b).r_n i < 3 / 2) ∧
      (∀ i, ∀ u' ∈ Metric.closedBall ((D_cross x b).w i) ((D_cross x b).r_bad i),
        ‖(WithLp.toLp 2 ![(D_cross x b).g₀_of i u', (D_cross x b).g₁_of i u'] : Euc 2)‖ + (D_cross x b).ε_n i ≤ 1) ∧
      (∀ i, Convex ℝ {u' : Euc 2 | u' ∈ closedBall ((D_cross x b).w i) ((D_cross x b).r_bad i) ∧
        (D_cross x b).ru_of i u' = 1 ∧ (D_cross x b).ww_of i u' ^ 2 + Real.sin ((D_cross x b).θ_of i) ^ 2 ≤ 1}) ∧
      (∀ i (u' : Euc 2), ‖u' - (D_cross x b).w i‖ < (D_cross x b).R_out i →
        swFinalA0CShiftedRealWallChart Qv ((D_cross x b).l_of i) ((D_cross x b).θ_of i) ((D_cross x b).θ₀_of i)
          ((D_cross x b).e_of i) ((D_cross x b).ε_n i) ((D_cross x b).ru_of i) ((D_cross x b).ww_of i)
          ((D_cross x b).g₀_of i) ((D_cross x b).g₁_of i) (euc2ProdToEuc4 (u', 0)) =
          (C_pre x).disc.extMap (euc2ProdToEuc4 (u', 0))))
    (hCore_outside_wall : ∀ (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2),
      (∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      (∀ b : Fin (swFinalGroupF_n Sel x), ∀ i : Fin (D_cross x b).m,
        u'.1 ∉ Metric.ball ((D_cross x b).w i) ((D_cross x b).r_bad i)) →
      ‖u'.1‖ ≤ G.r_col x.1 → (C_pre x).disc.core u' ∉ v6StepDKbB Qv) :
    let u := swFinalGroupA3_germCenter Sel k_exp
    let δ := swFinalGroupA3_germRadius Sel k_exp
    let ε_p := swFinalGroupA3_eps Sel
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (C_pre x).disc.core u') ∧
      (∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ → (C' x).disc.framing p = (C_pre x).disc.framing p) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C_pre x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Set.InjOn (C' x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
      (∀ x, Disjoint
        ((C' x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
        (S1.T x.1.1).stage.toThickened.thickening) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) (Z_cl x)) ∧
      SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p := by
  classical
  intro u δ ε_p
  let e_x (x : SwFinalGroupFPosIdx Sel) := Fintype.equivFin (Σ b : Fin (swFinalGroupF_n Sel x), Fin (D_cross x b).m)
  let D_x (x : SwFinalGroupFPosIdx Sel) : SwFinalA0CWallPatchData Qv.Q.S.κ :=
    swFinalA0C4_sigma_patchData (D_cross x) (e_x x)
  have hDx_w (x : SwFinalGroupFPosIdx Sel) (b : Fin (swFinalGroupF_n Sel x)) (k : Fin (D_cross x b).m) :
      (D_x x).w (e_x x ⟨b, k⟩) = (D_cross x b).w k := by
    let p : Σ b : Fin (swFinalGroupF_n Sel x), Fin (D_cross x b).m := ⟨b, k⟩
    change (D_cross x ((e_x x).symm (e_x x p)).1).w ((e_x x).symm (e_x x p)).2 = (D_cross x p.1).w p.2
    rw [(e_x x).symm_apply_apply]
  have hDx_r (x : SwFinalGroupFPosIdx Sel) (b : Fin (swFinalGroupF_n Sel x)) (k : Fin (D_cross x b).m) :
      (D_x x).r_bad (e_x x ⟨b, k⟩) = (D_cross x b).r_bad k := by
    let p : Σ b : Fin (swFinalGroupF_n Sel x), Fin (D_cross x b).m := ⟨b, k⟩
    change (D_cross x ((e_x x).symm (e_x x p)).1).r_bad ((e_x x).symm (e_x x p)).2 = (D_cross x p.1).r_bad p.2
    rw [(e_x x).symm_apply_apply]
  have hDx_Rm (x : SwFinalGroupFPosIdx Sel) (b : Fin (swFinalGroupF_n Sel x)) (k : Fin (D_cross x b).m) :
      (D_x x).R_mid (e_x x ⟨b, k⟩) = (D_cross x b).R_mid k := by
    let p : Σ b : Fin (swFinalGroupF_n Sel x), Fin (D_cross x b).m := ⟨b, k⟩
    change (D_cross x ((e_x x).symm (e_x x p)).1).R_mid ((e_x x).symm (e_x x p)).2 = (D_cross x p.1).R_mid p.2
    rw [(e_x x).symm_apply_apply]
  have hBall_sep (x : SwFinalGroupFPosIdx Sel) {b₁ b₂ : Fin (swFinalGroupF_n Sel x)} (hne : b₁ ≠ b₂) :
      2 * a x b₁ + 2 * a x b₂ ≤ ‖(swFinalGroupF_puncEquiv Sel x b₁).1.1 - (swFinalGroupF_puncEquiv Sel x b₂).1.1‖ := by
    by_contra hlt; push Not at hlt
    have ha1 : 0 < 2 * a x b₁ := by linarith [(hk_pos x b₁).1, (hk_pos x b₁).2]
    have ha2 : 0 < 2 * a x b₂ := by linarith [(hk_pos x b₂).1, (hk_pos x b₂).2]
    let p1 := (swFinalGroupF_puncEquiv Sel x b₁).1.1
    let p2 := (swFinalGroupF_puncEquiv Sel x b₂).1.1
    let t : ℝ := (2 * a x b₁) / (2 * a x b₁ + 2 * a x b₂)
    let mid : Euc 2 := p1 + t • (p2 - p1)
    have ht0 : 0 < t := div_pos ha1 (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1 : mid ∈ Metric.ball p1 (2 * a x b₁) := by
      rw [Metric.mem_ball, dist_eq_norm, show mid - p1 = t • (p2 - p1) by dsimp [mid]; abel,
        norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : mid ∈ Metric.ball p2 (2 * a x b₂) := by
      rw [Metric.mem_ball, dist_eq_norm, show mid - p2 = (1 - t) • (p1 - p2) by dsimp [mid]; module,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1t : 1 - t = (2 * a x b₂) / (2 * a x b₁ + 2 * a x b₂) := by
        dsimp only [t]; rw [one_sub_div (by linarith)]; ring
      rw [h1t, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    exact Set.disjoint_left.mp (ha_sep x hne) h1 h2
  -- Step 1: Fiber-shrink `C_pre x` outside `⋃ i, ball ((D_x x).w i) ((D_x x).R_mid i)` to clear `v6StepDKbB Qv`!
  have hShrink (x : SwFinalGroupFPosIdx Sel) :
      ∃ C₁ : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, C₁.disc.core u' = (C_pre x).disc.core u') ∧
        (∀ p : StandardHandle, G.r_col x.1 ≤ ‖p.1.1‖ → C₁.disc.framing p = (C_pre x).disc.framing p) ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C₁.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (C_pre x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Set.InjOn C₁.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        Disjoint (C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
          (S1.T x.1.1).stage.toThickened.thickening ∧
        Disjoint (C₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) (Z_cl x) ∧
        (∀ u' : Euc 2, ‖u'‖ < 1 → (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
          (∀ i : Fin (D_x x).m, (D_x x).R_mid i ≤ ‖u' - (D_x x).w i‖) →
          ∀ v : ClosedD2, C₁.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
    let E_out : Set (Euc 2) := {u' : Euc 2 |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) ∧
      (∀ i : Fin (D_x x).m, (D_x x).R_mid i ≤ ‖u' - (D_x x).w i‖)}
    let P_keep : Set (Euc 2) := ⋃ j : Fin (swFinalGroupF_g Sel x),
      Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
    have hE_cl : IsClosed E_out := by
      have h1 : IsClosed (⋂ j : Fin (swFinalGroupF_g Sel x), {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖}) :=
        isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      have h2 : IsClosed (⋂ i : Fin (D_x x).m, {u' : Euc 2 | (D_x x).R_mid i ≤ ‖u' - (D_x x).w i‖}) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      convert h1.inter h2 using 1; ext u'; simp [E_out]
    have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    obtain ⟨C₁, σ, _, hσ_bd, _, hC1_ext, hC1_core, hC1_fr, _, hC1_clear⟩ :=
      swP1LinkB02_selective_exterior_same_native_collar_gen (C_pre x) (bdyV2_v6StepDKbB_isClosed Qv) hE_cl hP_cl
        (G.hr_col x.1).2
        (fun u' hu' hr => hCore_outside_wall x u' hu'.1 (fun b k hmem => by
          have hi := hu'.2 (e_x x ⟨b, k⟩)
          have hrm := (hD_cross x b).1 k
          rw [hDx_w x b k, hDx_Rm x b k] at hi
          have hle : ‖u'.1 - (D_cross x b).w k‖ < (D_cross x b).r_bad k := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
          linarith [hrm.2.1]) hr)
        (fun p hpP hpE _ => by
          rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩
          exact hPunc_col_wall x j p hj (hpE.1 j))
        (hOuter_col_wall x)
    have hScale_pt (p : StandardHandle) :
        ∃ v' : ClosedD2, v'.1 = σ p.1.1 • p.2.1 ∧ C₁.disc.framing p = (C_pre x).disc.framing (p.1, v') := by
      have hv : ‖σ p.1.1 • p.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
        exact (mul_le_of_le_one_right (hσ_bd p.1.1).1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hσ_bd p.1.1).2
      refine ⟨⟨σ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr hv⟩, rfl, ?_⟩
      rw [← C₁.disc.extMap_eq, hC1_ext, ← (C_pre x).disc.extMap_eq]
      congr 1; unfold swP1LinkB02Scale4 handleToEuc4
      have hf : euc4FstCLM (euc2ProdToEuc4 (p.1.1, p.2.1)) = p.1.1 := by ext k; fin_cases k <;> rfl
      have hs : euc4SndCLM (euc2ProdToEuc4 (p.1.1, p.2.1)) = p.2.1 := by ext k; fin_cases k <;> rfl
      rw [hf, hs]
    refine ⟨C₁, hC1_core, fun p hlo => hC1_fr p (Or.inr hlo), ?_, ?_, ?_, ?_, fun u' hu'1 hp hR v => hC1_clear u' ⟨hp, hR⟩ hu'1 v⟩
    · intro j q
      have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      have hmem : u x j + δ x j • q.1.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hCollar.hδ0 x j).le, hq1, mul_one]; nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
      have hlt1 : ‖u x j + δ x j • q.1.1.1‖ ≤ 1 := by
        have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
        rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, hq1, mul_one] at htri
        nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
      let p : StandardHandle := (⟨u x j + δ x j • q.1.1.1, mem_closedBall_zero_iff.mpr hlt1⟩, q.1.2)
      change C₁.disc.extMap (handleToEuc4 p) = (C_pre x).disc.extMap (handleToEuc4 p)
      rw [C₁.disc.extMap_eq, (C_pre x).disc.extMap_eq]
      exact hC1_fr p (Or.inl (Set.mem_iUnion.mpr ⟨j, hmem⟩))
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨v₁, hv₁, hF₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hF₂⟩ := hScale_pt p₂
      rw [C₁.disc.extMap_eq, C₁.disc.extMap_eq, hF₁, hF₂, ← (C_pre x).disc.extMap_eq, ← (C_pre x).disc.extMap_eq] at hEq
      have hH := hC_inj x ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by
        have := congrArg euc4FstCLM hH; simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
      have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hH; simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hv₁, hv₂] using this
      rw [hp1_eq] at hv_eq
      have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)
      simp [handleToEuc4, hp1_eq, hp2_eq]
    · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hpO, hpD⟩, rfl⟩ hT
      obtain ⟨v', _, hF⟩ := hScale_pt p; rw [hF] at hT
      exact Set.disjoint_left.mp (hC_punc_lower x) ⟨(p.1, v'), ⟨hpO, hpD⟩, rfl⟩ hT
    · rw [Set.disjoint_left]; rintro _ ⟨p, hpD, rfl⟩ hZ
      obtain ⟨v', _, hF⟩ := hScale_pt p; rw [hF] at hZ
      exact Set.disjoint_left.mp (hC_Zcl x) ⟨(p.1, v'), hpD, rfl⟩ hZ
  choose C₁ hC1_core hC1_col hC1_rim hC1_inj hC1_low hC1_Zcl hC1_out using hShrink
  -- Step 2: Assemble `SwFinalA0CWallPatchSpec` for `C₁ x` and `D_x x`!
  have hSpec (x : SwFinalGroupFPosIdx Sel) :
      SwFinalA0CWallPatchSpec (Qv := Qv) (C₁ x) (R_src x) (u x) (δ x) (ε_p x) (D_x x) := by
    have hw_in_x (i : Fin (D_x x).m) : ‖(D_x x).w i‖ + (D_x x).R_bad i < R_src x := by
      set bk := (e_x x).symm i
      have h1 := (hD_cross x bk.1).2.1 bk.2
      have htri := norm_add_le ((D_cross x bk.1).w bk.2 - (swFinalGroupF_puncEquiv Sel x bk.1).1.1)
        (swFinalGroupF_puncEquiv Sel x bk.1).1.1
      rw [sub_add_cancel] at htri
      have ha0 : 0 < a x bk.1 := by linarith [(hk_pos x bk.1).1, (hk_pos x bk.1).2]
      dsimp [D_x, swFinalA0C4_sigma_patchData]; linarith [ha_R x bk.1, (hk_pos x bk.1).2]
    have hw_disj_x : Pairwise fun i₁ i₂ : Fin (D_x x).m =>
        (D_x x).R_bad i₁ + (D_x x).R_bad i₂ < ‖(D_x x).w i₁ - (D_x x).w i₂‖ := fun i₁ i₂ hne => by
      have hne_s : (e_x x).symm i₁ ≠ (e_x x).symm i₂ := fun h => hne ((e_x x).symm.injective h)
      dsimp only [D_x, swFinalA0C4_sigma_patchData]
      generalize (e_x x).symm i₁ = bk₁ at hne_s ⊢
      generalize (e_x x).symm i₂ = bk₂ at hne_s ⊢
      by_cases hb : bk₁.1 = bk₂.1
      · rcases bk₁ with ⟨b₁, k₁⟩; rcases bk₂ with ⟨b₂, k₂⟩
        dsimp only at hb; subst hb; exact (hD_cross x b₁).2.2.1 (fun h => hne_s (by subst h; rfl))
      · have hsep := hBall_sep x hb
        have h1 := (hD_cross x bk₁.1).2.1 bk₁.2; have h2 := (hD_cross x bk₂.1).2.1 bk₂.2
        have ha1 : 0 < a x bk₁.1 := by linarith [(hk_pos x bk₁.1).1, (hk_pos x bk₁.1).2]
        have ha2 : 0 < a x bk₂.1 := by linarith [(hk_pos x bk₂.1).1, (hk_pos x bk₂.1).2]
        have htri := norm_sub_le_norm_sub_add_norm_sub (swFinalGroupF_puncEquiv Sel x bk₁.1).1.1
          ((D_cross x bk₁.1).w bk₁.2) (swFinalGroupF_puncEquiv Sel x bk₂.1).1.1
        have htri2 := norm_sub_le_norm_sub_add_norm_sub ((D_cross x bk₁.1).w bk₁.2)
          ((D_cross x bk₂.1).w bk₂.2) (swFinalGroupF_puncEquiv Sel x bk₂.1).1.1
        rw [norm_sub_rev (swFinalGroupF_puncEquiv Sel x bk₁.1).1.1 ((D_cross x bk₁.1).w bk₁.2)] at htri
        change (D_cross x bk₁.1).R_bad bk₁.2 + (D_cross x bk₂.1).R_bad bk₂.2 <
          ‖(D_cross x bk₁.1).w bk₁.2 - (D_cross x bk₂.1).w bk₂.2‖
        linarith [hsep, h1, h2, htri, htri2, (hk_pos x bk₁.1).2, (hk_pos x bk₂.1).2]
    have hw_avoid_x (i : Fin (D_x x).m) (j : Fin (swFinalGroupF_g Sel x)) :
        (D_x x).R_bad i + (1 + ε_p x j) * δ x j < ‖(D_x x).w i - u x j‖ := by
      dsimp only [D_x, swFinalA0C4_sigma_patchData]
      generalize (e_x x).symm i = bk
      set b_j := swFinalGroupF_parent Sel x j
      by_cases hb : bk.1 = b_j
      · rcases bk with ⟨b, k⟩
        dsimp only at hb; subst hb
        have hc1 : (swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j)) 1 = 0 := by
          cases swFinalGroupF_isPos Sel x j <;> simp [swFinalGroupA3_flankOffset]
        have h := (hD_cross x b_j).2.2.2.1 k (swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j)) hc1
        dsimp [D_x, swFinalA0C4_sigma_patchData, u, δ, ε_p, swFinalGroupA3_germCenter,
          swFinalGroupA3_germRadius, swFinalGroupA3_eps, swFinalA0C4RhoS] at h ⊢
        linarith [show (1 + (1 / 512 : ℝ)) * (k_exp x b_j * ((17 / 16 : ℝ) * (1 / 4096))) =
          k_exp x b_j * ((1 + 1 / 512) * (17 / 16) * (1 / 4096)) by ring]
      · have hsep := hBall_sep x hb; have h1 := (hD_cross x bk.1).2.1 bk.2
        have ha1 : 0 < a x bk.1 := by linarith [(hk_pos x bk.1).1, (hk_pos x bk.1).2]
        have ha2 : 0 < a x b_j := by linarith [(hk_pos x b_j).1, (hk_pos x b_j).2]
        have hfl_n : ‖swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j)‖ = (9 / 2 : ℝ) * (1 / 4096) := by
          have hsq : ‖swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j)‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            cases swFinalGroupF_isPos Sel x j <;> (simp only [swFinalGroupA3_flankOffset, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num)
          nlinarith [norm_nonneg (swFinalGroupA3_flankOffset (swFinalGroupF_isPos Sel x j))]
        have hu_dist : ‖u x j - (swFinalGroupF_puncEquiv Sel x b_j).1.1‖ = k_exp x b_j * ((9 / 2 : ℝ) * (1 / 4096)) := by
          dsimp [u, swFinalGroupA3_germCenter, b_j]; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (hk_pos x b_j).1.le, hfl_n]
        have hrad : (1 + ε_p x j) * δ x j = k_exp x b_j * ((1 + 1 / 512 : ℝ) * ((17 / 16 : ℝ) * (1 / 4096))) := by
          dsimp [δ, ε_p, swFinalGroupA3_germRadius, swFinalGroupA3_eps, b_j]; ring
        have htri := norm_sub_le_norm_sub_add_norm_sub (swFinalGroupF_puncEquiv Sel x bk.1).1.1
          ((D_cross x bk.1).w bk.2) (swFinalGroupF_puncEquiv Sel x b_j).1.1
        have htri2 := norm_sub_le_norm_sub_add_norm_sub ((D_cross x bk.1).w bk.2)
          (u x j) (swFinalGroupF_puncEquiv Sel x b_j).1.1
        rw [norm_sub_rev (swFinalGroupF_puncEquiv Sel x bk.1).1.1 ((D_cross x bk.1).w bk.2)] at htri
        change (D_cross x bk.1).R_bad bk.2 + (1 + ε_p x j) * δ x j < ‖(D_cross x bk.1).w bk.2 - u x j‖
        linarith [hsep, h1, htri, htri2, hu_dist, hrad, ha1, ha2, (hk_pos x bk.1).2, (hk_pos x b_j).2, (hk_pos x b_j).1]
    refine {
      hr0 := fun i => ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).1
      hrM := fun i => ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.1
      hMo := fun i => ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.2.1
      hoB := fun i => ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.2.2
      hw_in := hw_in_x
      hw_disj := hw_disj_x
      hw_avoid_col := hw_avoid_x
      hθ_of := fun i => ((hD_cross x ((e_x x).symm i).1).2.2.2.2.1 ((e_x x).symm i).2).1
      he0_of := fun i => ((hD_cross x ((e_x x).symm i).1).2.2.2.2.1 ((e_x x).symm i).2).2.1
      he_of := fun i => ((hD_cross x ((e_x x).symm i).1).2.2.2.2.1 ((e_x x).symm i).2).2.2.1
      hεn0 := fun i => ((hD_cross x ((e_x x).symm i).1).2.2.2.2.1 ((e_x x).symm i).2).2.2.2.1
      hrn0 := fun i => ((hD_cross x ((e_x x).symm i).1).2.2.2.2.1 ((e_x x).symm i).2).2.2.2.2
      hΦ2_cd := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.1 ((e_x x).symm i).2
      hΦ2_bij := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.1 ((e_x x).symm i).2
      hΦ2_inj := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hg₀_cd := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hg₁_cd := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hbox := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hg_norm := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hcore_eq := fun i u' hu' => by
        have hEq := (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.2.2.2.2.2 ((e_x x).symm i).2 u' hu'
        have hu1 : ‖u'‖ ≤ 1 := by
          have htri := norm_add_le (u' - (D_x x).w i) ((D_x x).w i); rw [sub_add_cancel] at htri
          have hR : (D_x x).R_out i < (D_x x).R_bad i := ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.2.2
          linarith [hu', hR, hw_in_x i, hCollar.hRsrc1 x]
        let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu1⟩
        have hCeq : (C₁ x).disc.extMap (euc2ProdToEuc4 (u', 0)) = (C_pre x).disc.extMap (euc2ProdToEuc4 (u', 0)) := by
          change (C₁ x).disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
            (C_pre x).disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
          rw [(C₁ x).disc.extMap_eq, (C_pre x).disc.extMap_eq]; exact hC1_core x uD
        rw [hCeq]; exact hEq
      hBad_conv := fun i => (hD_cross x ((e_x x).symm i).1).2.2.2.2.2.2.2.2.2.2.2.2.1 ((e_x x).symm i).2
      hwall_collar := fun i u' hu' => by
        rw [hC1_core x u']
        have hi_le : ‖u'.1 - (D_x x).w i‖ ≤ (D_x x).R_mid i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'.1
        have hMo_i : (D_x x).R_mid i < (D_x x).R_out i := ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.2.1
        have hoB_i : (D_x x).R_out i < (D_x x).R_bad i := ((hD_cross x ((e_x x).symm i).1).1 ((e_x x).symm i).2).2.2.2
        have hu_punc : ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖ := fun j => by
          have htri := norm_sub_le_norm_sub_add_norm_sub ((D_x x).w i) u'.1 (u x j)
          rw [norm_sub_rev ((D_x x).w i) u'.1] at htri
          nlinarith [hw_avoid_x i j, hMo_i, hoB_i, hCollar.hδ0 x j, hCollar.hε0 x j]
        have hu_rcol : ‖u'.1‖ ≤ G.r_col x.1 := by
          have htri := norm_add_le (u'.1 - (D_x x).w i) ((D_x x).w i); rw [sub_add_cancel] at htri
          linarith [hw_in_x i, hMo_i, hoB_i, hRsrc_col x]
        refine hCore_outside_wall x u' hu_punc (fun b k hmem => ?_) hu_rcol
        let j_idx := e_x x ⟨b, k⟩
        by_cases hji : j_idx = i
        · have hEqw : (D_x x).w i = (D_cross x b).w k := by rw [← hji]; exact hDx_w x b k
          have hEqr : (D_x x).r_bad i = (D_cross x b).r_bad k := by rw [← hji]; exact hDx_r x b k
          exact hu'.2 (by rwa [hEqw, hEqr])
        · have hj_lt : ‖u'.1 - (D_x x).w j_idx‖ < (D_x x).r_bad j_idx := by
            rw [hDx_w x b k, hDx_r x b k]; simpa [Metric.mem_ball, dist_eq_norm] using hmem
          have hrM_j : (D_x x).r_bad j_idx < (D_x x).R_mid j_idx := ((hD_cross x ((e_x x).symm j_idx).1).1 ((e_x x).symm j_idx).2).2.1
          have hMo_j : (D_x x).R_mid j_idx < (D_x x).R_out j_idx := ((hD_cross x ((e_x x).symm j_idx).1).1 ((e_x x).symm j_idx).2).2.2.1
          have hoB_j : (D_x x).R_out j_idx < (D_x x).R_bad j_idx := ((hD_cross x ((e_x x).symm j_idx).1).1 ((e_x x).symm j_idx).2).2.2.2
          have htri := norm_sub_le_norm_sub_add_norm_sub ((D_x x).w j_idx) u'.1 ((D_x x).w i)
          rw [norm_sub_rev ((D_x x).w j_idx) u'.1] at htri
          linarith [hw_disj_x hji, hrM_j, hMo_j, hoB_j, hMo_i, hoB_i]
      hOutside_C := hC1_out x }
  obtain ⟨C', hC'_core, hC'_exact, hC'_rim, hC'_inj, hC'_low, hC'_Zcl, hWall⟩ :=
    swFinalA0C_allPosBranches_realWallAlign_to_98B_baseWall hCorner_pw C₁ hCollar hC1_inj hC1_low Z_cl hZcl hC1_Zcl D_x hSpec
  refine ⟨C', fun x u' => (hC'_core x u').trans (hC1_core x u'), ?_,
    fun x j q => (hC'_rim x j q).trans (hC1_rim x j q), hC'_inj, hC'_low, hC'_Zcl, hWall⟩
  intro x p hlo
  rw [← (C' x).disc.extMap_eq, hC'_exact x (handleToEuc4 p) (fun i => by
    have hfst : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext k; fin_cases k <;> rfl
    rw [hfst]
    have htri := norm_add_le (p.1.1 - (D_x x).w i) ((D_x x).w i)
    rw [sub_add_cancel] at htri
    linarith [(hSpec x).hw_in i, hRsrc_col x]), (C₁ x).disc.extMap_eq]
  exact hC1_col x p hlo

end BranchCombinerToV3BBaseWall

#print axioms Poincare4DModern.Core.swFinalA0C5_v3bBaseWall_of_cartesianNeckPushedCaps

end Poincare4DModern.Core
