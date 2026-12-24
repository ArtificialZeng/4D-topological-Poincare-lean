import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_PreparedInputNonVacuity5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckModel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckSourceBounds5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckAmbientTransfer5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Non-Vacuity Module 3a — Interior-`t` Exact Neck Blend, Global Partner Sphere `G`, and Polar Charts

Provides the three geometric engines needed to assemble `SmoothDoubleTubeNeckData` and
`SmoothDoubleTubedCliffordNeckFamily` on `(S² × S², orientS2xS2_A6, collar_A6, S_big_A6)`:

1. `exists_euclidean_neck_exactBlend_interior_A6`: exact-cap specialization of `NeckBlendData_A6`
   yielding a smooth `Ψ : Euc4 → Euc4` with all exact flat-strip agreements, source-band
   injectivity/regularity, box bounds, nonzero shaft, AND the strict interior-height bound
   `|z 3| ≤ 1 - 2 * εB ∧ z 2 = 0 → |(Ψ z) 3| < 1` whenever `b₀ = b₁ = 0` and `(K₀ X) 1 = (K₁ X) 1 = 0`.
2. Global Möbius-reparametrized partner sphere `G0_A6` and `G_of_delta_A6 hδ`, whose south-pole
   stereographic coordinate matches `att_A6.extMap` identically (`mobiusTo4_A6 w = σ₊(4 - ξ₁, -ξ₀)`),
   sitting in `y ∈ [yG_A6 - 1, yG_A6 + 1]` (`yG_A6 = 20 + W_H_A6`) where `fingerHM_A6 = id`,
   with opposite-sign pushoffs `gPos_A6` (`x₂ > 0`) and `gNeg_A6` (`x₂ < 0`) disjoint from each other,
   from `discCInf_A6`, from `L_of_params_A6`, from `collar_A6.b_int`, and (on their retained zones)
   from `collar_A6.K_W`.
3. Polar tubular charts `chart1_A6` and `chart2_A6` around `(yG_A6, ±R_L_A6)` of radius
   `rc_A6 = yG_A6 + 7/2`, globally smooth on `Euc4`, injective with bijective derivative on `B_box`,
   mutually disjoint (`x₂ > 1` vs `x₂ < -1`), disjoint from `collar_A6.K_W` (when `X ≠ 0`),
   `collar_A6.b_int`, and `discCInf_A6`, and avoiding `gPos_A6.core`, `gNeg_A6.core`, and
   `L_of_params_A6.core` whenever `|t| < 1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section PartnerAndChartsA6

private local instance instChartedSpaceS2xS2_A6_Partner :
    ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
private local instance instIsManifoldS2xS2_A6_Partner :
    IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7

/-! ## Section 1 — Exact-Cap Euclidean Neck Blend with Strict Interior-`t` Bound -/

private lemma exists_shaft_lower_bound_interior_A6
    (Ppath : ℝ → Euc 2 →L[ℝ] Euc 2)
    (hPpath_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Ppath p.1 p.2))
    (hPpath_bij : ∀ s, Function.Bijective (Ppath s))
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ c_shaft > 0, ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 5 / 2 →
      c_shaft ≤ ‖Ppath (neckBlendBeta_A6 x₃)
        (blendCapMap ((1 - neckBlendBeta_A6 x₃) * lam₀ + neckBlendBeta_A6 x₃ * lam₁) w)‖ := by
  let lamP : ℝ → ℝ := fun x => (1 - neckBlendBeta_A6 x) * lam₀ + neckBlendBeta_A6 x * lam₁
  have hlamP_cd : ContDiff ℝ ∞ lamP :=
    ((contDiff_const.sub neckBlendBeta_A6_contDiff).mul contDiff_const).add
      (neckBlendBeta_A6_contDiff.mul contDiff_const)
  have hlamP_bds : ∀ x, 0 ≤ lamP x ∧ lamP x ≤ 1 := fun x => by
    have hb := neckBlendBeta_A6_bds x; dsimp only [lamP]; constructor <;> nlinarith
  let K_sh : Set (ℝ × Euc 2) := Set.Icc (-2 : ℝ) 2 ×ˢ {w : Euc 2 | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2}
  have hKsh_cpt : IsCompact K_sh := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (Metric.isBounded_closedBall.subset fun _ hw => mem_closedBall_zero_iff.mpr hw.2))
  have hPφ_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖) K_sh := by
    intro p hp
    have hw3 : ‖p.2‖ < 3 := by linarith [hp.2.2]
    have hblend_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => blendCapMap (lamP q.1) q.2) p :=
      (contDiffAt_blendCapMap_A6 (lam := lamP p.1) hw3).comp
        (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
        (f := fun q : ℝ × Euc 2 => (lamP q.1, q.2)) p
        ((hlamP_cd.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((hPpath_cd.contDiffAt.comp p ((neckBlendBeta_A6_contDiff.contDiffAt.comp p contDiffAt_fst).prodMk hblend_cd)).continuousAt.norm).continuousWithinAt
  have hPφ_pos : ∀ p ∈ K_sh, 0 < ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖ := fun p hp => by
    rw [norm_pos_iff]
    intro h0
    have hφ0 : blendCapMap (lamP p.1) p.2 = 0 := (hPpath_bij (neckBlendBeta_A6 p.1)).1 (h0.trans (map_zero _).symm)
    have hbl_0 : blendCapMap (lamP p.1) 0 = 0 := smul_zero _
    have hweq : p.2 = 0 := blendCapMap_injOn_A6 (hlamP_bds p.1).1 (hlamP_bds p.1).2
      (by change ‖p.2‖ < 3; linarith [hp.2.2]) (by change ‖(0 : Euc 2)‖ < 3; norm_num) (hφ0.trans hbl_0.symm)
    have : (1 / 2 : ℝ) ≤ 0 := by simpa [hweq] using hp.2.1
    linarith
  have hne_K : K_sh.Nonempty := by
    refine ⟨(0, WithLp.toLp 2 ![(1 : ℝ), 0]), ⟨by norm_num, by norm_num⟩, ?_⟩
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p_sh, hp_sh_in, hp_sh_min⟩ := hKsh_cpt.exists_isMinOn hne_K hPφ_cont
  refine ⟨‖Ppath (neckBlendBeta_A6 p_sh.1) (blendCapMap (lamP p_sh.1) p_sh.2)‖,
    hPφ_pos p_sh hp_sh_in, fun x₃ w hx₃ hw_lo hw_hi => ?_⟩
  exact isMinOn_iff.mp hp_sh_min (x₃, w) ⟨abs_le.mp hx₃, hw_lo, hw_hi⟩

/-- Exact-cap Euclidean neck blend with uniform source width AND strict interior height `|(Ψ z) 3| < 1`
on `{z 2 = 0 ∧ |z 3| ≤ 1 - 2 * εB}`. -/
theorem exists_euclidean_neck_exactBlend_interior_A6
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (hK₀_1 : ∀ X : Euc 2, (K₀ X) 1 = 0) (hK₁_1 : ∀ X : Euc 2, (K₁ X) 1 = 0)
    (a₀ a₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, 0 * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, 0 * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ (εB εmax δ₀ : ℝ), 0 < εmax ∧ εmax ≤ εB ∧ εB ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ ε, 0 < ε → ε ≤ εmax → ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Ψ : Euc4 → Euc4,
        ContDiff ℝ ∞ Ψ ∧
        (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB → |z 3 + 1| ≤ 2 * εB →
          Ψ z = H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1,
            WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
        (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * εB → |z 3 - 1| ≤ 2 * εB →
          Ψ z = H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1,
            WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
        (∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) →
          ∀ (w : SphereS2) (v : Euc 2),
          |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 → 1 / 8 < 2 * (w.1 2 - c) →
          Ψ (neckModelMapZ c ε (w.1, v)) =
            H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ (neckSourceHorizontal c w.1), (δ * ε) • v))) ∧
        (∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) →
          ∀ (w : SphereS2) (v : Euc 2),
          |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 → 2 * (w.1 2 - c) < -1 / 8 →
          Ψ (neckModelMapZ c ε (w.1, v)) =
            H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ (neckSourceHorizontal c w.1),
              (δ * ε) • reflectV1Euc2CLE v))) ∧
        (∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) →
          Set.InjOn (fun w : SphereS2 => Ψ (neckModelMapZ c ε (w.1, 0)))
            {w : SphereS2 | |w.1 2 - c| ≤ 1 / 8}) ∧
        (∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) →
          ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - c| ≤ 1 / 8 →
          Function.Bijective (fderiv ℝ Ψ (neckModelMapZ c ε (p.1.1, p.2.1))) ∧
          Function.Bijective (fderiv ℝ (fun z : Euc4 =>
            neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1)))) ∧
        (∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) →
          ∀ (w : SphereS2) (v : Euc 2), |w.1 2 - c| ≤ 9 / 64 → ‖v‖ ≤ 3 / 2 →
          let z := Ψ (neckModelMapZ c ε (w.1, v))
          ‖(euc4ToEuc2Prod z).1‖ < r_box ∧ |z 2| < r_box ∧ |z 3| < 1 + r_box ∧
            (euc4ToEuc2Prod z).1 ≠ 0) ∧
        (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → z 2 = 0 → |z 3| ≤ 1 - 2 * εB →
          |(Ψ z) 3| < 1) := by
  classical
  have hcd (lam : ℝ) : ∀ δ > (0 : ℝ), ContDiffOn ℝ ∞ (fun w => δ • blendCapMap lam w) {w : Euc 2 | ‖w‖ < 3} :=
    fun δ _ w hw => (((contDiffAt_blendCapMap_A6 (lam := lam) hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).const_smul δ).contDiffWithinAt
  have hrem (lam : ℝ) : ∀ η > (0 : ℝ), ∃ δ_c > (0 : ℝ), ∀ δ,
      0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖δ • blendCapMap lam w - δ • blendCapMap lam w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => δ • blendCapMap lam u - δ • blendCapMap lam u) w‖ ≤ η * δ := fun η hη => by
    refine ⟨1, by norm_num, fun δ hδ _ w _ => ?_⟩
    have hz : (fun u => δ • blendCapMap lam u - δ • blendCapMap lam u) = fun _ => (0 : Euc 2) :=
      funext fun _ => sub_self _
    rw [hz]; simp [mul_nonneg hη.le hδ.le]
  obtain ⟨Ppath, hPpath_cd, hPpath_0, hPpath_1, hPpath_bij⟩ :=
    exists_gl2Pos_smoothPath_A6 P₀ P₁ hP₀_det hP₁_det
  obtain ⟨c_shaft, hcsh_pos, hcsh_le⟩ :=
    exists_shaft_lower_bound_interior_A6 Ppath hPpath_cd hPpath_bij hlam₀ hlam₁
  let D : NeckBlendData_A6 :=
    { r_H := r_H, r_box := r_box, hrH := hrH, hrBox := hrBox
      H₀ := H₀, H₁ := H₁, hH₀_cd := hH₀_cd, hH₁_cd := hH₁_cd, hH₀_0 := hH₀_0, hH₁_0 := hH₁_0
      P₀ := P₀, P₁ := P₁, hP₀_det := hP₀_det, hP₁_det := hP₁_det
      Bx₀ := Bx₀, Bx₁ := Bx₁, Bt₀ := Bt₀, Bt₁ := Bt₁
      K₀ := K₀, K₁ := K₁
      a₀ := a₀, a₁ := a₁, b₀ := 0, b₁ := 0, c₀ := c₀, c₁ := c₁
      ha₀ := ha₀, ha₁ := ha₁, hc₀ := hc₀, hc₁ := hc₁
      hJ₀ := hJ₀, hJ₁ := hJ₁
      lam₀ := lam₀, lam₁ := lam₁, hlam₀ := hlam₀, hlam₁ := hlam₁
      cap₀ := fun δ w => δ • blendCapMap lam₀ w, cap₁ := fun δ w => δ • blendCapMap lam₁ w
      hcap₀_cd := hcd lam₀, hcap₁_cd := hcd lam₁
      hcap₀_rem := hrem lam₀, hcap₁_rem := hrem lam₁
      Ppath := Ppath, hPpath_cd := hPpath_cd, hPpath_0 := hPpath_0, hPpath_1 := hPpath_1,
      hPpath_bij := hPpath_bij, c_shaft := c_shaft, hcsh_pos := hcsh_pos, hcsh_le := hcsh_le }
  have hε_pos := D.ε_pos
  have hε_le := D.ε_le
  have hMB_pos := D.M_B_pos
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := exists_pos_lower_bound_deriv_smoothTransition_A6
    (a := 1 / 8) (b := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c_w, hc_w_pos, hPbl_cl⟩ := D.exists_P_blend_colip
  obtain ⟨L_all, hLall_ge1, hLall_val, hLall_lip⟩ := D.exists_lip_all
  obtain ⟨c_lin, hclin_pos, δ_lin, hδlin_pos, hΦlin_cl⟩ :=
    D.exists_Φ_lin_colip hc_w_pos hLall_ge1 hm₀_pos hm₀_bd hPbl_cl hLall_val hLall_lip
  let η_fin : ℝ := min (min (c_lin / 4) (D.c_shaft / 8)) (min (D.r_box / 4) (D.ε * min D.c₀ D.c₁))
  have hηfin_pos : 0 < η_fin :=
    lt_min (lt_min (by positivity) (div_pos D.hcsh_pos (by norm_num)))
      (lt_min (div_pos D.hrBox (by norm_num)) (mul_pos hε_pos (lt_min D.hc₀ D.hc₁)))
  obtain ⟨δ_e, hδe_pos, hE_bd⟩ := D.exists_Etot_small η_fin hηfin_pos
  let M_box : ℝ := 1 + (L_all + D.M_B + 1) * (1 + L_all) + L_all * (2 * D.ε) + D.c₀ + D.c₁ + η_fin
  have hMbox_pos : 0 < M_box := by have := D.hc₀; have := D.hc₁; positivity
  let δ₀ : ℝ := min (min δ_lin δ_e) (min (D.r_box / (4 * M_box)) (1 / (2 * (D.c₀ + D.c₁))))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min hδlin_pos hδe_pos)
      (lt_min (div_pos D.hrBox (by positivity)) (div_pos one_pos (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))))
  obtain ⟨η_src, hη_src, hreg_src⟩ := exists_neckModelMapZ_uniform_width
  let εmax := min D.ε η_src
  have hεmax_pos : 0 < εmax := lt_min hε_pos hη_src
  refine ⟨D.ε, εmax, δ₀, hεmax_pos, min_le_left _ _, hε_le, hδ₀_pos, fun ε hε hε_le_max δ hδ hδ_le => ?_⟩
  have hε_le_B : ε ≤ D.ε := hε_le_max.trans (min_le_left _ _)
  have hε_le_η : ε ≤ η_src := hε_le_max.trans (min_le_right _ _)
  have hε_le_16 : ε ≤ 1 / 16 := hε_le_B.trans hε_le
  have hδ_lin : δ ≤ δ_lin := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ ≤ δ_e := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_box : δ * M_box ≤ D.r_box / 4 := by
    have h1 : δ ≤ D.r_box / (4 * M_box) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ_sm : δ * (D.c₀ + D.c₁) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (D.c₀ + D.c₁)) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))] at h1; linarith
  have hEtot_cd : ContDiff ℝ ∞ (D.E_tot δ) := D.E_tot_contDiff hδ
  have hlo : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 + 1| ≤ 2 * D.ε →
      D.Φ_final δ z = H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) := by
    intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 1 :=
      blendBump1D_A6_eq_one hε_pos (by positivity) (by simpa [sub_neg_eq_add] using hz3)
    have hχ1 : D.chi_p (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
    unfold NeckBlendData_A6.Φ_final NeckBlendData_A6.E_tot
    rw [hχ0, hχ1, one_smul, zero_smul, add_zero, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₀ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.1)
  have hhi : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 - 1| ≤ 2 * D.ε →
      D.Φ_final δ z = H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) := by
    intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
    have hχ1 : D.chi_p (z 3) = 1 := blendBump1D_A6_eq_one hε_pos (by positivity) hz3
    unfold NeckBlendData_A6.Φ_final NeckBlendData_A6.E_tot
    rw [hχ0, hχ1, zero_smul, one_smul, zero_add, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₁ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.2)
  have hinj_cyl : Set.InjOn (D.Φ_final δ) D.B_cyl := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hlin := hΦlin_cl δ hδ hδ_lin z₁
      ⟨hz₁.1.trans (by norm_num), hz₁.2.1.trans (by linarith), hz₁.2.2.trans (by linarith)⟩
      z₂ ⟨hz₂.1.trans (by norm_num), hz₂.2.1.trans (by linarith), hz₂.2.2.trans (by linarith)⟩
    have hE_mv : ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ ≤ (c_lin / 4) * δ * ‖z₁ - z₂‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (f := D.E_tot δ)
        (fun z _ => hEtot_cd.differentiable (by simp) z)
        (fun z hz => (hE_bd δ hδ hδ_e z hz).2.1.trans
          (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hδ.le))
        D.B_cyl_convex hz₂ hz₁
    have hsub0 : (D.Φ_lin δ z₁ - D.Φ_lin δ z₂) + (D.E_tot δ z₁ - D.E_tot δ z₂) = 0 := by
      have : D.Φ_final δ z₁ - D.Φ_final δ z₂ = 0 := sub_eq_zero.mpr hEq
      unfold NeckBlendData_A6.Φ_final at this; rw [← this]; abel
    have heq_n : ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖ = ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ := by
      rw [eq_neg_of_add_eq_zero_left hsub0, norm_neg]
    have hcd : 0 < c_lin * δ := mul_pos hclin_pos hδ
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsource (c : ℝ) (hc : c = 1 / 2 ∨ c = -1 / 2) (w : SphereS2) (v : Euc 2)
      (hw : |w.1 2 - c| ≤ 9 / 64) (hv : ‖v‖ ≤ 3 / 2) :
      let z := neckModelMapZ c ε (w.1, v)
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ z ∈ D.B_cyl := by
    obtain ⟨h1, h2, h3, h4⟩ := neckModelMapZ_blendCylinder hc hε hε_le_16 w v hw hv
    exact ⟨h1.le, h2.le, h3.le.trans (by linarith), h4.le.trans (by linarith)⟩
  refine ⟨D.Φ_final δ, D.Φ_final_contDiff hδ, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc w v hw hv hflat
    have hsrc := (hsource c hc w v hw hv).2
    have hcoord := neckModelMapZ_flat_lower (ε := ε) w.1 v hflat
    have hu : ‖neckSourceHorizontal c w.1‖ ≤ 5 / 2 := by
      have h1 := hsrc.1; rw [hcoord, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; exact h1
    have hvcoord (i : Fin 2) : |v i| ≤ 3 / 2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i| ≤ ‖v‖).trans hv
    have hz2 : |(neckModelMapZ c ε (w.1, v)) 2| ≤ 2 * D.ε := hsrc.2.1
    have hz3 : |(neckModelMapZ c ε (w.1, v)) 3 + 1| ≤ 2 * D.ε := by
      rw [hcoord]; change |-1 + ε * v 1 + 1| ≤ 2 * D.ε
      rw [show -1 + ε * v 1 + 1 = ε * v 1 by ring, abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hvcoord 1) hε.le).trans (by linarith)
    rw [hlo _ hsrc.1 hz2 hz3]
    congr 1; rw [hcoord]; congr 1
    refine Prod.ext (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]) ?_
    ext i; fin_cases i
    · change δ * (ε * v 0) = (δ * ε) * v 0; ring
    · change δ * (-1 + ε * v 1 + 1) = (δ * ε) * v 1; ring
  · intro c hc w v hw hv hflat
    have hsrc := (hsource c hc w v hw hv).2
    have hcoord := neckModelMapZ_flat_upper (ε := ε) w.1 v hflat
    have hvcoord (i : Fin 2) : |v i| ≤ 3 / 2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i| ≤ ‖v‖).trans hv
    have hz2 : |(neckModelMapZ c ε (w.1, v)) 2| ≤ 2 * D.ε := hsrc.2.1
    have hz3 : |(neckModelMapZ c ε (w.1, v)) 3 - 1| ≤ 2 * D.ε := by
      rw [hcoord]; change |1 - ε * v 1 - 1| ≤ 2 * D.ε
      rw [show 1 - ε * v 1 - 1 = -(ε * v 1) by ring, abs_neg, abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hvcoord 1) hε.le).trans (by linarith)
    rw [hhi _ hsrc.1 hz2 hz3]
    congr 1; rw [hcoord]; congr 1
    refine Prod.ext (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]) ?_
    ext i; fin_cases i
    · change δ * (ε * v 0) = (δ * ε) * v 0; ring
    · change δ * (1 - ε * v 1 - 1) = (δ * ε) * (-v 1); ring
  · intro c hc w₁ hw₁ w₂ hw₂ hEq
    have h1 := (hsource c hc w₁ 0 (hw₁.trans (by norm_num)) (by rw [norm_zero]; norm_num)).2
    have h2 := (hsource c hc w₂ 0 (hw₂.trans (by norm_num)) (by rw [norm_zero]; norm_num)).2
    have hz := hinj_cyl h1 h2 hEq
    have hLat (x : SphereS2) (hx : |x.1 2 - c| ≤ 1 / 8) : |x.1 2| < 1 := by
      have hh := abs_le.mp hx
      rcases hc with hc | hc <;> rw [hc] at hh <;> exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact neckModelMapZ_core_injOn c ε (hLat w₁ hw₁) (hLat w₂ hw₂) hz
  · intro c hc p hp
    have hsrc := (hsource c hc p.1 p.2.1 (hp.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))).2
    refine ⟨D.Φ_final_fderiv_bijective hclin_pos hδ (hΦlin_cl δ hδ hδ_lin) hsrc
      ((hE_bd δ hδ hδ_e _ hsrc).2.1.trans
        (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hδ.le)),
      hreg_src ε hε hε_le_η c hc p hp⟩
  · intro c hc w v hw hv
    obtain ⟨h1, hsrc⟩ := hsource c hc w v hw hv
    obtain ⟨hB1, hB2, hB3⟩ := D.Φ_final_box_bound hLall_ge1 hδ hδ_sm hδ_box hLall_val hsrc
      (hE_bd δ hδ hδ_e _ hsrc).1
    exact ⟨hB1, hB2, hB3, D.Φ_final_shaft_nonzero hδ h1 hsrc
      ((hE_bd δ hδ hδ_e _ hsrc).1.trans
        (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hδ.le))⟩
  · -- Strict interior height bound `|(D.Φ_final δ z) 3| < 1` on `z 2 = 0 ∧ |z 3| ≤ 1 - 2 * D.ε`!
    intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, by rw [hz2, abs_zero]; positivity,
      hz3.trans (by linarith)⟩
    have hK_zero : (D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1 = 0 := by
      change (1 - neckBlendBeta_A6 (z 3)) * (K₀ (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1 +
        neckBlendBeta_A6 (z 3) * (K₁ (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1 = 0
      rw [hK₀_1, hK₁_1]; ring
    have hlin3 : (D.Φ_lin δ z) 3 = neckHeightReparam δ D.c₀ D.c₁ (z 3) := by
      rw [D.Φ_lin_coord3, hK_zero, hz2]; simp [NeckBlendData_A6.b_x]
    have hmono := (strictMono_neckHeightReparam_A6 hδ D.hc₀ D.hc₁ hδ_sm).monotone
    have hlo_t : -1 + 2 * D.ε ≤ z 3 := by linarith only [(abs_le.mp hz3).1]
    have hhi_t : z 3 ≤ 1 - 2 * D.ε := (abs_le.mp hz3).2
    have hval_lo : neckHeightReparam δ D.c₀ D.c₁ (-1 + 2 * D.ε) = -1 + δ * D.c₀ * (2 * D.ε) := by
      rw [neckHeightReparam_of_le_A6 δ D.c₀ D.c₁ (by linarith only [hε_le])]; ring
    have hval_hi : neckHeightReparam δ D.c₀ D.c₁ (1 - 2 * D.ε) = 1 - δ * D.c₁ * (2 * D.ε) := by
      rw [neckHeightReparam_of_ge_A6 δ D.c₀ D.c₁ (by linarith only [hε_le])]; ring
    have hge : -1 + 2 * D.ε * δ * min D.c₀ D.c₁ ≤ (D.Φ_lin δ z) 3 := by
      have h1 := hmono hlo_t
      rw [hval_lo, ← hlin3] at h1
      have h2 : min D.c₀ D.c₁ ≤ D.c₀ := min_le_left _ _
      have h3 := mul_pos hε_pos hδ
      nlinarith only [h1, h2, h3]
    have hle : (D.Φ_lin δ z) 3 ≤ 1 - 2 * D.ε * δ * min D.c₀ D.c₁ := by
      have h1 := hmono hhi_t
      rw [hval_hi, ← hlin3] at h1
      have h2 : min D.c₀ D.c₁ ≤ D.c₁ := min_le_right _ _
      have h3 := mul_pos hε_pos hδ
      nlinarith only [h1, h2, h3]
    have hE3 : |(D.E_tot δ z) 3| ≤ D.ε * δ * min D.c₀ D.c₁ := by
      have h1 : |(D.E_tot δ z) 3| ≤ ‖D.E_tot δ z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.E_tot δ z) (3 : Fin 4)
      have h2 : ‖D.E_tot δ z‖ ≤ η_fin * δ := (hE_bd δ hδ hδ_e z hz_in).1
      have h3 : η_fin ≤ D.ε * min D.c₀ D.c₁ := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith only [h1, h2, h3, hδ]
    have hgap : 0 < D.ε * δ * min D.c₀ D.c₁ := mul_pos (mul_pos hε_pos hδ) (lt_min D.hc₀ D.hc₁)
    change |(D.Φ_lin δ z) 3 + (D.E_tot δ z) 3| < 1
    rw [abs_lt]; constructor <;> linarith only [hge, hle, hgap, (abs_le.mp hE3).1, (abs_le.mp hE3).2]

/-! ## Section 2 — Global Möbius Partner Sphere `G0_A6`, `G_of_delta_A6`, `gPos_A6`, `gNeg_A6` -/

/-- Height parameter `yG_A6 = 20 + W_H_A6 ≥ 30` placing `G0_A6` well outside `fingerBox_A6` (`y ≤ 6 + W_H_A6`). -/
def yG_A6 : ℝ := 20 + W_H_A6

/-- Polar arc radius `rc_A6 = yG_A6 + 7/2` connecting `y = yG_A6` (`G`) to `y = -7/2` (`L` poles on the arch). -/
def rc_A6 : ℝ := yG_A6 + 7 / 2

/-- Normal `x₂`-scale `sG_A6 = 2 * (R_L_A6 + rc_A6)` so `v₁ = (-1/2, 0)` maps to `x₂ = +(R_L_A6 + rc_A6)`
and `v₂ = (+1/2, 0)` maps to `x₂ = -(R_L_A6 + rc_A6)`. -/
def sG_A6 : ℝ := 2 * (R_L_A6 + rc_A6)

/-- Box radius `r_box_A6 = 1 / (100000 * rc_A6)` ensuring `|x₂| > 1` on BOTH neck boxes independent of `W_H_A6`! -/
def r_box_A6 : ℝ := 1 / (100000 * rc_A6)

/-- Endpoint ball radius `r_H_A6 = 1 / (100000 * rc_A6)` for all four endpoint inverse maps. -/
def r_H_A6 : ℝ := 1 / (100000 * rc_A6)

def v1_A6 : Euc 2 := WithLp.toLp 2 ![(-1 / 2 : ℝ), 0]
def v2_A6 : Euc 2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]

lemma yG_A6_ge : 30 ≤ yG_A6 := by unfold yG_A6; linarith [W_H_A6_ge_ten]
lemma rc_A6_ge : 33 ≤ rc_A6 := by unfold rc_A6; linarith [yG_A6_ge]
lemma rc_A6_pos : 0 < rc_A6 := by linarith [rc_A6_ge]
lemma sG_A6_pos : 0 < sG_A6 := by unfold sG_A6; linarith [R_L_A6_pos, rc_A6_pos]
lemma sG_A6_lt : sG_A6 < 4 * rc_A6 := by unfold sG_A6 R_L_A6 η_L_A6; linarith [rc_A6_ge]
lemma r_box_A6_pos : 0 < r_box_A6 := div_pos one_pos (mul_pos (by norm_num) rc_A6_pos)
lemma r_H_A6_pos : 0 < r_H_A6 := r_box_A6_pos
lemma r_box_A6_lt : r_box_A6 < 1 / 1000000 := by
  unfold r_box_A6; rw [div_lt_div_iff₀ (mul_pos (by norm_num) rc_A6_pos) (by norm_num)]; linarith [rc_A6_ge]
lemma r_H_A6_lt : r_H_A6 < 1 / 1000000 := r_box_A6_lt

lemma norm_v1_A6 : ‖v1_A6‖ = 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [v1_A6, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h : ((-1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

lemma norm_v2_A6 : ‖v2_A6‖ = 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [v2_A6, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h : ((1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Rational Möbius map `S² → S²` sending `neckSouthStereo⁻¹ (ξ₀, ξ₁) ↦ sphereS2HemispherePlus (4 - ξ₁, -ξ₀)`
identically on all of `S² \ {N}` and `southPoleS2 ↦ σ₊(4, 0)`. -/
def mobiusTo4Den_A6 (w : Euc 3) : ℝ := 21 - 13 * w 2 - 16 * w 1

def mobiusTo4_A6 (w : Euc 3) : Euc 3 :=
  let d := mobiusTo4Den_A6 w
  WithLp.toLp 2 ![(8 - 8 * w 2 - 4 * w 1) / d, (-4 * w 0) / d, (-19 + 11 * w 2 + 16 * w 1) / d]

def mobiusTo4InvDen_A6 (y : Euc 3) : ℝ := 21 + 19 * y 2 - 8 * y 0

def mobiusTo4Inv_A6 (y : Euc 3) : Euc 3 :=
  let d := mobiusTo4InvDen_A6 y
  WithLp.toLp 2 ![(-4 * y 1) / d, (16 + 16 * y 2 - 4 * y 0) / d, (13 + 11 * y 2 - 8 * y 0) / d]

lemma mobiusTo4Den_A6_pos {w : Euc 3} (hw : w ∈ SphereS2) : 0 < mobiusTo4Den_A6 w := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hcs : (13 * w 2 + 16 * w 1) ^ 2 ≤ 425 * (w 2 ^ 2 + w 1 ^ 2) := by
    have : 425 * (w 2 ^ 2 + w 1 ^ 2) - (13 * w 2 + 16 * w 1) ^ 2 = (16 * w 2 - 13 * w 1) ^ 2 := by ring
    nlinarith [sq_nonneg (16 * w 2 - 13 * w 1)]
  have hlt : (13 * w 2 + 16 * w 1) ^ 2 < 21 ^ 2 := by nlinarith [sq_nonneg (w 0)]
  unfold mobiusTo4Den_A6; nlinarith

lemma mobiusTo4InvDen_A6_pos {y : Euc 3} (hy : y ∈ SphereS2) : 0 < mobiusTo4InvDen_A6 y := by
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hy)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hcs : (-19 * y 2 + 8 * y 0) ^ 2 ≤ 425 * (y 2 ^ 2 + y 0 ^ 2) := by
    have : 425 * (y 2 ^ 2 + y 0 ^ 2) - (-19 * y 2 + 8 * y 0) ^ 2 = (8 * y 2 + 19 * y 0) ^ 2 := by ring
    nlinarith [sq_nonneg (8 * y 2 + 19 * y 0)]
  have hlt : (-19 * y 2 + 8 * y 0) ^ 2 < 21 ^ 2 := by nlinarith [sq_nonneg (y 1)]
  unfold mobiusTo4InvDen_A6; nlinarith

lemma mobiusTo4_A6_mem_sphere {w : Euc 3} (hw : w ∈ SphereS2) : mobiusTo4_A6 w ∈ SphereS2 := by
  have hd := (mobiusTo4Den_A6_pos hw).ne'
  have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  rw [SphereS2, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [mobiusTo4_A6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : ((8 - 8 * w 2 - 4 * w 1) / mobiusTo4Den_A6 w) ^ 2 +
      ((-4 * w 0) / mobiusTo4Den_A6 w) ^ 2 +
      ((-19 + 11 * w 2 + 16 * w 1) / mobiusTo4Den_A6 w) ^ 2 = 1 := by
    field_simp [hd]
    unfold mobiusTo4Den_A6
    have hid : (8 - 8 * w 2 - 4 * w 1) ^ 2 + (-4 * w 0) ^ 2 + (-19 + 11 * w 2 + 16 * w 1) ^ 2 -
        (21 - 13 * w 2 - 16 * w 1) ^ 2 = 16 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - 1) := by ring
    linarith
  rw [hsum, Real.sqrt_one]

lemma mobiusTo4Inv_A6_mobiusTo4_A6 {w : Euc 3} (hd : mobiusTo4Den_A6 w ≠ 0) :
    mobiusTo4Inv_A6 (mobiusTo4_A6 w) = w := by
  have hdinv : mobiusTo4InvDen_A6 (mobiusTo4_A6 w) = 16 / mobiusTo4Den_A6 w := by
    unfold mobiusTo4InvDen_A6 mobiusTo4_A6
    change 21 + 19 * ((-19 + 11 * w 2 + 16 * w 1) / mobiusTo4Den_A6 w) -
      8 * ((8 - 8 * w 2 - 4 * w 1) / mobiusTo4Den_A6 w) = 16 / mobiusTo4Den_A6 w
    field_simp [hd]; unfold mobiusTo4Den_A6; ring
  have hdinv_ne : mobiusTo4InvDen_A6 (mobiusTo4_A6 w) ≠ 0 := by rw [hdinv]; exact div_ne_zero (by norm_num) hd
  ext i; fin_cases i
  · unfold mobiusTo4Inv_A6; rw [hdinv]; unfold mobiusTo4_A6
    change (-4 * (-4 * w 0 / mobiusTo4Den_A6 w)) / (16 / mobiusTo4Den_A6 w) = w 0
    field_simp [hd]; ring
  · unfold mobiusTo4Inv_A6; rw [hdinv]; unfold mobiusTo4_A6
    change (16 + 16 * ((-19 + 11 * w 2 + 16 * w 1) / mobiusTo4Den_A6 w) -
      4 * ((8 - 8 * w 2 - 4 * w 1) / mobiusTo4Den_A6 w)) / (16 / mobiusTo4Den_A6 w) = w 1
    field_simp [hd]; unfold mobiusTo4Den_A6; ring
  · unfold mobiusTo4Inv_A6; rw [hdinv]; unfold mobiusTo4_A6
    change (13 + 11 * ((-19 + 11 * w 2 + 16 * w 1) / mobiusTo4Den_A6 w) -
      8 * ((8 - 8 * w 2 - 4 * w 1) / mobiusTo4Den_A6 w)) / (16 / mobiusTo4Den_A6 w) = w 2
    field_simp [hd]; unfold mobiusTo4Den_A6; ring

lemma mobiusTo4_A6_southPole :
    mobiusTo4_A6 southPoleS2.1 = sphereS2HemispherePlus (WithLp.toLp 2 ![(4 : ℝ), 0]) := by
  ext i; fin_cases i
  · change (8 - 8 * (-1 : ℝ) - 4 * 0) / (21 - 13 * (-1) - 16 * 0) = 2 * 4 / (1 + 4 ^ 2 + 0 ^ 2); norm_num
  · change (-4 * (0 : ℝ)) / (21 - 13 * (-1) - 16 * 0) = 2 * 0 / (1 + 4 ^ 2 + 0 ^ 2); norm_num
  · change (-19 + 11 * (-1 : ℝ) + 16 * 0) / (21 - 13 * (-1) - 16 * 0) = (1 - 4 ^ 2 - 0 ^ 2) / (1 + 4 ^ 2 + 0 ^ 2); norm_num

/-- Exact stereographic identity: `mobiusTo4_A6 w = σ₊(4 - ξ₁, -ξ₀)` where `ξ = neckSouthStereo w`! -/
lemma mobiusTo4_A6_of_neckSouthStereo {w : SphereS2} (hw : w.1 2 < 1) :
    let ξ := neckSouthStereo w.1
    mobiusTo4_A6 w.1 = sphereS2HemispherePlus (WithLp.toLp 2 ![4 - ξ 1, -ξ 0]) := by
  intro ξ
  have h1w : 0 < 1 - w.1 2 := by linarith
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hd_pos := mobiusTo4Den_A6_pos w.2
  have hden_pos : 0 < stereoDenom (WithLp.toLp 2 ![4 - ξ 1, -ξ 0]) := by
    unfold stereoDenom; positivity
  have hξ0 : ξ 0 = 2 * w.1 0 / (1 - w.1 2) := rfl
  have hξ1 : ξ 1 = 2 * w.1 1 / (1 - w.1 2) := rfl
  have hst_eq : stereoDenom (WithLp.toLp 2 ![4 - ξ 1, -ξ 0]) = mobiusTo4Den_A6 w.1 / (1 - w.1 2) := by
    unfold stereoDenom mobiusTo4Den_A6
    change 1 + (4 - ξ 1) ^ 2 + (-ξ 0) ^ 2 = (21 - 13 * w.1 2 - 16 * w.1 1) / (1 - w.1 2)
    rw [hξ0, hξ1]; field_simp [h1w.ne']
    have : 4 * (w.1 0 ^ 2 + w.1 1 ^ 2) = 4 * (1 - w.1 2 ^ 2) := by linarith
    nlinarith
  ext i; fin_cases i
  · change (8 - 8 * w.1 2 - 4 * w.1 1) / mobiusTo4Den_A6 w.1 =
      2 * (4 - ξ 1) / stereoDenom (WithLp.toLp 2 ![4 - ξ 1, -ξ 0])
    rw [hst_eq, hξ1]; field_simp [hd_pos.ne', h1w.ne']; ring
  · change (-4 * w.1 0) / mobiusTo4Den_A6 w.1 =
      2 * (-ξ 0) / stereoDenom (WithLp.toLp 2 ![4 - ξ 1, -ξ 0])
    rw [hst_eq, hξ0]; field_simp [hd_pos.ne', h1w.ne']; ring
  · change (-19 + 11 * w.1 2 + 16 * w.1 1) / mobiusTo4Den_A6 w.1 =
      (1 - (4 - ξ 1) ^ 2 - (-ξ 0) ^ 2) / stereoDenom (WithLp.toLp 2 ![4 - ξ 1, -ξ 0])
    rw [hst_eq, hξ0, hξ1]; field_simp [hd_pos.ne', h1w.ne']
    have : 4 * (w.1 0 ^ 2 + w.1 1 ^ 2) = 4 * (1 - w.1 2 ^ 2) := by linarith
    nlinarith

lemma contDiffAt_mobiusTo4_A6 {w : Euc 3} (hw : mobiusTo4Den_A6 w ≠ 0) :
    ContDiffAt ℝ ∞ mobiusTo4_A6 w := by
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ mobiusTo4Den_A6 w :=
    (contDiffAt_const.sub (contDiffAt_const.mul (hc 2))).sub (contDiffAt_const.mul (hc 1))
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![(8 - 8 * x 2 - 4 * x 1) / mobiusTo4Den_A6 x,
        (-4 * x 0) / mobiusTo4Den_A6 x,
        (-19 + 11 * x 2 + 16 * x 1) / mobiusTo4Den_A6 x]) w :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => (((contDiffAt_const.sub (contDiffAt_const.mul (hc 2))).sub (contDiffAt_const.mul (hc 1))).div hd hw)
      | 1 => ((contDiffAt_const.mul (hc 0)).div hd hw)
      | 2 => (((contDiffAt_const.add (contDiffAt_const.mul (hc 2))).add (contDiffAt_const.mul (hc 1))).div hd hw)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

lemma contDiffAt_mobiusTo4Inv_A6 {y : Euc 3} (hy : mobiusTo4InvDen_A6 y ≠ 0) :
    ContDiffAt ℝ ∞ mobiusTo4Inv_A6 y := by
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ mobiusTo4InvDen_A6 y :=
    (contDiffAt_const.add (contDiffAt_const.mul (hc 2))).sub (contDiffAt_const.mul (hc 0))
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![(-4 * x 1) / mobiusTo4InvDen_A6 x,
        (16 + 16 * x 2 - 4 * x 0) / mobiusTo4InvDen_A6 x,
        (13 + 11 * x 2 - 8 * x 0) / mobiusTo4InvDen_A6 x]) y :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => ((contDiffAt_const.mul (hc 1)).div hd hy)
      | 1 => (((contDiffAt_const.add (contDiffAt_const.mul (hc 2))).sub (contDiffAt_const.mul (hc 0))).div hd hy)
      | 2 => (((contDiffAt_const.add (contDiffAt_const.mul (hc 2))).sub (contDiffAt_const.mul (hc 0))).div hd hy)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp y hpi

private lemma sphereS2HemispherePlus_inj_A6 : Function.Injective sphereS2HemispherePlus := by
  intro u v h
  have hden (x : Euc 2) : 0 < stereoDenom x := by unfold stereoDenom; positivity
  have h1z (x : Euc 2) : 1 + sphereS2HemispherePlus x 2 = 2 / stereoDenom x := by
    change 1 + (1 - x 0 ^ 2 - x 1 ^ 2) / stereoDenom x = 2 / stereoDenom x
    have hd := (hden x).ne'; field_simp [hd]; unfold stereoDenom; ring
  have hinv (x : Euc 2) (i : Fin 2) : sphereS2HemispherePlus x i.castSucc / (1 + sphereS2HemispherePlus x 2) = x i := by
    rw [h1z]; fin_cases i
    · change (2 * x 0 / stereoDenom x) / (2 / stereoDenom x) = x 0; field_simp [(hden x).ne']
    · change (2 * x 1 / stereoDenom x) / (2 / stereoDenom x) = x 1; field_simp [(hden x).ne']
  ext i; rw [← hinv u i, ← hinv v i, h]

/-- Base partner sphere `G0_A6`: `S² × {σ₊(yG_A6 - v₁, -sG_A6 * v₀)}` reparametrized on `S²` by `mobiusTo4_A6`. -/
def G0_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  let hemi : Euc 2 → Euc 3 := fun v => sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v 1, -sG_A6 * v 0])
  have hhemi_mem : ∀ v, hemi v ∈ SphereS2 := fun _ => sphereS2HemispherePlus_mem_sphere _
  have hhemi_cd : ContDiff ℝ ∞ hemi := by
    refine contDiff_sphereS2HemispherePlus.comp ?_
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hhemi_inj : Function.Injective hemi := fun u v h => by
    have h1 := sphereS2HemispherePlus_inj_A6 h
    have h0 := congrArg (fun z : Euc 2 => z 0) h1
    have h2 := congrArg (fun z : Euc 2 => z 1) h1
    change yG_A6 - u 1 = yG_A6 - v 1 at h0
    change -sG_A6 * u 0 = -sG_A6 * v 0 at h2
    ext i; fin_cases i
    · exact mul_left_cancel₀ (neg_ne_zero.mpr sG_A6_pos.ne') h2
    · change u 1 = v 1; linarith
  let frm : SphereS2 × ClosedD2 → SphereS2 × SphereS2 := fun p =>
    (⟨mobiusTo4_A6 p.1.1, mobiusTo4_A6_mem_sphere p.1.2⟩, ⟨hemi p.2.1, hhemi_mem p.2.1⟩)
  have hfrm_cont : Continuous frm := by
    have h1 : Continuous (fun p : SphereS2 × ClosedD2 => (⟨mobiusTo4_A6 p.1.1, mobiusTo4_A6_mem_sphere p.1.2⟩ : SphereS2)) :=
      Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p =>
        (contDiffAt_mobiusTo4_A6 (mobiusTo4Den_A6_pos p.1.2).ne').continuousAt.comp
          (continuous_subtype_val.comp continuous_fst).continuousAt) _
    have h2 : Continuous (fun p : SphereS2 × ClosedD2 => (⟨hemi p.2.1, hhemi_mem p.2.1⟩ : SphereS2)) :=
      Continuous.subtype_mk (hhemi_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _
    exact h1.prodMk h2
  have hfrm_inj : Function.Injective frm := by
    rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ hEq
    have h1 := congrArg (fun p : SphereS2 × SphereS2 => p.1.1) hEq
    have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
    change mobiusTo4_A6 w₁.1 = mobiusTo4_A6 w₂.1 at h1
    have hw : w₁ = w₂ := Subtype.ext (by
      have := congrArg mobiusTo4Inv_A6 h1
      rwa [mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w₁.2).ne',
        mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w₂.2).ne'] at this)
    exact Prod.ext hw (Subtype.ext (hhemi_inj h2))
  let ext : Euc 3 × Euc 2 → SphereS2 × SphereS2 := fun p =>
    if hx : p.1 ≠ 0 then
      (⟨mobiusTo4_A6 (unitVec3 p.1), mobiusTo4_A6_mem_sphere (unitVec3_mem_sphere hx)⟩,
       ⟨hemi p.2, hhemi_mem p.2⟩)
    else (Core.northPoleS2, Core.northPoleS2)
  { framing := ⟨frm, hfrm_cont⟩
    disjoint_K := Set.disjoint_empty _
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hfrm_inj h⟩
    extMap := ext
    contMDiffOn_extMap := by
      have hf1 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => mobiusTo4_A6 (unitVec3 p.1)) annularSphereDomain := fun p hp =>
        ((contDiffAt_mobiusTo4_A6 (mobiusTo4Den_A6_pos (unitVec3_mem_sphere hp.1)).ne').comp
          (f := fun q : Euc 3 × Euc 2 => unitVec3 q.1) p
          ((contDiffAt_unitVec3 hp.1).comp p contDiffAt_fst)).contDiffWithinAt
      exact contMDiffOn_S2xS2_of_euc3_A7 hf1 (hhemi_cd.comp contDiff_snd).contDiffOn
        (fun p hp => mobiusTo4_A6_mem_sphere (unitVec3_mem_sphere hp.1))
        (fun p _ => hhemi_mem p.2) ext
        (fun p hp => by have hne : p.1 ≠ 0 := hp.1; dsimp only [ext]; rw [dite_eq_left hne]; exact ⟨rfl, rfl⟩)
    extMap_eq := fun w v => by
      have hx : w.1 ≠ 0 := fun h0 => by
        have h1 := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h1; norm_num at h1
      dsimp only [ext, frm]; rw [dite_eq_left hx]
      exact Prod.ext (Subtype.ext (congrArg mobiusTo4_A6 (unitVec3_of_mem_sphere w.2))) rfl }

lemma G0_A6_framing_inj : Function.Injective G0_A6.framing := by
  rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ hEq
  have h1 := congrArg (fun p : SphereS2 × SphereS2 => p.1.1) hEq
  have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
  change mobiusTo4_A6 w₁.1 = mobiusTo4_A6 w₂.1 at h1
  have hw : w₁ = w₂ := Subtype.ext (by
    have := congrArg mobiusTo4Inv_A6 h1
    rwa [mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w₁.2).ne',
      mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w₂.2).ne'] at this)
  have h2' := sphereS2HemispherePlus_inj_A6 h2
  have hv0 := congrArg (fun z : Euc 2 => z 1) h2'
  have hv1 := congrArg (fun z : Euc 2 => z 0) h2'
  change -sG_A6 * v₁.1 0 = -sG_A6 * v₂.1 0 at hv0
  change yG_A6 - v₁.1 1 = yG_A6 - v₂.1 1 at hv1
  refine Prod.ext hw (Subtype.ext (by ext i; fin_cases i; exact mul_left_cancel₀ (neg_ne_zero.mpr sG_A6_pos.ne') hv0; change v₁.1 1 = v₂.1 1; linarith))

lemma G0_A6_extMap_apply {w : Euc 3} (hw : w ≠ 0) (v : Euc 2) :
    G0_A6.extMap (w, v) =
      (⟨mobiusTo4_A6 (unitVec3 w), mobiusTo4_A6_mem_sphere (unitVec3_mem_sphere hw)⟩,
       ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v 1, -sG_A6 * v 0]), sphereS2HemispherePlus_mem_sphere _⟩) := by
  dsimp only [G0_A6]; rw [dite_eq_left hw]

lemma G0_A6_bijective_fderiv (w : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G0_A6.framing (w, v)) ∘ annularSphereLocalFramedMap4D G0_A6 w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  let p := G0_A6.framing (w, v)
  let ec := chartAt Euc4 p
  have hF_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (annularSphereLocalFramedMap4D G0_A6 w) :=
    contMDiff_annularSphereLocalFramedMap4D G0_A6 w
  have hF_z0 : annularSphereLocalFramedMap4D G0_A6 w z₀ = p := by
    change G0_A6.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = G0_A6.framing (w, v)
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G0_A6.extMap_eq w v
  have hF_cd : ContDiffAt ℝ ∞ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w) z₀ := by
    have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
    have hmd := ((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
      (ec.open_source.mem_nhds (hF_z0.symm ▸ mem_chart_source Euc4 p))).comp z₀ hF_md.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hmd
  -- Build explicit smooth local left inverse `L_inv : Euc4 → Euc4` of `ec ∘ annularSphereLocalFramedMap4D G0_A6 w`!
  have : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by simp [Euc3]⟩
  let U₁ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p.1))).repr
  let U₂ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p.2))).repr
  let s1 : Euc4 → Euc 3 := fun y =>
    stereoInvFunAux (-p.1 : Euc 3) ((U₁.symm (euc4ToEuc2Prod y).1 : (ℝ ∙ (-p.1 : Euc 3))ᗮ) : Euc 3)
  let s2 : Euc4 → Euc 3 := fun y =>
    stereoInvFunAux (-p.2 : Euc 3) ((U₂.symm (euc4ToEuc2Prod y).2 : (ℝ ∙ (-p.2 : Euc 3))ᗮ) : Euc 3)
  let Linv : Euc4 → Euc4 := fun y =>
    let u₁ := sphereLocalInv4D w (mobiusTo4Inv_A6 (s1 y))
    let qy := s2 y 0 / (1 + s2 y 2)
    let qx := s2 y 1 / (1 + s2 y 2)
    euc2ProdToEuc4 (u₁, WithLp.toLp 2 ![-qx / sG_A6, yG_A6 - qy])
  have hs_eq : ∀ y : Euc4, ((ec.symm y).1.1 = s1 y ∧ (ec.symm y).2.1 = s2 y) := fun y => ⟨rfl, rfl⟩
  have hs1_cd : ContDiff ℝ ∞ s1 :=
    (contDiff_stereoInvFunAux (m := ∞)).comp
      ((ℝ ∙ (-p.1 : Euc 3))ᗮ.subtypeL.contDiff.comp (U₁.symm.contDiff.comp (contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff)))
  have hs2_cd : ContDiff ℝ ∞ s2 :=
    (contDiff_stereoInvFunAux (m := ∞)).comp
      ((ℝ ∙ (-p.2 : Euc 3))ᗮ.subtypeL.contDiff.comp (U₂.symm.contDiff.comp (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)))
  have hs1_p : s1 (ec p) = p.1.1 := by rw [← (hs_eq (ec p)).1, ec.left_inv (mem_chart_source Euc4 p)]
  have hs2_p : s2 (ec p) = p.2.1 := by rw [← (hs_eq (ec p)).2, ec.left_inv (mem_chart_source Euc4 p)]
  have hp2_den : 0 < 1 + p.2.1 2 := by
    change 0 < 1 + (1 - (yG_A6 - v.1 1) ^ 2 - (-sG_A6 * v.1 0) ^ 2) / stereoDenom _
    have hd : 0 < stereoDenom (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) := by unfold stereoDenom; positivity
    have heq : 1 + (1 - (yG_A6 - v.1 1) ^ 2 - (-sG_A6 * v.1 0) ^ 2) /
        stereoDenom (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) =
        2 / stereoDenom (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) := by
      have hd_eq : stereoDenom (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) =
          1 + (yG_A6 - v.1 1) ^ 2 + (-sG_A6 * v.1 0) ^ 2 := by
        unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_div_iff hd.ne', add_mul, one_mul, div_mul_cancel₀ _ hd.ne', hd_eq]; ring
    rw [heq]; positivity
  have hLinv_cd : ContDiffAt ℝ ∞ Linv (ec p) := by
    have hminv_cd : ContDiffAt ℝ ∞ (fun y => mobiusTo4Inv_A6 (s1 y)) (ec p) :=
      (contDiffAt_mobiusTo4Inv_A6 (by rw [hs1_p]; exact (mobiusTo4InvDen_A6_pos p.1.2).ne')).comp (ec p) hs1_cd.contDiffAt
    have hu1_cd : ContDiffAt ℝ ∞ (fun y => sphereLocalInv4D w (mobiusTo4Inv_A6 (s1 y))) (ec p) := by
      have hval : mobiusTo4Inv_A6 (s1 (ec p)) = w.1 := by
        rw [hs1_p]; exact mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w.2).ne'
      have hsp_at : ContDiffAt ℝ ∞ (sphereLocalInv4D w) (mobiusTo4Inv_A6 (s1 (ec p))) := by
        rw [hval]; exact contDiffAt_sphereLocalInv4D w
      exact hsp_at.comp (ec p) hminv_cd
    have hs2_c (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => s2 y j) (ec p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (ec p) hs2_cd.contDiffAt
    have hden_cd : ContDiffAt ℝ ∞ (fun y => 1 + s2 y 2) (ec p) := contDiffAt_const.add (hs2_c 2)
    have hden_ne : 1 + s2 (ec p) 2 ≠ 0 := by rw [hs2_p]; exact hp2_den.ne'
    have hqy_cd : ContDiffAt ℝ ∞ (fun y => s2 y 0 / (1 + s2 y 2)) (ec p) := (hs2_c 0).div hden_cd hden_ne
    have hqx_cd : ContDiffAt ℝ ∞ (fun y => s2 y 1 / (1 + s2 y 2)) (ec p) := (hs2_c 1).div hden_cd hden_ne
    have hv_cd : ContDiffAt ℝ ∞ (fun y => WithLp.toLp 2 ![-(s2 y 1 / (1 + s2 y 2)) / sG_A6,
        yG_A6 - s2 y 0 / (1 + s2 y 2)]) (ec p) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp (ec p)
        (contDiffAt_pi.mpr fun i => match i with
          | 0 => hqx_cd.neg.div_const sG_A6
          | 1 => contDiffAt_const.sub hqy_cd)
    exact euc2ProdCLE_A6.contDiff.contDiffAt.comp (ec p) (hu1_cd.prodMk hv_cd)
  have hev_id : (Linv ∘ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w)) =ᶠ[𝓝 z₀] id := by
    have hmem : ∀ᶠ z in 𝓝 z₀, annularSphereLocalFramedMap4D G0_A6 w z ∈ ec.source :=
      hF_md.continuous.continuousAt.preimage_mem_nhds (ec.open_source.mem_nhds (hF_z0.symm ▸ mem_chart_source Euc4 p))
    filter_upwards [hmem] with z hz_src
    have hsp_mem := sphereLocalParam4D_mem_sphere w (euc4ToEuc2Prod z).1
    have hsp_ne : sphereLocalParam4D w (euc4ToEuc2Prod z).1 ≠ 0 := fun h0 => by
      have h := mem_sphere_zero_iff_norm.mp hsp_mem; rw [h0, norm_zero] at h; norm_num at h
    have hF_eq : annularSphereLocalFramedMap4D G0_A6 w z =
        (⟨mobiusTo4_A6 (sphereLocalParam4D w (euc4ToEuc2Prod z).1), mobiusTo4_A6_mem_sphere hsp_mem⟩,
         ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - (euc4ToEuc2Prod z).2 1, -sG_A6 * (euc4ToEuc2Prod z).2 0]),
          sphereS2HemispherePlus_mem_sphere _⟩) := by
      change G0_A6.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
      rw [G0_A6_extMap_apply hsp_ne]
      exact Prod.ext (Subtype.ext (congrArg mobiusTo4_A6 (unitVec3_of_mem_sphere hsp_mem))) rfl
    have hs1_z : s1 (ec (annularSphereLocalFramedMap4D G0_A6 w z)) = mobiusTo4_A6 (sphereLocalParam4D w (euc4ToEuc2Prod z).1) := by
      rw [← (hs_eq _).1, ec.left_inv hz_src, hF_eq]
    have hs2_z : s2 (ec (annularSphereLocalFramedMap4D G0_A6 w z)) =
        sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - (euc4ToEuc2Prod z).2 1, -sG_A6 * (euc4ToEuc2Prod z).2 0]) := by
      rw [← (hs_eq _).2, ec.left_inv hz_src, hF_eq]
    have hu1_z : sphereLocalInv4D w (mobiusTo4Inv_A6 (s1 (ec (annularSphereLocalFramedMap4D G0_A6 w z)))) =
        (euc4ToEuc2Prod z).1 := by
      rw [hs1_z, mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos hsp_mem).ne']
      exact sphereLocalInv4D_sphereLocalParam4D_self w (euc4ToEuc2Prod z).1
    have hst_inv (a b : ℝ) :
        let s := sphereS2HemispherePlus (WithLp.toLp 2 ![a, b])
        s 0 / (1 + s 2) = a ∧ s 1 / (1 + s 2) = b := by
      intro s
      have hd : 0 < stereoDenom (WithLp.toLp 2 ![a, b]) := by unfold stereoDenom; positivity
      have h1z : 1 + s 2 = 2 / stereoDenom (WithLp.toLp 2 ![a, b]) := by
        change 1 + (1 - a ^ 2 - b ^ 2) / stereoDenom (WithLp.toLp 2 ![a, b]) = _
        field_simp [hd.ne']; unfold stereoDenom
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      constructor
      · change (2 * a / stereoDenom (WithLp.toLp 2 ![a, b])) / (1 + s 2) = a; rw [h1z]; field_simp [hd.ne']
      · change (2 * b / stereoDenom (WithLp.toLp 2 ![a, b])) / (1 + s 2) = b; rw [h1z]; field_simp [hd.ne']
    have hpair := hst_inv (yG_A6 - (euc4ToEuc2Prod z).2 1) (-sG_A6 * (euc4ToEuc2Prod z).2 0)
    change Linv (ec (annularSphereLocalFramedMap4D G0_A6 w z)) = z
    dsimp only [Linv]
    rw [hu1_z, hs2_z, hpair.1, hpair.2]
    have hv_eq : (WithLp.toLp 2 ![-(-sG_A6 * (euc4ToEuc2Prod z).2 0) / sG_A6,
        yG_A6 - (yG_A6 - (euc4ToEuc2Prod z).2 1)] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i
      · change -(-sG_A6 * (euc4ToEuc2Prod z).2 0) / sG_A6 = (euc4ToEuc2Prod z).2 0
        field_simp [sG_A6_pos.ne']
      · change yG_A6 - (yG_A6 - (euc4ToEuc2Prod z).2 1) = (euc4ToEuc2Prod z).2 1; ring
    rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hcomp_d : HasFDerivAt (Linv ∘ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w))
      ((fderiv ℝ Linv (ec p)).comp (fderiv ℝ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w) z₀)) z₀ := by
    have hL : HasFDerivAt Linv (fderiv ℝ Linv (ec (annularSphereLocalFramedMap4D G0_A6 w z₀)))
        (ec (annularSphereLocalFramedMap4D G0_A6 w z₀)) := by
      rw [hF_z0]; exact (hLinv_cd.differentiableAt (by simp)).hasFDerivAt
    have h := hL.comp z₀ (hF_cd.differentiableAt (by simp)).hasFDerivAt
    rwa [hF_z0] at h
  have hid_d : HasFDerivAt (Linv ∘ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w))
      (ContinuousLinearMap.id ℝ Euc4) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hev_id
  have hEq_fd := hcomp_d.unique hid_d
  have hinj : Function.Injective (fderiv ℝ (ec ∘ annularSphereLocalFramedMap4D G0_A6 w) z₀) := by
    intro u₁ u₂ h
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u₁) hEq_fd
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u₂) hEq_fd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
    rw [← this, ← h2, h]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Orientation-preserving Möbius south-pole boost `SmoothS2Diffeo` for `mobiusSouthParam δ`. -/
def mobiusBoostZDiffeo_A6 {δ : ℝ} (hδ : 0 < δ) : SmoothS2Diffeo :=
  (exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one hδ)).choose

lemma mobiusBoostZDiffeo_A6_toFun {δ : ℝ} (hδ : 0 < δ) (w : Euc 3) :
    (mobiusBoostZDiffeo_A6 hδ).toFun w = mobiusBoostZ (mobiusSouthParam δ) w :=
  (exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one hδ)).choose_spec.1 w

/-- Parametrized partner sphere `G(δ) = G0_A6.reparamS2 (mobiusBoostZ (mobiusSouthParam δ))`. -/
def G_of_delta_A6 {δ : ℝ} (hδ : 0 < δ) : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  G0_A6.reparamS2 (mobiusBoostZDiffeo_A6 hδ)

lemma G_of_delta_A6_bijective_fderiv {δ : ℝ} (hδ : 0 < δ) (w : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G_of_delta_A6 hδ).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (G_of_delta_A6 hδ) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) :=
  G0_A6.reparamS2_bijective_fderiv (mobiusBoostZDiffeo_A6 hδ) G0_A6_bijective_fderiv w v

lemma G_of_delta_A6_framing_inj {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (G_of_delta_A6 hδ).framing := by
  rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ hEq
  have h := G0_A6_framing_inj hEq
  exact Prod.ext ((mobiusBoostZDiffeo_A6 hδ).toHomeomorph.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

lemma G_of_delta_A6_extMap {δ : ℝ} (hδ : 0 < δ) {w : Euc 3} (hw : w ≠ 0) (v : Euc 2) :
    (G_of_delta_A6 hδ).extMap (w, v) =
      (⟨mobiusTo4_A6 (mobiusBoostZ (mobiusSouthParam δ) (unitVec3 w)),
        mobiusTo4_A6_mem_sphere (mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) ⟨unitVec3 w, unitVec3_mem_sphere hw⟩)⟩,
       ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v 1, -sG_A6 * v 0]), sphereS2HemispherePlus_mem_sphere _⟩) := by
  have hm_mem : mobiusBoostZ (mobiusSouthParam δ) (unitVec3 w) ∈ SphereS2 :=
    mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) ⟨unitVec3 w, unitVec3_mem_sphere hw⟩
  have hm_ne : mobiusBoostZ (mobiusSouthParam δ) (unitVec3 w) ≠ 0 := fun h0 => by
    have h := mem_sphere_zero_iff_norm.mp hm_mem; rw [h0, norm_zero] at h; norm_num at h
  change G0_A6.extMap ((mobiusBoostZDiffeo_A6 hδ).toFun (unitVec3 w), v) = _
  rw [mobiusBoostZDiffeo_A6_toFun hδ, G0_A6_extMap_apply hm_ne]
  exact Prod.ext (Subtype.ext (congrArg mobiusTo4_A6 (unitVec3_of_mem_sphere hm_mem))) rfl

lemma G0_A6_framing_second_coord (w : SphereS2) (v : ClosedD2) :
    (G0_A6.framing (w, v)).2.1 =
      sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) := rfl

/-- Any point in `Set.range (G_of_delta_A6 hδ).framing` has second factor `σ₊(y, x₂)` with `y ≥ yG_A6 - 1 > 6 + W_H_A6`,
hence is disjoint from `belt_A6.core`, `whitneyModelOuterOpen`, `collar_A6.b_int`, `discCInf_A6`, and `L_of_params_A6`! -/
lemma G0_A6_second_y_ge {w : SphereS2} {v : ClosedD2} {x : Euc4}
    (hEq : psiS2xS2_A6 x = G0_A6.framing (w, v)) :
    x 1 = yG_A6 - v.1 1 ∧ x 2 = -sG_A6 * v.1 0 ∧ 29 ≤ x 1 := by
  have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
  rw [psiS2xS2_A6_apply] at h2
  change sphereS2HemispherePlus (WithLp.toLp 2 ![x 1, x 2]) =
    sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) at h2
  have hinj := sphereS2HemispherePlus_inj_A6 h2
  have hx1 : x 1 = yG_A6 - v.1 1 := congrArg (fun u : Euc 2 => u 0) hinj
  have hx2 : x 2 = -sG_A6 * v.1 0 := congrArg (fun u : Euc 2 => u 1) hinj
  have hv1 : |v.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  exact ⟨hx1, hx2, by linarith [yG_A6_ge, (abs_le.mp hv1).2]⟩

lemma G_of_delta_A6_disj_bdy {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (Set.range (G_of_delta_A6 hδ).framing) (Set.range (collar_A6.b_int ()).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨q, hq⟩
  have h := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w) (v := v) hq
  have h1 : whitneyInnerParam q.1 1 = 3 / 2 + (1 / 8 : ℝ) * q.1.1.1 1 := rfl
  have hu1 : |q.1.1.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.1.1.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.1.2)
  linarith [h.2.2, (abs_le.mp hu1).2]

lemma G_of_delta_A6_disj_disc {δ : ℝ} (hδ : 0 < δ) (u : ClosedD2) (w : SphereS2) (v : ClosedD2) :
    discCInf_A6.core u ≠ (G_of_delta_A6 hδ).framing (w, v) := by
  intro hEq
  rw [discCInf_A6_core_eq] at hEq
  have h := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w) (v := v) hEq
  have h1 : whitneyInnerCoreEuc4 u.1 1 = 3 / 2 + (1 / 8 : ℝ) * u.1 1 := rfl
  have hu1 : |u.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
  linarith [h.2.2, (abs_le.mp hu1).2]

lemma G_of_delta_A6_disj_L {δ r_L : ℝ} (hδ : 0 < δ) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1)
    (w₁ : SphereS2) (w₂ : SphereS2) (v₂ : ClosedD2) :
    (L_of_params_A6 hδ hrL hrL_le).core w₁ ≠ (G_of_delta_A6 hδ).framing (w₂, v₂) := by
  intro hEq
  rw [L_of_params_A6_core hδ hrL hrL_le] at hEq
  have h := G0_A6_second_y_ge (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w₂) (v := v₂) hEq
  have hs_mem := sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := w₁)
  have hs_ne : sphereLatStretch δ⁻¹ w₁.1 ≠ 0 := fun h0 => by
    have h1 := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h1; norm_num at h1
  have htb := L_base_euc_A6_mem_thinBox hs_ne (by rw [norm_zero]; norm_num)
  linarith [h.2.2, htb.2.2.1]

/-- Any point of `G0_A6.framing (w, v)` with `w ≠ southPoleS2` avoids `collar_A6.K_W` completely! -/
lemma G0_A6_not_mem_KW_of_ne_southPole {w : SphereS2} (hw : w ≠ southPoleS2) (v : ClosedD2) :
    G0_A6.framing (w, v) ∉ collar_A6.K_W := by
  rw [collar_A6_KW_eq]
  rintro ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨x, hxO, hEq⟩)
  · -- Cannot hit `belt_A6.core`: second factor has `y = 1` vs `y ≥ 29`!
    rw [belt_A6_core] at hs
    have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hs
    change sphereS2HemispherePlus (WithLp.toLp 2 ![(1 : ℝ), 0]) =
      sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - v.1 1, -sG_A6 * v.1 0]) at h2
    have h0 := congrArg (fun u : Euc 2 => u 0) (sphereS2HemispherePlus_inj_A6 h2)
    change (1 : ℝ) = yG_A6 - v.1 1 at h0
    have hv1 : |v.1 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
    linarith [yG_A6_ge, (abs_le.mp hv1).2]
  · -- Cannot hit `att_A6.core`: `G0_A6.framing` lies outside `fingerBox_A6`, so `fingerHM_A6 = id` there!
    have hnot : G0_A6.framing (w, v) ∉ psiS2xS2_A6 '' fingerBox_A6 := by
      rintro ⟨x, hxBox, hEq⟩
      have hy := G0_A6_second_y_ge hEq
      have hv1 : |v.1 1| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
      have hx1_le : x 1 ≤ 6 + W_H_A6 := hxBox.2.2.1
      unfold yG_A6 at hy; linarith [(abs_le.mp hv1).2]
    have hfix : fingerHM_A6 (G0_A6.framing (w, v)) = G0_A6.framing (w, v) :=
      fingerHM_A6_eq_self_of_not_mem hnot
    rw [att_A6_core, ← hfix] at hs
    have h0 := fingerHM_A6_injective hs
    rw [att0_A6_core] at h0
    have h1 := congrArg (fun p : SphereS2 × SphereS2 => p.1.1) h0
    change sphereS2HemispherePlus (WithLp.toLp 2 ![(4 : ℝ), 0]) = mobiusTo4_A6 w.1 at h1
    rw [← mobiusTo4_A6_southPole] at h1
    have hinv := congrArg mobiusTo4Inv_A6 h1
    rw [mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos southPoleS2.2).ne',
      mobiusTo4Inv_A6_mobiusTo4_A6 (mobiusTo4Den_A6_pos w.2).ne'] at hinv
    exact hw (Subtype.ext hinv.symm)
  · -- Cannot hit `psiS2xS2_A6 '' whitneyModelOuterOpen`: `|x 1| ≤ 3` vs `x 1 ≥ 29`!
    have hy := G0_A6_second_y_ge hEq
    have hx1_le : |x 1| ≤ 3 := hxO.1.2.1
    linarith [(abs_le.mp hx1_le).2]

/-- Retained north-cap avoidance of `collar_A6.K_W` for `gPos = (G_of_delta_A6 hδ).shiftFrame v1_A6 r₀`. -/
lemma gPos_A6_retained_disj_KW {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) (hb₁ : ‖v1_A6‖ + r₀ ≤ 1)
    (w : SphereS2) (v : ClosedD2) (hw : -1 / 4 < w.1 2) :
    ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).framing (w, v) ∉ collar_A6.K_W := by
  let w' : SphereS2 := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w
  let v' : ClosedD2 := ⟨v1_A6 + r₀ • v.1, by
    rw [mem_closedBall_zero_iff]
    calc ‖v1_A6 + r₀ • v.1‖ ≤ ‖v1_A6‖ + ‖r₀ • v.1‖ := norm_add_le _ _
      _ = ‖v1_A6‖ + r₀ * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v1_A6‖ + r₀ * 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2]
      _ ≤ 1 := by linarith⟩
  have hw'_ne : w' ≠ southPoleS2 := by
    intro hEq
    have h2 : (mobiusBoostZ (mobiusSouthParam δ) w.1) 2 = -1 := by
      have := congrArg (fun s : SphereS2 => s.1 2) hEq
      change ((mobiusBoostZDiffeo_A6 hδ).toFun w.1) 2 = -1 at this
      rwa [mobiusBoostZDiffeo_A6_toFun hδ] at this
    have hμ := mobiusSouthParam_abs_lt_one hδ
    have hden := mobiusBoostZ_denom_pos (w := w) hμ
    change (w.1 2 + mobiusSouthParam δ) / (1 + mobiusSouthParam δ * w.1 2) = -1 at h2
    rw [div_eq_iff hden.ne'] at h2
    have hfac : (1 + mobiusSouthParam δ) * (w.1 2 + 1) = 0 := by linarith
    have h1μ : 0 < 1 + mobiusSouthParam δ := by linarith [(abs_lt.mp hμ).1]
    have hw1 : 0 < w.1 2 + 1 := by linarith
    nlinarith
  exact G0_A6_not_mem_KW_of_ne_southPole hw'_ne v'

/-- Retained south-cap avoidance of `collar_A6.K_W` for `gNeg = ((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀).reverseOrientZ4D`. -/
lemma gNeg_A6_retained_disj_KW {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) (hb₂ : ‖v2_A6‖ + r₀ ≤ 1)
    (w : SphereS2) (v : ClosedD2) (hw : w.1 2 < 1 / 4) :
    (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).framing (w, v) ∉ collar_A6.K_W := by
  let wr : SphereS2 := reflectZSphereS2 w
  let w' : SphereS2 := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph wr
  let v' : ClosedD2 := ⟨v2_A6 + r₀ • (reflectV0ClosedD2 v).1, by
    rw [mem_closedBall_zero_iff]
    calc ‖v2_A6 + r₀ • (reflectV0ClosedD2 v).1‖ ≤ ‖v2_A6‖ + ‖r₀ • (reflectV0ClosedD2 v).1‖ := norm_add_le _ _
      _ = ‖v2_A6‖ + r₀ * ‖(reflectV0ClosedD2 v).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v2_A6‖ + r₀ * 1 := by nlinarith [mem_closedBall_zero_iff.mp (reflectV0ClosedD2 v).2]
      _ ≤ 1 := by linarith⟩
  have hw'_ne : w' ≠ southPoleS2 := by
    intro hEq
    have h2 : (mobiusBoostZ (mobiusSouthParam δ) wr.1) 2 = -1 := by
      have := congrArg (fun s : SphereS2 => s.1 2) hEq
      change ((mobiusBoostZDiffeo_A6 hδ).toFun wr.1) 2 = -1 at this
      rwa [mobiusBoostZDiffeo_A6_toFun hδ] at this
    have hμ := mobiusSouthParam_abs_lt_one hδ
    have hden := mobiusBoostZ_denom_pos (w := wr) hμ
    change (wr.1 2 + mobiusSouthParam δ) / (1 + mobiusSouthParam δ * wr.1 2) = -1 at h2
    rw [div_eq_iff hden.ne'] at h2
    have hfac : (1 + mobiusSouthParam δ) * (wr.1 2 + 1) = 0 := by linarith
    have h1μ : 0 < 1 + mobiusSouthParam δ := by linarith [(abs_lt.mp hμ).1]
    have hwr2 : wr.1 2 = -w.1 2 := rfl
    have hw1 : 0 < wr.1 2 + 1 := by linarith
    nlinarith
  exact G0_A6_not_mem_KW_of_ne_southPole hw'_ne v'

/-- `gPos` (`x₂ = +(R_L_A6 + rc_A6)`) and `gNeg` (`x₂ = -(R_L_A6 + rc_A6)`) have disjoint cores! -/
lemma gPos_A6_disj_gNeg_A6 {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) (hb₁ : ‖v1_A6‖ + r₀ ≤ 1)
    (hb₂ : ‖v2_A6‖ + r₀ ≤ 1) (w₁ w₂ : SphereS2) :
    ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).core w₁ ≠
      (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).core w₂ := by
  intro hEq
  have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
  change sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - (v1_A6 + r₀ • (0 : Euc 2)) 1,
      -sG_A6 * (v1_A6 + r₀ • (0 : Euc 2)) 0]) =
    sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 - (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1,
      -sG_A6 * (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 0]) at h2
  have hinj := congrArg (fun u : Euc 2 => u 1) (sphereS2HemispherePlus_inj_A6 h2)
  change -sG_A6 * (-1 / 2 + r₀ * 0) = -sG_A6 * (1 / 2 + r₀ * (-0)) at hinj
  linarith [sG_A6_pos]

/-! ## Section 3 — Polar Tubular Charts `chart1_A6` and `chart2_A6` -/

def chart1Euc_A6 (z : Euc4) : Euc4 :=
  let θ := Real.pi / 2 + (Real.pi / 4) * (z 3 + 1)
  WithLp.toLp 2 ![4 - z 1, yG_A6 + (rc_A6 - z 2) * Real.cos θ, R_L_A6 + (rc_A6 - z 2) * Real.sin θ, -z 0]

def chart2Euc_A6 (z : Euc4) : Euc4 :=
  let θ := Real.pi + (Real.pi / 4) * (z 3 + 1)
  WithLp.toLp 2 ![4 - z 1, yG_A6 + (rc_A6 - z 2) * Real.cos θ, -R_L_A6 + (rc_A6 - z 2) * Real.sin θ, -z 0]

def chart1_A6 (z : Euc4) : SphereS2 × SphereS2 := psiS2xS2_A6 (fingerH_A6 (chart1Euc_A6 z))
def chart2_A6 (z : Euc4) : SphereS2 × SphereS2 := psiS2xS2_A6 (fingerH_A6 (chart2Euc_A6 z))

lemma chart1_A6_eq_att (z : Euc4) :
    let θ := Real.pi / 2 + (Real.pi / 4) * (z 3 + 1)
    chart1_A6 z = att_A6.extMap
      (sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 + (rc_A6 - z 2) * Real.cos θ, R_L_A6 + (rc_A6 - z 2) * Real.sin θ]),
       WithLp.toLp 2 ![-z 1, -z 0]) := by
  intro θ; rw [att_A6_extMap_psi]; unfold chart1_A6 chart1Euc_A6
  congr 2

lemma chart2_A6_eq_att (z : Euc4) :
    let θ := Real.pi + (Real.pi / 4) * (z 3 + 1)
    chart2_A6 z = att_A6.extMap
      (sphereS2HemispherePlus (WithLp.toLp 2 ![yG_A6 + (rc_A6 - z 2) * Real.cos θ, -R_L_A6 + (rc_A6 - z 2) * Real.sin θ]),
       WithLp.toLp 2 ![-z 1, -z 0]) := by
  intro θ; rw [att_A6_extMap_psi]; unfold chart2_A6 chart2Euc_A6
  congr 2

private lemma chartGenEuc_contDiff_A6 (θ₀ x₂₀ : ℝ) :
    ContDiff ℝ ∞ (fun z : Euc4 =>
      let θ := θ₀ + (Real.pi / 4) * (z 3 + 1)
      WithLp.toLp 2 ![4 - z 1, yG_A6 + (rc_A6 - z 2) * Real.cos θ, x₂₀ + (rc_A6 - z 2) * Real.sin θ, -z 0]) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hθ : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ + (Real.pi / 4) * (z 3 + 1)) :=
    contDiff_const.add (contDiff_const.mul ((hc 3).add contDiff_const))
  have hr : ContDiff ℝ ∞ (fun z : Euc4 => rc_A6 - z 2) := contDiff_const.sub (hc 2)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
    | 0 => contDiff_const.sub (hc 1)
    | 1 => contDiff_const.add (hr.mul (Real.contDiff_cos.comp hθ))
    | 2 => contDiff_const.add (hr.mul (Real.contDiff_sin.comp hθ))
    | 3 => (hc 0).neg)

lemma chart1Euc_A6_contDiff : ContDiff ℝ ∞ chart1Euc_A6 := chartGenEuc_contDiff_A6 (Real.pi / 2) R_L_A6
lemma chart2Euc_A6_contDiff : ContDiff ℝ ∞ chart2Euc_A6 := chartGenEuc_contDiff_A6 Real.pi (-R_L_A6)

lemma chart1_A6_contMDiff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chart1_A6 :=
  psiS2xS2_A6_contMDiff.comp (fingerH_A6_contDiff.comp chart1Euc_A6_contDiff).contMDiff

lemma chart2_A6_contMDiff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chart2_A6 :=
  psiS2xS2_A6_contMDiff.comp (fingerH_A6_contDiff.comp chart2Euc_A6_contDiff).contMDiff

private lemma chartGenEuc_injOn_A6 (θ₀ x₂₀ : ℝ) :
    Set.InjOn (fun z : Euc4 =>
      let θ := θ₀ + (Real.pi / 4) * (z 3 + 1)
      WithLp.toLp 2 ![4 - z 1, yG_A6 + (rc_A6 - z 2) * Real.cos θ, x₂₀ + (rc_A6 - z 2) * Real.sin θ, -z 0])
      {z : Euc4 | |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6} := by
  intro a ha b hb hEq
  have ha0 : a 0 = b 0 := by have := congrArg (fun z : Euc4 => z 3) hEq; change -a 0 = -b 0 at this; linarith
  have ha1 : a 1 = b 1 := by have := congrArg (fun z : Euc4 => z 0) hEq; change 4 - a 1 = 4 - b 1 at this; linarith
  let θa := θ₀ + (Real.pi / 4) * (a 3 + 1)
  let θb := θ₀ + (Real.pi / 4) * (b 3 + 1)
  have hcos : (rc_A6 - a 2) * Real.cos θa = (rc_A6 - b 2) * Real.cos θb := by
    have := congrArg (fun z : Euc4 => z 1) hEq
    change yG_A6 + (rc_A6 - a 2) * Real.cos θa = yG_A6 + (rc_A6 - b 2) * Real.cos θb at this; linarith
  have hsin : (rc_A6 - a 2) * Real.sin θa = (rc_A6 - b 2) * Real.sin θb := by
    have := congrArg (fun z : Euc4 => z 2) hEq
    change x₂₀ + (rc_A6 - a 2) * Real.sin θa = x₂₀ + (rc_A6 - b 2) * Real.sin θb at this; linarith
  have hra : 0 < rc_A6 - a 2 := by linarith [(abs_lt.mp ha.1).2, rc_A6_ge, r_box_A6_lt]
  have hrb : 0 < rc_A6 - b 2 := by linarith [(abs_lt.mp hb.1).2, rc_A6_ge, r_box_A6_lt]
  have hr_sq : (rc_A6 - a 2) ^ 2 = (rc_A6 - b 2) ^ 2 := by
    have h1 : ((rc_A6 - a 2) * Real.cos θa) ^ 2 + ((rc_A6 - a 2) * Real.sin θa) ^ 2 = (rc_A6 - a 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θa
      calc ((rc_A6 - a 2) * Real.cos θa) ^ 2 + ((rc_A6 - a 2) * Real.sin θa) ^ 2
          = (rc_A6 - a 2) ^ 2 * (Real.cos θa ^ 2 + Real.sin θa ^ 2) := by ring
        _ = (rc_A6 - a 2) ^ 2 := by rw [this, mul_one]
    have h2 : ((rc_A6 - b 2) * Real.cos θb) ^ 2 + ((rc_A6 - b 2) * Real.sin θb) ^ 2 = (rc_A6 - b 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θb
      calc ((rc_A6 - b 2) * Real.cos θb) ^ 2 + ((rc_A6 - b 2) * Real.sin θb) ^ 2
          = (rc_A6 - b 2) ^ 2 * (Real.cos θb ^ 2 + Real.sin θb ^ 2) := by ring
        _ = (rc_A6 - b 2) ^ 2 := by rw [this, mul_one]
    rw [← h1, ← h2, hcos, hsin]
  have ha2 : a 2 = b 2 := by nlinarith only [hra, hrb, hr_sq]
  rw [ha2] at hcos hsin
  have hcos' : Real.cos θa = Real.cos θb := mul_left_cancel₀ hrb.ne' hcos
  have hsin' : Real.sin θa = Real.sin θb := mul_left_cancel₀ hrb.ne' hsin
  have hdiff_sin : Real.sin (θa - θb) = 0 := by rw [Real.sin_sub, hsin', hcos']; ring
  have hdiff_cos : Real.cos (θa - θb) = 1 := by
    rw [Real.cos_sub, hcos', hsin', ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θb
  have hdiff_bd : |θa - θb| < Real.pi := by
    have h1 : θa - θb = (Real.pi / 4) * (a 3 - b 3) := by dsimp only [θa, θb]; ring
    rw [h1, abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    have h2 : |a 3 - b 3| < 3 := by
      have ha3 := abs_lt.mp ha.2; have hb3 := abs_lt.mp hb.2
      rw [abs_lt]; constructor <;> linarith [r_box_A6_lt]
    nlinarith [Real.pi_pos]
  have hθ_eq : θa = θb := by
    by_contra hne
    have hd_ne : θa - θb ≠ 0 := sub_ne_zero.mpr hne
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · have hneg : 0 < -(θa - θb) := neg_pos.mpr hlt
      have hlt_pi : -(θa - θb) < Real.pi := by linarith [(abs_lt.mp hdiff_bd).1]
      have hpos := Real.sin_pos_of_pos_of_lt_pi hneg hlt_pi
      rw [Real.sin_neg, hdiff_sin, neg_zero] at hpos; linarith
    · have hlt_pi : θa - θb < Real.pi := (abs_lt.mp hdiff_bd).2
      have hpos := Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi
      linarith
  have ha3 : a 3 = b 3 := by
    have hpi : (Real.pi / 4 : ℝ) ≠ 0 := (div_pos Real.pi_pos (by norm_num)).ne'
    have : (Real.pi / 4) * (a 3 - b 3) = 0 := by dsimp only [θa, θb] at hθ_eq; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpi)
  ext i; fin_cases i; exact ha0; exact ha1; exact ha2; exact ha3

lemma chart1_A6_injOn_box :
    Set.InjOn chart1_A6 {z : Euc4 | |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6} := fun _ ha _ hb hEq =>
  chartGenEuc_injOn_A6 (Real.pi / 2) R_L_A6 ha hb (fingerH_A6_injective (psiS2xS2_A6_injective hEq))

lemma chart2_A6_injOn_box :
    Set.InjOn chart2_A6 {z : Euc4 | |z 2| < r_box_A6 ∧ |z 3| < 1 + r_box_A6} := fun _ ha _ hb hEq =>
  chartGenEuc_injOn_A6 Real.pi (-R_L_A6) ha hb (fingerH_A6_injective (psiS2xS2_A6_injective hEq))

private lemma chartGenEuc_bijective_fderiv_A6 (θ₀ x₂₀ : ℝ) {z : Euc4} (hz2 : |z 2| < r_box_A6) :
    Function.Bijective (fderiv ℝ (fun y : Euc4 =>
      let θ := θ₀ + (Real.pi / 4) * (y 3 + 1)
      WithLp.toLp 2 ![4 - y 1, yG_A6 + (rc_A6 - y 2) * Real.cos θ, x₂₀ + (rc_A6 - y 2) * Real.sin θ, -y 0]) z) := by
  let θ := θ₀ + (Real.pi / 4) * (z 3 + 1)
  let r := rc_A6 - z 2
  have hr : 0 < r := by dsimp only [r]; linarith [(abs_lt.mp hz2).2, rc_A6_ge, r_box_A6_lt]
  let p (i : Fin 4) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hθ_d : HasFDerivAt (fun y : Euc4 => θ₀ + (Real.pi / 4) * (y 3 + 1)) ((Real.pi / 4) • p 3) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) θ₀ z).add (((p 3).hasFDerivAt.add (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z)).const_mul (Real.pi / 4))
    rw [add_zero, zero_add] at h; exact h
  have hr_d : HasFDerivAt (fun y : Euc4 => rc_A6 - y 2) (-(p 2)) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) rc_A6 z).sub (p 2).hasFDerivAt
    rw [zero_sub] at h; exact h
  have hcos_d := (Real.hasDerivAt_cos θ).comp_hasFDerivAt z hθ_d
  have hsin_d := (Real.hasDerivAt_sin θ).comp_hasFDerivAt z hθ_d
  have hc0 : HasFDerivAt (fun y : Euc4 => 4 - y 1) (-(p 1)) z := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (4 : ℝ) z).sub (p 1).hasFDerivAt
    rw [zero_sub] at h; exact h
  have hc1 : HasFDerivAt (fun y : Euc4 => yG_A6 + (rc_A6 - y 2) * Real.cos (θ₀ + (Real.pi / 4) * (y 3 + 1)))
      ((-Real.cos θ) • p 2 + (-r * Real.sin θ * (Real.pi / 4)) • p 3) z := by
    have hm := hr_d.mul hcos_d
    have hadd := (hasFDerivAt_const (𝕜 := ℝ) yG_A6 z).add hm
    have hL : (-Real.cos θ) • p 2 + (-r * Real.sin θ * (Real.pi / 4)) • p 3 =
        0 + (r • ((-Real.sin θ) • ((Real.pi / 4) • p 3)) + Real.cos θ • (-(p 2))) :=
      ContinuousLinearMap.ext fun v => by simp [p]; ring
    rw [hL]; exact hadd
  have hc2 : HasFDerivAt (fun y : Euc4 => x₂₀ + (rc_A6 - y 2) * Real.sin (θ₀ + (Real.pi / 4) * (y 3 + 1)))
      ((-Real.sin θ) • p 2 + (r * Real.cos θ * (Real.pi / 4)) • p 3) z := by
    have hm := hr_d.mul hsin_d
    have hadd := (hasFDerivAt_const (𝕜 := ℝ) x₂₀ z).add hm
    have hL : (-Real.sin θ) • p 2 + (r * Real.cos θ * (Real.pi / 4)) • p 3 =
        0 + (r • ((Real.cos θ) • ((Real.pi / 4) • p 3)) + Real.sin θ • (-(p 2))) :=
      ContinuousLinearMap.ext fun v => by simp [p]; ring
    rw [hL]; exact hadd
  have hc3 : HasFDerivAt (fun y : Euc4 => -y 0) (-(p 0)) z := (p 0).hasFDerivAt.neg
  have hpi : HasFDerivAt (fun y : Euc4 => fun i : Fin 4 =>
      ![4 - y 1, yG_A6 + (rc_A6 - y 2) * Real.cos (θ₀ + (Real.pi / 4) * (y 3 + 1)),
        x₂₀ + (rc_A6 - y 2) * Real.sin (θ₀ + (Real.pi / 4) * (y 3 + 1)), -y 0] i)
      (ContinuousLinearMap.pi fun i : Fin 4 => match i with
        | 0 => -(p 1)
        | 1 => (-Real.cos θ) • p 2 + (-r * Real.sin θ * (Real.pi / 4)) • p 3
        | 2 => (-Real.sin θ) • p 2 + (r * Real.cos θ * (Real.pi / 4)) • p 3
        | 3 => -(p 0)) z :=
    hasFDerivAt_pi.mpr fun i => match i with | 0 => hc0 | 1 => hc1 | 2 => hc2 | 3 => hc3
  have htot : HasFDerivAt (fun y : Euc4 =>
      let θ := θ₀ + (Real.pi / 4) * (y 3 + 1)
      WithLp.toLp 2 ![4 - y 1, yG_A6 + (rc_A6 - y 2) * Real.cos θ, x₂₀ + (rc_A6 - y 2) * Real.sin θ, -y 0])
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 => match i with
          | 0 => -(p 1)
          | 1 => (-Real.cos θ) • p 2 + (-r * Real.sin θ * (Real.pi / 4)) • p 3
          | 2 => (-Real.sin θ) • p 2 + (r * Real.cos θ * (Real.pi / 4)) • p 3
          | 3 => -(p 0))) z :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp z hpi
  rw [htot.fderiv]
  have hinj : Function.Injective (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i : Fin 4 => match i with
        | 0 => -(p 1)
        | 1 => (-Real.cos θ) • p 2 + (-r * Real.sin θ * (Real.pi / 4)) • p 3
        | 2 => (-Real.sin θ) • p 2 + (r * Real.cos θ * (Real.pi / 4)) • p 3
        | 3 => -(p 0))) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h0 : -v 1 = 0 := congrArg (fun u : Euc4 => u 0) hv
    have h1 : -Real.cos θ * v 2 + (-r * Real.sin θ * (Real.pi / 4)) * v 3 = 0 := congrArg (fun u : Euc4 => u 1) hv
    have h2 : -Real.sin θ * v 2 + (r * Real.cos θ * (Real.pi / 4)) * v 3 = 0 := congrArg (fun u : Euc4 => u 2) hv
    have h3 : -v 0 = 0 := congrArg (fun u : Euc4 => u 3) hv
    have hcs := Real.cos_sq_add_sin_sq θ
    have hv2 : v 2 = 0 := by
      have : -(Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 2 =
          Real.cos θ * (-Real.cos θ * v 2 + (-r * Real.sin θ * (Real.pi / 4)) * v 3) +
          Real.sin θ * (-Real.sin θ * v 2 + (r * Real.cos θ * (Real.pi / 4)) * v 3) := by ring
      rw [h1, h2, hcs] at this; linarith
    have hv3 : v 3 = 0 := by
      have : r * (Real.pi / 4) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 3 =
          -Real.sin θ * (-Real.cos θ * v 2 + (-r * Real.sin θ * (Real.pi / 4)) * v 3) +
          Real.cos θ * (-Real.sin θ * v 2 + (r * Real.cos θ * (Real.pi / 4)) * v 3) := by ring
      rw [h1, h2, hcs, mul_one] at this
      have hfac : r * (Real.pi / 4) ≠ 0 := (mul_pos hr (div_pos Real.pi_pos (by norm_num))).ne'
      exact (mul_eq_zero.mp (by linarith)).resolve_left hfac
    ext i; fin_cases i
    · change v 0 = 0; linarith
    · change v 1 = 0; linarith
    · exact hv2
    · exact hv3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma chart1_A6_bijective_fderiv {z : Euc4} (hz2 : |z 2| < r_box_A6) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (chart1_A6 z) ∘ chart1_A6) z) := by
  let x := fingerH_A6 (chart1Euc_A6 z)
  let ec := chartAt Euc4 (psiS2xS2_A6 x)
  have hd_psi : DifferentiableAt ℝ (ec ∘ psiS2xS2_A6) x := by
    have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (psiS2xS2_A6 x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
        (ec.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x psiS2xS2_A6_contMDiff.contMDiffAt)).differentiableAt (by simp)
  have hd_fH : DifferentiableAt ℝ (fingerH_A6 ∘ chart1Euc_A6) z :=
    (fingerH_A6_contDiff.comp chart1Euc_A6_contDiff).differentiable (by simp) z
  change Function.Bijective (fderiv ℝ ((ec ∘ psiS2xS2_A6) ∘ (fingerH_A6 ∘ chart1Euc_A6)) z)
  rw [fderiv_comp z hd_psi hd_fH, fderiv_comp z (fingerH_A6_contDiff.differentiable (by simp) _)
    (chart1Euc_A6_contDiff.differentiable (by simp) z)]
  exact (psiS2xS2_A6_bijective_fderiv x).comp
    ((fingerH_A6_bijective_fderiv _).comp (chartGenEuc_bijective_fderiv_A6 (Real.pi / 2) R_L_A6 hz2))

lemma chart2_A6_bijective_fderiv {z : Euc4} (hz2 : |z 2| < r_box_A6) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (chart2_A6 z) ∘ chart2_A6) z) := by
  let x := fingerH_A6 (chart2Euc_A6 z)
  let ec := chartAt Euc4 (psiS2xS2_A6 x)
  have hd_psi : DifferentiableAt ℝ (ec ∘ psiS2xS2_A6) x := by
    have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (psiS2xS2_A6 x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas hec).contMDiffAt
        (ec.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x psiS2xS2_A6_contMDiff.contMDiffAt)).differentiableAt (by simp)
  have hd_fH : DifferentiableAt ℝ (fingerH_A6 ∘ chart2Euc_A6) z :=
    (fingerH_A6_contDiff.comp chart2Euc_A6_contDiff).differentiable (by simp) z
  change Function.Bijective (fderiv ℝ ((ec ∘ psiS2xS2_A6) ∘ (fingerH_A6 ∘ chart2Euc_A6)) z)
  rw [fderiv_comp z hd_psi hd_fH, fderiv_comp z (fingerH_A6_contDiff.differentiable (by simp) _)
    (chart2Euc_A6_contDiff.differentiable (by simp) z)]
  exact (psiS2xS2_A6_bijective_fderiv x).comp
    ((fingerH_A6_bijective_fderiv _).comp (chartGenEuc_bijective_fderiv_A6 Real.pi (-R_L_A6) hz2))

/-- Sharp lower bound `x₂ > 1` on ALL of `chart1_A6 '' B_box`, giving instant disjointness from
`belt_A6`, `whitneyModelOuterOpen`, `collar_A6.b_int`, `discCInf_A6`, and `chart2_A6 '' B_box`! -/
lemma chart1Euc_A6_x2_gt_one {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1 + r_box_A6) :
    1 < (fingerH_A6 (chart1Euc_A6 z)) 2 := by
  rw [fingerH_A6_x2_coord]
  change 1 < R_L_A6 + (rc_A6 - z 2) * Real.sin (Real.pi / 2 + (Real.pi / 4) * (z 3 + 1))
  let θ := Real.pi / 2 + (Real.pi / 4) * (z 3 + 1)
  have hr_pos : 0 < rc_A6 - z 2 := by linarith [(abs_lt.mp hz2).2, rc_A6_ge, r_box_A6_lt]
  have hr_le : rc_A6 - z 2 < 2 * rc_A6 := by linarith [(abs_lt.mp hz2).1, rc_A6_ge, r_box_A6_lt]
  have hR_val : R_L_A6 = 1 + 1 / 8192 := by unfold R_L_A6 η_L_A6; norm_num
  have hpi4_le : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  by_cases hle : z 3 ≤ 1
  · have hθ_lo : 0 ≤ θ := by dsimp only [θ]; nlinarith [(abs_lt.mp hz3).1, Real.pi_pos, r_box_A6_lt]
    have hθ_hi : θ ≤ Real.pi := by dsimp only [θ]; nlinarith [Real.pi_pos]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_lo hθ_hi
    nlinarith [mul_nonneg hr_pos.le hsin]
  · push Not at hle
    have hα_pos : 0 < (Real.pi / 4) * (z 3 - 1) := mul_pos (div_pos Real.pi_pos (by norm_num)) (by linarith)
    have hα_lt : (Real.pi / 4) * (z 3 - 1) < r_box_A6 := by
      have : z 3 - 1 < r_box_A6 := by linarith [(abs_lt.mp hz3).2]
      nlinarith
    have hθ_eq : θ = (Real.pi / 4) * (z 3 - 1) + Real.pi := by dsimp only [θ]; ring
    have hsin_eq : Real.sin θ = -Real.sin ((Real.pi / 4) * (z 3 - 1)) := by
      rw [hθ_eq, Real.sin_add_pi]
    have hsin_bd : Real.sin ((Real.pi / 4) * (z 3 - 1)) ≤ r_box_A6 :=
      (Real.sin_le hα_pos.le).trans hα_lt.le
    have hprod : (rc_A6 - z 2) * r_box_A6 < 1 / 50000 := by
      have h1 : (2 * rc_A6) * r_box_A6 = 1 / 50000 := by
        unfold r_box_A6; field_simp [rc_A6_pos.ne']; ring
      nlinarith [r_box_A6_pos]
    nlinarith

/-- Sharp upper bound `x₂ < -1` on ALL of `chart2_A6 '' B_box`! -/
lemma chart2Euc_A6_x2_lt_neg_one {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1 + r_box_A6) :
    (fingerH_A6 (chart2Euc_A6 z)) 2 < -1 := by
  rw [fingerH_A6_x2_coord]
  change -R_L_A6 + (rc_A6 - z 2) * Real.sin (Real.pi + (Real.pi / 4) * (z 3 + 1)) < -1
  let θ := Real.pi + (Real.pi / 4) * (z 3 + 1)
  have hr_pos : 0 < rc_A6 - z 2 := by linarith [(abs_lt.mp hz2).2, rc_A6_ge, r_box_A6_lt]
  have hr_le : rc_A6 - z 2 < 2 * rc_A6 := by linarith [(abs_lt.mp hz2).1, rc_A6_ge, r_box_A6_lt]
  have hR_val : R_L_A6 = 1 + 1 / 8192 := by unfold R_L_A6 η_L_A6; norm_num
  have hpi4_le : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  by_cases hge : -1 ≤ z 3
  · have hα_lo : 0 ≤ (Real.pi / 4) * (z 3 + 1) := mul_nonneg (div_pos Real.pi_pos (by norm_num)).le (by linarith)
    have hα_hi : (Real.pi / 4) * (z 3 + 1) ≤ Real.pi := by nlinarith [(abs_lt.mp hz3).2, Real.pi_pos, r_box_A6_lt]
    have hsin_eq : Real.sin θ = -Real.sin ((Real.pi / 4) * (z 3 + 1)) := by
      dsimp only [θ]; rw [add_comm, Real.sin_add_pi]
    have hsin : 0 ≤ Real.sin ((Real.pi / 4) * (z 3 + 1)) := Real.sin_nonneg_of_nonneg_of_le_pi hα_lo hα_hi
    nlinarith [mul_nonneg hr_pos.le hsin]
  · push Not at hge
    have hα_pos : 0 < (Real.pi / 4) * (-1 - z 3) := mul_pos (div_pos Real.pi_pos (by norm_num)) (by linarith)
    have hα_lt : (Real.pi / 4) * (-1 - z 3) < r_box_A6 := by
      have : -1 - z 3 < r_box_A6 := by linarith [(abs_lt.mp hz3).1]
      nlinarith
    have hsin_eq : Real.sin θ = Real.sin ((Real.pi / 4) * (-1 - z 3)) := by
      dsimp only [θ]; rw [add_comm, Real.sin_add_pi, ← Real.sin_neg]; congr 1; ring
    have hsin_bd : Real.sin ((Real.pi / 4) * (-1 - z 3)) ≤ r_box_A6 :=
      (Real.sin_le hα_pos.le).trans hα_lt.le
    have hprod : (rc_A6 - z 2) * r_box_A6 < 1 / 50000 := by
      have h1 : (2 * rc_A6) * r_box_A6 = 1 / 50000 := by
        unfold r_box_A6; field_simp [rc_A6_pos.ne']; ring
      nlinarith [r_box_A6_pos]
    nlinarith

lemma chart1_A6_disj_chart2_A6 {z₁ z₂ : Euc4}
    (h12 : |z₁ 2| < r_box_A6) (h13 : |z₁ 3| < 1 + r_box_A6)
    (h22 : |z₂ 2| < r_box_A6) (h23 : |z₂ 3| < 1 + r_box_A6) :
    chart1_A6 z₁ ≠ chart2_A6 z₂ := by
  intro hEq
  have hx := congrArg (fun x : Euc4 => x 2) (psiS2xS2_A6_injective hEq)
  linarith [chart1Euc_A6_x2_gt_one h12 h13, chart2Euc_A6_x2_lt_neg_one h22 h23]

private lemma chart_x2_gt_one_disj_KW_bdy_disc_A6 {x : Euc4}
    (hx2 : 1 < |(fingerH_A6 x) 2|) (hX : x 0 ≠ 4 ∨ x 3 ≠ 0) :
    psiS2xS2_A6 (fingerH_A6 x) ∉ collar_A6.K_W ∧
      psiS2xS2_A6 (fingerH_A6 x) ∉ Set.range (collar_A6.b_int ()).map ∧
      ∀ u : ClosedD2, discCInf_A6.core u ≠ psiS2xS2_A6 (fingerH_A6 x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [collar_A6_KW_eq]
    rintro ((hB | ⟨w, hw⟩) | ⟨y, hyO, hEq⟩)
    · have h0 := ((psi_mem_belt_A6_iff _).mp hB).2; rw [h0, abs_zero] at hx2; linarith
    · rw [att_A6_core, ← fingerHM_A6_psi] at hw
      have h0 := fingerHM_A6_injective hw
      rw [att0_A6_core] at h0
      have h1 := congrArg (fun p : SphereS2 × SphereS2 => p.1.1) h0
      rw [psiS2xS2_A6_apply] at h1
      change sphereS2HemispherePlus (WithLp.toLp 2 ![(4 : ℝ), 0]) =
        sphereS2HemispherePlus (WithLp.toLp 2 ![x 0, x 3]) at h1
      have hinj := sphereS2HemispherePlus_inj_A6 h1
      have h0' : (4 : ℝ) = x 0 := congrArg (fun u : Euc 2 => u 0) hinj
      have h3' : (0 : ℝ) = x 3 := congrArg (fun u : Euc 2 => u 1) hinj
      rcases hX with h | h <;> exact h (by linarith)
    · have hyEq : y = fingerH_A6 x := psiS2xS2_A6_injective hEq
      rw [hyEq] at hyO
      have h23 : (fingerH_A6 x) 2 ^ 2 + (fingerH_A6 x) 3 ^ 2 ≤ 1 := hyO.1.2.2
      have hsq : 1 < (fingerH_A6 x) 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((fingerH_A6 x) 2)]
      nlinarith [sq_nonneg ((fingerH_A6 x) 3)]
  · rintro ⟨q, hq⟩
    have hxEq : whitneyInnerParam q.1 = fingerH_A6 x := psiS2xS2_A6_injective hq
    have h2 : |whitneyInnerParam q.1 2| ≤ 1 := by
      change |q.1.2.1 0| ≤ 1
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    rw [hxEq] at h2; linarith
  · intro u hEq
    rw [discCInf_A6_core_eq] at hEq
    have hxEq : whitneyInnerCoreEuc4 u.1 = fingerH_A6 x := psiS2xS2_A6_injective hEq
    have h2 : (fingerH_A6 x) 2 = 0 := by rw [← hxEq]; rfl
    rw [h2, abs_zero] at hx2; linarith

lemma chart1_A6_avoid_KW_bdy_disc {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1 + r_box_A6)
    (hX : (euc4ToEuc2Prod z).1 ≠ 0) :
    chart1_A6 z ∉ collar_A6.K_W ∧ chart1_A6 z ∉ Set.range (collar_A6.b_int ()).map ∧
      ∀ u : ClosedD2, discCInf_A6.core u ≠ chart1_A6 z := by
  have hx2 : 1 < |(fingerH_A6 (chart1Euc_A6 z)) 2| :=
    (chart1Euc_A6_x2_gt_one hz2 hz3).trans_le (le_abs_self _)
  have hX' : chart1Euc_A6 z 0 ≠ 4 ∨ chart1Euc_A6 z 3 ≠ 0 := by
    by_contra h; push Not at h
    apply hX; ext i; fin_cases i
    · change z 0 = 0; have := h.2; change -z 0 = 0 at this; linarith
    · change z 1 = 0; have := h.1; change 4 - z 1 = 4 at this; linarith
  exact chart_x2_gt_one_disj_KW_bdy_disc_A6 hx2 hX'

lemma chart2_A6_avoid_KW_bdy_disc {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1 + r_box_A6)
    (hX : (euc4ToEuc2Prod z).1 ≠ 0) :
    chart2_A6 z ∉ collar_A6.K_W ∧ chart2_A6 z ∉ Set.range (collar_A6.b_int ()).map ∧
      ∀ u : ClosedD2, discCInf_A6.core u ≠ chart2_A6 z := by
  have hx2 : 1 < |(fingerH_A6 (chart2Euc_A6 z)) 2| := by
    have h := chart2Euc_A6_x2_lt_neg_one hz2 hz3
    rw [abs_of_neg (by linarith)]; linarith
  have hX' : chart2Euc_A6 z 0 ≠ 4 ∨ chart2Euc_A6 z 3 ≠ 0 := by
    by_contra h; push Not at h
    apply hX; ext i; fin_cases i
    · change z 0 = 0; have := h.2; change -z 0 = 0 at this; linarith
    · change z 1 = 0; have := h.1; change 4 - z 1 = 4 at this; linarith
  exact chart_x2_gt_one_disj_KW_bdy_disc_A6 hx2 hX'

/-- On the strict interior `|z 3| < 1` of `chart1_A6`, BOTH `x₂ > R_L_A6` (missing `L.core`) AND `y < yG_A6`
(missing `gPos.core` and `gNeg.core`)! -/
lemma chart1_A6_interior_disj_cores {δ r₀ r_L : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v1_A6‖ + r₀ ≤ 1) (hb₂ : ‖v2_A6‖ + r₀ ≤ 1) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1)
    {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1) :
    (∀ w : SphereS2, chart1_A6 z ≠ (L_of_params_A6 hδ hrL hrL_le).core w) ∧
    (∀ w : SphereS2, chart1_A6 z ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).core w) ∧
    (∀ w : SphereS2, chart1_A6 z ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).core w) := by
  let θ := Real.pi / 2 + (Real.pi / 4) * (z 3 + 1)
  have hr_pos : 0 < rc_A6 - z 2 := by linarith [(abs_lt.mp hz2).2, rc_A6_ge, r_box_A6_lt]
  have hθ_lo : Real.pi / 2 < θ := by dsimp only [θ]; nlinarith [(abs_lt.mp hz3).1, Real.pi_pos]
  have hθ_hi : θ < Real.pi := by dsimp only [θ]; nlinarith [(abs_lt.mp hz3).2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_hi
  have hcos_neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith [Real.pi_pos])
  have hx2_gt : R_L_A6 < (fingerH_A6 (chart1Euc_A6 z)) 2 := by
    rw [fingerH_A6_x2_coord]
    change R_L_A6 < R_L_A6 + (rc_A6 - z 2) * Real.sin θ
    linarith [mul_pos hr_pos hsin_pos]
  have hy_lt : (fingerH_A6 (chart1Euc_A6 z)) 1 < yG_A6 := by
    have hy0 : chart1Euc_A6 z 1 < yG_A6 := by
      change yG_A6 + (rc_A6 - z 2) * Real.cos θ < yG_A6
      linarith [mul_neg_of_pos_of_neg hr_pos hcos_neg]
    by_cases hbox : chart1Euc_A6 z ∈ fingerBox_A6
    · have h1 := (fingerH_A6_maps_box hbox).2.2.1; unfold yG_A6; linarith
    · rw [fingerH_A6_eq_self_of_not_mem hbox]; exact hy0
  refine ⟨fun w hEq => ?_, fun w hEq => ?_, fun w hEq => ?_⟩
  · rw [L_of_params_A6_core hδ hrL hrL_le] at hEq
    have hxEq := congrArg (fun x : Euc4 => x 2) (psiS2xS2_A6_injective hEq)
    have hs_mem := sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := w)
    have hs_ne : sphereLatStretch δ⁻¹ w.1 ≠ 0 := fun h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h1; norm_num at h1
    have hle := (abs_le.mp (L_base_euc_A6_abs_x2_le_R hs_ne)).2
    linarith
  · have h2 := G0_A6_second_y_ge
      (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w)
      (v := ⟨v1_A6 + r₀ • (0 : Euc 2), by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by linarith : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    have hv1 : (v1_A6 + r₀ • (0 : Euc 2)) 1 = 0 := by simp [v1_A6]
    linarith [h2.1, hv1]
  · have h2 := G0_A6_second_y_ge
      (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph (reflectZSphereS2 w))
      (v := ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by linarith : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    have hv1 : (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 = 0 := by simp [v2_A6, reflectV0Euc2CLE]
    linarith [h2.1, hv1]

/-- On the strict interior `|z 3| < 1` of `chart2_A6`, BOTH `x₂ < -R_L_A6` (missing `L.core`) AND `y < yG_A6`
(missing `gPos.core` and `gNeg.core`)! -/
lemma chart2_A6_interior_disj_cores {δ r₀ r_L : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v1_A6‖ + r₀ ≤ 1) (hb₂ : ‖v2_A6‖ + r₀ ≤ 1) (hrL : 0 < r_L) (hrL_le : r_L ≤ 1)
    {z : Euc4} (hz2 : |z 2| < r_box_A6) (hz3 : |z 3| < 1) :
    (∀ w : SphereS2, chart2_A6 z ≠ (L_of_params_A6 hδ hrL hrL_le).core w) ∧
    (∀ w : SphereS2, chart2_A6 z ≠ ((G_of_delta_A6 hδ).shiftFrame v1_A6 r₀ hr₀ hb₁).core w) ∧
    (∀ w : SphereS2, chart2_A6 z ≠ (((G_of_delta_A6 hδ).shiftFrame v2_A6 r₀ hr₀ hb₂).reverseOrientZ4D).core w) := by
  let θ := Real.pi + (Real.pi / 4) * (z 3 + 1)
  have hr_pos : 0 < rc_A6 - z 2 := by linarith [(abs_lt.mp hz2).2, rc_A6_ge, r_box_A6_lt]
  have hα_pos : 0 < (Real.pi / 4) * (z 3 + 1) := mul_pos (div_pos Real.pi_pos (by norm_num)) (by linarith [(abs_lt.mp hz3).1])
  have hα_lt : (Real.pi / 4) * (z 3 + 1) < Real.pi / 2 := by nlinarith [(abs_lt.mp hz3).2, Real.pi_pos]
  have hsin_neg : Real.sin θ < 0 := by
    dsimp only [θ]; rw [add_comm, Real.sin_add_pi]
    linarith [Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])]
  have hcos_neg : Real.cos θ < 0 := by
    dsimp only [θ]; rw [add_comm, Real.cos_add_pi]
    linarith [Real.cos_pos_of_mem_Ioo (show (Real.pi / 4) * (z 3 + 1) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hα_lt⟩)]
  have hx2_lt : (fingerH_A6 (chart2Euc_A6 z)) 2 < -R_L_A6 := by
    rw [fingerH_A6_x2_coord]
    change -R_L_A6 + (rc_A6 - z 2) * Real.sin θ < -R_L_A6
    linarith [mul_neg_of_pos_of_neg hr_pos hsin_neg]
  have hy_lt : (fingerH_A6 (chart2Euc_A6 z)) 1 < yG_A6 := by
    have hy0 : chart2Euc_A6 z 1 < yG_A6 := by
      change yG_A6 + (rc_A6 - z 2) * Real.cos θ < yG_A6
      linarith [mul_neg_of_pos_of_neg hr_pos hcos_neg]
    by_cases hbox : chart2Euc_A6 z ∈ fingerBox_A6
    · have h1 := (fingerH_A6_maps_box hbox).2.2.1; unfold yG_A6; linarith
    · rw [fingerH_A6_eq_self_of_not_mem hbox]; exact hy0
  refine ⟨fun w hEq => ?_, fun w hEq => ?_, fun w hEq => ?_⟩
  · rw [L_of_params_A6_core hδ hrL hrL_le] at hEq
    have hxEq := congrArg (fun x : Euc4 => x 2) (psiS2xS2_A6_injective hEq)
    have hs_mem := sphereLatStretch_mem_sphere (inv_pos.mpr hδ) (w := w)
    have hs_ne : sphereLatStretch δ⁻¹ w.1 ≠ 0 := fun h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp hs_mem; rw [h0, norm_zero] at h1; norm_num at h1
    have hlo := (abs_le.mp (L_base_euc_A6_abs_x2_le_R hs_ne)).1
    linarith
  · have h2 := G0_A6_second_y_ge
      (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph w)
      (v := ⟨v1_A6 + r₀ • (0 : Euc 2), by simpa [mem_closedBall_zero_iff, norm_v1_A6] using (by linarith : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    have hv1 : (v1_A6 + r₀ • (0 : Euc 2)) 1 = 0 := by simp [v1_A6]
    linarith [h2.1, hv1]
  · have h2 := G0_A6_second_y_ge
      (w := (mobiusBoostZDiffeo_A6 hδ).toHomeomorph (reflectZSphereS2 w))
      (v := ⟨v2_A6 + r₀ • (reflectV0Euc2CLE 0), by simpa [mem_closedBall_zero_iff, norm_v2_A6] using (by linarith : (1 / 2 : ℝ) ≤ 1)⟩) hEq
    have hv1 : (v2_A6 + r₀ • (reflectV0Euc2CLE 0)) 1 = 0 := by simp [v2_A6, reflectV0Euc2CLE]
    linarith [h2.1, hv1]

end PartnerAndChartsA6

#print axioms exists_euclidean_neck_exactBlend_interior_A6
#print axioms G0_A6
#print axioms G_of_delta_A6_bijective_fderiv
#print axioms chart1_A6_bijective_fderiv
#print axioms chart2_A6_bijective_fderiv
#print axioms chart1_A6_interior_disj_cores
#print axioms chart2_A6_interior_disj_cores

end Poincare4DModern.Outer
