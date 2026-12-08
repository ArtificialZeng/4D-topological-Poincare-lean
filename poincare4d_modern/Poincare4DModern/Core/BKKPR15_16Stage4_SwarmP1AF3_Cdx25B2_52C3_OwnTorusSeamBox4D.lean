import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C1_SeamConeAndSector4D

/-! Compactness & forward-cone own-torus separation (`Cdx25B2_52C3_OwnTorusSeamBox4D`):
1. `cdx25B2_own_torus_away_from_seam_box`: separates `F_base '' Box(a, d_tor)` from the
   portion of `torusMap '' modelPuncturedTorus4D` outside `closedBall p₀ d_q × ClosedD2`.
2. `cdx25B2_forward_cone_box_clear_own_torus`: combines (1) with `52C1`'s
   `cdx25B2_forward_cone_clear_own_torus` to show EVERY point of `F_base '' Box(a, d_own)`
   in the positive forward cone avoids the ENTIRE `torusMap '' modelPuncturedTorus4D`. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Every unit vector `θ ∈ S¹` within `η ≤ 1/2` of `rotAngle2D α₀ e_base` (`‖e_base‖ = 1`)
equals `rotAngle2D (α₀ + δ) e_base` with `|δ| < 2 * η`. -/
private lemma cdx25B2_angle_near_unit {α₀ η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    {e_base θ : Euc 2} (heb : ‖e_base‖ = 1) (hθ : ‖θ‖ = 1)
    (hdist : ‖θ - rotAngle2D α₀ e_base‖ < η) :
    ∃ δ : ℝ, |δ| < 2 * η ∧ θ = rotAngle2D (α₀ + δ) e_base := by
  let w := rotAngle2D (-α₀) θ
  have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [norm_rotAngle2D, hθ]
  have hw_dist : ‖w - e_base‖ < η := by
    have hlin : ∀ u v : Euc 2, rotAngle2D (-α₀) (u - v) = rotAngle2D (-α₀) u - rotAngle2D (-α₀) v :=
      fun u v => by ext i; fin_cases i <;> (simp [rotAngle2D]; ring)
    have hEq : w - e_base = rotAngle2D (-α₀) (θ - rotAngle2D α₀ e_base) := by
      rw [hlin, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
    rw [hEq, norm_rotAngle2D]; exact hdist
  let e_perp : Euc 2 := WithLp.toLp 2 ![-e_base 1, e_base 0]
  have he_sq : (e_base 0) ^ 2 + (e_base 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e_base
    rw [Fin.sum_univ_two, heb, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  let c : ℝ := inner ℝ w e_base
  let s : ℝ := inner ℝ w e_perp
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have h1 : c = w 0 * e_base 0 + w 1 * e_base 1 := by
      dsimp [c]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    have h2 : s = w 0 * (-e_base 1) + w 1 * e_base 0 := by
      dsimp [s, e_perp]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two, hw_norm, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    rw [h1, h2]; nlinarith [he_sq, hw_sq]
  have hc_pos : 0 < c := by
    have h := norm_sub_sq_real w e_base
    rw [hw_norm, heb] at h
    have hlt : ‖w - e_base‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (w - e_base)]
    dsimp [c]; linarith
  have hs_lt : |s| < η := by
    have horth : inner ℝ e_base e_perp = 0 := by
      dsimp [e_perp]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    have hs_eq : s = inner ℝ (w - e_base) e_perp := by
      dsimp [s]; rw [inner_sub_left, horth, sub_zero]
    have hep_norm : ‖e_perp‖ = 1 := by
      have h := EuclideanSpace.norm_sq_eq e_perp
      rw [Fin.sum_univ_two] at h
      simp only [e_perp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq] at h
      nlinarith [norm_nonneg e_perp, he_sq]
    rw [hs_eq]; exact (abs_real_inner_le_norm _ _).trans_lt (by rw [hep_norm, mul_one]; exact hw_dist)
  let δ := Real.arcsin s
  have hs_bd : -1 ≤ s ∧ s ≤ 1 := by
    have := abs_lt.mp hs_lt; constructor <;> linarith
  have hsinδ : Real.sin δ = s := Real.sin_arcsin hs_bd.1 hs_bd.2
  have hcosδ : Real.cos δ = c := by
    rw [Real.cos_arcsin]
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [hcs_sq]
    rw [← hc2, Real.sqrt_sq hc_pos.le]
  have hδ_abs : |δ| < 2 * η := by
    have habs_eq : |δ| = Real.arcsin |s| := by
      by_cases h0 : 0 ≤ s
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.mpr h0)]
      · push Not at h0
        rw [abs_of_neg h0, abs_of_neg (Real.arcsin_lt_zero.mpr h0), ← Real.arcsin_neg]
    have hconc : (2 / Real.pi) * Real.arcsin |s| ≤ Real.sin (Real.arcsin |s|) :=
      Real.mul_le_sin (Real.arcsin_nonneg.mpr (abs_nonneg s)) (Real.arcsin_le_pi_div_two _)
    rw [Real.sin_arcsin (by linarith [abs_nonneg s]) (by linarith [hs_lt, hη])] at hconc
    rw [habs_eq]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have h1 : 2 * Real.arcsin |s| ≤ Real.pi * |s| := by
      have := mul_le_mul_of_nonneg_left hconc hpi0.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hpi0.ne'] at this
    nlinarith [abs_nonneg s, Real.arcsin_nonneg.mpr (abs_nonneg s)]
  refine ⟨δ, hδ_abs, ?_⟩
  have hw_eq : w = rotAngle2D δ e_base := by
    have h1 : c = w 0 * e_base 0 + w 1 * e_base 1 := by
      dsimp [c]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    have h2 : s = w 0 * (-e_base 1) + w 1 * e_base 0 := by
      dsimp [s, e_perp]; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    ext i; fin_cases i
    · change w 0 = Real.cos δ * e_base 0 - Real.sin δ * e_base 1
      rw [hcosδ, hsinδ, h1, h2]
      calc w 0 = w 0 * (e_base 0 ^ 2 + e_base 1 ^ 2) := by rw [he_sq, mul_one]
        _ = _ := by ring
    · change w 1 = Real.sin δ * e_base 0 + Real.cos δ * e_base 1
      rw [hcosδ, hsinδ, h1, h2]
      calc w 1 = w 1 * (e_base 0 ^ 2 + e_base 1 ^ 2) := by rw [he_sq, mul_one]
        _ = _ := by ring
  have hθ_eq : θ = rotAngle2D α₀ w := by
    dsimp [w]; rw [← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
  rw [hθ_eq, hw_eq, ← rotAngle2D_add]

/-- Compactness separation of `F_base '' Box(a, d_tor)` from the portion of
`(torusMap '' modelPuncturedTorus4D)` outside `s31cMerTubeChart4D false '' (closedBall p₀ d_q × ClosedD2)`. -/
theorem cdx25B2_own_torus_away_from_seam_box
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F_base torusMap : Euc4 → M} {U_nat U_tor : Set Euc4}
    (hU_nat : IsOpen U_nat) (hF_cont : ContinuousOn F_base U_nat)
    (hTor_cont : ContinuousOn torusMap U_tor)
    (hMod_sub : modelPuncturedTorus4D ⊆ U_tor)
    (hTor_inj : InjOn torusMap modelPuncturedTorus4D)
    (a : Euc 2) (hDisc_nat : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_nat)
    (hSeam_eq : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_base (euc2ProdToEuc4 (a, v)) =
        torusMap (s31cMerTubeChart4D false
          (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))))
    {d_q : ℝ} (hdq0 : 0 < d_q) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    ∃ d_tor : ℝ, 0 < d_tor ∧
      ∀ p ∈ euc2ProdToEuc4 '' (Metric.closedBall a d_tor ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_tor)),
        ∀ y ∈ modelPuncturedTorus4D, F_base p = torusMap y →
          ∃ q ∈ Metric.closedBall p₀ d_q, ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧
            y = s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v')) := by
  intro p₀
  let η : ℝ := min (1 / 2) (d_q / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_dq : 4 * η ≤ d_q := by have := min_le_right (1 / 2 : ℝ) (d_q / 4); linarith
  let θ₀ : Euc 2 := rotAngle2D s31cMerTubeSeamAlpha torusAntiE0
  let φ₀ : Euc 2 := torusBaseE0
  let U_near : Set Euc4 :=
    torusThickOpenDom ∩ {y : Euc4 | ‖torusThickInvTheta y - θ₀‖ < η ∧ ‖torusThickInvPhi y - φ₀‖ < η}
  have hU_near_open : IsOpen U_near := by
    have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom :=
      continuous_fst.comp_continuousOn contDiffOn_torusThickInv.continuousOn
    have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
      (continuous_fst.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
    have h1 : ContinuousOn (fun y => ‖torusThickInvTheta y - θ₀‖) torusThickOpenDom :=
      (hθ_c.sub continuousOn_const).norm
    have h2 : ContinuousOn (fun y => ‖torusThickInvPhi y - φ₀‖) torusThickOpenDom :=
      (hφ_c.sub continuousOn_const).norm
    have ho1 := h1.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := η))
    have ho2 := h2.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := η))
    have hEq : U_near = (torusThickOpenDom ∩ (fun y => ‖torusThickInvTheta y - θ₀‖) ⁻¹' Iio η) ∩
        (torusThickOpenDom ∩ (fun y => ‖torusThickInvPhi y - φ₀‖) ⁻¹' Iio η) := by
      ext y; simp [U_near, mem_Iio]; tauto
    rw [hEq]; exact ho1.inter ho2
  let K_away : Set Euc4 := modelPuncturedTorus4D \ U_near
  have hK_away_cpt : IsCompact K_away := v0_isCompact_modelPuncturedTorus4D.diff hU_near_open
  have hImg_closed : IsClosed (torusMap '' K_away) :=
    (hK_away_cpt.image_of_continuousOn (hTor_cont.mono (sdiff_subset.trans hMod_sub))).isClosed
  let V : Set Euc4 := U_nat ∩ F_base ⁻¹' (torusMap '' K_away)ᶜ
  have hV_open : IsOpen V := hF_cont.isOpen_inter_preimage hU_nat hImg_closed.isOpen_compl
  have hDisc_sub : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [show u = a from hu]
    refine ⟨hDisc_nat ⟨(a, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy_mod, hy_not⟩, hEq⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hSeamPt : s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v)) ∈ modelPuncturedTorus4D := by
      refine ⟨(⟨⟨θ₀, mem_sphere_zero_iff_norm.mpr (by dsimp [θ₀]; rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
        ⟨φ₀, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩⟩, ⟨v, hv⟩), ⟨?_, mem_univ _⟩, ?_⟩
      · have h1 := cdx25B2_sin_seamAlpha_gt_eighth
        dsimp [torusPunctured2D, θ₀, φ₀]
        have hN : ‖rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 - torusBaseE0‖ ^ 2 = 1 / 16 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hcs := Real.sin_sq_add_cos_sq s31cMerTubeSeamAlpha
          nlinarith [h1.2.1]
        rw [hN, sub_self, norm_zero]; norm_num
      · simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, θ₀, φ₀, p₀, rotAngle2D_zero]
    have hy_eq : y = s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v)) :=
      hTor_inj hy_mod hSeamPt (hEq.trans (hSeam_eq v hv1))
    apply hy_not
    have hInv := torusThickInv_leftInverse
      (show ‖θ₀‖ = 1 by dsimp [θ₀]; rw [norm_rotAngle2D, norm_torusAntiE0]) norm_torusBaseE0 hv1
    have hChart : s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v)) = torusThickMap θ₀ φ₀ v := by
      simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, θ₀, φ₀, p₀, rotAngle2D_zero]
    rw [hy_eq, hChart]
    exact ⟨modelPuncturedTorus4D_subset_openDom (hChart ▸ hSeamPt),
      by rw [hInv.1, sub_self, norm_zero]; exact hη0,
      by rw [hInv.2.1, sub_self, norm_zero]; exact hη0⟩
  have hK0 : IsCompact (euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
    (isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨e_th, he_th, hTh⟩ := hK0.exists_thickening_subset_open hV_open hDisc_sub
  refine ⟨e_th / 4, by positivity, fun p hp y hy hEq => ?_⟩
  have hpV : p ∈ V := by
    rcases hp with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let v₁ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv1_le : ‖v₁‖ ≤ 1 := by
      dsimp [v₁]; split_ifs with h1
      · exact h1
      · have hpos : 0 < ‖v‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hv_diff : ‖v - v₁‖ ≤ e_th / 4 := by
      dsimp [v₁]; split_ifs with h1
      · rw [sub_self, norm_zero]; positivity
      · have hpos : 0 < ‖v‖ := by linarith
        have hE : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hE, norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', mul_one]
        linarith [mem_closedBall_zero_iff.mp hv]
    refine hTh (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (a, v₁),
      ⟨(a, v₁), ⟨rfl, mem_closedBall_zero_iff.mpr hv1_le⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v₁) = euc2ProdToEuc4 (u - a, v - v₁) by
      change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
      rw [← map_sub]; rfl]
    refine (childBAnn_euc2ProdToEuc4_norm_le _ _).trans_lt ?_
    have hu_le : ‖u - a‖ ≤ e_th / 4 := by simpa [mem_closedBall, dist_eq_norm] using hu
    linarith
  have hy_near : y ∈ U_near := by
    by_contra hnot; exact hpV.2 ⟨y, ⟨hy, hnot⟩, hEq.symm⟩
  rcases hy with ⟨⟨⟨θ, φ⟩, v'⟩, _, rfl⟩
  have hv'1 : ‖(v' : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
  have hInv := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv'1
  have hθ_d : ‖(θ : Euc 2) - θ₀‖ < η := by simpa [hInv.1] using hy_near.2.1
  have hφ_d : ‖(φ : Euc 2) - φ₀‖ < η := by simpa [hInv.2.1] using hy_near.2.2
  obtain ⟨δ, hδ_lt, hθ_eq⟩ :=
    cdx25B2_angle_near_unit (α₀ := s31cMerTubeSeamAlpha) hη0 hη_half norm_torusAntiE0 (norm_eq_one_of_boundaryS1 θ) hθ_d
  obtain ⟨ψ, hψ_lt, hφ_eq⟩ :=
    cdx25B2_angle_near_unit (α₀ := 0) hη0 hη_half norm_torusBaseE0 (norm_eq_one_of_boundaryS1 φ)
      (by simpa [φ₀, rotAngle2D_zero] using hφ_d)
  refine ⟨WithLp.toLp 2 ![s31cMerTubeSeamAlpha + δ, ψ], ?_, v'.1, hv'1, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![s31cMerTubeSeamAlpha + δ, ψ] - p₀‖ ^ 2 = δ ^ 2 + ψ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left,
        sub_zero, Real.norm_eq_abs, sq_abs]
    have hle : ‖WithLp.toLp 2 ![s31cMerTubeSeamAlpha + δ, ψ] - p₀‖ ≤ |δ| + |ψ| := by
      nlinarith [hsq, sq_abs δ, sq_abs ψ, norm_nonneg (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + δ, ψ] - p₀),
        abs_nonneg δ, abs_nonneg ψ]
    linarith
  · simp only [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte]
    rw [zero_add] at hφ_eq
    rw [hθ_eq, hφ_eq]

/-- **Full Own-Torus Forward-Cone Clearance**: for any `c_cone > 0`, there is `d_own > 0` such that
EVERY point `p = (p₁, p₂)` in `Box(a, d_own) ∩ U_nat` lying in the positive forward cone
`0 < inner (p₁ - a) z_s`, `c_cone * ‖p₁ - a‖ ≤ inner (p₁ - a) z_s` satisfies
`F_base p ∉ torusMap '' modelPuncturedTorus4D`. -/
theorem cdx25B2_forward_cone_box_clear_own_torus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F_base torusMap : Euc4 → M} {U_nat U_tor W : Set Euc4} {T : Euc4 → Euc4}
    (hU_nat : IsOpen U_nat) (hF_cont : ContinuousOn F_base U_nat) (hF_inj : InjOn F_base U_nat)
    (hTor_cont : ContinuousOn torusMap U_tor)
    (hMod_sub : modelPuncturedTorus4D ⊆ U_tor)
    (hTor_inj : InjOn torusMap modelPuncturedTorus4D)
    (hW : IsOpen W) (hT_cd : ContDiffOn ℝ ∞ T W)
    (hCompat : ∀ p ∈ W, T p ∈ U_nat ∧ F_base (T p) = torusMap (s31cMerTubeChart4D false p))
    (a z_s : Euc 2) (hzs : ‖z_s‖ = 1)
    (Est : Cdx25B2SeamEstimateData T W (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) a)
    (hSeam : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v)) = euc2ProdToEuc4 (a, v))
    (hSeamDeriv : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![0, 1])) z_s = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![1, 0])) z_s)
    {c_cone : ℝ} (hc_cone : 0 < c_cone) :
    ∃ d_own : ℝ, 0 < d_own ∧
      ∀ p ∈ euc2ProdToEuc4 '' (Metric.closedBall a d_own ×ˢ Metric.closedBall (0 : Euc 2) (1 + d_own)),
        p ∈ U_nat →
        0 < inner ℝ (euc4FstCLM p - a) z_s →
        c_cone * ‖euc4FstCLM p - a‖ ≤ inner ℝ (euc4FstCLM p - a) z_s →
        F_base p ∉ torusMap '' modelPuncturedTorus4D := by
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
  obtain ⟨d_q, hdq0, hdq_le, hCone⟩ :=
    cdx25B2_forward_cone_clear_own_torus T hW a z_s hzs hT_cd Est hSeamDeriv hc_cone
  have hDisc_W (v : Euc 2) (hv : ‖v‖ ≤ 1) : euc2ProdToEuc4 (p₀, v) ∈ W :=
    Est.hBox ⟨(p₀, v), ⟨mem_closedBall_self (by linarith [Est.hδ]),
      mem_closedBall_zero_iff.mpr (by linarith [Est.hε])⟩, rfl⟩
  have hDisc_nat : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_nat := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = a := hu; subst hu'
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    rw [← hSeam v hv1]; exact (hCompat _ (hDisc_W v hv1)).1
  have hSeam_eq (v : Euc 2) (hv : ‖v‖ ≤ 1) :
      F_base (euc2ProdToEuc4 (a, v)) = torusMap (s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v))) := by
    rw [← hSeam v hv]; exact (hCompat _ (hDisc_W v hv)).2
  obtain ⟨d_tor, hdtor0, hAway⟩ :=
    cdx25B2_own_torus_away_from_seam_box hU_nat hF_cont hTor_cont hMod_sub hTor_inj a hDisc_nat hSeam_eq hdq0
  refine ⟨d_tor, hdtor0, fun p hp hpU hpos hco ⟨y, hy_mod, hEq⟩ => ?_⟩
  obtain ⟨q, hq_dq, v', hv'1, rfl⟩ := hAway p hp y hy_mod hEq.symm
  have hqv_W : euc2ProdToEuc4 (q, v') ∈ W :=
    Est.hBox ⟨(q, v'), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hq_dq,
      mem_closedBall_zero_iff.mpr (by linarith [Est.hε])⟩, rfl⟩
  have hTpU : T (euc2ProdToEuc4 (q, v')) ∈ U_nat := (hCompat _ hqv_W).1
  have hTpF : F_base (T (euc2ProdToEuc4 (q, v'))) = F_base p := (hCompat _ hqv_W).2.trans hEq
  have hpeq : p = T (euc2ProdToEuc4 (q, v')) := (hF_inj hTpU hpU hTpF).symm
  rw [hpeq] at hpos hco
  exact hCone q v' hq_dq hv'1 hpos hco hy_mod

#print axioms cdx25B2_own_torus_away_from_seam_box
#print axioms cdx25B2_forward_cone_box_clear_own_torus

end Poincare4DModern.Core
