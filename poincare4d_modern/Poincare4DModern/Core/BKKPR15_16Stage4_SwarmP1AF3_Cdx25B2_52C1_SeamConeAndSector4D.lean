import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D

/-! Pure Euclidean seam-cone and inward-sector calculus (`Cdx25B2_52C1_SeamConeAndSector4D`):
1. `cdx25B2_sin_seamAlpha_gt_eighth`: `1 / 8 < Real.sin s31cMerTubeSeamAlpha`,
   `Real.cos s31cMerTubeSeamAlpha = -(31 / 32)`, `2 < s31cMerTubeSeamAlpha < Real.pi`.
2. `cdx25B2_forward_cone_not_mem_modelPuncturedTorus4D`: any point `(α, ψ, v)` (`‖v‖ ≤ 1`) in a
   small positive `α > α_seam` cone violates `2(1 + cos α) + 2(1 - cos ψ) ≥ 1/16`, hence clears
   `modelPuncturedTorus4D`.
3. `cdx25B2_seam_kappa_and_taylor`: compactness lower bound `κ_sec > 0` on
   `inner ℝ (s31cSeamBlockU T (p₀, v) !₂[1, 0]) z_s` and uniform quadratic expansion of
   `T₁(q, v) - a` and `inner ℝ (T₁(q, v) - a) z_s` on `childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀)`.
4. `cdx25B2_forward_cone_clear_own_torus` & `cdx25B2_inward_sector_clear_retBase`:
   both outward-cone avoidance of `modelPuncturedTorus4D` (for `C_seam`) and inward-sector
   avoidance of `S1.B.swarmRetainedBase` (for `Far Leg` near `α_seam`). -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-- Exact trigonometric bounds at `s31cMerTubeSeamAlpha = π - arccos (31 / 32)`. -/
lemma cdx25B2_sin_seamAlpha_gt_eighth :
    (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAlpha ∧
    Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) ∧
    (2 : ℝ) < s31cMerTubeSeamAlpha ∧ s31cMerTubeSeamAlpha < Real.pi := by
  have hb := s31cMerTubeSeamAngle_bounds
  have hsin : Real.sin s31cMerTubeSeamAlpha = Real.sqrt (1 - (31 / 32 : ℝ) ^ 2) := by
    unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
    rw [Real.sin_pi_sub, Real.sin_arccos]
  have hcos : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hsin_gt : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAlpha := by
    rw [hsin]
    have hsq : Real.sqrt (1 - (31 / 32 : ℝ) ^ 2) ^ 2 = 1 - (31 / 32 : ℝ) ^ 2 :=
      Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1 - (31 / 32 : ℝ) ^ 2)]
  exact ⟨hsin_gt, hcos, by unfold s31cMerTubeSeamAlpha; linarith [hb.2, Real.pi_gt_three],
    by unfold s31cMerTubeSeamAlpha; linarith [hb.1]⟩

/-- Any `(α, ψ, v)` (`‖v‖ ≤ 1`) inside a small positive cone `α - α_seam ≥ c_α * ‖(α, ψ) - p₀‖ > 0`
cannot lie in `modelPuncturedTorus4D`. -/
lemma cdx25B2_forward_cone_not_mem_modelPuncturedTorus4D
    {α ψ c_α : ℝ} {v : Euc 2} (hv : ‖v‖ ≤ 1) (hc : 0 < c_α)
    (hα_gt : 0 < α - s31cMerTubeSeamAlpha)
    (hnorm_le : ‖WithLp.toLp 2 ![α, ψ] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]‖ ≤ 1 / 2)
    (hcone : c_α * ‖WithLp.toLp 2 ![α, ψ] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]‖ ≤
      α - s31cMerTubeSeamAlpha)
    (hsmall : ‖WithLp.toLp 2 ![α, ψ] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]‖ < c_α / 16) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  intro hMem
  rcases hMem with ⟨⟨⟨θ, φ⟩, v'⟩, ⟨hPunc, _⟩, hEq⟩
  have hv'1 : ‖(v' : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
  have h1 := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv'1
  have h2 := torusThickInv_leftInverse
    (show ‖rotAngle2D α torusAntiE0‖ = 1 by rw [norm_rotAngle2D, norm_torusAntiE0])
    (show ‖rotAngle2D ψ torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0]) hv
  have hChart : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) =
      torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
    simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
  rw [hChart] at hEq
  change torusThickMap θ.1 φ.1 v'.1 = _ at hEq
  have hθ_eq : (θ : Euc 2) = rotAngle2D α torusAntiE0 := by rw [← h1.1, hEq, h2.1]
  have hφ_eq : (φ : Euc 2) = rotAngle2D ψ torusBaseE0 := by rw [← h1.2.1, hEq, h2.2.1]
  have hp : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have := hPunc; dsimp [torusPunctured2D] at this; rwa [hθ_eq, hφ_eq] at this
  have hN1 : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq α; linarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]
  have hN2 : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos ψ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq ψ; linarith [sq_nonneg (Real.cos ψ), sq_nonneg (Real.sin ψ)]
  rw [hN1, hN2] at hp
  let dq : Euc 2 := WithLp.toLp 2 ![α, ψ] - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
  let δα := α - s31cMerTubeSeamAlpha
  have hdq_sq : ‖dq‖ ^ 2 = δα ^ 2 + ψ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [dq, δα, Real.norm_eq_abs, sq_abs]
  have hδα_le : δα ≤ ‖dq‖ := by nlinarith [hdq_sq, sq_nonneg ψ, norm_nonneg dq]
  have hψ_sq : ψ ^ 2 ≤ ‖dq‖ ^ 2 := by nlinarith [hdq_sq, sq_nonneg δα]
  have hcos_sub (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
    have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have hc := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (x / 2); linarith
    have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  have hsin_ge : δα / 2 ≤ Real.sin δα := by
    have hgt := Real.sin_gt_sub_cube hα_gt
    nlinarith [sq_nonneg δα]
  obtain ⟨hsinS, hcosS, _, _⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  have hcosα : Real.cos α ≤ -(31 / 32 : ℝ) + δα ^ 2 / 2 - δα / 16 := by
    rw [show α = s31cMerTubeSeamAlpha + δα by dsimp [δα]; ring, Real.cos_add, hcosS]
    have h1 := hcos_sub δα
    have h2 : (1 / 8 : ℝ) * (δα / 2) ≤ Real.sin s31cMerTubeSeamAlpha * Real.sin δα :=
      mul_le_mul hsinS.le hsin_ge (by linarith) (by linarith)
    nlinarith
  have h2ψ : 2 - 2 * Real.cos ψ ≤ ‖dq‖ ^ 2 := by linarith [hcos_sub ψ, hψ_sq]
  have hδα_sq : δα ^ 2 ≤ ‖dq‖ ^ 2 := by nlinarith [hdq_sq, sq_nonneg ψ]
  have hdq_pos : 0 < ‖dq‖ := lt_of_lt_of_le hα_gt hδα_le
  have hlin : (1 / 16 : ℝ) ≤ 1 / 16 - δα / 8 + δα ^ 2 + ‖dq‖ ^ 2 := by linarith
  have hbad : 2 * ‖dq‖ ^ 2 < (c_α / 8) * ‖dq‖ := by nlinarith
  nlinarith

/-- Uniform positive lower bound `κ_sec > 0` on `inner ℝ (s31cSeamBlockU T (p₀, v) e₀) z_s` and
uniform quadratic Taylor expansion of `T₁(q, v) - a` on `childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀)`. -/
theorem cdx25B2_seam_kappa_and_taylor
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W) (p₀ a z_s : Euc 2)
    (hzs : ‖z_s‖ = 1)
    (hT_cd : ContDiffOn ℝ ∞ T W)
    (Est : Cdx25B2SeamEstimateData T W p₀ a)
    (hSeamDeriv : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![0, 1])) z_s = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![1, 0])) z_s) :
    ∃ κ_sec : ℝ, 0 < κ_sec ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        κ_sec ≤ inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![1, 0])) z_s) ∧
      (∀ q ∈ Metric.closedBall p₀ Est.δ₀, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
        let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
        let err := Est.M_T * (‖q - p₀‖ ^ 2 + ‖q - p₀‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
        ‖v₀‖ ≤ 1 ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a -
          s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀)‖ ≤ err ∧
        |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_s -
          (q - p₀) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (WithLp.toLp 2 ![1, 0])) z_s| ≤
            err) := by
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hBoxSubW : childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) ⊆ W := fun q hq => by
    rcases hq with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact Est.hBox ⟨(x, y), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hx,
      Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hy⟩, rfl⟩
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hf_cont : ContinuousOn
      (fun v : Euc 2 => inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) e₀) z_s)
      (Metric.closedBall (0 : Euc 2) 1) := by
    have hfd := (hT_cd.fderiv_of_isOpen hW (m := ∞) (by simp)).continuousOn
    have hmap : ContinuousOn (fun v : Euc 2 => euc2ProdToEuc4 (p₀, v)) (Metric.closedBall 0 1) :=
      (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hsub : MapsTo (fun v : Euc 2 => euc2ProdToEuc4 (p₀, v)) (Metric.closedBall 0 1) W := fun v hv =>
      hBoxSubW ⟨(p₀, v), ⟨mem_closedBall_self Est.hδ.le, Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hv⟩, rfl⟩
    have h1 : ContinuousOn (fun v : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (p₀, v))) (Metric.closedBall 0 1) :=
      hfd.comp hmap hsub
    have h2 : ContinuousOn (fun v : Euc 2 => s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) e₀) (Metric.closedBall 0 1) :=
      (euc4FstCLM.continuous.comp ((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 e₀)).continuous)).comp_continuousOn h1
    exact h2.inner continuousOn_const
  obtain ⟨v_min, hv_min, hMin⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf_cont
  let κ_sec := inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v_min)) e₀) z_s
  have hκ0 : 0 < κ_sec := (hSeamDeriv v_min (mem_closedBall_zero_iff.mp hv_min)).2
  refine ⟨κ_sec, hκ0, fun v hv => hMin (mem_closedBall_zero_iff.mpr hv), fun q hq v hv => ?_⟩
  let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv0_norm : ‖v₀‖ ≤ 1 := by
    dsimp [v₀]; split_ifs with h1
    · exact h1
    · have hpos : 0 < ‖v‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hv_dist : ‖v - v₀‖ = max 0 (‖v‖ - 1) := by
    dsimp [v₀]; split_ifs with h1
    · rw [sub_self, norm_zero, max_eq_left (by linarith)]
    · have hpos : 0 < ‖v‖ := by linarith
      have heq : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', mul_one,
        max_eq_right (by linarith)]
  have hMemBox : ∀ t ∈ Icc (0 : ℝ) 1,
      euc2ProdToEuc4 (p₀ + t • (q - p₀), v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun t ht => by
    refine ⟨(p₀ + t • (q - p₀), v), ⟨?_, hv⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa [mem_closedBall, dist_eq_norm] using hq)
  have hMemV0 : euc2ProdToEuc4 (p₀, v₀) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
    ⟨(p₀, v₀), ⟨mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr (by linarith [Est.hε])⟩, rfl⟩
  let g : ℝ → Euc 2 := fun t =>
    euc4FstCLM (T (euc2ProdToEuc4 (p₀ + t • (q - p₀), v))) -
      t • s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀)
  have hg_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((s31cSeamBlockU T (euc2ProdToEuc4 (p₀ + t • (q - p₀), v)) -
        s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))) (q - p₀)) t := fun t ht => by
    have hTd := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox t ht)))).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasDerivAt (fun s : ℝ => euc2ProdToEuc4 (p₀ + s • (q - p₀), v)) (childBAnnInl4 (q - p₀)) t := by
      have h1 : (fun s : ℝ => euc2ProdToEuc4 (p₀ + s • (q - p₀), v)) =
          fun s => euc2ProdToEuc4 (p₀, v) + s • childBAnnInl4 (q - p₀) := by
        funext s; change euc2ProdToEuc4CLM (p₀ + s • (q - p₀), v) =
          euc2ProdToEuc4CLM (p₀, v) + s • euc2ProdToEuc4CLM (q - p₀, 0)
        rw [← map_smul, ← map_add]; congr 1; exact Prod.ext rfl (by simp)
      rw [h1]
      exact (((hasDerivAt_id t).smul_const (childBAnnInl4 (q - p₀))).const_add _).congr_deriv (one_smul _ _)
    have hcomp := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt t (hTd.comp_hasDerivAt t hlin))
    have hsub := ((hasDerivAt_id t).smul_const (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀))).congr_deriv
      (one_smul _ _)
    exact hcomp.sub hsub
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv g t‖ ≤ Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ := fun t ht => by
    rw [(hg_d t ht).deriv]
    have hlip := childBAnn_fderiv_lip_on_prodBox hW hT_cd hBoxSubW
      (fun x hx => (Est.hBlock x hx).2.2.2) (hMemBox t ht) hMemV0
    have hblk := childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inl4
      (fderiv ℝ T (euc2ProdToEuc4 (p₀ + t • (q - p₀), v))) (fderiv ℝ T (euc2ProdToEuc4 (p₀, v₀)))
    have hdist : ‖euc2ProdToEuc4 (p₀ + t • (q - p₀), v) - euc2ProdToEuc4 (p₀, v₀)‖ ≤
        ‖q - p₀‖ + max 0 (‖v‖ - 1) := by
      rw [show euc2ProdToEuc4 (p₀ + t • (q - p₀), v) - euc2ProdToEuc4 (p₀, v₀) =
          euc2ProdToEuc4 (t • (q - p₀), v - v₀) by
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; exact Prod.ext (add_sub_cancel_left _ _) rfl]
      refine (childBAnn_euc2ProdToEuc4_norm_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1, hv_dist]
      linarith [mul_le_of_le_one_left (norm_nonneg (q - p₀)) ht.2]
    calc ‖(s31cSeamBlockU T (euc2ProdToEuc4 (p₀ + t • (q - p₀), v)) -
            s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))) (q - p₀)‖
        ≤ ‖s31cSeamBlockU T (euc2ProdToEuc4 (p₀ + t • (q - p₀), v)) -
            s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))‖ * ‖q - p₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1))) * ‖q - p₀‖ :=
          mul_le_mul_of_nonneg_right (hblk.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hMT0.le))) (norm_nonneg _)
  have hmvt : ‖g 1 - g 0‖ ≤ Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg_d t ht).differentiableAt) hg_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h
  have hT1_p0 : ‖euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a‖ ≤ 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 := by
    simpa only [sub_self, norm_zero, zero_add] using (Est.hTaylor p₀ (mem_closedBall_self Est.hδ.le) v hv).2.2.1
  have hTot : ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a -
      s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀)‖ ≤
      Est.M_T * (‖q - p₀‖ ^ 2 + ‖q - p₀‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2) := by
    have hEq : euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a -
        s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀) =
        (g 1 - g 0) + (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) := by
      dsimp [g]; simp only [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero]; abel
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    linarith [hmvt, hT1_p0]
  refine ⟨hv0_norm, hTot, ?_⟩
  have hSplit : q - p₀ = (q - p₀) 0 • e₀ + (q - p₀) 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hInnLin : inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) (q - p₀)) z_s =
      (q - p₀) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀)) e₀) z_s := by
    conv_lhs => rw [hSplit]
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      (hSeamDeriv v₀ hv0_norm).1]
    simp
  rw [← hInnLin, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hzs, mul_one]; exact hTot)

/-- Any point in a small positive forward cone `inner (p₁ - a) z_s ≥ c_cone * ‖p₁ - a‖ > 0`
cannot equal `T (q, v')` for `(q, v') ∈ childBAnnProdBox p₀ Est.δ₀ 1` with
`s31cMerTubeChart4D false (q, v') ∈ modelPuncturedTorus4D`. -/
theorem cdx25B2_forward_cone_clear_own_torus
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W) (a z_s : Euc 2) (hzs : ‖z_s‖ = 1)
    (hT_cd : ContDiffOn ℝ ∞ T W)
    (Est : Cdx25B2SeamEstimateData T W (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) a)
    (hSeamDeriv : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![0, 1])) z_s = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![1, 0])) z_s)
    {c_cone : ℝ} (hc_cone : 0 < c_cone) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    ∃ d_q : ℝ, 0 < d_q ∧ d_q ≤ Est.δ₀ ∧
      ∀ (q v' : Euc 2), q ∈ Metric.closedBall p₀ d_q → ‖v'‖ ≤ 1 →
        let p₁ := euc4FstCLM (T (euc2ProdToEuc4 (q, v')))
        0 < inner ℝ (p₁ - a) z_s → c_cone * ‖p₁ - a‖ ≤ inner ℝ (p₁ - a) z_s →
        s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v')) ∉ modelPuncturedTorus4D := by
  intro p₀
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  obtain ⟨κ_sec, hκ0, hκ_ge, hTay⟩ :=
    cdx25B2_seam_kappa_and_taylor T hW p₀ a z_s hzs hT_cd Est hSeamDeriv
  let c_α : ℝ := c_cone * Est.c_A / (4 * Est.M_T)
  have hcα0 : 0 < c_α := div_pos (mul_pos hc_cone Est.hc) (by positivity)
  let d_q : ℝ := min Est.δ₀ (min (1 / 2) (min (Est.c_A / (2 * Est.M_T))
    (min (c_cone * Est.c_A / (4 * Est.M_T)) (c_α / 32))))
  have hdq0 : 0 < d_q := lt_min Est.hδ (lt_min (by norm_num) (lt_min (div_pos Est.hc (by positivity))
    (lt_min (div_pos (mul_pos hc_cone Est.hc) (by positivity)) (by positivity))))
  refine ⟨d_q, hdq0, min_le_left _ _, fun q v' hq hv' hpos hcone => ?_⟩
  let p₁ : Euc 2 := euc4FstCLM (T (euc2ProdToEuc4 (q, v')))
  have hq_norm : ‖q - p₀‖ ≤ d_q := by simpa [mem_closedBall, dist_eq_norm] using hq
  have hq_δ0 : q ∈ Metric.closedBall p₀ Est.δ₀ := Metric.closedBall_subset_closedBall (min_le_left _ _) hq
  have hv'_eps : v' ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
    mem_closedBall_zero_iff.mpr (by linarith [Est.hε])
  have hT := hTay q hq_δ0 v' hv'_eps
  have hmax0 : max (0 : ℝ) (‖v'‖ - 1) = 0 := max_eq_left (by linarith)
  simp only [hv', ↓reduceIte, hmax0, mul_zero, zero_pow two_ne_zero, add_zero] at hT
  have hq_ne : q ≠ p₀ := by
    intro hEq; subst hEq
    have h0 : ‖p₁ - a‖ = 0 := by
      have := hT.2.1; simp only [sub_self, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero] at this
      exact le_antisymm this (norm_nonneg _)
    have hp1a : p₁ = a := sub_eq_zero.mp (norm_eq_zero.mp h0)
    dsimp [p₁] at hp1a
    rw [hp1a, sub_self, inner_zero_left] at hpos; exact lt_irrefl _ hpos
  have hq_pos : 0 < ‖q - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)
  have hMemV' : euc2ProdToEuc4 (p₀, v') ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
    ⟨(p₀, v'), ⟨mem_closedBall_self Est.hδ.le, hv'_eps⟩, rfl⟩
  have hLinLo : Est.c_A * ‖q - p₀‖ ≤ ‖s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (q - p₀)‖ :=
    (Est.hBlock _ hMemV').1 (q - p₀)
  have hp1_lo : (Est.c_A / 2) * ‖q - p₀‖ ≤ ‖p₁ - a‖ := by
    have htri := norm_add_le (p₁ - a) (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (q - p₀) - (p₁ - a))
    rw [add_sub_cancel, norm_sub_rev (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (q - p₀)) (p₁ - a)] at htri
    have hle1 : ‖q - p₀‖ ≤ Est.c_A / (2 * Est.M_T) :=
      hq_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hM2 : Est.M_T * ‖q - p₀‖ ^ 2 ≤ (Est.c_A / 2) * ‖q - p₀‖ := by
      have h1 : Est.M_T * ‖q - p₀‖ ≤ Est.c_A / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * Est.M_T by positivity)).mp hle1; linarith
      nlinarith
    have hT21 : ‖p₁ - a - s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (q - p₀)‖ ≤ Est.M_T * ‖q - p₀‖ ^ 2 := hT.2.1
    linarith [hT21]
  have hInn_bd : inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (WithLp.toLp 2 ![1, 0])) z_s ≤ Est.M_T := by
    have he0n : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have h1 := abs_real_inner_le_norm (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (WithLp.toLp 2 ![1, 0])) z_s
    rw [hzs, mul_one] at h1
    have h2 : ‖s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (WithLp.toLp 2 ![1, 0])‖ ≤ Est.M_T :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [he0n, mul_one]; exact (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ hMemV').2.2.1)
    exact (le_abs_self _).trans (h1.trans h2)
  have hInn_pos : 0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (WithLp.toLp 2 ![1, 0])) z_s :=
    (hSeamDeriv v' hv').2
  have hle2 : ‖q - p₀‖ ≤ c_cone * Est.c_A / (4 * Est.M_T) :=
    hq_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hM3 : Est.M_T * ‖q - p₀‖ ^ 2 ≤ (c_cone * Est.c_A / 4) * ‖q - p₀‖ := by
    have h1 : Est.M_T * ‖q - p₀‖ ≤ c_cone * Est.c_A / 4 := by
      have := (le_div_iff₀ (show 0 < 4 * Est.M_T by positivity)).mp hle2; linarith
    nlinarith
  have hprod_ge : (c_cone * Est.c_A / 4) * ‖q - p₀‖ ≤
      (q - p₀) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v')) (WithLp.toLp 2 ![1, 0])) z_s := by
    have h1 := (abs_le.mp hT.2.2).2
    have h2 : c_cone * ((Est.c_A / 2) * ‖q - p₀‖) ≤ inner ℝ (p₁ - a) z_s :=
      (mul_le_mul_of_nonneg_left hp1_lo hc_cone.le).trans hcone
    linarith
  have hq0_pos : 0 < (q - p₀) 0 := by
    have hL : 0 < (c_cone * Est.c_A / 4) * ‖q - p₀‖ :=
      mul_pos (div_pos (mul_pos hc_cone Est.hc) (by norm_num)) hq_pos
    nlinarith
  have hq0_ge : c_α * ‖q - p₀‖ ≤ (q - p₀) 0 := by
    have h1 : (c_cone * Est.c_A / 4) * ‖q - p₀‖ ≤ (q - p₀) 0 * Est.M_T :=
      hprod_ge.trans (mul_le_mul_of_nonneg_left hInn_bd hq0_pos.le)
    have h2 := div_le_div_of_nonneg_right h1 hMT0.le
    rw [mul_div_cancel_right₀ _ hMT0.ne'] at h2
    calc c_α * ‖q - p₀‖ = (c_cone * Est.c_A / 4) * ‖q - p₀‖ / Est.M_T := by dsimp [c_α]; ring
      _ ≤ (q - p₀) 0 := h2
  have hqEq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
  have hq0_eq : (q - p₀) 0 = q 0 - s31cMerTubeSeamAlpha := by simp [p₀]
  rw [hqEq]
  have hdq_lt : d_q < c_α / 16 := by
    have hle : d_q ≤ c_α / 32 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  refine cdx25B2_forward_cone_not_mem_modelPuncturedTorus4D hv' hcα0 (by rwa [← hq0_eq])
    (by rw [← hqEq]; exact hq_norm.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by rw [← hqEq, ← hq0_eq]; exact hq0_ge)
    (by rw [← hqEq]; exact hq_norm.trans_lt hdq_lt)

/-- Inward-sector clearance of `Metric.closedBall u_j δ_j` (hence `S1.B.swarmRetainedBase`):
for `α_seam - δ_sec ≤ α ≤ α_seam - s_min`, `|ψ| ≤ δ_w`, `‖v‖ ≤ 1 + 2 * e` under explicit
smallness bounds, `‖T₁(α, ψ, v) - u_j‖ < δ_j` AND `inner (T₁(α, ψ, v) - a) z_s < 0`. -/
theorem cdx25B2_inward_sector_clear_retBase
    (T : Euc4 → Euc4) {W : Set Euc4}
    (u_j z_s : Euc 2) {δ_j : ℝ} (hδj : 0 < δ_j) (hzs : ‖z_s‖ = 1)
    (Est : Cdx25B2SeamEstimateData T W (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) (u_j + δ_j • z_s))
    {κ_sec : ℝ} (hκ0 : 0 < κ_sec)
    (hTay : ∀ q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) Est.δ₀,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
        let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
        let err := Est.M_T * (‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]‖ ^ 2 +
          ‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
        ‖v₀‖ ≤ 1 ∧
        |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - (u_j + δ_j • z_s)) z_s -
          (q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) 0 *
            inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v₀))
              (WithLp.toLp 2 ![1, 0])) z_s| ≤ err)
    (hκ_ge : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      κ_sec ≤ inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![1, 0])) z_s)
    {δ_sec s_min δ_w e : ℝ} (hsmin0 : 0 < s_min) (hδw0 : 0 ≤ δ_w) (he0 : 0 ≤ e)
    (hδsec_le : δ_sec + δ_w ≤ Est.δ₀) (he_le : 2 * e ≤ Est.ε₀)
    (hδw_le : δ_w ≤ s_min)
    (hSmall_s : (4 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * δ_sec ≤ κ_sec / 4)
    (hSmall_e : (2 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * (2 * e) ≤ κ_sec / 4)
    (hSmall_e2 : (2 * Est.M_T + 32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2) ≤ (κ_sec / 4) * s_min)
    {α ψ : ℝ} {v : Euc 2}
    (hα_lo : s31cMerTubeSeamAlpha - δ_sec ≤ α) (hα_hi : α ≤ s31cMerTubeSeamAlpha - s_min)
    (hψ : |ψ| ≤ δ_w) (hv : ‖v‖ ≤ 1 + 2 * e) :
    let p₁ := euc4FstCLM (T (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
    inner ℝ (p₁ - (u_j + δ_j • z_s)) z_s < 0 ∧ ‖p₁ - u_j‖ < δ_j := by
  intro p₁
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
  let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
  let s : ℝ := s31cMerTubeSeamAlpha - α
  have hs_lo : s_min ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ δ_sec := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_of_lt_of_le hsmin0 hs_lo
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hqn : ‖q - p₀‖ ≤ s + δ_w := by
    have hsq : ‖q - p₀‖ ^ 2 = s ^ 2 + ψ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q, p₀, s, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]
      ring
    have hψ2 : ψ ^ 2 ≤ δ_w ^ 2 := by rw [← sq_abs ψ]; exact pow_le_pow_left₀ (abs_nonneg _) hψ 2
    nlinarith [norm_nonneg (q - p₀)]
  have hqn_2s : ‖q - p₀‖ ≤ 2 * s := by linarith
  have hq_mem : q ∈ Metric.closedBall p₀ Est.δ₀ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hT := hTay q hq_mem v hv_mem
  have hmax_le : max (0 : ℝ) (‖v‖ - 1) ≤ 2 * e := max_le (by linarith) (by linarith)
  have hmax_sq : (max (0 : ℝ) (‖v‖ - 1)) ^ 2 ≤ 4 * e ^ 2 := by
    nlinarith [le_max_left (0 : ℝ) (‖v‖ - 1), hmax_le]
  have hq0 : (q - p₀) 0 = -s := by simp [q, p₀, s]
  have hInn_neg : inner ℝ (p₁ - (u_j + δ_j • z_s)) z_s ≤
      -κ_sec * s + Est.M_T * (4 * s ^ 2 + 2 * s * (2 * e) + 2 * (4 * e ^ 2)) := by
    have h1 := (abs_le.mp hT.2).2
    rw [hq0] at h1
    have h2 : κ_sec ≤ inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀,
        if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v)) (WithLp.toLp 2 ![1, 0])) z_s := hκ_ge _ hT.1
    have h3 : ‖q - p₀‖ ^ 2 ≤ 4 * s ^ 2 := by nlinarith [norm_nonneg (q - p₀)]
    have h4 : ‖q - p₀‖ * max 0 (‖v‖ - 1) ≤ 2 * s * (2 * e) :=
      mul_le_mul hqn_2s hmax_le (le_max_left _ _) (by linarith)
    nlinarith
  have hp1_norm : ‖p₁ - (u_j + δ_j • z_s)‖ ≤ 4 * Est.M_T * s + 8 * Est.M_T * e ^ 2 := by
    have h := (Est.hTaylor q hq_mem v hv_mem).2.2.1
    nlinarith [hqn_2s, hmax_sq]
  have hp1_sq : ‖p₁ - (u_j + δ_j • z_s)‖ ^ 2 ≤ 32 * Est.M_T ^ 2 * s ^ 2 + 128 * Est.M_T ^ 2 * e ^ 4 := by
    have h1 : ‖p₁ - (u_j + δ_j • z_s)‖ ^ 2 ≤ (4 * Est.M_T * s + 8 * Est.M_T * e ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp1_norm 2
    nlinarith [sq_nonneg (4 * Est.M_T * s - 8 * Est.M_T * e ^ 2)]
  have hErr1 : Est.M_T * (4 * s ^ 2 + 2 * s * (2 * e) + 2 * (4 * e ^ 2)) < κ_sec * s := by
    have h1 : 4 * Est.M_T * s ≤ (κ_sec / 4) := by
      have : 0 ≤ 16 * Est.M_T ^ 2 / δ_j := by positivity
      nlinarith
    have h2 : 2 * Est.M_T * (2 * e) ≤ (κ_sec / 4) := by
      have : 0 ≤ 16 * Est.M_T ^ 2 / δ_j := by positivity
      nlinarith
    have h3 : 2 * Est.M_T * (4 * e ^ 2) ≤ (κ_sec / 4) * s := by
      have : 0 ≤ 32 * Est.M_T ^ 2 / δ_j := by positivity
      nlinarith
    nlinarith
  refine ⟨by linarith, ?_⟩
  have hDistSq : ‖p₁ - u_j‖ ^ 2 = δ_j ^ 2 + 2 * δ_j * inner ℝ (p₁ - (u_j + δ_j • z_s)) z_s +
      ‖p₁ - (u_j + δ_j • z_s)‖ ^ 2 := by
    rw [show p₁ - u_j = δ_j • z_s + (p₁ - (u_j + δ_j • z_s)) by abel, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg hδj.le, hzs, mul_one, inner_smul_left, real_inner_comm]
    simp; ring
  have hTerm1 : (4 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * s ≤ κ_sec / 4 := by
    have : 0 ≤ 4 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j := by positivity
    nlinarith
  have hTerm2 : (2 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * (2 * e) ≤ κ_sec / 4 := hSmall_e
  have hTerm3 : (2 * Est.M_T + 32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2) ≤ (κ_sec / 4) * s := by
    nlinarith [hs_lo, hκ0]
  have he2_le : 4 * e ^ 2 ≤ 1 := by nlinarith [Est.hεle, he_le]
  have hDiv1 : 32 * Est.M_T ^ 2 * s ^ 2 = 2 * δ_j * ((16 * Est.M_T ^ 2 / δ_j) * s * s) := by
    field_simp [hδj.ne']; ring
  have hDiv2 : 128 * Est.M_T ^ 2 * e ^ 4 ≤ 2 * δ_j * ((32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2)) := by
    have h4 : e ^ 4 ≤ e ^ 2 / 4 := by nlinarith [sq_nonneg e]
    have : 128 * Est.M_T ^ 2 * e ^ 4 ≤ 256 * Est.M_T ^ 2 * e ^ 2 := by nlinarith [sq_nonneg e, sq_nonneg Est.M_T]
    have hEq : 2 * δ_j * ((32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2)) = 256 * Est.M_T ^ 2 * e ^ 2 := by
      field_simp [hδj.ne']; ring
    linarith
  have hNegTot : 2 * δ_j * inner ℝ (p₁ - (u_j + δ_j • z_s)) z_s + ‖p₁ - (u_j + δ_j • z_s)‖ ^ 2 < 0 := by
    have hA : (4 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * s * s ≤ (κ_sec / 4) * s :=
      mul_le_mul_of_nonneg_right hTerm1 hs0.le
    have hB : (2 * Est.M_T + 16 * Est.M_T ^ 2 / δ_j) * (2 * e) * s ≤ (κ_sec / 4) * s :=
      mul_le_mul_of_nonneg_right hTerm2 hs0.le
    have hSum : Est.M_T * (4 * s ^ 2 + 2 * s * (2 * e) + 2 * (4 * e ^ 2)) +
        (16 * Est.M_T ^ 2 / δ_j) * s * s + (32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2) < κ_sec * s := by
      have h1 : 0 ≤ (16 * Est.M_T ^ 2 / δ_j) * (2 * e) * s := by positivity
      linarith [hA, hB, hTerm3, mul_pos hκ0 hs0]
    have hC : 2 * δ_j * (-κ_sec * s + Est.M_T * (4 * s ^ 2 + 2 * s * (2 * e) + 2 * (4 * e ^ 2))) +
        (2 * δ_j * ((16 * Est.M_T ^ 2 / δ_j) * s * s) + 2 * δ_j * ((32 * Est.M_T ^ 2 / δ_j) * (4 * e ^ 2))) < 0 := by
      nlinarith [hδj, hSum]
    nlinarith [hInn_neg, hp1_sq, hDiv1, hDiv2, hδj, hC]
  nlinarith [hDistSq, norm_nonneg (p₁ - u_j)]

#print axioms cdx25B2_sin_seamAlpha_gt_eighth
#print axioms cdx25B2_forward_cone_not_mem_modelPuncturedTorus4D
#print axioms cdx25B2_seam_kappa_and_taylor
#print axioms cdx25B2_forward_cone_clear_own_torus
#print axioms cdx25B2_inward_sector_clear_retBase

end Poincare4DModern.Core
