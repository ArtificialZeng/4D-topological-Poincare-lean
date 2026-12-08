import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_54_SeamBridgeModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_86_CommonSeamEstimates4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_80_NativeBridgeLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Frontier #3 `Sub2.5` Joint Same-Body Closure — Module `Cdx25P1_55`: Forward-Cone Clearance & Seam-Bridge Lift
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_55_ForwardConeAndSeamLift4D`)

Connects the Euclidean Phase A + Phase BC seam bridge models (`Cdx25P1_54`) to the common native
Stage-1 chart (`Cdx25B_86`) and lifts `(A_flip, C_2A, C_2BC)` into the manifold `M`:
1. `cdx25p1_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one` &
   `cdx25p1_merTube_not_mem_modelPuncturedTorus_of_cone`: puncture-hole exclusion in torus coordinates.
2. `cdx25p1_seam_forwardCone_taylor`: forward (`+α`) and backward (`-α`) inner-product Taylor bounds
   for `inner ℝ z_seam.1 (euc4FstCLM (T (q₁, v)) - a)` from `Cdx25B_86` estimates.
3. `cdx25p1_common_seam_sector_and_estimates`: augments `cdx25B_common_seam_transition_estimates`
   on the common native chart `U_nat` with `V_G`-shrinkage, uniform `κ_sec > 0`, and uniform
   forward-sector clearance of `S1.B.swarmRetainedBase S1.ρ k` and `(S1.t k).torusMap j '' modelPuncturedTorus4D`.
4. `cdx25p1_lift_seamBridge_pair`: constructs `(flipW, δ_bridge)` and lifted regular annuli
   `(A_flip, C_2A, C_2BC)` with exact matching seams, pairwise open/closed separation, box &
   forward-cone containment, Stage-1 clearance, and Zone 0 / Zone 1 separation from `Turn 1 ∪ GlideMid`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section ForwardConePrimitives

private lemma cdx25p1_merTube_torusThick_eq
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv2 : ‖v‖ < 2)
    {θ φ : BoundaryS1} {w : ClosedD2}
    (hEq : torusThickMap θ.1 φ.1 w.1 = s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) :
    (s31cMerTubeTorusPt isB α ψ).1 = θ.1 ∧ (s31cMerTubeTorusPt isB α ψ).2 = φ.1 ∧ v = w.1 := by
  rw [s31cMerTubeChart4D_apply] at hEq
  have hlt2 : ∀ x : Euc 2, ‖x‖ < 2 → |x 0| < 2 ∧ |x 1| < 2 := fun x hx =>
    ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx,
     lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1) hx⟩
  have hv := hlt2 v hv2; have hw := hlt2 w.1 (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) one_lt_two)
  have hn1 : ‖(s31cMerTubeTorusPt isB α ψ).1‖ = 1 ∧ ‖(s31cMerTubeTorusPt isB α ψ).2‖ = 1 := by
    cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  obtain ⟨ht1, hp1, hv1, _⟩ := torusThickInv_leftInverse_open hn1.1 hn1.2 hv.1 hv.2
  obtain ⟨ht2, hp2, hw1, _⟩ := torusThickInv_leftInverse_open
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hw.1 hw.2
  exact ⟨by rw [← ht1, ← ht2]; exact congrArg torusThickInvTheta hEq.symm,
    by rw [← hp1, ← hp2]; exact congrArg torusThickInvPhi hEq.symm,
    by rw [← hv1, ← hw1]; exact congrArg torusThickInvV hEq.symm⟩

lemma cdx25p1_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, w⟩, _, hEq⟩
  have hvw := (cdx25p1_merTube_torusThick_eq isB α ψ hv2 hEq).2.2
  have hle : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2; rw [← hvw] at hle; linarith

lemma cdx25p1_merTube_not_mem_modelPuncturedTorus_of_cone
    (isB : Bool) {α ψ : ℝ} {v : Euc 2}
    (hα_gt : s31cMerTubeSeamAlpha < α)
    (hα_le : α ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2)
    (hψ_cone : ψ ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α - s31cMerTubeSeamAlpha))
    (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hnorm_base : ∀ u : ℝ, ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := fun u => by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq u, show (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 =
      (Real.cos u ^ 2 + Real.sin u ^ 2) + 1 - 2 * Real.cos u by ring]
  have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp
  let θ := Real.pi - α; let θ₀ := s31cMerTubeSeamAngle
  have hθ_lt : θ < θ₀ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_gt; linarith
  have hθ_lo : θ₀ / 2 ≤ θ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_le; linarith
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hθ_lt
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
  have hsin_le : Real.sin (θ₀ / 2) ≤ Real.sin c :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hbd.1]) (by linarith [hbd.2]) (by linarith)
  have hcos_diff : Real.sin (θ₀ / 2) * (α - s31cMerTubeSeamAlpha) ≤ Real.cos θ - Real.cos θ₀ := by
    have hdiff_eq : θ₀ - θ = α - s31cMerTubeSeamAlpha := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha; ring
    have h1 : Real.cos θ₀ - Real.cos θ = (-Real.sin c) * (θ₀ - θ) :=
      (div_eq_iff (sub_pos.mpr hθ_lt).ne').mp hslope.symm
    rw [show Real.cos θ - Real.cos θ₀ = Real.sin c * (α - s31cMerTubeSeamAlpha) by rw [← hdiff_eq]; linarith]
    exact mul_le_mul_of_nonneg_right hsin_le (by linarith)
  have hcos_θ₀ : Real.cos θ₀ = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hψ_bd : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by
    have h1 : 1 - Real.cos ψ = 2 * (Real.sin (ψ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring] at h2
      nlinarith only [h2, Real.cos_sq_add_sin_sq (ψ / 2)]
    have h2 : (Real.sin (ψ / 2)) ^ 2 ≤ (ψ / 2) ^ 2 := by
      have ha := Real.abs_sin_le_abs (x := ψ / 2)
      nlinarith only [ha, sq_abs (Real.sin (ψ / 2)), sq_abs (ψ / 2), abs_nonneg (Real.sin (ψ / 2)), abs_nonneg (ψ / 2)]
    linarith
  have hdist_lt : ‖(s31cMerTubeTorusPt isB α ψ).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB α ψ).2 - torusBaseE0‖ ^ 2 < 1 / 16 := by
    have hA : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos θ := by rw [hrot, hnorm_base, Real.cos_neg]
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true] <;>
      linarith [hA, hnorm_base ψ, hcos_diff, hcos_θ₀, hψ_bd, hψ_cone]
  rintro ⟨⟨⟨θ', φ'⟩, w⟩, ⟨hq_mem, _⟩, hEq⟩
  obtain ⟨hθeq, hφeq, _⟩ := cdx25p1_merTube_torusThick_eq isB α ψ hv2 hEq
  rw [hθeq, hφeq] at hdist_lt; exact not_lt_of_ge hq_mem hdist_lt

/-- **Forward & Backward Cone Inner-Product Taylor Bounds (`cdx25p1_seam_forwardCone_taylor`)**:
From `Cdx25B_86` estimates and uniform `κ_sec > 0`, controls `inner ℝ z.1 (T₁(q₁, v) - a)` from
below on the forward ray (`q₁ 0 ≥ p₀ 0, q₁ 1 = p₀ 1`) and from above on the backward half-plane (`q₁ 0 ≤ p₀ 0`). -/
theorem cdx25p1_seam_forwardCone_taylor
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 a : Euc 2} {z_seam : BoundaryS1} {δ_0 ε_0 M_T κ_sec : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T) (_hκ0 : 0 < κ_sec)
    (hSeam : ∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (a, v))
    (hJac : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1 ∧
      inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_seam.1 = 0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ q₁ ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q₁, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)))
    {q₁ v : Euc 2} (hq₁ : q₁ ∈ Metric.closedBall p_0 δ_0)
    (hv : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0)) :
    (p_0 0 ≤ q₁ 0 → q₁ 1 = p_0 1 →
      κ_sec * (q₁ 0 - p_0 0) - M_T * (q₁ 0 - p_0 0) ^ 2 -
        M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) ≤
        inner ℝ z_seam.1 (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a)) ∧
    (q₁ 0 ≤ p_0 0 →
      inner ℝ z_seam.1 (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) ≤
        -κ_sec * (p_0 0 - q₁ 0) + M_T * ‖q₁ - p_0‖ ^ 2 +
          M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1)) := by
  let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv₀_mem : v₀ ∈ ClosedD2 := by
    dsimp only [v₀]; split_ifs with hle
    · exact mem_closedBall_zero_iff.mpr hle
    · have hgt : 0 < ‖v‖ := by linarith [not_le.mp hle]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgt.le), inv_mul_cancel₀ hgt.ne']
  have hdv₀ : ‖v - v₀‖ = max 0 (‖v‖ - 1) := by
    dsimp only [v₀]; split_ifs with hle
    · rw [sub_self, norm_zero, max_eq_left (by linarith)]
    · have hgt : 1 < ‖v‖ := not_le.mp hle
      have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith), max_eq_right (by linarith)]
  have hbox_sub' : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact hBox_sub ⟨(u, w), ⟨Metric.closedBall_subset_closedBall (by linarith) hu,
      Metric.closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩
  -- Step 1: Vertical error `‖T₁(q₁, v) - T₁(q₁, v₀)‖ ≤ M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1)`:
  have hErr_v : ‖euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀)))‖ ≤
      M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) := by
    have hseg : ∀ w ∈ segment ℝ v₀ v, ‖w‖ ≤ 1 + ε_0 ∧ max 0 (‖w‖ - 1) ≤ max 0 (‖v‖ - 1) := fun w hw => by
      rcases hw with ⟨s, t, hs, ht, hst, rfl⟩
      have h1 : ‖s • v₀ + t • v‖ ≤ max 1 ‖v‖ := by
        calc ‖s • v₀ + t • v‖ ≤ s * ‖v₀‖ + t * ‖v‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
          _ ≤ s * max 1 ‖v‖ + t * max 1 ‖v‖ := add_le_add
              (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hv₀_mem).trans (le_max_left _ _)) hs)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
          _ = max 1 ‖v‖ := by rw [← add_mul, hst, one_mul]
      refine ⟨h1.trans (max_le (by linarith) (mem_closedBall_zero_iff.mp hv)), ?_⟩
      rcases le_total ‖v‖ 1 with hle | hge
      · rw [max_eq_left hle] at h1; rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      · rw [max_eq_right hge] at h1
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖v‖ - 1)]
        exact max_le (by linarith) (by linarith)
    have hgd : ∀ w ∈ segment ℝ v₀ v, HasFDerivAt (fun x => euc4FstCLM (T (euc2ProdToEuc4 (q₁, x))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q₁, w))).comp childBAnnInr4)) w := fun w hw => by
      have hmem : euc2ProdToEuc4 (q₁, w) ∈ W_t :=
        hbox_sub' ⟨(q₁, w), ⟨hq₁, mem_closedBall_zero_iff.mpr (hseg w hw).1⟩, rfl⟩
      exact euc4FstCLM.hasFDerivAt.comp w
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp
          w (childBAnn_hasFDerivAt_prod_inr q₁ w))
    have hm := (convex_segment v₀ v).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hgd w hw).differentiableAt)
      (fun w hw => by
        rw [(hgd w hw).fderiv]
        exact (hDeriv_bd q₁ hq₁ w (mem_closedBall_zero_iff.mpr (hseg w hw).1)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg w hw).2) (by linarith)))
      (left_mem_segment ℝ v₀ v) (right_mem_segment ℝ v₀ v)
    rwa [hdv₀] at hm
  -- Step 2: Horizontal quadratic Taylor error `‖T₁(q₁, v₀) - a - A_T(p_0, v₀)(q₁ - p_0)‖ ≤ M_T * ‖q₁ - p_0‖^2`:
  let A₀ : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v₀))).comp childBAnnInl4)
  have hErr_u : ‖(euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀))) - a) - A₀ (q₁ - p_0)‖ ≤ M_T * ‖q₁ - p_0‖ ^ 2 := by
    let g : Euc 2 → Euc 2 := fun x => euc4FstCLM (T (euc2ProdToEuc4 (x, v₀))) - A₀ (x - p_0)
    have hbox_x : ∀ x ∈ segment ℝ p_0 q₁, euc2ProdToEuc4 (x, v₀) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun x hx =>
      ⟨(x, v₀), ⟨(convex_closedBall p_0 δ_0).segment_subset (mem_closedBall_self hδ0.le) hq₁ hx,
        Metric.closedBall_subset_closedBall (by linarith) hv₀_mem⟩, rfl⟩
    have hfd_lip : ∀ c ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ d ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        ‖fderiv ℝ T c - fderiv ℝ T d‖ ≤ M_T * ‖c - d‖ := fun c hc d hd =>
      (childBAnnProdBox_convex p_0 δ_0 (1 + ε_0)).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => ((hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)).contDiffAt
          (hWt_open.mem_nhds (hbox_sub' hq))).differentiableAt (by simp))
        (fun q hq => (hBox_est q hq).2) hd hc
    have hgd : ∀ x ∈ segment ℝ p_0 q₁, HasFDerivAt g
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (x, v₀)) -
          fderiv ℝ T (euc2ProdToEuc4 (p_0, v₀))).comp childBAnnInl4)) x := fun x hx => by
      have hTd := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hbox_sub' (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
      have hinl : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (y, v₀)) childBAnnInl4 x := by
        simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v₀ x
      have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x hinl)
      have h2 := A₀.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p_0)
      exact (h1.sub h2).congr_fderiv (by ext h; simp [A₀, sub_apply])
    have hm := (convex_segment p_0 q₁).norm_image_sub_le_of_norm_fderiv_le (C := M_T * ‖q₁ - p_0‖)
      (fun x hx => (hgd x hx).differentiableAt)
      (fun x hx => by
        rw [(hgd x hx).fderiv]
        have h0b := hbox_x p_0 (left_mem_segment ℝ p_0 q₁)
        refine (childBAnn_opNorm_fst_inl _).trans ((hfd_lip _ (hbox_x x hx) _ h0b).trans ?_)
        have hd_x : ‖euc2ProdToEuc4 (x, v₀) - euc2ProdToEuc4 (p_0, v₀)‖ = ‖x - p_0‖ := by
          have := childBAnn_euc4_dist_inl p_0 (x - p_0) v₀; rwa [add_sub_cancel] at this
        have hx_le : ‖x - p_0‖ ≤ ‖q₁ - p_0‖ := by
          rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
          have : s • p_0 + t • q₁ - p_0 = t • (q₁ - p_0) := by
            have hs_eq : s = 1 - t := by linarith
            rw [hs_eq]; module
          rw [this, norm_smul, Real.norm_of_nonneg ht]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
      (left_mem_segment ℝ p_0 q₁) (right_mem_segment ℝ p_0 q₁)
    have hg0 : g p_0 = a := by
      dsimp only [g]; rw [sub_self, map_zero, sub_zero, hSeam v₀ hv₀_mem, childBAnn_euc4Fst_mk]
    rw [hg0] at hm; dsimp only [g] at hm
    have hrew : (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀))) - A₀ (q₁ - p_0)) - a =
        (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀))) - a) - A₀ (q₁ - p_0) := by abel
    rw [hrew] at hm; nlinarith only [hm]
  -- Step 3: Exact linear term `inner ℝ z_seam.1 (A₀ (q₁ - p_0)) = (q₁ 0 - p_0 0) * f_sec v₀`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hq_decomp : q₁ - p_0 = (q₁ 0 - p_0 0) • e0 + (q₁ 1 - p_0 1) • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hlin : inner ℝ z_seam.1 (A₀ (q₁ - p_0)) = (q₁ 0 - p_0 0) * inner ℝ (A₀ e0) z_seam.1 := by
    have hA0e1 : inner ℝ (A₀ e1) z_seam.1 = 0 := (hJac v₀ hv₀_mem).2
    rw [hq_decomp, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (A₀ e1) z_seam.1, hA0e1, mul_zero, add_zero, real_inner_comm (A₀ e0) z_seam.1]
  have htot_err : |inner ℝ z_seam.1 (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) -
      (q₁ 0 - p_0 0) * inner ℝ (A₀ e0) z_seam.1| ≤
      M_T * ‖q₁ - p_0‖ ^ 2 + M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) := by
    rw [← hlin, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_eq_one_of_boundaryS1 z_seam, one_mul]
    have hsplit : (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) - A₀ (q₁ - p_0) =
        (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀)))) +
        ((euc4FstCLM (T (euc2ProdToEuc4 (q₁, v₀))) - a) - A₀ (q₁ - p_0)) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith [hErr_v, hErr_u])
  have hκ_v₀ : κ_sec ≤ inner ℝ (A₀ e0) z_seam.1 := (hJac v₀ hv₀_mem).1
  constructor
  · intro hge h1eq
    have hnorm_eq : ‖q₁ - p_0‖ = q₁ 0 - p_0 0 := by
      have hsq := EuclideanSpace.norm_sq_eq (q₁ - p_0)
      rw [Fin.sum_univ_two] at hsq
      simp only [PiLp.sub_apply, h1eq, sub_self, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
      nlinarith [hsq, norm_nonneg (q₁ - p_0), hge]
    rw [hnorm_eq] at htot_err ⊢
    have h1 : κ_sec * (q₁ 0 - p_0 0) ≤ (q₁ 0 - p_0 0) * inner ℝ (A₀ e0) z_seam.1 := by nlinarith
    linarith [(abs_le.mp htot_err).1, h1]
  · intro hle
    have h1 : (q₁ 0 - p_0 0) * inner ℝ (A₀ e0) z_seam.1 ≤ -κ_sec * (p_0 0 - q₁ 0) := by nlinarith
    linarith [(abs_le.mp htot_err).2, h1]

end ForwardConePrimitives

section CommonSeamSectorAndLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Common Native Seam Chart + Uniform `κ_sec` + Forward-Sector Clearance
(`cdx25p1_common_seam_sector_and_estimates`)**:
Augments `cdx25B_common_seam_transition_estimates` on the common native chart `U_nat` with
uniform `κ_sec > 0` and uniform forward-sector exclusion of BOTH `S1.B.swarmRetainedBase S1.ρ k`
AND `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
theorem cdx25p1_common_seam_sector_and_estimates
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {U_nat : Set Euc4} (hU : IsOpen U_nat)
    (hSub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hFinj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_nat) :
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let G_tor : Euc4 → M := (S1.t k).torusMap j ∘ s31cMerTubeChart4D isB
    let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    ∃ (W_tr : Set Euc4) (T : Euc4 → Euc4) (δ_0 ε_0 c_A M_T M_st κ_sec : ℝ),
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧
      ContDiffOn ℝ ∞ T W_tr ∧
      (∀ q ∈ W_tr, Function.Bijective (fderiv ℝ T q)) ∧
      Set.InjOn T W_tr ∧
      (∀ q ∈ W_tr, T q ∈ U_nat ∧ F_base (T q) = G_tor q) ∧
      (∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_seam, v)) ∧
      0 < δ_0 ∧ 0 < ε_0 ∧ ε_0 ≤ 1 / 4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧ 1 ≤ M_st ∧ 0 < κ_sec ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st) ∧
      childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr ∧
      (∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
        Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
        ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T) ∧
      (∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) - u_seam‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2)) ∧
      (∀ v ∈ ClosedD2,
        κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1 ∧
        inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_seam.1 = 0) ∧
      (∀ θ_sec : ℝ, 0 < θ_sec → θ_sec ≤ 1 →
        ∃ (r_half ε_sec : ℝ), 0 < r_half ∧ 0 < ε_sec ∧ ε_sec ≤ ε_0 ∧
          childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ U_nat ∧
          (∀ u : Euc 2, 0 < ‖u - u_seam‖ → ‖u - u_seam‖ ≤ r_half →
            θ_sec * ‖u - u_seam‖ ≤ inner ℝ z_seam.1 (u - u_seam) →
            ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
              F_base (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
              F_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  intro F_base G_tor z_seam u_seam p_0
  obtain ⟨W_tr0, T, _, _, _, _, M_st, hWtr0_open, hDisc_sub0, hT_cd0, hT_bij0, hT_inj0, hT_compat0,
    hT_seam, hT_jac, _, _, _, _, _, hMst1, hMst_bd, _, _, _⟩ :=
    cdx25B_common_seam_transition_estimates k j isB hU hSub
  -- Shrink `W_tr0` into an open injective thickening `V_G` of `modelPuncturedTorus4D` and `{‖v‖ < 2}`:
  obtain ⟨r_G, hrG0, _hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) s32c_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  have hVG_open : IsOpen V_G := Metric.isOpen_thickening
  let W_tr : Set Euc4 := W_tr0 ∩ {z : Euc4 | ‖euc4SndCLM z‖ < 2} ∩ (s31cMerTubeChart4D isB) ⁻¹' V_G
  have hWtr_open : IsOpen W_tr :=
    (hWtr0_open.inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
      (hVG_open.preimage (s31cMerTubeChart4D_contDiff isB).continuous)
  have hWtr_sub0 : W_tr ⊆ W_tr0 := inter_subset_left.trans inter_subset_left
  have hDisc_sub : s31cSeamDisc4D ⊆ W_tr := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    refine ⟨⟨hDisc_sub0 ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩, ?_⟩
    · change ‖euc4SndCLM (euc2ProdToEuc4 (p_0, v))‖ < 2
      rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]
    · refine Metric.self_subset_thickening hrG0 _ ?_
      rw [s31cMerTubeChart4D_apply]
      let q_s := s31cMerTubeSeamPt isB
      exact ⟨(q_s.1, ⟨v, hv⟩), ⟨le_of_eq q_s.2.symm, trivial⟩, rfl⟩
  -- Re-extract quantitative estimates on shrunk `W_tr`:
  obtain ⟨_, δ_0, ε_0, c_A, M_T, hδ0, hε0, hε0_le, hcA, hMT1, hBox_Wtr, hBox_est, hDeriv_est⟩ :=
    childBAnn_seamTransition_estimates T hWtr_open p_0 u_seam hDisc_sub
      (hT_cd0.mono hWtr_sub0) (fun q hq => hT_bij0 q (hWtr_sub0 hq))
      (fun v hv => hT_seam v (mem_closedBall_zero_iff.mp hv))
  -- Compactness lower bound `κ_sec > 0` on `ClosedD2`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let f_in : Euc 2 → ℝ := fun v => inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 e0))) z_seam.1
  have hfin_cont : ContinuousOn f_in ClosedD2 := by
    have hfd_cont : ContinuousOn (fderiv ℝ T) W_tr :=
      ((hT_cd0.mono hWtr_sub0).fderiv_of_isOpen hWtr_open (m := 1) (by simp)).continuousOn
    have h1 : ContinuousOn (fun v : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (p_0, v)) (childBAnnInl4 e0)) ClosedD2 :=
      (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 e0)).continuous.comp_continuousOn
        (hfd_cont.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun v hv => hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)
    exact ((innerSL ℝ z_seam.1).continuous.comp_continuousOn (euc4FstCLM.continuous.comp_continuousOn h1)).congr
      fun v _ => real_inner_comm _ _
  obtain ⟨v_min, hvmin_mem, hvmin⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hfin_cont
  let κ_sec : ℝ := f_in v_min
  have hκ_pos : 0 < κ_sec := (hT_jac v_min (mem_closedBall_zero_iff.mp hvmin_mem)).2.2.2
  have hκ_ge : ∀ v ∈ ClosedD2, κ_sec ≤ f_in v := fun v hv => isMinOn_iff.mp hvmin v hv
  -- Construct smooth two-sided inverse `T_inv` of `T` on `W_b := T '' W_tr`:
  obtain ⟨e_tr, he_max, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hWtr_open (hT_cd0.mono hWtr_sub0).contMDiffOn
      (hT_inj0.mono hWtr_sub0) (fun z hz => by simpa using hT_bij0 z (hWtr_sub0 hz))
  let W_b : Set Euc4 := e_tr.source
  let T_inv : Euc4 → Euc4 := e_tr
  have hWb_open : IsOpen W_b := e_tr.open_source
  have hTinv_cd : ContDiffOn ℝ ∞ T_inv W_b :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he_max)
  have hTinv_map : ∀ q ∈ W_b, T_inv q ∈ W_tr ∧ T (T_inv q) = q := fun q hq => by
    have hmem : T_inv q ∈ W_tr := by rw [← he_tgt]; exact e_tr.map_source hq
    exact ⟨hmem, by rw [← he_symm _ hmem]; exact e_tr.left_inv hq⟩
  have hTinv_bij : ∀ q ∈ W_b, Function.Bijective (fderiv ℝ T_inv q) := fun q hq => by
    have h1 := hTinv_map q hq
    have hfd_comp : (fderiv ℝ T (T_inv q)).comp (fderiv ℝ T_inv q) = ContinuousLinearMap.id ℝ Euc4 :=
      (((((hT_cd0.mono hWtr_sub0).contDiffAt (hWtr_open.mem_nhds h1.1)).differentiableAt (by simp)).hasFDerivAt.comp q
        ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hq) fun x hx => (hTinv_map x hx).2.symm)).unique (hasFDerivAt_id q)
    have hinj : Function.Injective (fderiv ℝ T_inv q) := fun a b hab => by
      have h3 : ∀ x, fderiv ℝ T (T_inv q) (fderiv ℝ T_inv q x) = x := fun x =>
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd_comp
      simpa only [h3] using congrArg (fderiv ℝ T (T_inv q)) hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hDisc_b : euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2) ⊆ W_b := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩; rw [show W_b = T '' W_tr from he_src]
    exact ⟨euc2ProdToEuc4 (p_0, v), hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩, hT_seam v (mem_closedBall_zero_iff.mp hv)⟩
  have hTinv_seam : ∀ v ∈ ClosedD2, T_inv (euc2ProdToEuc4 (u_seam, v)) = euc2ProdToEuc4 (p_0, v) := fun v hv => by
    rw [← hT_seam v (mem_closedBall_zero_iff.mp hv)]; exact he_apply _ (hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)
  obtain ⟨_, δ_inv, ε_inv, _, M_inv, hδinv0, hεinv0, _, _, hMinv1, hBox_Wb, hBox_inv_est, hDeriv_inv⟩ :=
    childBAnn_seamTransition_estimates T_inv hWb_open u_seam p_0 hDisc_b hTinv_cd hTinv_bij hTinv_seam
  have hAinv_coord0 : ∀ v ∈ ClosedD2, ∀ w : Euc 2,
      (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v)) (childBAnnInl4 w))) 0 =
        inner ℝ z_seam.1 w / f_in v := fun v hv w => by
    let q_b := euc2ProdToEuc4 (u_seam, v); let q_t := euc2ProdToEuc4 (p_0, v)
    have hqb : q_b ∈ W_b := hDisc_b ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩
    have hqt : q_t ∈ W_tr := hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    have hTd_qb : HasFDerivAt T (fderiv ℝ T q_t) (T_inv q_b) := by
      have hqt_eq : T_inv q_b = q_t := hTinv_seam v hv
      rw [hqt_eq]
      exact (((hT_cd0.mono hWtr_sub0).contDiffAt (hWtr_open.mem_nhds hqt)).differentiableAt (by simp)).hasFDerivAt
    have hfd_comp : (fderiv ℝ T q_t).comp (fderiv ℝ T_inv q_b) = ContinuousLinearMap.id ℝ Euc4 :=
      ((hTd_qb.comp q_b ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hqb)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hqb) fun x hx => (hTinv_map x hx).2.symm)).unique (hasFDerivAt_id q_b)
    let d := euc4FstCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    let k_v := euc4SndCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    have hsplit : fderiv ℝ T_inv q_b (childBAnnInl4 w) = childBAnnInl4 d + childBAnnInr4 k_v := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ T_inv q_b (childBAnnInl4 w))]
      change euc2ProdToEuc4CLM (d, k_v) = euc2ProdToEuc4CLM (d, 0) + euc2ProdToEuc4CLM (0, k_v)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hAw : euc4FstCLM (fderiv ℝ T q_t (childBAnnInl4 d)) = w := by
      have h1 : fderiv ℝ T q_t (fderiv ℝ T_inv q_b (childBAnnInl4 w)) = childBAnnInl4 w :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (childBAnnInl4 w)) hfd_comp
      rw [hsplit, map_add, show fderiv ℝ T q_t (childBAnnInr4 k_v) = childBAnnInr4 k_v from
        (hT_jac v (mem_closedBall_zero_iff.mp hv)).1 k_v] at h1
      have h3 := congrArg euc4FstCLM h1
      rwa [map_add, show euc4FstCLM (childBAnnInr4 k_v) = 0 from childBAnn_euc4Fst_mk 0 k_v, add_zero,
        show euc4FstCLM (childBAnnInl4 w) = w from childBAnn_euc4Fst_mk w 0] at h3
    have hd_decomp : d = d 0 • e0 + d 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    have hinner : inner ℝ w z_seam.1 = d 0 * f_in v := by
      have he1_zero : inner ℝ (euc4FstCLM ((fderiv ℝ T q_t) (childBAnnInl4 e1))) z_seam.1 = 0 :=
        (hT_jac v (mem_closedBall_zero_iff.mp hv)).2.2.1
      conv_lhs => rw [← hAw, hd_decomp]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      rw [he1_zero, mul_zero, add_zero]
    rw [real_inner_comm w z_seam.1, hinner, mul_div_cancel_right₀ _ (lt_of_lt_of_le hκ_pos (hκ_ge v hv)).ne']
  refine ⟨W_tr, T, δ_0, ε_0, c_A, M_T, M_st, κ_sec, hWtr_open, hDisc_sub, hT_cd0.mono hWtr_sub0,
    fun q hq => hT_bij0 q (hWtr_sub0 hq), hT_inj0.mono hWtr_sub0,
    fun q hq => hT_compat0 q (hWtr_sub0 hq), fun v hv => hT_seam v (mem_closedBall_zero_iff.mp hv),
    hδ0, hε0, hε0_le, hcA, hMT1, hMst1, hκ_pos, hMst_bd, hBox_Wtr, hBox_est, hDeriv_est,
    fun v hv => ⟨hκ_ge v hv, (hT_jac v (mem_closedBall_zero_iff.mp hv)).2.2.1⟩, ?_⟩
  -- Forward-sector clearance on `U_nat`:
  intro θ_sec hθ0 hθ1
  let c_0 : ℝ := 1 / (8 * M_inv); have hc0_pos : 0 < c_0 := by positivity
  have hsin_pos : 0 < Real.sin (s31cMerTubeSeamAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos s31cMerTubeSeamAngle_bounds.1)
      (by linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos])
  let C_inv_2 : ℝ := M_inv * (1 + 2 / c_0 + 2 / c_0 ^ 2); have hCinv2_pos : 0 < C_inv_2 := by positivity
  let C_ψ : ℝ := 2 * M_inv * (1 + 1 / c_0 ^ 2); have hCψ_pos : 0 < C_ψ := by positivity
  let r_half : ℝ := min (min (δ_inv / 2) (1 / 2))
    (min (θ_sec / (8 * M_T * C_inv_2))
      (min (s31cMerTubeSeamAngle / (8 * M_inv * (1 + 1 / c_0 ^ 2)))
        (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T * C_ψ ^ 2))))
  let ε_sec : ℝ := min ε_0 (min ε_inv (1 / (8 * M_inv)))
  have hθ₀_pos : 0 < s31cMerTubeSeamAngle := s31cMerTubeSeamAngle_bounds.1
  have hrh0 : 0 < r_half := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεsec0 : 0 < ε_sec := lt_min hε0 (lt_min hεinv0 (by positivity))
  have hBox_sub_Wb : childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ W_b := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine hBox_Wb ⟨(u, v), ⟨Metric.closedBall_subset_closedBall
      (by have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith) hu,
      Metric.closedBall_subset_closedBall
      (by have : ε_sec ≤ ε_inv := (min_le_right _ _).trans (min_le_left _ _); linarith) hv⟩, rfl⟩
  have hBox_sub_Unat : childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ U_nat := fun q hq => by
    have h1 := hTinv_map q (hBox_sub_Wb hq); rw [← h1.2]; exact (hT_compat0 _ (hWtr_sub0 h1.1)).1
  refine ⟨r_half, ε_sec, hrh0, hεsec0, min_le_left _ _, hBox_sub_Unat, fun u hu_pos hu_le hcone v hv1 hv2 => ?_⟩
  have hqv_box : euc2ProdToEuc4 (u, v) ∈ childBAnnProdBox u_seam r_half (1 + ε_sec) :=
    ⟨(u, v), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hqv_Unat : euc2ProdToEuc4 (u, v) ∈ U_nat := hBox_sub_Unat hqv_box
  have hqv_Wb : euc2ProdToEuc4 (u, v) ∈ W_b := hBox_sub_Wb hqv_box
  refine ⟨?_, ?_⟩
  · -- Disjoint from `S1.B.swarmRetainedBase S1.ρ k` via `hFinj` on `U_nat`:
    rintro ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hp_Unat : handleToEuc4 p ∈ U_nat :=
      hSub ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    have hz_eq : handleToEuc4 p = euc2ProdToEuc4 (u, v) := hFinj hp_Unat hqv_Unat hEq
    have hv_eq : p.2.1 = v := by simpa only [handleToEuc4, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hz_eq
    have hp2 : ‖v‖ ≤ 1 := by rw [← hv_eq]; exact mem_closedBall_zero_iff.mp p.2.2
    linarith
  · -- Disjoint from `(S1.t k).torusMap j '' modelPuncturedTorus4D`:
    have hT_map := hTinv_map _ hqv_Wb
    have hF_eq : F_base (euc2ProdToEuc4 (u, v)) = G_tor (T_inv (euc2ProdToEuc4 (u, v))) := by
      conv_lhs => rw [← hT_map.2]
      exact (hT_compat0 _ (hWtr_sub0 hT_map.1)).2
    rw [hF_eq]
    rintro ⟨y, hy_mod, hEq⟩
    have hy_VG : y ∈ V_G := Metric.self_subset_thickening hrG0 _ hy_mod
    have hchart_eq : s31cMerTubeChart4D isB (T_inv (euc2ProdToEuc4 (u, v))) = y :=
      hrG_inj hT_map.1.2 hy_VG hEq.symm
    have hnot_mod : s31cMerTubeChart4D isB (T_inv (euc2ProdToEuc4 (u, v))) ∉ modelPuncturedTorus4D := by
      let q_out := T_inv (euc2ProdToEuc4 (u, v))
      let α_out := (euc4FstCLM q_out) 0
      let ψ_out := (euc4FstCLM q_out) 1
      let v_out := euc4SndCLM q_out
      have hq_rew : q_out = euc2ProdToEuc4 (WithLp.toLp 2 ![α_out, ψ_out], v_out) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod q_out]; apply congrArg euc2ProdToEuc4; apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      have hvout_lt2 : ‖v_out‖ < 2 := hT_map.1.1.2
      have hu_dinv : u ∈ Metric.closedBall u_seam δ_inv := by
        have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _)
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le.trans (by linarith)
      have hv_einv : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_inv) := by
        have hε_le_inv : ε_sec ≤ ε_inv := (min_le_right _ _).trans (min_le_left _ _)
        exact mem_closedBall_zero_iff.mpr (hv2.trans (by linarith))
      have hEst_q := hDeriv_inv u hu_dinv v hv_einv
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖v‖ - 1)] at hEst_q
      change s31cMerTubeChart4D isB q_out ∉ modelPuncturedTorus4D
      rw [hq_rew]
      by_cases hcase : ‖u - u_seam‖ ≤ c_0 * (‖v‖ - 1)
      · refine cdx25p1_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one isB α_out ψ_out ?_ hvout_lt2
        have hε_c0 : ε_sec ≤ 1 / (8 * M_inv) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2) ≤ (1 / 2 : ℝ) * (‖v‖ - 1) := by
          have h2 : (‖v‖ - 1) ^ 2 ≤ (1 / (8 * M_inv)) * (‖v‖ - 1) := by nlinarith only [hv1, hv2, hε_c0]
          have h14 : (1 / (8 * M_inv)) + (1 / (8 * M_inv)) = 1 / (4 * M_inv) := by
            field_simp [show M_inv ≠ 0 by linarith]; ring
          have h3 : ‖u - u_seam‖ + (‖v‖ - 1) ^ 2 ≤ (1 / (4 * M_inv)) * (‖v‖ - 1) := by
            rw [← h14, add_mul]; dsimp only [c_0] at hcase; linarith only [hcase, h2]
          calc 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2)
              ≤ 2 * M_inv * ((1 / (4 * M_inv)) * (‖v‖ - 1)) := mul_le_mul_of_nonneg_left h3 (by linarith)
            _ = (1 / 2 : ℝ) * (‖v‖ - 1) := by field_simp [show M_inv ≠ 0 by linarith]; ring
        have htri := norm_add_le v_out (v - v_out); rw [add_sub_cancel, norm_sub_rev] at htri
        linarith [hEst_q.2.2.2]
      · have hv_u : ‖v‖ - 1 < ‖u - u_seam‖ / c_0 := (lt_div_iff₀ hc0_pos).mpr (by linarith [lt_of_not_ge hcase])
        let v_p : Euc 2 := ‖v‖⁻¹ • v
        have hvp_mem : v_p ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
            inv_mul_cancel₀ (by linarith)]
        have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
          have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hMain : (θ_sec / M_T) * ‖u - u_seam‖ ≤
            (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) 0 := by
          rw [hAinv_coord0 v_p hvp_mem (u - u_seam)]
          have hfin_le : f_in v_p ≤ M_T := by
            have h1 := abs_real_inner_le_norm (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e0))) z_seam.1
            rw [norm_eq_one_of_boundaryS1 z_seam, mul_one] at h1
            have he0 : ‖e0‖ = 1 := by
              have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
              nlinarith only [hsq, norm_nonneg e0]
            have h2 : ‖euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e0))‖ ≤ M_T := by
              have hp_box : euc2ProdToEuc4 (p_0, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
                ⟨(p_0, v_p), ⟨mem_closedBall_self hδ0.le, Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
              exact (ContinuousLinearMap.le_opNorm (euc4FstCLM.comp ((fderiv ℝ T _).comp childBAnnInl4)) e0).trans
                ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ hp_box).2.2.1) he0.le (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
            exact (le_abs_self _).trans (h1.trans h2)
          have hfin_pos : 0 < f_in v_p := lt_of_lt_of_le hκ_pos (hκ_ge v_p hvp_mem)
          calc (θ_sec / M_T) * ‖u - u_seam‖ = (θ_sec * ‖u - u_seam‖) / M_T := by ring
            _ ≤ inner ℝ z_seam.1 (u - u_seam) / M_T := div_le_div_of_nonneg_right hcone (by linarith)
            _ ≤ inner ℝ z_seam.1 (u - u_seam) / f_in v_p :=
                div_le_div_of_nonneg_left (by nlinarith [hcone, hθ0, hu_pos]) hfin_pos hfin_le
        have hErr_u : ‖(euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))‖ ≤
            M_inv * ‖u - u_seam‖ ^ 2 := by
          let g : Euc 2 → Euc 2 := fun x =>
            euc4FstCLM (T_inv (euc2ProdToEuc4 (x, v_p))) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (x - u_seam)))
          have hbox_x : ∀ x ∈ segment ℝ u_seam u, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv) := fun x hx =>
            ⟨(x, v_p), ⟨(convex_closedBall u_seam δ_inv).segment_subset (mem_closedBall_self hδinv0.le) hu_dinv hx,
              Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
          have hbox_sub_inv : childBAnnProdBox u_seam δ_inv (1 + ε_inv) ⊆ W_b := by
            rintro _ ⟨⟨a', b'⟩, ⟨ha, hb⟩, rfl⟩
            exact hBox_Wb ⟨(a', b'), ⟨Metric.closedBall_subset_closedBall (by linarith) ha,
              Metric.closedBall_subset_closedBall (by linarith) hb⟩, rfl⟩
          have hfd_inv_lip : ∀ a' ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv),
              ∀ b' ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv),
                ‖fderiv ℝ T_inv a' - fderiv ℝ T_inv b'‖ ≤ M_inv * ‖a' - b'‖ := fun a' ha b' hb =>
            (childBAnnProdBox_convex u_seam δ_inv (1 + ε_inv)).norm_image_sub_le_of_norm_fderiv_le
              (fun q hq => ((hTinv_cd.fderiv_of_isOpen hWb_open (m := ∞) (by simp)).contDiffAt
                (hWb_open.mem_nhds (hbox_sub_inv hq))).differentiableAt (by simp))
              (fun q hq => (hBox_inv_est q hq).2.2.2) hb ha
          have hg_d : ∀ x ∈ segment ℝ u_seam u, HasFDerivAt g
              (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (x, v_p)) -
                fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p))).comp childBAnnInl4)) x := fun x hx => by
            have hTd := ((hTinv_cd.contDiffAt (hWb_open.mem_nhds (hbox_sub_inv (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
            have hinl : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (y, v_p)) childBAnnInl4 x := by
              simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x
            have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x hinl)
            have h2 := (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p))).comp childBAnnInl4)).hasFDerivAt.comp
              x ((hasFDerivAt_id x).sub_const u_seam)
            exact (h1.sub h2).congr_fderiv (by ext h; simp [sub_apply])
          have hm := (convex_segment u_seam u).norm_image_sub_le_of_norm_fderiv_le (C := M_inv * ‖u - u_seam‖)
            (fun x hx => (hg_d x hx).differentiableAt)
            (fun x hx => by
              rw [(hg_d x hx).fderiv]
              have h0b := hbox_x u_seam (left_mem_segment ℝ u_seam u)
              refine (childBAnn_opNorm_fst_inl _).trans ((hfd_inv_lip _ (hbox_x x hx) _ h0b).trans ?_)
              have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (u_seam, v_p)‖ = ‖x - u_seam‖ := by
                have := childBAnn_euc4_dist_inl u_seam (x - u_seam) v_p; rwa [add_sub_cancel] at this
              have hx_le : ‖x - u_seam‖ ≤ ‖u - u_seam‖ := by
                rcases hx with ⟨a', b', ha, hb, hab, rfl⟩
                have : a' • u_seam + b' • u - u_seam = b' • (u - u_seam) := by
                  have ha_eq : a' = 1 - b' := by linarith
                  rw [ha_eq]; module
                rw [this, norm_smul, Real.norm_of_nonneg hb]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
              rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
            (left_mem_segment ℝ u_seam u) (right_mem_segment ℝ u_seam u)
          have hg0 : g u_seam = p_0 := by
            dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero, hTinv_seam v_p hvp_mem, childBAnn_euc4Fst_mk]
          rw [hg0] at hm; dsimp only [g] at hm
          have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) - p_0 =
              (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))) := by abel
          rw [hrew] at hm; nlinarith only [hm]
        have hErr_v : ‖euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))‖ ≤
            M_inv * (‖u - u_seam‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
          have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ε_inv ∧ max 0 (‖w‖ - 1) ≤ ‖v‖ - 1 := fun w hw => by
            rcases hw with ⟨a', b', ha, hb, hab, rfl⟩
            have h1 : ‖a' • v_p + b' • v‖ ≤ ‖v‖ := by
              calc ‖a' • v_p + b' • v‖ ≤ a' * ‖v_p‖ + b' * ‖v‖ := by
                    refine (norm_add_le _ _).trans ?_
                    rw [norm_smul a' v_p, norm_smul b' v, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
                _ ≤ a' * ‖v‖ + b' * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp_mem]) ha) le_rfl
                _ = ‖v‖ := by rw [← add_mul, hab, one_mul]
            exact ⟨h1.trans (mem_closedBall_zero_iff.mp hv_einv), max_le (by linarith) (by linarith)⟩
          have hg_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (T_inv (euc2ProdToEuc4 (u, x))))
              (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (u, w))).comp childBAnnInr4)) w := fun w hw => by
            have hmem : euc2ProdToEuc4 (u, w) ∈ W_b :=
              hBox_Wb ⟨(u, w), ⟨Metric.closedBall_subset_closedBall (by linarith) hu_dinv,
                mem_closedBall_zero_iff.mpr (by linarith [(hseg_w w hw).1])⟩, rfl⟩
            exact euc4FstCLM.hasFDerivAt.comp w
              ((((hTinv_cd.contDiffAt (hWb_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp w (childBAnn_hasFDerivAt_prod_inr u w))
          have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw => (hg_d w hw).differentiableAt)
            (fun w hw => by
              rw [(hg_d w hw).fderiv]
              exact ((hDeriv_inv u hu_dinv w (mem_closedBall_zero_iff.mpr (hseg_w w hw).1)).1).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg_w w hw).2) (by linarith)))
            (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
          rwa [hdv_p] at hm
        have hErr_tot : ‖(euc4FstCLM q_out - p_0) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))‖ ≤
            C_inv_2 * ‖u - u_seam‖ ^ 2 := by
          have htri := norm_add_le (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))))
            ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))))
          have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))) +
              ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
                euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) =
              (euc4FstCLM q_out - p_0) -
                euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))) := by abel
          rw [hrew] at htri
          have hvu_le : ‖v‖ - 1 ≤ ‖u - u_seam‖ / c_0 := hv_u.le
          have hsq_v : (‖u - u_seam‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ (1 / c_0 + 1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
            have hrew1 : (1 + 1 / c_0) * ‖u - u_seam‖ = ‖u - u_seam‖ + ‖u - u_seam‖ / c_0 := by ring
            have h1 : ‖u - u_seam‖ + (‖v‖ - 1) ≤ (1 + 1 / c_0) * ‖u - u_seam‖ := by linarith only [hvu_le, hrew1]
            have h2 := mul_le_mul h1 hvu_le (by linarith) (by positivity)
            have h3 : (1 + 1 / c_0) * ‖u - u_seam‖ * (‖u - u_seam‖ / c_0) = (1 / c_0 + 1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
              field_simp [hc0_pos.ne']
            linarith only [h2, h3]
          have hC : M_inv * (1 + 1 / c_0 + 1 / c_0 ^ 2) ≤ C_inv_2 := by
            dsimp only [C_inv_2]
            have h1 : 2 / c_0 = 2 * (1 / c_0) := by ring
            have h2 : 2 / c_0 ^ 2 = 2 * (1 / c_0 ^ 2) := by ring
            rw [h1, h2]
            nlinarith only [hMinv1, div_pos one_pos hc0_pos, div_pos one_pos (sq_pos_of_pos hc0_pos)]
          nlinarith only [htri, hErr_u, hErr_v, hsq_v, hC, hMinv1, sq_nonneg ‖u - u_seam‖]
        have hErr_coord0 : |(α_out - s31cMerTubeSeamAlpha) -
            (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) 0| ≤
            C_inv_2 * ‖u - u_seam‖ ^ 2 :=
          (show |((euc4FstCLM q_out - p_0) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) 0| ≤
              ‖(euc4FstCLM q_out - p_0) -
                euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))‖ by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0).trans hErr_tot
        have hr_C : C_inv_2 * r_half ≤ θ_sec / (8 * M_T) :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
            hCinv2_pos.le).trans_eq (by field_simp [hCinv2_pos.ne', show M_T ≠ 0 by linarith])
        have hα_lo : (θ_sec / (2 * M_T)) * ‖u - u_seam‖ ≤ α_out - s31cMerTubeSeamAlpha := by
          have h1 : C_inv_2 * ‖u - u_seam‖ ^ 2 ≤ (θ_sec / (8 * M_T)) * ‖u - u_seam‖ :=
            calc C_inv_2 * ‖u - u_seam‖ ^ 2 = (C_inv_2 * ‖u - u_seam‖) * ‖u - u_seam‖ := by ring
              _ ≤ (C_inv_2 * r_half) * ‖u - u_seam‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hCinv2_pos.le) (norm_nonneg _)
              _ ≤ (θ_sec / (8 * M_T)) * ‖u - u_seam‖ := mul_le_mul_of_nonneg_right hr_C (norm_nonneg _)
          have h2 : (θ_sec / (2 * M_T)) * ‖u - u_seam‖ + (θ_sec / (8 * M_T)) * ‖u - u_seam‖ ≤ (θ_sec / M_T) * ‖u - u_seam‖ := by
            have hpos_q : 0 < θ_sec / M_T := div_pos hθ0 (by linarith)
            have hrew1 : θ_sec / (2 * M_T) = (1 / 2) * (θ_sec / M_T) := by ring
            have hrew2 : θ_sec / (8 * M_T) = (1 / 8) * (θ_sec / M_T) := by ring
            rw [hrew1, hrew2]; nlinarith only [hpos_q, hu_pos]
          linarith only [(abs_le.mp hErr_coord0).1, hMain, h1, h2]
        have hq_norm_bd : ‖euc4FstCLM q_out - p_0‖ ≤ C_ψ * ‖u - u_seam‖ := by
          have hvu_sq : (‖v‖ - 1) ^ 2 ≤ (1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
            calc (‖v‖ - 1) ^ 2 = (‖v‖ - 1) * (‖v‖ - 1) := sq _
              _ ≤ (‖u - u_seam‖ / c_0) * (‖u - u_seam‖ / c_0) :=
                mul_le_mul hv_u.le hv_u.le (by linarith) (by positivity)
              _ = (1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by ring
          have hu_le1 : ‖u - u_seam‖ ≤ 1 := hu_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
          have hsq_le : ‖u - u_seam‖ ^ 2 ≤ ‖u - u_seam‖ := by nlinarith only [hu_pos, hu_le1]
          have hvu_lin : (‖v‖ - 1) ^ 2 ≤ (1 / c_0 ^ 2) * ‖u - u_seam‖ :=
            hvu_sq.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
          have hsum : ‖u - u_seam‖ + (‖v‖ - 1) ^ 2 ≤ (1 + 1 / c_0 ^ 2) * ‖u - u_seam‖ := by
            rw [add_mul, one_mul]; linarith only [hvu_lin]
          calc ‖euc4FstCLM q_out - p_0‖
              ≤ 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2) := hEst_q.2.2.1
            _ ≤ 2 * M_inv * ((1 + 1 / c_0 ^ 2) * ‖u - u_seam‖) :=
                mul_le_mul_of_nonneg_left hsum (by linarith)
            _ = C_ψ * ‖u - u_seam‖ := by dsimp only [C_ψ]; ring
        have hα_hi : α_out ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2 := by
          have ha : |α_out - s31cMerTubeSeamAlpha| ≤ C_ψ * ‖u - u_seam‖ :=
            (show |(euc4FstCLM q_out - p_0) 0| ≤ ‖euc4FstCLM q_out - p_0‖ by
              rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0).trans hq_norm_bd
          have h2 : C_ψ * r_half ≤ s31cMerTubeSeamAngle / 4 :=
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
              hCψ_pos.le).trans_eq (by dsimp only [C_ψ]; field_simp [show M_inv ≠ 0 by linarith, show (1 + 1 / c_0 ^ 2 : ℝ) ≠ 0 by positivity]; ring)
          linarith only [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hu_le hCψ_pos.le, h2, s31cMerTubeSeamAngle_bounds.1]
        have hψ_cone : ψ_out ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) := by
          have hb : |ψ_out| ≤ C_ψ * ‖u - u_seam‖ := by
            simpa [ψ_out, p_0] using (show |(euc4FstCLM q_out - p_0) 1| ≤ ‖euc4FstCLM q_out - p_0‖ by
              rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1).trans hq_norm_bd
          have hψ_sq : ψ_out ^ 2 ≤ C_ψ ^ 2 * ‖u - u_seam‖ ^ 2 := by nlinarith only [hb, sq_abs ψ_out, abs_nonneg ψ_out, hCψ_pos, hu_pos]
          have h2 : C_ψ ^ 2 * r_half ≤ Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T) :=
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
              (sq_nonneg C_ψ)).trans_eq (by field_simp [hCψ_pos.ne', show M_T ≠ 0 by linarith])
          have h3 : C_ψ ^ 2 * ‖u - u_seam‖ ^ 2 ≤ (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) * ‖u - u_seam‖ :=
            calc C_ψ ^ 2 * ‖u - u_seam‖ ^ 2 = (C_ψ ^ 2 * ‖u - u_seam‖) * ‖u - u_seam‖ := by ring
              _ ≤ (C_ψ ^ 2 * r_half) * ‖u - u_seam‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (sq_nonneg C_ψ)) (norm_nonneg _)
              _ ≤ (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) * ‖u - u_seam‖ :=
                mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          have hMT0 : 0 < M_T := by linarith
          have h4 : (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / M_T) * ‖u - u_seam‖ ≤
              2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) :=
            le_trans (le_of_eq (by field_simp [hMT0.ne']))
              (mul_le_mul_of_nonneg_left hα_lo (by positivity : (0 : ℝ) ≤ 2 * Real.sin (s31cMerTubeSeamAngle / 2)))
          have hpos_rhs : 0 < (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) * ‖u - u_seam‖ := by positivity
          have h4_eq : Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / M_T =
              4 * (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) := by ring
          rw [h4_eq] at h4; linarith only [hψ_sq, h3, h4, hpos_rhs]
        exact cdx25p1_merTube_not_mem_modelPuncturedTorus_of_cone isB
          (by
            have hMT0 : 0 < M_T := by linarith
            have hpos : 0 < (θ_sec / (2 * M_T)) * ‖u - u_seam‖ := by positivity
            linarith only [hα_lo, hpos])
          hα_hi hψ_cone hvout_lt2
    exact hnot_mod (hchart_eq ▸ hy_mod)

/-- **Lifted Seam-Bridge Pair (`cdx25p1_lift_seamBridge_pair`)**:
Given the common native chart `U_nat`, seam chart `T` + estimates + forward-sector clearance,
box radius `d_box`, base exit annulus `A`, linear seam budget `(ell, e)` (`r_end = 1 + 3*e/2`,
`qdist = ell * e`), and target torus normal frame `L_end`, produces `(flipW, δ_bridge)` and for any
`0 < δ_tor ≤ δ_bridge` lifts `(A_flip, C_2A, C_2BC)` into `M` with exact matching seams, mutual
separation, box containment, Stage-1 clearance, and Zone 0 / Zone 1 separation from `Turn 1 ∪ GlideMid`! -/
theorem cdx25p1_lift_seamBridge_pair
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {U_nat W_tr : Set Euc4} {T : Euc4 → Euc4}
    {δ_0 ε_0 c_A M_T M_st κ_sec d_box r_half ε_sec : ℝ}
    (hU : IsOpen U_nat)
    (hFcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hFbij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hFinj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hRet_sub : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hWtr_open : IsOpen W_tr) (hT_cd : ContDiffOn ℝ ∞ T W_tr) (hT_inj : Set.InjOn T W_tr)
    (hT_compat : ∀ q ∈ W_tr, T q ∈ U_nat ∧
      (S1.B.base k).F (S1.ρ k) (T q) = (S1.t k).torusMap j (s31cMerTubeChart4D false q))
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hκ0 : 0 < κ_sec)
    (hMst_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hBox_Wtr : childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr)
    (hT_seam : ∀ v ∈ ClosedD2,
      T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) =
        euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1, v))
    (hBox_est : ∀ q ∈ childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_est : ∀ q_1 ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤
          M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) -
            ((S1.C k).u j + (S1.δ k).1 j • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1)‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hJac : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0]))))
        (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1 ∧
      inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![0, 1]))))
        (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1 = 0)
    (hdbox0 : 0 < d_box) (hdbox_rh : d_box ≤ r_half) (hdbox_ε : d_box ≤ ε_sec) (hεsec_le : ε_sec ≤ ε_0)
    (hBox_Unat : childBAnnProdBox ((S1.C k).u j + (S1.δ k).1 j • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box) ⊆ U_nat)
    (hSector : ∀ u : Euc 2,
      let z_s := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)
      let a := (S1.C k).u j + (S1.δ k).1 j • z_s.1
      0 < ‖u - a‖ → ‖u - a‖ ≤ r_half →
      min (1 / 4 : ℝ) (κ_sec / (16 * M_T)) * ‖u - a‖ ≤ inner ℝ z_s.1 (u - a) →
      ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D)
    (A : Cdx25B2RegularAnnulus M) {a_exit : Euc 2} {δ_out R_out src : ℝ}
    (hsrc0 : 0 < src) (hsrc_box : src < d_box / 2)
    (hδout0 : 0 < δ_out) (_hRout1 : 1 < R_out) (hRout_box : R_out < 1 + d_box / 2) (_hRout_ε : R_out < 1 + ε_0 / 2)
    (hFace_ball : ∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈
      Metric.ball (((S1.C k).u j + (S1.δ k).1 j • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1) +
        src • (((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)).1) (src / 4))
    (hAout : ∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1)))
    (hA_above : A.F '' cdx25B_openAnnulus ⊆
      (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hA_closed : A.F '' cdx25B_annulus ⊆
      (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    {ell e : ℝ} (hell0 : 0 < ell) (hell8 : ell ≤ 1 / 8) (he0 : 0 < e)
    (hSmall_B1 : M_T * (ell * e + (7 * e / 2)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / e) * (2 * M_T * (ell * e + (7 * e / 2) ^ 2)) ≤ 1 / 8)
    (he_R : 1 + 7 * e / 2 < R_out) (he_δ0 : e ≤ δ_0 / 2)
    (he_ell : e ≤ ell / 32) (he_κ : 25 * M_T * e ≤ κ_sec * ell / 4)
    (he_dbox : 3 * M_T * (ell * e) ≤ d_box / 2)
    (he_cone : 7 * M_T * e ^ 2 < (1 / 4 : ℝ) * min src (κ_sec * (ell * e)))
    (he_mte : 2 * M_T * e ≤ κ_sec / 4)
    (he_rad : 2 * M_T * (2 * ell * e + 4 * e ^ 2) < e / 8)
    (he_ret : e ≤ min (1 / (64 * M_T)) (κ_sec / (512 * M_T ^ 2)))
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖) :
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let z_s : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)
    let a : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_s.1
    let q_ex : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0]
    let r_end : ℝ := 1 + 3 * e / 2
    ∃ (flipW : Bool) (δ_bridge : ℝ), 0 < δ_bridge ∧ δ_bridge ≤ ell * e / 4 ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_bridge →
        ∃ (A_flip C_2A C_2BC : Cdx25B2RegularAnnulus M),
          A_flip.F '' cdx25B_annulus = A.F '' cdx25B_annulus ∧
          A_flip.F '' cdx25B_openAnnulus = A.F '' cdx25B_openAnnulus ∧
          (∀ q : attachingRegion, A_flip.F (handleToEuc4 q.1) = A.F (handleToEuc4 (s31cFlipAtt flipW q).1)) ∧
          (∀ q : attachingRegion, A_flip.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = C_2A.F (handleToEuc4 q.1)) ∧
          (∀ q : attachingRegion, C_2A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = C_2BC.F (handleToEuc4 q.1)) ∧
          (∀ q : attachingRegion, C_2BC.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (S1.t k).torusMap j (s31cMerTubeChart4D false (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1)))) ∧
          Disjoint (A_flip.F '' cdx25B_openAnnulus) (C_2A.F '' cdx25B_annulus) ∧
          Disjoint (A_flip.F '' cdx25B_annulus) (C_2BC.F '' cdx25B_annulus) ∧
          Disjoint (C_2A.F '' cdx25B_openAnnulus) (C_2BC.F '' cdx25B_annulus) ∧
          C_2A.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) ∧
          C_2BC.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) ∧
          Disjoint (C_2A.F '' cdx25B_annulus ∪ C_2BC.F '' cdx25B_annulus) (S1.B.swarmRetainedBase S1.ρ k) ∧
          Disjoint (C_2A.F '' cdx25B_annulus ∪ C_2BC.F '' cdx25B_annulus) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
          -- Zone 0 (`α_0 ≤ α ≤ α_0 + ell*e + δ_tor`, `|ψ| ≤ δ_tor`, `1 + e/2 ≤ ‖v‖ ≤ r_end`): clears `C_2A`, `C_2BC '' open`, `A_flip`, and retained base!
          (∀ (α ψ : ℝ) (v : Euc 2), s31cMerTubeSeamAlpha ≤ α → α ≤ s31cMerTubeSeamAlpha + ell * e + δ_tor →
            |ψ| ≤ δ_tor → 1 + e / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
            let pt := (S1.t k).torusMap j (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
            pt ∉ C_2A.F '' cdx25B_annulus ∧ pt ∉ C_2BC.F '' cdx25B_openAnnulus ∧
              pt ∉ A_flip.F '' cdx25B_annulus ∧ pt ∉ S1.B.swarmRetainedBase S1.ρ k) ∧
          -- Zone 1 (`α_0 - δ_ret ≤ α ≤ α_0`, `|ψ| ≤ δ_tor`, `1 + e/2 ≤ ‖v‖ ≤ 1 + 2*e`): clears `C_2A`, `C_2BC`, and retained base!
          (∀ (α ψ : ℝ) (v : Euc 2),
            s31cMerTubeSeamAlpha - min (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ k).1 j * κ_sec) / (128 * M_T ^ 2))) ≤ α →
            α ≤ s31cMerTubeSeamAlpha → |ψ| ≤ δ_tor → 1 + e / 2 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * e →
            let pt := (S1.t k).torusMap j (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
            pt ∉ C_2A.F '' cdx25B_annulus ∧ pt ∉ C_2BC.F '' cdx25B_annulus ∧ pt ∉ S1.B.swarmRetainedBase S1.ρ k) := by
  intro F_base z_s a q_ex r_end
  have hMT0 : 0 < M_T := by linarith
  have hMst0 : 0 < M_st := by linarith
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let qdist : ℝ := ell * e
  let r_mid_1 : ℝ := r_end + e
  let r_mid : ℝ := r_end + 2 * e
  have hqdist0 : 0 < qdist := mul_pos hell0 he0
  have hqex_diff : q_ex - p_0 = WithLp.toLp 2 ![qdist, 0] := by
    ext i; fin_cases i <;> simp [q_ex, p_0, qdist]
  have hqex_norm : ‖q_ex - p_0‖ = qdist := by
    rw [hqex_diff]
    have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![qdist, (0 : ℝ)])
    rw [Fin.sum_univ_two] at hsq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 ![qdist, (0 : ℝ)]), hqdist0]
  have he_δ : ell * e ≤ δ_0 / 2 := by nlinarith [hell8, he0, he_δ0]
  have hqex_mem : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_norm]; exact he_δ
  have hrm_val : r_mid = 1 + 7 * e / 2 := by dsimp only [r_mid, r_end]; ring
  have hrm_le : r_mid ≤ 1 + ε_0 := by linarith [hrm_val, he_R, hRout_ε, hε0]
  have hqex0_box : euc2ProdToEuc4 (q_ex, 0) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
    ⟨(q_ex, 0), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex_mem,
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith)⟩, rfl⟩
  -- Choose `flipW : Bool` matching orientation at `(q_ex, 0)`:
  obtain ⟨flipW, hDet_pos⟩ :=
    cdx25B2_seam_flip_orientation
      (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4))
      L_end (hBox_est _ hqex0_box).2.1 hLend_bij
  -- Obtain `δ_A` and `δ_BC` from `Cdx25P1_54`:
  obtain ⟨δ_A, hδA0, hPhaseA⟩ := cdx25p1_seamPhaseA_regular (a_exit := a_exit) (r_mid := r_mid) (R_out := R_out)
    T hWtr_open hT_cd hBox_Wtr
    hδ0 hε0 hMT1 hqex_mem hδout0 (by dsimp only [r_mid, r_end]; linarith)
    (by linarith [hrm_val, he_R]) (by linarith [hRout_ε, hε0])
    (fun q hq => ⟨(hBox_est q hq).2.1, (hBox_est q hq).2.2.1⟩)
    flipW L_end hLend_bij hLend_norm hDet_pos
  obtain ⟨δ_BC, hδBC0, hPhaseBC⟩ := cdx25p1_seamPhaseBC_regular (r_end := r_end) (r_mid_1 := r_mid_1) (r_mid := r_mid)
    T hWtr_open hT_cd hBox_Wtr
    hδ0 hε0 hcA hMT1 hMst1 hMst_bd hqex_mem
    (by dsimp only [r_end]; linarith) (by dsimp only [r_mid_1]; linarith)
    (by dsimp only [r_mid, r_mid_1]; linarith) hrm_le
    (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.2.1⟩)
    (fun v hv => ⟨(hDeriv_est q_ex (Metric.closedBall_subset_closedBall (by linarith) hqex_mem) v hv).1,
      (hDeriv_est q_ex (Metric.closedBall_subset_closedBall (by linarith) hqex_mem) v hv).2.1,
      (hDeriv_est q_ex (Metric.closedBall_subset_closedBall (by linarith) hqex_mem) v hv).2.2.2⟩)
    (by rw [hqex_norm, hrm_val]; simpa only [add_sub_cancel_left] using hSmall_B1)
    (by rw [hqex_norm, show r_mid - r_mid_1 = e by dsimp only [r_mid, r_mid_1]; ring, hrm_val]
        simpa only [add_sub_cancel_left] using hSmall_B2)
    L_end hLend_bij hLend_norm
  -- Cone margin `m_cone := min src (κ_sec * qdist) > 0` and `θ_sec := min (1/4) (κ_sec / (16 * M_T))`:
  let m_cone : ℝ := min src (κ_sec * qdist)
  have hmcone0 : 0 < m_cone := lt_min hsrc0 (mul_pos hκ0 hqdist0)
  let θ_sec : ℝ := min (1 / 4 : ℝ) (κ_sec / (16 * M_T))
  have hθsec0 : 0 < θ_sec := lt_min (by norm_num) (by positivity)
  let δ_bridge : ℝ := min (min δ_A δ_BC)
    (min (min (ell * e / 4) (d_box / (8 * M_T)))
      (min (m_cone / (16 * M_T)) (e / (32 * M_T))))
  have hδbr0 : 0 < δ_bridge :=
    lt_min (lt_min hδA0 hδBC0) (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨flipW, δ_bridge, hδbr0, (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  intro δ_tor hδtor0 hδtor_le
  have hδ_A : δ_tor ≤ δ_A := hδtor_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_BC : δ_tor ≤ δ_BC := hδtor_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_ell4 : δ_tor ≤ ell * e / 4 := hδtor_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_ell : δ_tor ≤ ell * e := hδ_ell4.trans (by linarith)
  have hδ_box : 2 * M_T * δ_tor ≤ d_box / 4 := by
    have h1 : δ_tor ≤ d_box / (8 * M_T) := hδtor_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M_T)
    have h3 : (2 * M_T) * (d_box / (8 * M_T)) = d_box / 4 := by field_simp [show M_T ≠ 0 by linarith]; ring
    linarith
  have hδ_cone : 2 * M_T * δ_tor ≤ m_cone / 8 := by
    have h1 : δ_tor ≤ m_cone / (16 * M_T) := hδtor_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M_T)
    have h3 : (2 * M_T) * (m_cone / (16 * M_T)) = m_cone / 8 := by field_simp [show M_T ≠ 0 by linarith]; ring
    linarith
  have hδ_e : M_T * δ_tor ≤ e / 32 := by
    have h1 : δ_tor ≤ e / (32 * M_T) := hδtor_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M_T)
    have h3 : M_T * (e / (32 * M_T)) = e / 32 := by field_simp [show M_T ≠ 0 by linarith]
    linarith
  -- Instantiate flipped `A_flip`, Euclidean `Φ_A`, and Euclidean `Φ_BC`:
  obtain ⟨A_flip, hAf_cl, hAf_op, hAf_in, hAf_out⟩ := cdx25B2_regular_annulus_flip A flipW
  obtain ⟨U_A, Φ_A, hUA_open, hUA_sub, hΦA_cd, hΦA_bij, hΦA_inj, hΦA_in, hΦA_out, hΦA_bds⟩ :=
    hPhaseA hδtor0 hδ_A
  obtain ⟨U_BC, Φ_BC, hUBC_open, hUBC_sub, hΦBC_cd, hΦBC_bij, hΦBC_inj, hΦBC_in, hΦBC_out, hΦBC_bds⟩ :=
    hPhaseBC hδtor0 hδ_BC
  -- Key forward-cone bounds for `a_exit` and `T₁(q_ex, v)` (`‖v‖ ≤ r_mid`):
  have haex_in_ball : a_exit ∈ Metric.ball (a + src • z_s.1) (src / 4) := by
    have := hFace_ball 0 (by simp); simpa using this
  have hball_cone : ∀ u ∈ Metric.ball (a + src • z_s.1) (src / 4),
      (3 / 4 : ℝ) * src < inner ℝ z_s.1 (u - a) ∧ ‖u - a‖ < (5 / 4 : ℝ) * src ∧
      (3 / 5 : ℝ) * ‖u - a‖ ≤ inner ℝ z_s.1 (u - a) := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hdiff : u - a = src • z_s.1 + (u - (a + src • z_s.1)) := by abel
    have hnorm_lt : ‖u - a‖ < (5 / 4 : ℝ) * src := by
      rw [hdiff]
      have h1 : ‖src • z_s.1‖ = src := by rw [norm_smul, Real.norm_of_nonneg hsrc0.le, norm_eq_one_of_boundaryS1 z_s, mul_one]
      linarith [norm_add_le (src • z_s.1) (u - (a + src • z_s.1))]
    have hinn_gt : (3 / 4 : ℝ) * src < inner ℝ z_s.1 (u - a) := by
      rw [hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_s, one_pow, mul_one]
      have hcs := abs_real_inner_le_norm z_s.1 (u - (a + src • z_s.1))
      rw [norm_eq_one_of_boundaryS1 z_s, one_mul] at hcs
      linarith [(abs_le.mp hcs).1]
    exact ⟨hinn_gt, hnorm_lt, by linarith⟩
  have hTqex_cone : ∀ v : Euc 2, ‖v‖ ≤ r_mid →
      (3 / 4 : ℝ) * (κ_sec * qdist) ≤ inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - a) ∧
      ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - a‖ ≤ 3 * M_T * qdist := fun v hv => by
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := mem_closedBall_zero_iff.mpr (hv.trans hrm_le)
    have hq_d : q_ex ∈ Metric.closedBall p_0 δ_0 := Metric.closedBall_subset_closedBall (by linarith) hqex_mem
    have hmax_le : max 0 (‖v‖ - 1) ≤ 7 * e / 2 := max_le (by linarith) (by linarith [hrm_val])
    have hTay := (cdx25p1_seam_forwardCone_taylor T hWtr_open hT_cd hBox_Wtr hδ0 hε0 hMT1 hκ0 hT_seam hJac
      (fun q hq => ⟨(hBox_est q hq).2.2.1, (hBox_est q hq).2.2.2⟩)
      (fun q₁ hq₁ v' hv' => (hDeriv_est q₁ hq₁ v' hv').1) hq_d hv_eps).1
      (by simp [q_ex]; linarith) (by simp [q_ex])
    have hq0_sub : q_ex 0 - p_0 0 = qdist := by simp [q_ex, p_0, qdist]
    rw [hq0_sub, hqex_norm] at hTay
    have hquad_bd : M_T * qdist ^ 2 + M_T * (qdist + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) ≤ 25 * M_T * e ^ 2 := by
      have hq_e : qdist ≤ e / 8 := by dsimp only [qdist]; nlinarith only [hell8, he0]
      have h1 : qdist ^ 2 ≤ e ^ 2 := by nlinarith only [hqdist0, hq_e]
      have h2 : (qdist + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) ≤ (4 * e) * (4 * e) :=
        mul_le_mul (by linarith) (by linarith) (le_max_left _ _) (by linarith)
      nlinarith only [h1, h2, hMT1]
    have hnorm_bd : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - a‖ ≤ 3 * M_T * qdist := by
      have hd := (hDeriv_est q_ex hq_d v hv_eps).2.2.1
      rw [hqex_norm] at hd
      have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ qdist / 2 := by
        have h1 : (max 0 (‖v‖ - 1)) ^ 2 ≤ (7 * e / 2) ^ 2 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1)]
        have h2 : (7 * e / 2) ^ 2 ≤ (16 * e) * e := by nlinarith only [he0]
        dsimp only [qdist]; nlinarith only [h1, h2, he_ell, he0]
      nlinarith only [hd, hsq, hMT1]
    exact ⟨by dsimp only [qdist] at hTay hquad_bd ⊢; nlinarith only [hTay, hquad_bd, he_κ, he0], hnorm_bd⟩
  -- Helper: any `p` close to the cone lies in `childBAnnProdBox a d_box (1 + d_box)` and satisfies the forward-sector bounds!
  have hCone_of_pt : ∀ (p : Euc4),
      1 < ‖(euc4ToEuc2Prod p).2‖ → ‖(euc4ToEuc2Prod p).2‖ ≤ 1 + d_box →
      ‖(euc4ToEuc2Prod p).1 - a‖ ≤ d_box →
      (1 / 2 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod p).1 - a) →
      θ_sec * ‖(euc4ToEuc2Prod p).1 - a‖ ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod p).1 - a) →
      p ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      F_base p ∉ S1.B.swarmRetainedBase S1.ρ k ∧
      F_base p ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := fun p hp2_gt hp2_le hp1_le hinn hth => by
    have hbox : p ∈ childBAnnProdBox a d_box (1 + d_box) :=
      ⟨euc4ToEuc2Prod p, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1_le,
        mem_closedBall_zero_iff.mpr hp2_le⟩, euc2ProdToEuc4_euc4ToEuc2Prod p⟩
    have hnorm_pos : 0 < ‖(euc4ToEuc2Prod p).1 - a‖ := by
      have hcs := abs_real_inner_le_norm z_s.1 ((euc4ToEuc2Prod p).1 - a)
      rw [norm_eq_one_of_boundaryS1 z_s, one_mul] at hcs
      have : (1 / 2 : ℝ) * m_cone ≤ ‖(euc4ToEuc2Prod p).1 - a‖ := (le_abs_self _).trans hcs |>.trans' hinn
      linarith
    have hsec := hSector (euc4ToEuc2Prod p).1 hnorm_pos (hp1_le.trans hdbox_rh) hth
      (euc4ToEuc2Prod p).2 hp2_gt (hp2_le.trans (by linarith))
    rw [euc2ProdToEuc4_euc4ToEuc2Prod p] at hsec
    exact ⟨hbox, hsec.1, hsec.2⟩
  -- Verify `Φ_A '' cdx25B_annulus` satisfies box, cone, and `≤ R_out`:
  have hΦA_props : ∀ z ∈ cdx25B_annulus,
      Φ_A z ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      r_mid ≤ ‖(euc4ToEuc2Prod (Φ_A z)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ_A z)).2‖ ≤ R_out ∧
      (1 / 2 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - a) ∧
      F_base (Φ_A z) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
      F_base (Φ_A z) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := fun z hz => by
    obtain ⟨hp2_lo, hp2_hi, _, hloc⟩ := hΦA_bds z hz
    have hp2_gt1 : 1 < ‖(euc4ToEuc2Prod (Φ_A z)).2‖ := by linarith [hrm_val, he0]
    have hp2_dbox : ‖(euc4ToEuc2Prod (Φ_A z)).2‖ ≤ 1 + d_box := by linarith [hRout_box, hdbox0]
    have hpt1 : ‖(euc4ToEuc2Prod (Φ_A z)).1 - a‖ ≤ d_box ∧
        (1 / 2 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - a) ∧
        θ_sec * ‖(euc4ToEuc2Prod (Φ_A z)).1 - a‖ ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - a) := by
      rcases hloc with hcl | ⟨v_m, hvm_norm, c, ⟨s, t, hs, ht, hst, rfl⟩, hc_dist⟩
      · have hw_ball : (euc4ToEuc2Prod (Φ_A z)).1 ∈ Metric.ball (a + src • z_s.1) (src / 4) := by
          let d_w : Euc 2 := δ_out⁻¹ • ((euc4ToEuc2Prod (Φ_A z)).1 - a_exit)
          have hdw_le : ‖d_w‖ ≤ 1 := by
            dsimp only [d_w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le)]
            have h1 : ‖(euc4ToEuc2Prod (Φ_A z)).1 - a_exit‖ ≤ δ_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
            exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδout0.le)).trans_eq (inv_mul_cancel₀ hδout0.ne')
          have hEq : a_exit + δ_out • d_w = (euc4ToEuc2Prod (Φ_A z)).1 := by
            dsimp only [d_w]; rw [smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
          rw [← hEq]; exact hFace_ball d_w hdw_le
        obtain ⟨hi, hn, hth⟩ := hball_cone _ hw_ball
        refine ⟨by linarith [hsrc_box], by linarith [min_le_left src (κ_sec * qdist)], ?_⟩
        have : θ_sec ≤ 3 / 5 := (min_le_left _ _).trans (by norm_num)
        nlinarith only [hth, this, norm_nonneg ((euc4ToEuc2Prod (Φ_A z)).1 - a)]
      · obtain ⟨hi_a, hn_a, hth_a⟩ := hball_cone a_exit haex_in_ball
        obtain ⟨hi_T, hn_T⟩ := hTqex_cone v_m hvm_norm.le
        have hth_T : (2 * θ_sec) * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖ ≤
            inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
          have h1 : 2 * θ_sec ≤ κ_sec / (8 * M_T) := by
            have hle : θ_sec ≤ κ_sec / (16 * M_T) := min_le_right _ _
            have heq : 2 * (κ_sec / (16 * M_T)) = κ_sec / (8 * M_T) := by ring
            linarith only [hle, heq]
          have h2 : (κ_sec / (8 * M_T)) * (3 * M_T * qdist) = (3 / 8 : ℝ) * (κ_sec * qdist) := by
            field_simp [hMT0.ne']
          calc (2 * θ_sec) * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖
              ≤ (κ_sec / (8 * M_T)) * (3 * M_T * qdist) :=
                mul_le_mul h1 hn_T (norm_nonneg _) (by positivity)
            _ = (3 / 8 : ℝ) * (κ_sec * qdist) := h2
            _ ≤ (3 / 4 : ℝ) * (κ_sec * qdist) := by nlinarith only [mul_pos hκ0 hqdist0]
            _ ≤ inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := hi_T
        have hth_a2 : (2 * θ_sec) * ‖a_exit - a‖ ≤ inner ℝ z_s.1 (a_exit - a) := by
          have : 2 * θ_sec ≤ 3 / 5 := by have := min_le_left (1 / 4 : ℝ) (κ_sec / (16 * M_T)); dsimp only [θ_sec]; linarith
          nlinarith only [hth_a, this, norm_nonneg (a_exit - a)]
        let c0 := s • a_exit + t • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))
        have hc0_sub : c0 - a = s • (a_exit - a) + t • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
          dsimp only [c0]
          calc s • a_exit + t • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a
              = s • a_exit + t • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - (s + t) • a := by rw [hst, one_smul]
            _ = s • (a_exit - a) + t • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
                rw [add_smul, smul_sub, smul_sub]; abel
        have hc0_norm : ‖c0 - a‖ ≤ s * ‖a_exit - a‖ + t * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖ := by
          rw [hc0_sub]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        have hc0_inn : (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (c0 - a) := by
          rw [hc0_sub, inner_add_right, inner_smul_right, inner_smul_right]
          have h1 : (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (a_exit - a) := by linarith [min_le_left src (κ_sec * qdist)]
          have h2 : (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
            linarith [min_le_right src (κ_sec * qdist)]
          have hs1 := mul_le_mul_of_nonneg_left h1 hs
          have ht1 := mul_le_mul_of_nonneg_left h2 ht
          have hsum : s * ((3 / 4 : ℝ) * m_cone) + t * ((3 / 4 : ℝ) * m_cone) = (3 / 4 : ℝ) * m_cone := by
            rw [← add_mul, hst, one_mul]
          linarith only [hs1, ht1, hsum]
        have hc0_th : (2 * θ_sec) * ‖c0 - a‖ ≤ inner ℝ z_s.1 (c0 - a) := by
          rw [hc0_sub, inner_add_right, inner_smul_right, inner_smul_right]
          calc (2 * θ_sec) * ‖s • (a_exit - a) + t • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a)‖
              ≤ (2 * θ_sec) * (s * ‖a_exit - a‖ + t * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖) :=
                mul_le_mul_of_nonneg_left (by simpa only [← hc0_sub] using hc0_norm) (by positivity)
            _ = s * ((2 * θ_sec) * ‖a_exit - a‖) + t * ((2 * θ_sec) * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖) := by ring
            _ ≤ s * inner ℝ z_s.1 (a_exit - a) + t * inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a) :=
                add_le_add (mul_le_mul_of_nonneg_left hth_a2 hs) (mul_le_mul_of_nonneg_left hth_T ht)
        have hc0_box : ‖c0 - a‖ ≤ (5 / 8 : ℝ) * d_box := by
          have h1 : ‖a_exit - a‖ ≤ (5 / 8 : ℝ) * d_box := by linarith [hn_a, hsrc_box]
          have h2 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))) - a‖ ≤ (5 / 8 : ℝ) * d_box := by linarith [hn_T, he_dbox, hdbox0]
          have hs1 := mul_le_mul_of_nonneg_left h1 hs
          have ht1 := mul_le_mul_of_nonneg_left h2 ht
          have hsum : s * ((5 / 8 : ℝ) * d_box) + t * ((5 / 8 : ℝ) * d_box) = (5 / 8 : ℝ) * d_box := by
            rw [← add_mul, hst, one_mul]
          linarith only [hc0_norm, hs1, ht1, hsum]
        have hp1_tri : ‖(euc4ToEuc2Prod (Φ_A z)).1 - a‖ ≤ ‖c0 - a‖ + M_T * δ_tor := by
          have h := norm_add_le ((euc4ToEuc2Prod (Φ_A z)).1 - c0) (c0 - a); rw [sub_add_sub_cancel] at h; linarith
        have hp1_inn : inner ℝ z_s.1 (c0 - a) - M_T * δ_tor ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - a) := by
          have hcs := abs_real_inner_le_norm z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - c0)
          rw [norm_eq_one_of_boundaryS1 z_s, one_mul, inner_sub_right] at hcs
          have hsub : inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1 - a) - inner ℝ z_s.1 (c0 - a) =
              inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_A z)).1) - inner ℝ z_s.1 c0 := by
            rw [inner_sub_right, inner_sub_right]; ring
          linarith [(abs_le.mp hcs).1]
        have hθ_half : θ_sec ≤ 1 / 4 := min_le_left _ _
        refine ⟨by linarith [hp1_tri, hc0_box, hδ_box, hdbox0], by linarith [hp1_inn, hc0_inn, hδ_cone], ?_⟩
        have h1 : θ_sec * ‖(euc4ToEuc2Prod (Φ_A z)).1 - a‖ ≤ θ_sec * ‖c0 - a‖ + θ_sec * (M_T * δ_tor) := by
          nlinarith only [hp1_tri, hθsec0]
        have h2 : θ_sec * ‖c0 - a‖ ≤ (1 / 2 : ℝ) * inner ℝ z_s.1 (c0 - a) := by linarith [hc0_th]
        have h3 : (1 / 2 : ℝ) * inner ℝ z_s.1 (c0 - a) + θ_sec * (M_T * δ_tor) ≤ inner ℝ z_s.1 (c0 - a) - M_T * δ_tor := by
          nlinarith only [hc0_inn, hδ_cone, hθ_half, show 0 ≤ M_T * δ_tor by positivity]
        linarith only [h1, h2, h3, hp1_inn]
    obtain ⟨hbox, hret, htor⟩ := hCone_of_pt (Φ_A z) hp2_gt1 hp2_dbox hpt1.1 hpt1.2.1 hpt1.2.2
    exact ⟨hbox, hp2_lo, hp2_hi, hpt1.2.1, hret, htor⟩
  -- Verify `Φ_BC '' cdx25B_annulus` satisfies box, cone, and `≤ r_mid`:
  have hΦBC_props : ∀ z ∈ cdx25B_annulus,
      Φ_BC z ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ r_mid ∧
      (1 / 2 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - a) ∧
      F_base (Φ_BC z) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
      F_base (Φ_BC z) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := fun z hz => by
    have hz1 : 1 ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have hz2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 := hz.2.1
    let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
    let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
    have hrz_lo : r_end ≤ r_z := by dsimp only [r_z, r_mid, r_end]; nlinarith only [hz2, he0]
    have hrz_hi : r_z ≤ r_mid := by dsimp only [r_z, r_mid, r_end]; nlinarith only [hz1, he0]
    have hvz_norm : ‖v_z‖ = r_z := by
      dsimp only [v_z]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by dsimp only [r_end] at hrz_lo; linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith)]
    obtain ⟨hfst_bd, hsnd_bd, hp2_le, _⟩ := hΦBC_bds z hz
    have hsnd_bd' : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ ≤ 2 * M_T * (qdist + (7 * e / 2) ^ 2) + M_T * δ_tor := by
      refine hsnd_bd.trans_eq ?_
      rw [hqex_norm, hrm_val, add_sub_cancel_left]
    have hsnd_small : 2 * M_T * (qdist + (7 * e / 2) ^ 2) + M_T * δ_tor ≤ e / 4 := by
      have h1 : (2 * M_st / e) * (2 * M_T * (qdist + (7 * e / 2) ^ 2)) ≤ 1 / 8 := hSmall_B2
      have h2 : 2 * M_st * (2 * M_T * (qdist + (7 * e / 2) ^ 2)) ≤ e / 8 := by
        have h0 : 2 * M_st * (2 * M_T * (qdist + (7 * e / 2) ^ 2)) / e ≤ 1 / 8 := by
          rw [← div_mul_eq_mul_div]; exact h1
        have := (div_le_iff₀ he0).mp h0; linarith only [this]
      have h3 : 2 * M_T * (qdist + (7 * e / 2) ^ 2) ≤ e / 8 := by
        nlinarith only [h2, hMst1, show 0 ≤ 2 * M_T * (qdist + (7 * e / 2) ^ 2) by positivity]
      linarith only [h3, hδ_e, he0]
    have hp2_gt1 : 1 < ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ := by
      have htri := norm_add_le (euc4ToEuc2Prod (Φ_BC z)).2 (v_z - (euc4ToEuc2Prod (Φ_BC z)).2)
      rw [add_sub_cancel, norm_sub_rev, hvz_norm] at htri
      dsimp only [r_end] at hrz_lo; linarith only [htri, hrz_lo, hsnd_bd', hsnd_small, he0]
    have hp2_dbox : ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ 1 + d_box := by linarith [hp2_le, hrm_val, he_R, hRout_box, hdbox0]
    obtain ⟨hi_T, hn_T⟩ := hTqex_cone v_z (hvz_norm.symm ▸ hrz_hi)
    have hp1_box : ‖(euc4ToEuc2Prod (Φ_BC z)).1 - a‖ ≤ d_box := by
      have htri := norm_add_le ((euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a)
      rw [sub_add_sub_cancel] at htri
      linarith [hfst_bd, hn_T, he_dbox, hδ_box, hdbox0]
    have hp1_inn : (1 / 2 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - a) := by
      have hcs := abs_real_inner_le_norm z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
      rw [norm_eq_one_of_boundaryS1 z_s, one_mul, inner_sub_right] at hcs
      have hsub : inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - a) -
          inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a) =
          inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1) - inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        rw [inner_sub_right, inner_sub_right]; ring
      linarith [(abs_le.mp hcs).1, hfst_bd, hi_T, min_le_right src (κ_sec * qdist), hδ_cone]
    have hp1_th : θ_sec * ‖(euc4ToEuc2Prod (Φ_BC z)).1 - a‖ ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - a) := by
      have htri := norm_add_le ((euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a)
      rw [sub_add_sub_cancel] at htri
      have hcs := abs_real_inner_le_norm z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))))
      rw [norm_eq_one_of_boundaryS1 z_s, one_mul, inner_sub_right] at hcs
      have hsub : inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1 - a) -
          inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a) =
          inner ℝ z_s.1 ((euc4ToEuc2Prod (Φ_BC z)).1) - inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        rw [inner_sub_right, inner_sub_right]; ring
      have h1 : θ_sec ≤ κ_sec / (16 * M_T) := min_le_right _ _
      have h2 : θ_sec ≤ 1 / 4 := min_le_left _ _
      have h3 : (κ_sec / (16 * M_T)) * (3 * M_T * qdist) = (3 / 16 : ℝ) * (κ_sec * qdist) := by
        field_simp [show M_T ≠ 0 by linarith]
      have h4 : θ_sec * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a‖ ≤ (3 / 16 : ℝ) * (κ_sec * qdist) :=
        (mul_le_mul h1 hn_T (norm_nonneg _) (by positivity)).trans_eq h3
      have h5 : θ_sec * (2 * M_T * δ_tor) ≤ m_cone / 32 := by nlinarith only [h2, hδ_cone, show 0 ≤ 2 * M_T * δ_tor by positivity]
      have h6 : θ_sec * ‖(euc4ToEuc2Prod (Φ_BC z)).1 - a‖ ≤ θ_sec * (2 * M_T * δ_tor) +
          θ_sec * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - a‖ := by
        nlinarith only [htri, hfst_bd, hθsec0]
      linarith [(abs_le.mp hcs).1, hfst_bd, hi_T, h4, h5, h6, hδ_cone, min_le_right src (κ_sec * qdist), hmcone0]
    obtain ⟨hbox, hret, htor⟩ := hCone_of_pt (Φ_BC z) hp2_gt1 hp2_dbox hp1_box hp1_inn hp1_th
    exact ⟨hbox, hp2_le, hp1_inn, hret, htor⟩
  -- Lift `Φ_A` and `Φ_BC` via `cdx25B_lift_native_radial_bridge`!
  obtain ⟨C_2A, hC2A_eq, hSep_Af_2A, hC2A_sub⟩ := cdx25B_lift_native_radial_bridge hU hFcd hFbij hFinj A_flip
    (by rw [hAf_op]; exact hA_above) hUA_open hUA_sub hΦA_cd hΦA_bij hΦA_inj
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hBox_Unat (hΦA_props z hz).1, (hΦA_props z hz).2.2.1⟩)
  have hC2A_open_gt : C_2A.F '' cdx25B_openAnnulus ⊆ F_base '' (U_nat ∩ {p | r_mid < ‖(euc4ToEuc2Prod p).2‖}) := by
    rintro _ ⟨z, hz, rfl⟩
    have hza : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    refine ⟨Φ_A z, ⟨hBox_Unat (hΦA_props z hza).1, (hΦA_bds z hza).2.2.1 hz.2.1⟩, ?_⟩
    rw [hC2A_eq]; rfl
  obtain ⟨C_2BC, hC2BC_eq, hSep_2A_2BC, hC2BC_sub⟩ := cdx25B_lift_native_radial_bridge hU hFcd hFbij hFinj C_2A
    hC2A_open_gt hUBC_open hUBC_sub hΦBC_cd hΦBC_bij hΦBC_inj
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hBox_Unat (hΦBC_props z hz).1, (hΦBC_props z hz).2.1⟩)
  have hSep_Af_2BC : Disjoint (A_flip.F '' cdx25B_annulus) (C_2BC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ h1 h2
    rw [hAf_cl] at h1
    rcases hA_closed h1 with ⟨p₁, ⟨hp1U, hp1R⟩, hp1eq⟩
    rcases hC2BC_sub h2 with ⟨p₂, ⟨hp2U, hp2r⟩, hp2eq⟩
    have hpeq : p₁ = p₂ := hFinj hp1U hp2U (hp1eq.trans hp2eq.symm)
    rw [hpeq] at hp1R
    change R_out ≤ ‖(euc4ToEuc2Prod p₂).2‖ at hp1R
    change ‖(euc4ToEuc2Prod p₂).2‖ ≤ r_mid at hp2r
    linarith only [hp1R, hp2r, hrm_val, he_R]
  refine ⟨A_flip, C_2A, C_2BC, hAf_cl, hAf_op, hAf_in, ?_, ?_, ?_, hSep_Af_2A, hSep_Af_2BC, hSep_2A_2BC,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Seam `A_flip.outer = C_2A.inner`:
    intro q
    rw [hAf_out q, hC2A_eq]; change A.F _ = F_base (Φ_A (handleToEuc4 q.1))
    rw [hΦA_in q]
    let q' : attachingRegion := ⟨(q.1.1, ⟨tgReflY2D flipW q.1.2.1,
      mem_closedBall_zero_iff.mpr (by rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    exact hAout q'
  · -- Seam `C_2A.outer = C_2BC.inner`:
    intro q
    rw [hC2A_eq, hC2BC_eq]; change F_base (Φ_A _) = F_base (Φ_BC _)
    rw [hΦA_out q, hΦBC_in q]
  · -- Seam `C_2BC.outer = torusMap ∘ s31cMerTubeChart4D`:
    intro q
    rw [hC2BC_eq]; change F_base (Φ_BC _) = _
    rw [hΦBC_out q]
    have hmem_Wtr : euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1) ∈ W_tr := by
      refine hBox_Wtr ⟨(q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
        have h1 : ‖δ_tor • L_end q.1.2.1‖ ≤ δ_tor := by
          rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
          exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp q.1.2.2)
        exact (norm_add_le _ _).trans (by rw [hqex_norm]; linarith [he_δ, hδ_ell])
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by dsimp only [r_end]; linarith),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
        linarith [hrm_le, show r_end ≤ r_mid by dsimp only [r_mid]; linarith]
    exact (hT_compat _ hmem_Wtr).2
  · rintro _ ⟨z, hz, rfl⟩; rw [hC2A_eq]; exact ⟨Φ_A z, (hΦA_props z hz).1, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; rw [hC2BC_eq]; exact ⟨Φ_BC z, (hΦBC_props z hz).1, rfl⟩
  · rw [Set.disjoint_left]; rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) hret
    · rw [hC2A_eq] at hret; exact (hΦA_props z hz).2.2.2.2.1 hret
    · rw [hC2BC_eq] at hret; exact (hΦBC_props z hz).2.2.2.1 hret
  · rw [Set.disjoint_left]; rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) htor
    · rw [hC2A_eq] at htor; exact (hΦA_props z hz).2.2.2.2.2 htor
    · rw [hC2BC_eq] at htor; exact (hΦBC_props z hz).2.2.2.2 htor
  · -- Zone 0 (`α_0 ≤ α ≤ α_0 + ell*e + δ_tor`, `|ψ| ≤ δ_tor`, `1 + e/2 ≤ ‖v‖ ≤ r_end`):
    intro α ψ v hα1 hα2 hψ hv1 hv2 pt
    let q₁ : Euc 2 := WithLp.toLp 2 ![α, ψ]
    have hq1_dist : ‖q₁ - p_0‖ ≤ 2 * ell * e := by
      have h0 : |α - s31cMerTubeSeamAlpha| ≤ (5 / 4 : ℝ) * ell * e := abs_le.mpr ⟨by linarith, by linarith [hδ_ell4]⟩
      have h1 : |ψ - 0| ≤ (1 / 4 : ℝ) * ell * e := by rw [sub_zero]; linarith [hψ, hδ_ell4]
      have hsq := EuclideanSpace.norm_sq_eq (q₁ - p_0)
      rw [Fin.sum_univ_two] at hsq
      simp only [q₁, p_0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hsq
      have : (α - s31cMerTubeSeamAlpha) ^ 2 + (ψ - 0) ^ 2 ≤ (2 * ell * e) ^ 2 := by
        nlinarith only [sq_abs (α - s31cMerTubeSeamAlpha), sq_abs (ψ - 0), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg (ψ - 0), h0, h1, hqdist0, show qdist = ell * e from rfl]
      nlinarith only [hsq, this, norm_nonneg (q₁ - p_0), hqdist0, show qdist = ell * e from rfl]
    have hq1_d0 : q₁ ∈ Metric.closedBall p_0 δ_0 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hq1_dist, he_δ]
    have hv_e0 : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
      mem_closedBall_zero_iff.mpr (hv2.trans (by linarith [hrm_le, show r_end ≤ r_mid by dsimp [r_mid]; linarith]))
    have hqv_Wtr : euc2ProdToEuc4 (q₁, v) ∈ W_tr :=
      hBox_Wtr ⟨(q₁, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hq1_d0,
        Metric.closedBall_subset_closedBall (by linarith) hv_e0⟩, rfl⟩
    have hpt_eq : pt = F_base (T (euc2ProdToEuc4 (q₁, v))) := (hT_compat _ hqv_Wtr).2.symm
    have hTqv_U : T (euc2ProdToEuc4 (q₁, v)) ∈ U_nat := (hT_compat _ hqv_Wtr).1
    have hTqv_snd_err : ‖euc4SndCLM (T (euc2ProdToEuc4 (q₁, v))) - v‖ < e / 8 := by
      have hd := (hDeriv_est q₁ hq1_d0 v hv_e0).2.2.2
      have hmax : max 0 (‖v‖ - 1) ≤ 2 * e := max_le (by linarith) (by dsimp only [r_end] at hv2; linarith)
      have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e ^ 2 := by nlinarith [hmax, le_max_left (0 : ℝ) (‖v‖ - 1)]
      have herr : 2 * M_T * (‖q₁ - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) < e / 8 := by
        have h1 : 2 * M_T * (‖q₁ - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ≤ 2 * M_T * (2 * ell * e + 4 * e ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [he_rad]
      linarith
    have hTqv_snd_le : ‖(euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).2‖ < r_end + e / 8 := by
      have htri := norm_sub_norm_le (euc4SndCLM (T (euc2ProdToEuc4 (q₁, v)))) v
      change ‖euc4SndCLM (T (euc2ProdToEuc4 (q₁, v)))‖ < _
      linarith
    have hTqv_snd_gt1 : 1 < ‖(euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).2‖ := by
      have htri := norm_sub_norm_le v (euc4SndCLM (T (euc2ProdToEuc4 (q₁, v))))
      rw [norm_sub_rev] at htri
      change 1 < ‖euc4SndCLM (T (euc2ProdToEuc4 (q₁, v)))‖
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨z, hz, hEq⟩
      rw [hC2A_eq] at hEq
      have hpeq := hFinj (hBox_Unat (hΦA_props z hz).1) hTqv_U (hEq.trans hpt_eq)
      have hlo := (hΦA_props z hz).2.1
      rw [hpeq] at hlo
      dsimp only [r_mid] at hlo; linarith
    · rintro ⟨z, hz, hEq⟩
      have hza : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      rw [hC2BC_eq] at hEq
      have hpeq := hFinj (hBox_Unat (hΦBC_props z hza).1) hTqv_U (hEq.trans hpt_eq)
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
      let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
      have hrz_gt : r_end < r_z := by dsimp only [r_z, r_mid, r_end]; nlinarith [hz.2.1, he0]
      have hvz_norm : ‖v_z‖ = r_z := by
        dsimp only [v_z]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by dsimp only [r_end] at hrz_gt; linarith) (by linarith [hz.1])),
          div_mul_cancel₀ _ (by linarith [hz.1])]
      obtain ⟨_, hsnd_bd, _, hT_exact⟩ := hΦBC_bds z hza
      by_cases hlow : r_z ≤ r_end + (r_mid_1 - r_end) / 4
      · have hPhi_eq := hT_exact hlow
        have hmem_z : euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4ToEuc2Prod z).2, v_z) ∈ W_tr := by
          refine hBox_Wtr ⟨(q_ex + δ_tor • L_end (euc4ToEuc2Prod z).2, v_z), ⟨?_, ?_⟩, rfl⟩
          · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
            have h1 : ‖δ_tor • L_end (euc4ToEuc2Prod z).2‖ ≤ δ_tor := by
              rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
              exact mul_le_of_le_one_right hδtor0.le hz.2.2
            exact (norm_add_le _ _).trans (by rw [hqex_norm]; linarith [he_δ, hδ_ell])
          · rw [mem_closedBall_zero_iff, hvz_norm]
            have : r_z ≤ r_mid := by dsimp only [r_z, r_mid, r_end]; nlinarith [hz.1, he0]
            linarith [hrm_le]
        have harg_eq := hT_inj hmem_z hqv_Wtr (hPhi_eq.symm.trans hpeq)
        have hveq : v_z = v := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM harg_eq
        rw [← hveq, hvz_norm] at hv2; linarith
      · have hgt : r_end + e / 4 < r_z := by dsimp only [r_mid_1] at hlow; linarith only [not_le.mp hlow]
        have hsnd_bd' : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ ≤ 2 * M_T * (qdist + (7 * e / 2) ^ 2) + M_T * δ_tor := by
          refine hsnd_bd.trans_eq ?_
          rw [hqex_norm, hrm_val, add_sub_cancel_left]
        have h1 : 2 * M_st * (2 * M_T * (qdist + (7 * e / 2) ^ 2)) ≤ e / 8 := by
          have h0 : 2 * M_st * (2 * M_T * (qdist + (7 * e / 2) ^ 2)) / e ≤ 1 / 8 := by
            rw [← div_mul_eq_mul_div]; exact hSmall_B2
          have := (div_le_iff₀ he0).mp h0; linarith only [this]
        have h2 : 2 * M_T * (qdist + (7 * e / 2) ^ 2) ≤ e / 16 := by
          nlinarith only [h1, hMst1, show 0 ≤ 2 * M_T * (qdist + (7 * e / 2) ^ 2) by positivity]
        have htri := norm_add_le (euc4ToEuc2Prod (Φ_BC z)).2 (v_z - (euc4ToEuc2Prod (Φ_BC z)).2)
        rw [add_sub_cancel, norm_sub_rev, hvz_norm, hpeq] at htri
        rw [hpeq] at hsnd_bd'
        linarith only [htri, hgt, hsnd_bd', h2, hδ_e, hTqv_snd_le, he0]
    · intro hmem
      rw [hAf_cl] at hmem
      rcases hA_closed hmem with ⟨p_a, ⟨hpaU, hpaR⟩, hpaEq⟩
      have hpeq := hFinj hpaU hTqv_U (hpaEq.trans hpt_eq)
      rw [hpeq] at hpaR
      change R_out ≤ ‖(euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).2‖ at hpaR
      linarith only [hpaR, hTqv_snd_le, he_R, show r_end + e / 8 < 1 + 7 * e / 2 by dsimp only [r_end]; linarith only [he0]]
    · rintro ⟨_, ⟨p_r, hp_ret, rfl⟩, hEq⟩
      have hpr_mem : handleToEuc4 p_r ∈ cdx25B_nativeRetProduct (S1 := S1) k 1 :=
        ⟨(p_r.1.1, p_r.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_r.1.2, hp_ret⟩, p_r.2.2⟩, rfl⟩
      have hpeq := hFinj (hRet_sub hpr_mem) hTqv_U (hEq.trans hpt_eq)
      have hv_le1 : ‖(euc4ToEuc2Prod (handleToEuc4 p_r)).2‖ ≤ 1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p_r.2.2
      rw [hpeq] at hv_le1; linarith
  · -- Zone 1 (`α_0 - δ_ret ≤ α ≤ α_0`, `|ψ| ≤ δ_tor`, `1 + e/2 ≤ ‖v‖ ≤ 1 + 2*e`):
    intro α ψ v hα1 hα2 hψ hv1 hv2 pt
    let q₁ : Euc 2 := WithLp.toLp 2 ![α, ψ]
    let Δα : ℝ := s31cMerTubeSeamAlpha - α
    have hΔα0 : 0 ≤ Δα := by dsimp only [Δα]; linarith
    have hΔα_δ : Δα ≤ δ_0 / 2 := by
      dsimp only [Δα]; linarith [min_le_left (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ k).1 j * κ_sec) / (128 * M_T ^ 2)))]
    have hΔα_κ : Δα ≤ κ_sec / (4 * M_T) := by
      dsimp only [Δα]
      have := (min_le_right (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ k).1 j * κ_sec) / (128 * M_T ^ 2)))).trans (min_le_left _ _)
      linarith
    have hΔα_ret : Δα ≤ (3 * (S1.δ k).1 j * κ_sec) / (128 * M_T ^ 2) := by
      dsimp only [Δα]
      have := (min_le_right (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ k).1 j * κ_sec) / (128 * M_T ^ 2)))).trans (min_le_right _ _)
      linarith
    have hψ_e : |ψ| ≤ e := hψ.trans (hδ_ell4.trans (by nlinarith only [hell8, he0]))
    have hq1_sq : ‖q₁ - p_0‖ ^ 2 = Δα ^ 2 + ψ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q₁, p_0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
      dsimp only [Δα]; ring
    have hq1_norm : ‖q₁ - p_0‖ ≤ Δα + |ψ| := by
      have h1 : Δα ^ 2 + ψ ^ 2 ≤ (Δα + |ψ|) ^ 2 := by nlinarith only [sq_abs ψ, abs_nonneg ψ, hΔα0]
      nlinarith only [hq1_sq, h1, norm_nonneg (q₁ - p_0), abs_nonneg ψ, hΔα0]
    have hq1_d0 : q₁ ∈ Metric.closedBall p_0 δ_0 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hq1_norm, hΔα_δ, hψ_e, he_δ0]
    have hv_e0 : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
      mem_closedBall_zero_iff.mpr (hv2.trans (by linarith [hrm_le, hrm_val, he0]))
    have hqv_Wtr : euc2ProdToEuc4 (q₁, v) ∈ W_tr :=
      hBox_Wtr ⟨(q₁, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hq1_d0,
        Metric.closedBall_subset_closedBall (by linarith) hv_e0⟩, rfl⟩
    have hpt_eq : pt = F_base (T (euc2ProdToEuc4 (q₁, v))) := (hT_compat _ hqv_Wtr).2.symm
    have hTqv_U : T (euc2ProdToEuc4 (q₁, v)) ∈ U_nat := (hT_compat _ hqv_Wtr).1
    have hTay := (cdx25p1_seam_forwardCone_taylor T hWtr_open hT_cd hBox_Wtr hδ0 hε0 hMT1 hκ0 hT_seam hJac
      (fun q hq => ⟨(hBox_est q hq).2.2.1, (hBox_est q hq).2.2.2⟩)
      (fun q₁' hq₁' v' hv' => (hDeriv_est q₁' hq₁' v' hv').1) hq1_d0 hv_e0).2
      (by simp [q₁]; exact hα2)
    have hmax : max 0 (‖v‖ - 1) ≤ 2 * e := max_le (by linarith only [he0]) (by linarith only [hv2])
    have hMΔ : M_T * Δα ^ 2 ≤ (κ_sec / 4) * Δα := by
      have h0 : Δα * (4 * M_T) ≤ κ_sec := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_T)).mp hΔα_κ
      have h1 : M_T * Δα ≤ κ_sec / 4 := by linarith only [h0]
      nlinarith only [h1, hΔα0]
    have hM_prod : M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) ≤ (κ_sec / 4) * Δα + 6 * M_T * e ^ 2 := by
      have h1 : ‖q₁ - p_0‖ + max 0 (‖v‖ - 1) ≤ Δα + 3 * e := by linarith only [hq1_norm, hψ_e, hmax]
      have h2 : M_T * (‖q₁ - p_0‖ + max 0 (‖v‖ - 1)) * max 0 (‖v‖ - 1) ≤ M_T * (Δα + 3 * e) * (2 * e) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith only [hMT1])) hmax (le_max_left _ _) (by positivity)
      have h3 : M_T * (Δα + 3 * e) * (2 * e) = (2 * M_T * e) * Δα + 6 * M_T * e ^ 2 := by ring
      nlinarith only [h2, h3, he_mte, hΔα0]
    have hψ_sq : M_T * ψ ^ 2 ≤ M_T * e ^ 2 := by
      have : ψ ^ 2 ≤ e ^ 2 := by nlinarith only [sq_abs ψ, abs_nonneg ψ, hψ_e, he0]
      nlinarith only [this, hMT1]
    have hinn_est : inner ℝ z_s.1 ((euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).1 - a) ≤
        -(κ_sec / 2) * Δα + 7 * M_T * e ^ 2 := by
      change inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) ≤ _
      have hp0_sub : p_0 0 - q₁ 0 = Δα := rfl
      rw [hp0_sub, hq1_sq] at hTay
      linarith only [hTay, hMΔ, hM_prod, hψ_sq]
    have hinn_lt : inner ℝ z_s.1 ((euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).1 - a) < (1 / 2 : ℝ) * m_cone := by
      linarith only [hinn_est, he_cone, hΔα0, hmcone0, mul_nonneg (half_pos hκ0).le hΔα0]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨z, hz, hEq⟩
      rw [hC2A_eq] at hEq
      have hpeq := hFinj (hBox_Unat (hΦA_props z hz).1) hTqv_U (hEq.trans hpt_eq)
      have hge := (hΦA_props z hz).2.2.2.1
      rw [hpeq] at hge; linarith only [hge, hinn_lt]
    · rintro ⟨z, hz, hEq⟩
      rw [hC2BC_eq] at hEq
      have hpeq := hFinj (hBox_Unat (hΦBC_props z hz).1) hTqv_U (hEq.trans hpt_eq)
      have hge := (hΦBC_props z hz).2.2.1
      rw [hpeq] at hge; linarith only [hge, hinn_lt]
    · -- Retained base clearance on Zone 1 (`Δα ≤ e/(8*M_T)` → `‖p.2‖ > 1`; `Δα > e/(8*M_T)` → `‖p.1 - u_j‖ < δ_j`):
      rintro ⟨_, ⟨p_r, hp_ret, rfl⟩, hEq⟩
      have hpr_mem : handleToEuc4 p_r ∈ cdx25B_nativeRetProduct (S1 := S1) k 1 :=
        ⟨(p_r.1.1, p_r.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_r.1.2, hp_ret⟩, p_r.2.2⟩, rfl⟩
      have hpeq := hFinj (hRet_sub hpr_mem) hTqv_U (hEq.trans hpt_eq)
      have he_64 : e ≤ 1 / (64 * M_T) := he_ret.trans (min_le_left _ _)
      have he_512 : e ≤ κ_sec / (512 * M_T ^ 2) := he_ret.trans (min_le_right _ _)
      have hM_e2 : 8 * M_T * e ^ 2 ≤ e / 8 := by
        have h1 : 64 * M_T * e ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * M_T)).mp he_64; linarith only [this]
        nlinarith only [h1, he0]
      rcases le_or_gt Δα (e / (8 * M_T)) with hΔ_sm | hΔ_lg
      · -- Case A: `Δα ≤ e / (8 * M_T)` → `‖euc4SndCLM (T (q₁, v))‖ > 1`!
        have hMΔ_le : 2 * M_T * Δα ≤ e / 4 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp hΔ_sm; linarith only [this]
        have hMψ_le : 2 * M_T * |ψ| ≤ e / 16 := by nlinarith only [hψ, hδ_e, hMT1]
        have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e ^ 2 := by nlinarith only [hmax, le_max_left (0 : ℝ) (‖v‖ - 1)]
        have hd := (hDeriv_est q₁ hq1_d0 v hv_e0).2.2.2
        have herr : ‖euc4SndCLM (T (euc2ProdToEuc4 (q₁, v))) - v‖ < e / 2 := by
          have h1 : 2 * M_T * (‖q₁ - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ≤ 2 * M_T * (Δα + |ψ| + 4 * e ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hq1_norm, hsq]) (by positivity)
          linarith only [hd, h1, hMΔ_le, hMψ_le, hM_e2, he0]
        have htri := norm_sub_norm_le v (euc4SndCLM (T (euc2ProdToEuc4 (q₁, v))))
        rw [norm_sub_rev] at htri
        have hv_le1 : ‖euc4SndCLM (handleToEuc4 p_r)‖ ≤ 1 := by
          change ‖euc4SndCLM (euc2ProdToEuc4 (p_r.1.1, p_r.2.1))‖ ≤ 1
          rw [childBAnn_euc4Snd_mk]; exact mem_closedBall_zero_iff.mp p_r.2.2
        rw [hpeq] at hv_le1; linarith only [htri, herr, hv_le1, hv1]
      · -- Case B: `e / (8 * M_T) < Δα` → `‖euc4FstCLM (T (q₁, v)) - u_j‖ < δ_j`!
        have h7e : 7 * M_T * e ^ 2 < (κ_sec / 8) * Δα := by
          have h1 : 512 * M_T ^ 2 * e ≤ κ_sec := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T ^ 2)).mp he_512; linarith only [this]
          have h3 : 7 * M_T * e ^ 2 ≤ (7 / 512 : ℝ) * (κ_sec / M_T) * e := by
            have h4 : 512 * M_T ^ 2 * e ^ 2 ≤ κ_sec * e := by nlinarith only [h1, he0]
            have h5 : (7 / 512 : ℝ) * (κ_sec / M_T) * e = (7 * κ_sec * e) / (512 * M_T) := by
              field_simp [hMT0.ne']
            rw [h5, le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T)]
            nlinarith only [h4]
          have h4 : (1 / 64 : ℝ) * (κ_sec / M_T) * e < (κ_sec / 8) * Δα := by
            have h5 : (1 / 64 : ℝ) * (κ_sec / M_T) * e = (κ_sec / 8) * (e / (8 * M_T)) := by ring
            rw [h5]; exact mul_lt_mul_of_pos_left hΔ_lg (by positivity)
          have h5 : (7 / 512 : ℝ) * (κ_sec / M_T) * e ≤ (1 / 64 : ℝ) * (κ_sec / M_T) * e := by
            have : 0 < (κ_sec / M_T) * e := by positivity
            linarith only [this]
          linarith only [h3, h4, h5]
        have hinn_neg : inner ℝ z_s.1 (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) < -(3 / 8 : ℝ) * κ_sec * Δα := by
          change inner ℝ z_s.1 ((euc4ToEuc2Prod (T (euc2ProdToEuc4 (q₁, v)))).1 - a) < _
          linarith only [hinn_est, h7e]
        have hu_norm : ‖euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a‖ ≤ 4 * M_T * Δα := by
          have hd := (hDeriv_est q₁ hq1_d0 v hv_e0).2.2.1
          have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e ^ 2 := by nlinarith only [hmax, le_max_left (0 : ℝ) (‖v‖ - 1)]
          have hψ_lt : |ψ| ≤ Δα / 4 := by
            have : |ψ| ≤ e / (32 * M_T) := by
              have h1 : M_T * |ψ| ≤ e / 32 := by nlinarith only [hψ, hδ_e, hMT1]
              rw [le_div_iff₀' (by positivity : (0 : ℝ) < 32 * M_T)]; nlinarith only [h1]
            have hdiv : e / (32 * M_T) = (1 / 4 : ℝ) * (e / (8 * M_T)) := by ring
            linarith only [this, hdiv, hΔ_lg]
          have he2_lt : 4 * e ^ 2 ≤ Δα / 2 := by
            have h1 : 4 * e ^ 2 ≤ e / (16 * M_T) := by
              rw [le_div_iff₀' (by positivity : (0 : ℝ) < 16 * M_T)]; nlinarith only [hM_e2]
            have hdiv : e / (16 * M_T) = (1 / 2 : ℝ) * (e / (8 * M_T)) := by ring
            linarith only [h1, hdiv, hΔ_lg]
          have h1 : ‖q₁ - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2 ≤ 2 * Δα := by linarith only [hq1_norm, hψ_lt, he2_lt, hsq, hΔα0]
          exact hd.trans (by nlinarith only [h1, hMT1])
        have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
        have hdiff_u : euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - (S1.C k).u j =
            (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a) + (S1.δ k).1 j • z_s.1 := by
          dsimp only [a]; abel
        have hsq_u : ‖euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - (S1.C k).u j‖ ^ 2 < ((S1.δ k).1 j) ^ 2 := by
          rw [hdiff_u, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_s, mul_one,
            inner_smul_right, real_inner_comm]
          have hsq_a : ‖euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a‖ ^ 2 ≤ 16 * M_T ^ 2 * Δα ^ 2 := by
            nlinarith only [hu_norm, norm_nonneg (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - a)]
          have hquad : 16 * M_T ^ 2 * Δα ^ 2 ≤ (3 / 8 : ℝ) * (S1.δ k).1 j * κ_sec * Δα := by
            have h1 : 128 * M_T ^ 2 * Δα ≤ 3 * (S1.δ k).1 j * κ_sec := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * M_T ^ 2)).mp hΔα_ret; linarith only [this]
            nlinarith only [h1, hΔα0]
          have hΔ_pos : 0 < Δα := lt_trans (by positivity) hΔ_lg
          nlinarith only [hinn_neg, hsq_a, hquad, hδj0, hΔ_pos]
        have hret_ge : (S1.δ k).1 j ≤ ‖euc4FstCLM (handleToEuc4 p_r) - (S1.C k).u j‖ := by
          change (S1.δ k).1 j ≤ ‖euc4FstCLM (euc2ProdToEuc4 (p_r.1.1, p_r.2.1)) - (S1.C k).u j‖
          rw [childBAnn_euc4Fst_mk]; exact hp_ret j
        rw [hpeq] at hret_ge
        nlinarith only [hsq_u, hret_ge, hδj0, norm_nonneg (euc4FstCLM (T (euc2ProdToEuc4 (q₁, v))) - (S1.C k).u j)]

end CommonSeamSectorAndLift

#print axioms Poincare4DModern.Core.cdx25p1_merTube_not_mem_modelPuncturedTorus_of_cone
#print axioms Poincare4DModern.Core.cdx25p1_seam_forwardCone_taylor
#print axioms Poincare4DModern.Core.cdx25p1_common_seam_sector_and_estimates
#print axioms Poincare4DModern.Core.cdx25p1_lift_seamBridge_pair

end Poincare4DModern.Core
