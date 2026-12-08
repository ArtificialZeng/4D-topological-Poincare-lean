import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D

/-!
# Slot 3 Orthogonal Seam Route — Module 01B: Manifold Seam Transition, Inverse `T_inv`,
# Collar-or-Cone Clearance, and Zone-4 Seam Strip Avoidance
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01B_ManifoldSeamAndTinv4D`)

Strictly compiled `.olean` imports only. Exports:
1. `swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one` &
   `swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_cone`: puncture-hole exclusion.
2. `swSeamAlt_seamTransition_inv_and_hull_clear`: wraps `cdx25B_common_native_seam_chart`
   with smooth inverse `T_inv` (`M_inv`), `Cdx25B2SeamEstimateData` (`Est`), `κ_sec > 0`,
   and proves BOTH:
   - **Collar-or-Cone Own-Torus Clearance & `Φ_seam ↔ T_tor` Separation**:
     for `u` in the collar-or-cone hull and `1 + (r_end - 1) / 3 < ‖v‖ ≤ 1 + ε_sec`,
     `F_base (u, v)` avoids `swarmRetainedBase` and own `modelPuncturedTorus4D`, AND whenever
     `r_end + (r_end - 1) / 8 ≤ ‖v‖`, `q_out := T_inv (u, v) ∈ W_tr` satisfies
     `s31cMerTubeSeamAlpha < (euc4FstCLM q_out) 0 ∨ r_end < ‖euc4SndCLM q_out‖`.
   - **Zone-4 Seam Strip (`α ∈ [α_seam - δ_z4, α_seam + δ_w]`) Base-Retained & Own-Torus
     Avoidance**: for `r_end - 1 ≤ e_z4` and `δ_w ≤ (r_end - 1) / (64 * Est.M_T)`, every point
     with `1 + (r_end - 1)/2 ≤ ‖v‖ ≤ r_end` avoids `swarmRetainedBase` and own torus.
3. `swSeamAlt_arc4_lowDescentFoot`: proves `1/8 < Real.sin s31cMerTubeSeamAngle` and
   `cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha 0 0 1 ⊆ cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle`,
   plus strict `1/16 < Q` on `cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_cut) 0 0 1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section MerTubeExclusion

private lemma swSeamAlt_merTube_torusThick_eq
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv2 : ‖v‖ < 2)
    {θ φ : BoundaryS1} {w : ClosedD2}
    (hEq : torusThickMap θ.1 φ.1 w.1 = s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) :
    (s31cMerTubeTorusPt isB α ψ).1 = θ.1 ∧ (s31cMerTubeTorusPt isB α ψ).2 = φ.1 ∧ v = w.1 := by
  rw [s31cMerTubeChart4D_apply] at hEq
  have hlt2 : ∀ x : Euc 2, ‖x‖ < 2 → |x 0| < 2 ∧ |x 1| < 2 := fun x hx =>
    ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx,
     lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1) hx⟩
  have hv := hlt2 v hv2
  have hw := hlt2 w.1 (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) one_lt_two)
  have hn1 : ‖(s31cMerTubeTorusPt isB α ψ).1‖ = 1 ∧ ‖(s31cMerTubeTorusPt isB α ψ).2‖ = 1 := by
    cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  obtain ⟨ht1, hp1, hv1, _⟩ := torusThickInv_leftInverse_open hn1.1 hn1.2 hv.1 hv.2
  obtain ⟨ht2, hp2, hw1, _⟩ := torusThickInv_leftInverse_open
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hw.1 hw.2
  exact ⟨by rw [← ht1, ← ht2]; exact congrArg torusThickInvTheta hEq.symm,
    by rw [← hp1, ← hp2]; exact congrArg torusThickInvPhi hEq.symm,
    by rw [← hv1, ← hw1]; exact congrArg torusThickInvV hEq.symm⟩

lemma swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, w⟩, _, hEq⟩
  have hvw := (swSeamAlt_merTube_torusThick_eq isB α ψ hv2 hEq).2.2
  have hle : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  rw [← hvw] at hle; linarith

lemma swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_cone
    (isB : Bool) {α ψ : ℝ} {v : Euc 2}
    (hα_gt : s31cMerTubeSeamAlpha < α)
    (hα_le : α ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2)
    (hψ_cone : ψ ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α - s31cMerTubeSeamAlpha))
    (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hnorm_base : ∀ u : ℝ, ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := fun u => by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq u,
      show (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 = (Real.cos u ^ 2 + Real.sin u ^ 2) + 1 - 2 * Real.cos u by ring]
  have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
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
      eq_mul_of_div_eq_right (sub_pos.mpr hθ_lt).ne' hslope.symm
    rw [show Real.cos θ - Real.cos θ₀ = Real.sin c * (α - s31cMerTubeSeamAlpha) by rw [← hdiff_eq]; linarith]
    exact mul_le_mul_of_nonneg_right hsin_le (by linarith)
  have hcos_θ₀ : Real.cos θ₀ = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hψ_bd : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by
    have h1 : 1 - Real.cos ψ = 2 * (Real.sin (ψ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring] at h2
      nlinarith only [h2, Real.cos_sq_add_sin_sq (ψ / 2)]
    have h2 : (Real.sin (ψ / 2)) ^ 2 ≤ (ψ / 2) ^ 2 := by
      have ha := Real.abs_sin_le_abs (x := ψ / 2)
      nlinarith only [ha, sq_abs (Real.sin (ψ / 2)), sq_abs (ψ / 2),
        abs_nonneg (Real.sin (ψ / 2)), abs_nonneg (ψ / 2)]
    linarith
  have hdist_lt : ‖(s31cMerTubeTorusPt isB α ψ).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB α ψ).2 - torusBaseE0‖ ^ 2 < 1 / 16 := by
    have hA : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos θ := by
      rw [hrot, hnorm_base, Real.cos_neg]
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true] <;>
      linarith [hA, hnorm_base ψ, hcos_diff, hcos_θ₀, hψ_bd, hψ_cone]
  rintro ⟨⟨⟨θ', φ'⟩, w⟩, ⟨hq_mem, _⟩, hEq⟩
  obtain ⟨hθeq, hφeq, _⟩ := swSeamAlt_merTube_torusThick_eq isB α ψ hv2 hEq
  rw [hθeq, hφeq] at hdist_lt; exact not_lt_of_ge hq_mem hdist_lt

lemma swSeamAlt_sin_seamAngle_gt_eighth : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAngle := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hcos : Real.cos s31cMerTubeSeamAngle = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hpos : 0 < Real.sin s31cMerTubeSeamAngle :=
    Real.sin_pos_of_pos_of_lt_pi hbd.1 (by linarith [hbd.2, Real.pi_pos])
  have hsq : Real.sin s31cMerTubeSeamAngle ^ 2 = 63 / 1024 := by
    have := Real.sin_sq_add_cos_sq s31cMerTubeSeamAngle; rw [hcos] at this; linarith
  nlinarith

lemma swSeamAlt_arc4_subset_lowDescentFoot :
    cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha 0 0 1 ⊆
      cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle := by
  intro z hz
  obtain ⟨α, ψ, v, hα2, hαhi, hψ, _, hv1, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  have hψ0 : ψ = 0 := abs_nonpos_iff.mp hψ
  subst hψ0
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbd := s31cMerTubeSeamAngle_bounds
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D 0 torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  have hnorm : ‖Θ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (Real.pi - α) := by
    have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
    dsimp only [Θ]; rw [hrot, rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero, Real.cos_neg, Real.sin_neg, neg_sq]
    linarith [Real.cos_sq_add_sin_sq (Real.pi - α),
      show (Real.cos (Real.pi - α) - 1) ^ 2 + Real.sin (Real.pi - α) ^ 2 =
        (Real.cos (Real.pi - α) ^ 2 + Real.sin (Real.pi - α) ^ 2) + 1 - 2 * Real.cos (Real.pi - α) by ring]
  have hθ_ge : s31cMerTubeSeamAngle ≤ Real.pi - α := by unfold s31cMerTubeSeamAlpha at hαhi; linarith
  have hθ_le : Real.pi - α ≤ Real.pi / 2 := by linarith
  have hcos_le : Real.cos (Real.pi - α) ≤ 31 / 32 := by
    rw [show (31 / 32 : ℝ) = Real.cos s31cMerTubeSeamAngle from (Real.cos_arccos (by norm_num) (by norm_num)).symm]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hbd.1.le, by linarith⟩ ⟨by linarith [hbd.1], by linarith⟩ hθ_ge
  have hQ : (1 / 16 : ℝ) ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2 := by
    linarith [hnorm, hcos_le, sq_nonneg ‖Φ.1 - torusBaseE0‖]
  have hMod : torusThickMap Θ.1 Φ.1 v ∈ modelPuncturedTorus4D :=
    ⟨((Θ, Φ), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hQ, trivial⟩, rfl⟩
  have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv1
  have hsin : Real.sin s31cMerTubeSeamAngle ≤ Real.sin α := by
    rw [← Real.sin_pi_sub α]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hbd.1], by linarith⟩ ⟨by linarith [hbd.1], hθ_le⟩ hθ_ge
  refine ⟨hMod, ?_, ?_⟩
  · change (torusThickInvTheta (torusThickMap Θ.1 Φ.1 v)) 1 ≤ -Real.sin s31cMerTubeSeamAngle
    rw [hI.1]; simpa [Θ, rotAngle2D_torusAntiE0] using neg_le_neg hsin
  · change 0 ≤ (torusThickInvPhi (torusThickMap Θ.1 Φ.1 v)) 0
    rw [hI.2.1]; simp [Φ, rotAngle2D_torusBaseE0]

lemma swSeamAlt_far4_strictQ {δ_cut α : ℝ} (hδ0 : 0 < δ_cut)
    (hα2 : 2 ≤ α) (hαhi : α ≤ s31cMerTubeSeamAlpha - δ_cut) :
    (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D 0 torusBaseE0 - torusBaseE0‖ ^ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbd := s31cMerTubeSeamAngle_bounds
  have hnorm : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (Real.pi - α) := by
    have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [hrot, rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero, Real.cos_neg, Real.sin_neg, neg_sq]
    linarith [Real.cos_sq_add_sin_sq (Real.pi - α),
      show (Real.cos (Real.pi - α) - 1) ^ 2 + Real.sin (Real.pi - α) ^ 2 =
        (Real.cos (Real.pi - α) ^ 2 + Real.sin (Real.pi - α) ^ 2) + 1 - 2 * Real.cos (Real.pi - α) by ring]
  have hθ_gt : s31cMerTubeSeamAngle < Real.pi - α := by unfold s31cMerTubeSeamAlpha at hαhi; linarith
  have hcos_lt : Real.cos (Real.pi - α) < 31 / 32 := by
    rw [show (31 / 32 : ℝ) = Real.cos s31cMerTubeSeamAngle from (Real.cos_arccos (by norm_num) (by norm_num)).symm]
    exact Real.strictAntiOn_cos ⟨hbd.1.le, by linarith⟩ ⟨by linarith [hbd.1], by linarith⟩ hθ_gt
  linarith [hnorm, hcos_lt, sq_nonneg ‖rotAngle2D 0 torusBaseE0 - torusBaseE0‖]

end MerTubeExclusion

section SeamTransitionAndInv

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Manifold Seam Transition, Smooth Inverse `T_inv`, Hull Separation, and Zone-4 Seam Strip
Avoidance (`swSeamAlt_seamTransition_inv_and_hull_clear`)**:
Given an injective native base chart `U_nat` and injective torus chart `V_inj ⊇ modelPuncturedTorus4D`,
builds `Ttr` on `W_tr` (mapping into `U_nat` and whose `s31cMerTubeChart4D false` image lies in
`V_inj ∩ {-(1/2) < α < π, |ψ| < 1/2, ‖v‖ < 2}`), its smooth inverse `T_inv` on `W_b`, uniform
`Cdx25B2SeamEstimateData` (`Est`), `M_inv ≥ 1`, `κ_sec > 0`, `(r_half, ε_sec, δ_z4, e_z4)`, and proves:
1. **Collar-or-Cone Clearance & `Φ_seam ↔ T_tor` Separation**:
   on `‖u - a‖ ≤ r_half`, `1 + (r_end - 1) / 3 < ‖v‖ ≤ 1 + ε_sec`, with `u` in the collar
   `‖u - a‖ < 16 * r_col` (`r_col ≤ (r_end - 1) / (1024 * M_inv)`) OR the forward cone
   `(1/2) * ‖u - a‖ < inner (u - a) z.1`, we have `(u, v) ∈ W_b ∩ U_nat`, `F_base (u, v)` avoids
   `swarmRetainedBase` and own torus `modelPuncturedTorus4D`, AND whenever
   `r_end + (r_end - 1) / 8 ≤ ‖v‖`, `q_out := T_inv (u, v)` satisfies
   `s31cMerTubeSeamAlpha < (euc4FstCLM q_out) 0 ∨ r_end < ‖euc4SndCLM q_out‖`.
2. **Zone-4 Seam Strip (`α ∈ [α_seam - δ_z4, α_seam + δ_w]`) Base-Retained & Own-Torus Avoidance**:
   for `1 < r_end ≤ 1 + e_z4`, `0 < δ_w ≤ (r_end - 1) / (64 * Est.M_T)`, every `(α, ψ, v)` with
   `α_seam - δ_z4 ≤ α ≤ α_seam + δ_w`, `|ψ| ≤ 2 * δ_w`, `1 + (r_end - 1)/2 ≤ ‖v‖ ≤ r_end` lies in
   `W_tr` and maps via `torusMap ∘ s31cMerTubeChart4D false` outside both `swarmRetainedBase` and
   own torus `modelPuncturedTorus4D`! -/
theorem swSeamAlt_seamTransition_inv_and_hull_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {U_nat : Set Euc4} (hU_open : IsOpen U_nat)
    (hU_ret : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hU_inj : InjOn ((S1.B.base k).F (S1.ρ k)) U_nat)
    {V_inj : Set Euc4} (hVinj_open : IsOpen V_inj)
    (hMod_Vinj : modelPuncturedTorus4D ⊆ V_inj)
    (hVinj_inj : InjOn ((S1.t k).torusMap j) V_inj) :
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let G_tor : Euc4 → M := (S1.t k).torusMap j ∘ s31cMerTubeChart4D false
    let z : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt false)
    let a : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z.1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    ∃ (W_tr W_b : Set Euc4) (Ttr T_inv : Euc4 → Euc4)
      (Est : Cdx25B2SeamEstimateData Ttr W_tr p₀ a)
      (M_inv r_half ε_sec δ_z4 e_z4 : ℝ),
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧
      ContDiffOn ℝ ∞ Ttr W_tr ∧
      (∀ q ∈ W_tr, Bijective (fderiv ℝ Ttr q)) ∧ InjOn Ttr W_tr ∧
      (∀ q ∈ W_tr, Ttr q ∈ U_nat ∧ F_base (Ttr q) = G_tor q ∧
        s31cMerTubeChart4D false q ∈ V_inj ∧
        (-(1 / 2 : ℝ) < (euc4FstCLM q) 0 ∧ (euc4FstCLM q) 0 < Real.pi) ∧
        |(euc4FstCLM q) 1| < 1 / 2 ∧ ‖euc4SndCLM q‖ < 2) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 → Ttr (euc2ProdToEuc4 (p₀, v)) = euc2ProdToEuc4 (a, v)) ∧
      IsOpen W_b ∧ (∀ q ∈ W_b, T_inv q ∈ W_tr ∧ Ttr (T_inv q) = q) ∧
      1 ≤ M_inv ∧ 0 < r_half ∧ 0 < ε_sec ∧
      ε_sec ≤ min (Est.ε₀ / 2) (1 / (32 * M_inv)) ∧
      0 < δ_z4 ∧ δ_z4 ≤ min (Est.δ₀ / 2) (1 / 4) ∧
      0 < e_z4 ∧ e_z4 ≤ min (Est.ε₀ / 2) (1 / (32 * Est.M_T)) ∧
      childBAnnProdBox a r_half (1 + ε_sec) ⊆ W_b ∧
      childBAnnProdBox a r_half (1 + ε_sec) ⊆ U_nat ∧
      -- (1) Hull clearance & `Φ_seam ↔ T_tor` separation:
      (∀ {r_end r_col : ℝ}, 1 < r_end → 0 < r_col → r_col ≤ (r_end - 1) / (1024 * M_inv) →
        ∀ {u v : Euc 2}, ‖u - a‖ ≤ r_half → 1 + (r_end - 1) / 3 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
          (‖u - a‖ < 16 * r_col ∨ (1 / 2 : ℝ) * ‖u - a‖ < inner ℝ (u - a) z.1) →
          let q_b := euc2ProdToEuc4 (u, v)
          q_b ∈ W_b ∧ q_b ∈ U_nat ∧
          F_base q_b ∉ S1.B.swarmRetainedBase S1.ρ k ∧
          F_base q_b ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
          (r_end + (r_end - 1) / 8 ≤ ‖v‖ →
            s31cMerTubeSeamAlpha < (euc4FstCLM (T_inv q_b)) 0 ∨
              r_end < ‖euc4SndCLM (T_inv q_b)‖)) ∧
      -- (2) Zone-4 seam strip avoidance of `swarmRetainedBase` & own torus:
      (∀ {r_end δ_w : ℝ}, 1 < r_end → r_end ≤ 1 + e_z4 →
        0 < δ_w → δ_w ≤ (r_end - 1) / (64 * Est.M_T) →
        ∀ {α ψ : ℝ} {v : Euc 2},
          s31cMerTubeSeamAlpha - δ_z4 ≤ α → α ≤ s31cMerTubeSeamAlpha + δ_w →
          |ψ| ≤ 2 * δ_w → 1 + (r_end - 1) / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
          let q := euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)
          q ∈ W_tr ∧
          G_tor q ∉ S1.B.swarmRetainedBase S1.ρ k ∧
          G_tor q ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D) := by
  classical
  intro F_base G_tor z a p₀
  obtain ⟨W_tr0, Ttr, hW0_open, hDisc0, hT0_cd, hT0_bij, hT0_inj, hT0_compat, hT0_seam, hT0_jac⟩ :=
    cdx25B_common_native_seam_chart (S1 := S1) k j false hU_open hU_ret
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbd := s31cMerTubeSeamAngle_bounds
  -- Restrict `W_tr` to the injective torus chart `V_inj` and clean `(α, ψ, v)` coordinate window:
  let W_tr : Set Euc4 := W_tr0 ∩
    (s31cMerTubeChart4D false) ⁻¹' V_inj ∩
    {q : Euc4 | -(1 / 2 : ℝ) < (euc4FstCLM q) 0 ∧ (euc4FstCLM q) 0 < Real.pi} ∩
    {q : Euc4 | |(euc4FstCLM q) 1| < 1 / 2} ∩
    {q : Euc4 | ‖euc4SndCLM q‖ < 2}
  have hWtr_open : IsOpen W_tr := by
    have h1 : IsOpen {q : Euc4 | -(1 / 2 : ℝ) < (euc4FstCLM q) 0 ∧ (euc4FstCLM q) 0 < Real.pi} :=
      (isOpen_lt continuous_const ((continuous_apply (0 : Fin 2)).comp euc4FstCLM.continuous)).inter
        (isOpen_lt ((continuous_apply (0 : Fin 2)).comp euc4FstCLM.continuous) continuous_const)
    have h2 : IsOpen {q : Euc4 | |(euc4FstCLM q) 1| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp ((continuous_apply (1 : Fin 2)).comp euc4FstCLM.continuous)) continuous_const
    have h3 : IsOpen {q : Euc4 | ‖euc4SndCLM q‖ < 2} :=
      isOpen_lt euc4SndCLM.continuous.norm continuous_const
    exact (((hW0_open.inter (hVinj_open.preimage (s31cMerTubeChart4D_contDiff false).continuous)).inter h1).inter h2).inter h3
  have hWtr_sub0 : W_tr ⊆ W_tr0 := fun _ h => h.1.1.1.1
  have hDisc : s31cSeamDisc4D ⊆ W_tr := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    refine ⟨⟨⟨⟨hDisc0 ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · apply hMod_Vinj
      rw [s31cMerTubeChart4D_apply]
      let qs := s31cMerTubeSeamPt false
      exact ⟨(qs.1, ⟨v, hv⟩), ⟨le_of_eq qs.2.symm, trivial⟩, rfl⟩
    · rw [childBAnn_euc4Fst_mk]
      change -(1 / 2 : ℝ) < s31cMerTubeSeamAlpha ∧ s31cMerTubeSeamAlpha < Real.pi
      unfold s31cMerTubeSeamAlpha; exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
    · rw [childBAnn_euc4Fst_mk]; change |(0 : ℝ)| < 1 / 2; norm_num
    · rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]
  have hT_cd : ContDiffOn ℝ ∞ Ttr W_tr := hT0_cd.mono hWtr_sub0
  have hT_bij : ∀ q ∈ W_tr, Bijective (fderiv ℝ Ttr q) := fun q hq => hT0_bij q (hWtr_sub0 hq)
  have hT_inj : InjOn Ttr W_tr := hT0_inj.mono hWtr_sub0
  obtain ⟨Est⟩ := cdx25B2_seam_estimate_data Ttr hWtr_open p₀ a hDisc hT_cd hT_bij
    (fun v hv => hT0_seam v (mem_closedBall_zero_iff.mp hv))
  -- Uniform lower bound `κ_sec > 0` for `inner (s31cSeamBlockU Ttr (p₀, v) e₀) z.1` on `ClosedD2`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let f_in : Euc 2 → ℝ := fun v => inner ℝ (s31cSeamBlockU Ttr (euc2ProdToEuc4 (p₀, v)) e0) z.1
  have hfin_cont : ContinuousOn f_in ClosedD2 := by
    have hfd : ContinuousOn (fderiv ℝ Ttr) W_tr := (hT_cd.fderiv_of_isOpen hWtr_open (m := 1) (by simp)).continuousOn
    have h1 : ContinuousOn (fun v : Euc 2 => fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v)) (childBAnnInl4 e0)) ClosedD2 :=
      (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 e0)).continuous.comp_continuousOn
        (hfd.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun v hv => hDisc ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩)
    exact ((innerSL ℝ z.1).continuous.comp_continuousOn (euc4FstCLM.continuous.comp_continuousOn h1)).congr
      fun v _ => real_inner_comm _ _
  obtain ⟨v_min, hvmin_mem, hvmin⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hfin_cont
  let κ_sec : ℝ := f_in v_min
  have hκ_pos : 0 < κ_sec := (hT0_jac v_min (mem_closedBall_zero_iff.mp hvmin_mem)).2.2.2
  have hκ_ge : ∀ v ∈ ClosedD2, κ_sec ≤ f_in v := fun v hv => isMinOn_iff.mp hvmin v hv
  -- Smooth inverse `T_inv` of `Ttr` on `W_b := Ttr '' W_tr`:
  obtain ⟨e_tr, he_max, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hWtr_open hT_cd.contMDiffOn hT_inj
      (fun q hq => by simpa using hT_bij q hq)
  let W_b : Set Euc4 := e_tr.source
  let T_inv : Euc4 → Euc4 := e_tr
  have hWb_open : IsOpen W_b := e_tr.open_source
  have hTinv_cd : ContDiffOn ℝ ∞ T_inv W_b :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he_max)
  have hTinv_map : ∀ q ∈ W_b, T_inv q ∈ W_tr ∧ Ttr (T_inv q) = q := fun q hq => by
    have hmem : T_inv q ∈ W_tr := by rw [← he_tgt]; exact e_tr.map_source hq
    exact ⟨hmem, by rw [← he_symm _ hmem]; exact e_tr.right_inv hq⟩
  have hTinv_bij : ∀ q ∈ W_b, Bijective (fderiv ℝ T_inv q) := fun q hq => by
    have h1 := hTinv_map q hq
    have hfd_comp : (fderiv ℝ Ttr (T_inv q)).comp (fderiv ℝ T_inv q) = ContinuousLinearMap.id ℝ Euc4 :=
      (((hT_cd.contDiffAt (hWtr_open.mem_nhds h1.1)).differentiableAt (by simp)).hasFDerivAt.comp q
        ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hq) fun x hx => (hTinv_map x hx).2) |>.unique (hasFDerivAt_id q)
    have hinj : Injective (fderiv ℝ T_inv q) := fun x y hxy => by
      have h3 : ∀ w, fderiv ℝ Ttr (T_inv q) (fderiv ℝ T_inv q w) = w :=
        fun w => congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hfd_comp
      simpa only [h3] using congrArg (fderiv ℝ Ttr (T_inv q)) hxy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hDisc_b : euc2ProdToEuc4 '' ({a} ×ˢ ClosedD2) ⊆ W_b := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩; rw [show W_b = Ttr '' W_tr from he_src]
    exact ⟨euc2ProdToEuc4 (p₀, v), hDisc ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩,
      hT0_seam v (mem_closedBall_zero_iff.mp hv)⟩
  have hTinv_seam : ∀ v ∈ ClosedD2, T_inv (euc2ProdToEuc4 (a, v)) = euc2ProdToEuc4 (p₀, v) := fun v hv => by
    rw [← hT0_seam v (mem_closedBall_zero_iff.mp hv)]; exact he_apply _ (hDisc ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩)
  obtain ⟨_, δ_inv, ε_inv, _, M_inv, hδinv0, hεinv0, _, _, hMinv1, hBox_Wb, hBox_inv_est, hDeriv_inv⟩ :=
    childBAnn_seamTransition_estimates T_inv hWb_open a p₀ hDisc_b hTinv_cd hTinv_bij hTinv_seam
  -- Exact coordinate-0 formula for `D(T_inv)_u(a, v)` along `z.1`:
  have hAinv_coord0 : ∀ v ∈ ClosedD2, ∀ w : Euc 2,
      (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v)) (childBAnnInl4 w))) 0 =
        inner ℝ z.1 w / f_in v := fun v hv w => by
    let q_b := euc2ProdToEuc4 (a, v); let q_t := euc2ProdToEuc4 (p₀, v)
    have hqb : q_b ∈ W_b := hDisc_b ⟨(a, v), ⟨rfl, hv⟩, rfl⟩
    have hqt : q_t ∈ W_tr := hDisc ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩
    have hfd_comp : (fderiv ℝ Ttr q_t).comp (fderiv ℝ T_inv q_b) = ContinuousLinearMap.id ℝ Euc4 :=
      (((hTinv_seam v hv ▸ ((hT_cd.contDiffAt (hWtr_open.mem_nhds hqt)).differentiableAt (by simp))).hasFDerivAt.comp q_b
        ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hqb)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hqb) fun x hx => (hTinv_map x hx).2)).unique (hasFDerivAt_id q_b)
    let d := euc4FstCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    let k_v := euc4SndCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    have hsplit : fderiv ℝ T_inv q_b (childBAnnInl4 w) = childBAnnInl4 d + childBAnnInr4 k_v := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ T_inv q_b (childBAnnInl4 w))]
      change euc2ProdToEuc4CLM (d, k_v) = euc2ProdToEuc4CLM (d, 0) + euc2ProdToEuc4CLM (0, k_v)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hAw : euc4FstCLM (fderiv ℝ Ttr q_t (childBAnnInl4 d)) = w := by
      have h1 : fderiv ℝ Ttr q_t (fderiv ℝ T_inv q_b (childBAnnInl4 w)) = childBAnnInl4 w :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (childBAnnInl4 w)) hfd_comp
      rw [hsplit, map_add, show fderiv ℝ Ttr q_t (childBAnnInr4 k_v) = childBAnnInr4 k_v from
        (hT0_jac v (mem_closedBall_zero_iff.mp hv)).1 k_v] at h1
      have h3 := congrArg euc4FstCLM h1
      rwa [map_add, show euc4FstCLM (childBAnnInr4 k_v) = 0 from childBAnn_euc4Fst_mk 0 k_v, add_zero,
        show euc4FstCLM (childBAnnInl4 w) = w from childBAnn_euc4Fst_mk w 0] at h3
    have hd_decomp : d = d 0 • e0 + d 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    have hinner : inner ℝ w z.1 = d 0 * f_in v := by
      rw [← hAw, hd_decomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      change d 0 * f_in v + d 1 * inner ℝ (s31cSeamBlockU Ttr q_t e1) z.1 = d 0 * f_in v
      rw [(hT0_jac v (mem_closedBall_zero_iff.mp hv)).2.2.1, mul_zero, add_zero]
    rw [real_inner_comm z.1 w, hinner, mul_div_cancel_right₀ _ (lt_of_lt_of_le hκ_pos (hκ_ge v hv)).ne']
  -- Quantitative constants for collar-or-cone (`θ_sec = 1/2`, `c_0 = 1/(64*M_inv)`) and Zone-4 strip:
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  let c_0 : ℝ := 1 / (64 * M_inv)
  have hc0_pos : 0 < c_0 := by positivity
  have hsin_pos : 0 < Real.sin (s31cMerTubeSeamAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hbd.1) (by linarith [hbd.2, Real.pi_pos])
  let C_inv_2 : ℝ := M_inv * (1 + 2 / c_0 + 2 / c_0 ^ 2)
  have hCinv2_pos : 0 < C_inv_2 := by positivity
  let C_ψ : ℝ := 2 * M_inv * (1 + 1 / c_0 ^ 2)
  have hCψ_pos : 0 < C_ψ := by positivity
  let r_half : ℝ := min (min (δ_inv / 2) (1 / 2))
    (min ((1 / 2 : ℝ) / (8 * Est.M_T * C_inv_2))
      (min (s31cMerTubeSeamAngle / (8 * M_inv * (1 + 1 / c_0 ^ 2)))
        (Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / (4 * Est.M_T * C_ψ ^ 2))))
  let ε_sec : ℝ := min (Est.ε₀ / 2) (min ε_inv (1 / (32 * M_inv)))
  have hrh0 : 0 < r_half := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεsec0 : 0 < ε_sec := lt_min (half_pos Est.hε) (lt_min hεinv0 (by positivity))
  have hBox_sub_Wb : childBAnnProdBox a r_half (1 + ε_sec) ⊆ W_b := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine hBox_Wb ⟨(u, v), ⟨Metric.closedBall_subset_closedBall
      (by have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith) hu,
      Metric.closedBall_subset_closedBall
      (by have : ε_sec ≤ ε_inv := (min_le_right _ _).trans (min_le_left _ _); linarith) hv⟩, rfl⟩
  have hBox_sub_Unat : childBAnnProdBox a r_half (1 + ε_sec) ⊆ U_nat := fun q hq => by
    have h1 := hTinv_map q (hBox_sub_Wb hq)
    rw [← h1.2]; exact (hT0_compat _ (hWtr_sub0 h1.1)).1
  let δ_z4 : ℝ := min (Est.δ₀ / 2) (min (1 / 4)
    (min (κ_sec / (2200 * Est.M_T ^ 3)) ((S1.δ k).1 j * κ_sec / (10000 * Est.M_T ^ 4))))
  let e_z4 : ℝ := min (Est.ε₀ / 2) (min (1 / (32 * Est.M_T)) (Est.δ₀ / 2))
  have hδz4_0 : 0 < δ_z4 := lt_min (half_pos Est.hδ) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hez4_0 : 0 < e_z4 := lt_min (half_pos Est.hε) (lt_min (by positivity) (half_pos Est.hδ))
  refine ⟨W_tr, W_b, Ttr, T_inv, Est, M_inv, r_half, ε_sec, δ_z4, e_z4,
    hWtr_open, hDisc, hT_cd, hT_bij, hT_inj,
    fun q hq => ⟨(hT0_compat q (hWtr_sub0 hq)).1, (hT0_compat q (hWtr_sub0 hq)).2,
      hq.1.1.1.2, hq.1.1.2, hq.1.2, hq.2⟩,
    hT0_seam, hWb_open, hTinv_map, hMinv1, hrh0, hεsec0,
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)),
    hδz4_0, le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)),
    hez4_0, le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)),
    hBox_sub_Wb, hBox_sub_Unat, ?_, ?_⟩
  · -- (1) Collar-or-Cone Hull Clearance & `Φ_seam ↔ T_tor` Separation:
    intro r_end r_col hrend1 hrcol0 hrcol_le u v hu_rh hv_lo hv_hi hcol_cone
    have hv1 : 1 < ‖v‖ := by linarith
    have hqb_box : euc2ProdToEuc4 (u, v) ∈ childBAnnProdBox a r_half (1 + ε_sec) :=
      ⟨(u, v), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_rh, mem_closedBall_zero_iff.mpr hv_hi⟩, rfl⟩
    have hqb_Wb : euc2ProdToEuc4 (u, v) ∈ W_b := hBox_sub_Wb hqb_box
    have hqb_Unat : euc2ProdToEuc4 (u, v) ∈ U_nat := hBox_sub_Unat hqb_box
    have hT_map := hTinv_map _ hqb_Wb
    let q_out := T_inv (euc2ProdToEuc4 (u, v))
    let α_out := (euc4FstCLM q_out) 0
    let ψ_out := (euc4FstCLM q_out) 1
    let v_out := euc4SndCLM q_out
    have hq_rew : q_out = euc2ProdToEuc4 (WithLp.toLp 2 ![α_out, ψ_out], v_out) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod q_out]; congr 1; apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    have hvout_lt2 : ‖v_out‖ < 2 := hT_map.1.2
    have hu_dinv : u ∈ Metric.closedBall a δ_inv := by
      have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu_rh.trans (by linarith)
    have hv_einv : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_inv) :=
      mem_closedBall_zero_iff.mpr (hv_hi.trans (by linarith [(min_le_right _ _).trans (min_le_left _ _)]))
    have hEst_q := hDeriv_inv u hu_dinv v hv_einv
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖v‖ - 1)] at hEst_q
    have hε_32 : ε_sec ≤ 1 / (32 * M_inv) := (min_le_right _ _).trans (min_le_right _ _)
    have hs_32 : ‖v‖ - 1 ≤ 1 / (32 * M_inv) := by linarith
    -- Helper: if `‖u - a‖ ≤ c_0 * (‖v‖ - 1)` then `‖v_out‖ > 1` (and `> r_end` if `‖v‖ ≥ r_end + (r_end-1)/8`):
    have hSmallU : ‖u - a‖ ≤ c_0 * (‖v‖ - 1) →
        1 < ‖v_out‖ ∧ (r_end + (r_end - 1) / 8 ≤ ‖v‖ → r_end < ‖v_out‖) := fun hcase => by
      have hsq : (‖v‖ - 1) ^ 2 ≤ (1 / (32 * M_inv)) * (‖v‖ - 1) := by nlinarith only [hv1, hs_32]
      have h2M : 2 * M_inv * (‖u - a‖ + (‖v‖ - 1) ^ 2) ≤ (3 / 32 : ℝ) * (‖v‖ - 1) := by
        have hsum : ‖u - a‖ + (‖v‖ - 1) ^ 2 ≤ (3 / (64 * M_inv)) * (‖v‖ - 1) := by
          dsimp only [c_0] at hcase
          have : (1 / (64 * M_inv) + 1 / (32 * M_inv)) = 3 / (64 * M_inv) := by
            field_simp [show M_inv ≠ 0 by linarith]; ring
          linarith
        calc 2 * M_inv * (‖u - a‖ + (‖v‖ - 1) ^ 2)
            ≤ 2 * M_inv * ((3 / (64 * M_inv)) * (‖v‖ - 1)) := mul_le_mul_of_nonneg_left hsum (by linarith)
          _ = (3 / 32 : ℝ) * (‖v‖ - 1) := by field_simp [show M_inv ≠ 0 by linarith]; ring
      have htri := norm_add_le v_out (v - v_out); rw [add_sub_cancel, norm_sub_rev] at htri
      have hvo : ‖v‖ - (3 / 32 : ℝ) * (‖v‖ - 1) ≤ ‖v_out‖ := by linarith [hEst_q.2.2.2]
      exact ⟨by linarith, fun hbig => by linarith⟩
    -- Helper: if `‖u - a‖ < 16 * r_col` then `‖v_out‖ > 1` (and `> r_end` if `‖v‖ ≥ r_end + (r_end-1)/8`):
    have hCollar : ‖u - a‖ < 16 * r_col →
        1 < ‖v_out‖ ∧ (r_end + (r_end - 1) / 8 ≤ ‖v‖ → r_end < ‖v_out‖) := fun hcol => by
      have h16 : 2 * M_inv * (16 * r_col) ≤ (1 / 32 : ℝ) * (r_end - 1) := by
        calc 2 * M_inv * (16 * r_col)
            ≤ 2 * M_inv * (16 * ((r_end - 1) / (1024 * M_inv))) := by gcongr
          _ = (1 / 32 : ℝ) * (r_end - 1) := by field_simp [show M_inv ≠ 0 by linarith]; ring
      have hsq : 2 * M_inv * (‖v‖ - 1) ^ 2 ≤ (1 / 16 : ℝ) * (‖v‖ - 1) := by
        have h1 : (‖v‖ - 1) ^ 2 ≤ (1 / (32 * M_inv)) * (‖v‖ - 1) := by nlinarith only [hv1, hs_32]
        calc 2 * M_inv * (‖v‖ - 1) ^ 2 ≤ 2 * M_inv * ((1 / (32 * M_inv)) * (‖v‖ - 1)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 / 16 : ℝ) * (‖v‖ - 1) := by field_simp [show M_inv ≠ 0 by linarith]; ring
      have htri := norm_add_le v_out (v - v_out); rw [add_sub_cancel, norm_sub_rev] at htri
      have hvo : ‖v‖ - (1 / 32 : ℝ) * (r_end - 1) - (1 / 16 : ℝ) * (‖v‖ - 1) ≤ ‖v_out‖ := by
        nlinarith [hEst_q.2.2.2, hcol, h16, hsq, hMinv1]
      exact ⟨by linarith, fun hbig => by linarith⟩
    -- Helper: if `(1/2) * ‖u - a‖ < inner (u - a) z.1` and `c_0 * (‖v‖ - 1) < ‖u - a‖`,
    -- then `s31cMerTubeChart4D false q_out ∉ modelPuncturedTorus4D` AND `α_seam < α_out`:
    have hCone : (1 / 2 : ℝ) * ‖u - a‖ < inner ℝ (u - a) z.1 → c_0 * (‖v‖ - 1) < ‖u - a‖ →
        s31cMerTubeChart4D false q_out ∉ modelPuncturedTorus4D ∧ s31cMerTubeSeamAlpha < α_out := fun hcone hgt => by
      have hu_pos : 0 < ‖u - a‖ := lt_of_le_of_lt (mul_nonneg hc0_pos.le (by linarith)) hgt
      have hv_u : ‖v‖ - 1 < ‖u - a‖ / c_0 := (lt_div_iff₀ hc0_pos).mpr (by linarith)
      let v_p : Euc 2 := ‖v‖⁻¹ • v
      have hvp_mem : v_p ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith)]
      have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
        have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hMain : ((1 / 2 : ℝ) / Est.M_T) * ‖u - a‖ ≤
          (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))) 0 := by
        rw [hAinv_coord0 v_p hvp_mem (u - a)]
        have hfin_le : f_in v_p ≤ Est.M_T := by
          have h1 := abs_real_inner_le_norm (s31cSeamBlockU Ttr (euc2ProdToEuc4 (p₀, v_p)) e0) z.1
          rw [norm_eq_one_of_boundaryS1 z, mul_one] at h1
          have he0 : ‖e0‖ = 1 := by
            have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
            nlinarith only [hsq, norm_nonneg e0]
          have hp_box : euc2ProdToEuc4 (p₀, v_p) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
            ⟨(p₀, v_p), ⟨mem_closedBall_self Est.hδ.le,
              Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hvp_mem⟩, rfl⟩
          have h2 : ‖s31cSeamBlockU Ttr (euc2ProdToEuc4 (p₀, v_p)) e0‖ ≤ Est.M_T :=
            (ContinuousLinearMap.le_opNorm (s31cSeamBlockU Ttr (euc2ProdToEuc4 (p₀, v_p))) e0).trans
              ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ hp_box).2.2.1)
                he0.le (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
          exact (le_abs_self _).trans (h1.trans h2)
        have hfin_pos : 0 < f_in v_p := lt_of_lt_of_le hκ_pos (hκ_ge v_p hvp_mem)
        have hcone' : (1 / 2 : ℝ) * ‖u - a‖ ≤ inner ℝ z.1 (u - a) := by rw [real_inner_comm]; exact hcone.le
        calc ((1 / 2 : ℝ) / Est.M_T) * ‖u - a‖ = ((1 / 2 : ℝ) * ‖u - a‖) / Est.M_T := by ring
          _ ≤ inner ℝ z.1 (u - a) / Est.M_T := div_le_div_of_nonneg_right hcone' (by linarith)
          _ ≤ inner ℝ z.1 (u - a) / f_in v_p :=
              div_le_div_of_nonneg_left (by nlinarith) hfin_pos hfin_le
      have hbox_sub_inv : childBAnnProdBox a δ_inv (1 + ε_inv) ⊆ W_b := by
        rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
        exact hBox_Wb ⟨(x1, x2), ⟨Metric.closedBall_subset_closedBall (by linarith) hx1,
          Metric.closedBall_subset_closedBall (by linarith) hx2⟩, rfl⟩
      have hErr_u : ‖(euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p₀) -
          euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))‖ ≤
          M_inv * ‖u - a‖ ^ 2 := by
        let g : Euc 2 → Euc 2 := fun x =>
          euc4FstCLM (T_inv (euc2ProdToEuc4 (x, v_p))) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (x - a)))
        have hbox_x : ∀ x ∈ segment ℝ a u, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox a δ_inv (1 + ε_inv) := fun x hx =>
          ⟨(x, v_p), ⟨(convex_closedBall a δ_inv).segment_subset (mem_closedBall_self hδinv0.le) hu_dinv hx,
            Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
        have hfd_inv_lip : ∀ p1 ∈ childBAnnProdBox a δ_inv (1 + ε_inv),
            ∀ p2 ∈ childBAnnProdBox a δ_inv (1 + ε_inv),
              ‖fderiv ℝ T_inv p1 - fderiv ℝ T_inv p2‖ ≤ M_inv * ‖p1 - p2‖ := fun p1 hp1 p2 hp2 =>
          (childBAnnProdBox_convex a δ_inv (1 + ε_inv)).norm_image_sub_le_of_norm_fderiv_le
            (fun q hq => ((hTinv_cd.fderiv_of_isOpen hWb_open (m := ∞) (by simp)).contDiffAt
              (hWb_open.mem_nhds (hbox_sub_inv hq))).differentiableAt (by simp))
            (fun q hq => (hBox_inv_est q hq).2.2.2) hp2 hp1
        have hg_d : ∀ x ∈ segment ℝ a u, HasFDerivAt g
            (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (x, v_p)) -
              fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p))).comp childBAnnInl4)) x := fun x hx => by
          have hTd := ((hTinv_cd.contDiffAt (hWb_open.mem_nhds (hbox_sub_inv (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
          have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x))
          have h2 := (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p))).comp childBAnnInl4)).hasFDerivAt.comp
            x ((hasFDerivAt_id x).sub_const a)
          exact (h1.sub h2).congr_fderiv (by ext h; simp [sub_apply])
        have hm := (convex_segment a u).norm_image_sub_le_of_norm_fderiv_le
          (fun x hx => (hg_d x hx).differentiableAt)
          (fun x hx => by
            rw [(hg_d x hx).fderiv]
            refine (childBAnn_opNorm_fst_inl _).trans ((hfd_inv_lip _ (hbox_x x hx) _ (hbox_x a (left_mem_segment ℝ a u))).trans ?_)
            have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (a, v_p)‖ = ‖x - a‖ := by
              have := childBAnn_euc4_dist_inl a (x - a) v_p; rwa [add_sub_cancel] at this
            have hx_le : ‖x - a‖ ≤ ‖u - a‖ := by
              rcases hx with ⟨s1, s2, hs1, hs2, hs12, rfl⟩
              have : s1 • a + s2 • u - a = s2 • (u - a) := by have : s1 = 1 - s2 := by linarith; subst this; module
              rw [this, norm_smul, Real.norm_of_nonneg hs2]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
          (left_mem_segment ℝ a u) (right_mem_segment ℝ a u)
        have hg0 : g a = p₀ := by
          dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero, hTinv_seam v_p hvp_mem, childBAnn_euc4Fst_mk]
        dsimp only [g] at hm; rw [hg0] at hm
        have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))) - p₀ =
            (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p₀) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a))) := by abel
        rw [hrew] at hm; nlinarith only [hm]
      have hErr_v : ‖euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))‖ ≤
          M_inv * (‖u - a‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
        have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ε_inv ∧ max 0 (‖w‖ - 1) ≤ ‖v‖ - 1 := fun w hw => by
          rcases hw with ⟨s1, s2, hs1, hs2, hs12, rfl⟩
          have h1 : ‖s1 • v_p + s2 • v‖ ≤ ‖v‖ := by
            calc ‖s1 • v_p + s2 • v‖ ≤ s1 * ‖v_p‖ + s2 * ‖v‖ := by
                  refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs2]
              _ ≤ s1 * ‖v‖ + s2 * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp_mem]) hs1) le_rfl
              _ = ‖v‖ := by rw [← add_mul, hs12, one_mul]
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
      have hErr_tot : ‖(euc4FstCLM q_out - p₀) -
          euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))‖ ≤
          C_inv_2 * ‖u - a‖ ^ 2 := by
        have htri := norm_add_le (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))))
          ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p₀) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a))))
        have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))) +
            ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p₀) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))) =
            (euc4FstCLM q_out - p₀) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a))) := by abel
        rw [hrew] at htri
        have hvu_le : ‖v‖ - 1 ≤ ‖u - a‖ / c_0 := hv_u.le
        have hsq_v : (‖u - a‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ (1 / c_0 + 1 / c_0 ^ 2) * ‖u - a‖ ^ 2 := by
          have h1 : ‖u - a‖ + (‖v‖ - 1) ≤ (1 + 1 / c_0) * ‖u - a‖ := by nlinarith only [hvu_le]
          have h2 := mul_le_mul h1 hvu_le (by linarith) (by positivity)
          have h3 : (1 + 1 / c_0) * ‖u - a‖ * (‖u - a‖ / c_0) = (1 / c_0 + 1 / c_0 ^ 2) * ‖u - a‖ ^ 2 := by
            field_simp [hc0_pos.ne']; ring
          linarith
        have hC : M_inv * (1 + 1 / c_0 + 1 / c_0 ^ 2) ≤ C_inv_2 := by
          dsimp only [C_inv_2]; nlinarith only [hMinv1, div_pos one_pos hc0_pos, div_pos one_pos (sq_pos_of_pos hc0_pos)]
        nlinarith only [htri, hErr_u, hErr_v, hsq_v, hC, hMinv1, sq_nonneg ‖u - a‖]
      have hErr_coord0 : |(α_out - s31cMerTubeSeamAlpha) -
          (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (a, v_p)) (childBAnnInl4 (u - a)))) 0| ≤
          C_inv_2 * ‖u - a‖ ^ 2 :=
        (show |((euc4FstCLM q_out - p₀) - _) 0| ≤ ‖(euc4FstCLM q_out - p₀) - _‖ from
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans hErr_tot
      have hr_C : C_inv_2 * r_half ≤ (1 / 2 : ℝ) / (8 * Est.M_T) :=
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hCinv2_pos.le).trans_eq
          (by field_simp [hCinv2_pos.ne', show Est.M_T ≠ 0 by linarith])
      have hα_lo : ((1 / 2 : ℝ) / (2 * Est.M_T)) * ‖u - a‖ ≤ α_out - s31cMerTubeSeamAlpha := by
        have h1 : C_inv_2 * ‖u - a‖ ^ 2 ≤ ((1 / 2 : ℝ) / (8 * Est.M_T)) * ‖u - a‖ := by
          nlinarith only [hr_C, hu_rh, hu_pos, hCinv2_pos]
        have hpos_q : 0 < (1 / 2 : ℝ) / Est.M_T := by positivity
        have hrew1 : (1 / 2 : ℝ) / (2 * Est.M_T) = (1 / 2) * ((1 / 2 : ℝ) / Est.M_T) := by ring
        have hrew2 : (1 / 2 : ℝ) / (8 * Est.M_T) = (1 / 8) * ((1 / 2 : ℝ) / Est.M_T) := by ring
        linarith [(abs_le.mp hErr_coord0).1, hMain, h1, hrew1, hrew2,
          show ((1 / 2 : ℝ) / (2 * Est.M_T)) * ‖u - a‖ + ((1 / 2 : ℝ) / (8 * Est.M_T)) * ‖u - a‖ ≤
            ((1 / 2 : ℝ) / Est.M_T) * ‖u - a‖ by rw [hrew1, hrew2]; nlinarith only [hpos_q, hu_pos]]
      have hq_norm_bd : ‖euc4FstCLM q_out - p₀‖ ≤ C_ψ * ‖u - a‖ := by
        have hvu_sq : (‖v‖ - 1) ^ 2 ≤ (1 / c_0 ^ 2) * ‖u - a‖ ^ 2 :=
          (mul_le_mul hv_u.le hv_u.le (by linarith) (by positivity)).trans_eq (by field_simp [hc0_pos.ne'])
        have hu_le1 : ‖u - a‖ ≤ 1 := hu_rh.trans ((min_le_left _ _).trans (min_le_right _ _) |>.trans (by norm_num))
        have hsq_le : ‖u - a‖ ^ 2 ≤ ‖u - a‖ := by nlinarith only [hu_pos, hu_le1]
        dsimp only [C_ψ]; nlinarith only [hEst_q.2.2.1, hvu_sq, hsq_le, hMinv1, div_pos one_pos (sq_pos_of_pos hc0_pos)]
      have hα_hi : α_out ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2 := by
        have ha : |α_out - s31cMerTubeSeamAlpha| ≤ C_ψ * ‖u - a‖ :=
          (show |(euc4FstCLM q_out - p₀) 0| ≤ ‖euc4FstCLM q_out - p₀‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans hq_norm_bd
        have h2 : C_ψ * r_half ≤ s31cMerTubeSeamAngle / 4 :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            hCψ_pos.le).trans_eq (by dsimp only [C_ψ]; field_simp [show M_inv ≠ 0 by linarith, show (1 + 1 / c_0 ^ 2 : ℝ) ≠ 0 by positivity]; ring)
        linarith [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hu_rh hCψ_pos.le, h2, hbd.1]
      have hψ_cone : ψ_out ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) := by
        have hb : |ψ_out| ≤ C_ψ * ‖u - a‖ := by
          simpa [ψ_out, p₀] using (show |(euc4FstCLM q_out - p₀) 1| ≤ ‖euc4FstCLM q_out - p₀‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans hq_norm_bd
        have hψ_sq : ψ_out ^ 2 ≤ C_ψ ^ 2 * ‖u - a‖ ^ 2 := by nlinarith only [hb, sq_abs ψ_out, abs_nonneg ψ_out, hCψ_pos, hu_pos]
        have h2 : C_ψ ^ 2 * r_half ≤ Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / (4 * Est.M_T) :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            (sq_nonneg C_ψ)).trans_eq (by field_simp [hCψ_pos.ne', show Est.M_T ≠ 0 by linarith])
        have h3 : C_ψ ^ 2 * ‖u - a‖ ^ 2 ≤ (Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / (4 * Est.M_T)) * ‖u - a‖ := by
          nlinarith only [h2, hu_rh, hu_pos, sq_nonneg C_ψ]
        have h4 : (Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / Est.M_T) * ‖u - a‖ ≤
            2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) :=
          le_trans (le_of_eq (by field_simp [show Est.M_T ≠ 0 by linarith]))
            (mul_le_mul_of_nonneg_left hα_lo (by positivity : (0 : ℝ) ≤ 2 * Real.sin (s31cMerTubeSeamAngle / 2)))
        have hpos_rhs : 0 < (Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / (4 * Est.M_T)) * ‖u - a‖ := by positivity
        have h4_eq : Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / Est.M_T =
            4 * (Real.sin (s31cMerTubeSeamAngle / 2) * (1 / 2 : ℝ) / (4 * Est.M_T)) := by ring
        rw [h4_eq] at h4; linarith
      have hα_gt : s31cMerTubeSeamAlpha < α_out := by
        linarith [hα_lo, show 0 < ((1 / 2 : ℝ) / (2 * Est.M_T)) * ‖u - a‖ by positivity]
      exact ⟨hq_rew ▸ swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_cone false hα_gt hα_hi hψ_cone hvout_lt2, hα_gt⟩
    -- Assemble all 5 conclusions of (1):
    refine ⟨hqb_Wb, hqb_Unat, ?_, ?_, ?_⟩
    · -- Avoids `S1.B.swarmRetainedBase S1.ρ k`:
      rintro ⟨_, ⟨p_ret, hp_ret, rfl⟩, hEq⟩
      have hp_Unat : handleToEuc4 p_ret ∈ U_nat :=
        hU_ret ⟨(p_ret.1.1, p_ret.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_ret.1.2, hp_ret⟩, p_ret.2.2⟩, rfl⟩
      have hz_eq := hU_inj hp_Unat hqb_Unat hEq
      have hv_eq : p_ret.2.1 = v := by simpa only [handleToEuc4, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hz_eq
      linarith [mem_closedBall_zero_iff.mp p_ret.2.2]
    · -- Avoids `(S1.t k).torusMap j '' modelPuncturedTorus4D`:
      have hF_eq : F_base (euc2ProdToEuc4 (u, v)) = G_tor q_out := by
        rw [← hT_map.2]; exact (hT0_compat _ (hWtr_sub0 hT_map.1)).2
      rw [hF_eq]
      rintro ⟨y, hy_mod, hEq⟩
      have hchart_eq : s31cMerTubeChart4D false q_out = y :=
        hVinj_inj hT_map.1.1.1.1.2 (hMod_Vinj hy_mod) hEq.symm
      rcases hcol_cone with hcol | hcone
      · exact swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α_out ψ_out
          (hCollar hcol).1 hvout_lt2 (hq_rew ▸ hchart_eq ▸ hy_mod)
      · by_cases hcase : ‖u - a‖ ≤ c_0 * (‖v‖ - 1)
        · exact swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α_out ψ_out
            (hSmallU hcase).1 hvout_lt2 (hq_rew ▸ hchart_eq ▸ hy_mod)
        · exact (hCone hcone (lt_of_not_ge hcase)).1 (hchart_eq ▸ hy_mod)
    · -- Separation bound when `r_end + (r_end - 1) / 8 ≤ ‖v‖`:
      intro hbig
      rcases hcol_cone with hcol | hcone
      · exact Or.inr ((hCollar hcol).2 hbig)
      · by_cases hcase : ‖u - a‖ ≤ c_0 * (‖v‖ - 1)
        · exact Or.inr ((hSmallU hcase).2 hbig)
        · exact Or.inl (hCone hcone (lt_of_not_ge hcase)).2
  · -- (2) Zone-4 Seam Strip (`α ∈ [α_seam - δ_z4, α_seam + δ_w]`) Avoidance:
    intro r_end δ_w hrend1 hrend_ez hδw0 hδw_le α ψ v hα_lo hα_hi hψ_le hv_lo hv_hi
    let q_u : Euc 2 := WithLp.toLp 2 ![α, ψ]
    let q := euc2ProdToEuc4 (q_u, v)
    have hδz4_δ0 : δ_z4 ≤ Est.δ₀ / 2 := min_le_left _ _
    have hez4_ε0 : e_z4 ≤ Est.ε₀ / 2 := min_le_left _ _
    have hez4_32 : e_z4 ≤ 1 / (32 * Est.M_T) := (min_le_right _ _).trans (min_le_left _ _)
    have hez4_δ0 : e_z4 ≤ Est.δ₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδw_δ0 : δ_w ≤ Est.δ₀ / 128 := by
      have : r_end - 1 ≤ Est.δ₀ / 2 := by linarith
      have : (r_end - 1) / (64 * Est.M_T) ≤ (Est.δ₀ / 2) / 64 := by
        have h1 : 64 ≤ 64 * Est.M_T := by linarith
        exact (div_le_div_of_nonneg_right this (by positivity)).trans (div_le_div_of_nonneg_left (by linarith [Est.hδ]) (by norm_num) h1)
      linarith
    have hqu_norm : ‖q_u - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
      have hsq : ‖q_u - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [q_u, p₀, Real.norm_eq_abs, sq_abs]
      nlinarith [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ, abs_nonneg (α - s31cMerTubeSeamAlpha),
        abs_nonneg ψ, norm_nonneg (q_u - p₀)]
    have hqu_mem : q_u ∈ Metric.closedBall p₀ Est.δ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ max δ_z4 δ_w :=
        abs_le.mpr ⟨by linarith [le_max_left δ_z4 δ_w], by linarith [le_max_right δ_z4 δ_w]⟩
      have hmax : max δ_z4 δ_w ≤ Est.δ₀ / 2 := max_le hδz4_δ0 (by linarith [Est.hδ])
      linarith
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    have hq_box : q ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := ⟨(q_u, v), ⟨hqu_mem, hv_mem⟩, rfl⟩
    have hq_Wtr : q ∈ W_tr := Est.hBox ⟨(q_u, v), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqu_mem,
      Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hv_mem⟩, rfl⟩
    have hT_eq : G_tor q = F_base (Ttr q) := (hT0_compat q (hWtr_sub0 hq_Wtr)).2.symm
    have hTq_Unat : Ttr q ∈ U_nat := (hT0_compat q (hWtr_sub0 hq_Wtr)).1
    refine ⟨hq_Wtr, ?_, ?_⟩
    · -- Avoids `S1.B.swarmRetainedBase S1.ρ k`:
      rw [hT_eq]
      rintro ⟨_, ⟨p_ret, hp_ret, rfl⟩, hEq⟩
      have hp_Unat : handleToEuc4 p_ret ∈ U_nat :=
        hU_ret ⟨(p_ret.1.1, p_ret.2.1), ⟨⟨mem_closedBall_zero_iff.mp p_ret.1.2, hp_ret⟩, p_ret.2.2⟩, rfl⟩
      have hz_eq := hU_inj hp_Unat hTq_Unat hEq
      have hH1 : ‖euc4SndCLM (Ttr q)‖ ≤ 1 := by
        rw [← hz_eq]; simpa [handleToEuc4, childBAnn_euc4Snd_mk] using mem_closedBall_zero_iff.mp p_ret.2.2
      have hH2 : (S1.δ k).1 j ≤ ‖euc4FstCLM (Ttr q) - (S1.C k).u j‖ := by
        rw [← hz_eq]; simpa [handleToEuc4, childBAnn_euc4Fst_mk] using hp_ret j
      have hTay := Est.hTaylor q_u hqu_mem v hv_mem
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖v‖ - 1)] at hTay
      by_cases hnear : s31cMerTubeSeamAlpha - α ≤ (r_end - 1) / (32 * Est.M_T)
      · -- Case A: near `p₀`, so `‖(Ttr q).2‖ > 1`, contradicting `hH1`:
        have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ (r_end - 1) / (32 * Est.M_T) :=
          abs_le.mpr ⟨by linarith, by linarith [show δ_w ≤ (r_end - 1) / (32 * Est.M_T) by linarith]⟩
        have hq_bd : ‖q_u - p₀‖ ≤ (r_end - 1) / (16 * Est.M_T) := by
          have : 2 * δ_w ≤ (r_end - 1) / (32 * Est.M_T) := by linarith
          have : (r_end - 1) / (32 * Est.M_T) + (r_end - 1) / (32 * Est.M_T) = (r_end - 1) / (16 * Est.M_T) := by ring
          linarith
        have hv_sq : (‖v‖ - 1) ^ 2 ≤ (r_end - 1) / (32 * Est.M_T) := by
          have h1 : ‖v‖ - 1 ≤ r_end - 1 := by linarith
          have h2 : r_end - 1 ≤ 1 / (32 * Est.M_T) := by linarith
          nlinarith only [hv_lo, h1, h2, hrend1]
        have h2M : 2 * Est.M_T * (‖q_u - p₀‖ + (‖v‖ - 1) ^ 2) ≤ (3 / 16 : ℝ) * (r_end - 1) := by
          have hsum : ‖q_u - p₀‖ + (‖v‖ - 1) ^ 2 ≤ (3 / (32 * Est.M_T)) * (r_end - 1) := by
            have : (r_end - 1) / (16 * Est.M_T) + (r_end - 1) / (32 * Est.M_T) = (3 / (32 * Est.M_T)) * (r_end - 1) := by ring
            linarith
          calc 2 * Est.M_T * (‖q_u - p₀‖ + (‖v‖ - 1) ^ 2)
              ≤ 2 * Est.M_T * ((3 / (32 * Est.M_T)) * (r_end - 1)) := mul_le_mul_of_nonneg_left hsum (by linarith)
            _ = (3 / 16 : ℝ) * (r_end - 1) := by field_simp [show Est.M_T ≠ 0 by linarith]; ring
        have htri := norm_add_le (euc4SndCLM (Ttr q)) (v - euc4SndCLM (Ttr q))
        rw [add_sub_cancel, norm_sub_rev] at htri
        linarith [hTay.2.2.2]
      · -- Case B: `h := α_seam - α > (r_end - 1) / (32 * Est.M_T)`, so `‖T₁ - u_j‖ < δ_j`, contradicting `hH2`:
        push Not at hnear
        let h := s31cMerTubeSeamAlpha - α
        have hh0 : 0 < h := lt_trans (by positivity) hnear
        have hh_le : h ≤ δ_z4 := by dsimp only [h]; linarith
        have hψ_lt : |ψ| ≤ h := by
          have : 2 * δ_w ≤ (r_end - 1) / (32 * Est.M_T) := by linarith
          linarith
        have hqu_2h : ‖q_u - p₀‖ ≤ 2 * h := by
          have : |α - s31cMerTubeSeamAlpha| = h := by rw [abs_of_neg (by dsimp only [h]; linarith)]; dsimp only [h]; ring
          linarith
        have hv_32 : ‖v‖ - 1 ≤ 32 * Est.M_T * h := by
          have h1 : r_end - 1 < 32 * Est.M_T * h := (div_lt_iff₀ (by positivity : 0 < 32 * Est.M_T)).mp hnear |>.trans_eq (by ring)
          linarith
        let v_p : Euc 2 := ‖v‖⁻¹ • v
        have hvp_mem : v_p ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
            inv_mul_cancel₀ (by linarith)]
        have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
          have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hbox_sub_Wtr : childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) ⊆ W_tr := by
          rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
          exact Est.hBox ⟨(x1, x2), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hx1,
            Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hx2⟩, rfl⟩
        have hErr_u : ‖(euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))) - a) -
            euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))‖ ≤
            Est.M_T * ‖q_u - p₀‖ ^ 2 := by
          let g : Euc 2 → Euc 2 := fun x =>
            euc4FstCLM (Ttr (euc2ProdToEuc4 (x, v_p))) -
              euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (x - p₀)))
          have hbox_x : ∀ x ∈ segment ℝ p₀ q_u, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun x hx =>
            ⟨(x, v_p), ⟨(convex_closedBall p₀ Est.δ₀).segment_subset (mem_closedBall_self Est.hδ.le) hqu_mem hx,
              Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hvp_mem⟩, rfl⟩
          have hfd_lip : ∀ p1 ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀),
              ∀ p2 ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀),
                ‖fderiv ℝ Ttr p1 - fderiv ℝ Ttr p2‖ ≤ Est.M_T * ‖p1 - p2‖ := fun p1 hp1 p2 hp2 =>
            (childBAnnProdBox_convex p₀ Est.δ₀ (1 + Est.ε₀)).norm_image_sub_le_of_norm_fderiv_le
              (fun x hx => ((hT_cd.fderiv_of_isOpen hWtr_open (m := ∞) (by simp)).contDiffAt
                (hWtr_open.mem_nhds (hbox_sub_Wtr hx))).differentiableAt (by simp))
              (fun x hx => (Est.hBlock x hx).2.2.2) hp2 hp1
          have hg_d : ∀ x ∈ segment ℝ p₀ q_u, HasFDerivAt g
              (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (x, v_p)) -
                fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p))).comp childBAnnInl4)) x := fun x hx => by
            have hTd := ((hT_cd.contDiffAt (hWtr_open.mem_nhds (hbox_sub_Wtr (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
            have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x))
            have h2 := (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p))).comp childBAnnInl4)).hasFDerivAt.comp
              x ((hasFDerivAt_id x).sub_const p₀)
            exact (h1.sub h2).congr_fderiv (by ext w; simp [sub_apply])
          have hm := (convex_segment p₀ q_u).norm_image_sub_le_of_norm_fderiv_le
            (fun x hx => (hg_d x hx).differentiableAt)
            (fun x hx => by
              rw [(hg_d x hx).fderiv]
              refine (childBAnn_opNorm_fst_inl _).trans ((hfd_lip _ (hbox_x x hx) _ (hbox_x p₀ (left_mem_segment ℝ p₀ q_u))).trans ?_)
              have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (p₀, v_p)‖ = ‖x - p₀‖ := by
                have := childBAnn_euc4_dist_inl p₀ (x - p₀) v_p; rwa [add_sub_cancel] at this
              have hx_le : ‖x - p₀‖ ≤ ‖q_u - p₀‖ := by
                rcases hx with ⟨s1, s2, hs1, hs2, hs12, rfl⟩
                have : s1 • p₀ + s2 • q_u - p₀ = s2 • (q_u - p₀) := by have : s1 = 1 - s2 := by linarith; subst this; module
                rw [this, norm_smul, Real.norm_of_nonneg hs2]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
              rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
            (left_mem_segment ℝ p₀ q_u) (right_mem_segment ℝ p₀ q_u)
          have hg0 : g p₀ = a := by
            dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero,
              hT0_seam v_p (mem_closedBall_zero_iff.mp hvp_mem), childBAnn_euc4Fst_mk]
          dsimp only [g] at hm; rw [hg0] at hm
          have hrew : (euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))) -
              euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))) - a =
              (euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))) - a) -
              euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀))) := by abel
          rw [hrew] at hm; nlinarith only [hm]
        have hErr_v : ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v))) - euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p)))‖ ≤
            Est.M_T * (‖q_u - p₀‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
          have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + Est.ε₀ ∧ max 0 (‖w‖ - 1) ≤ ‖v‖ - 1 := fun w hw => by
            rcases hw with ⟨s1, s2, hs1, hs2, hs12, rfl⟩
            have h1 : ‖s1 • v_p + s2 • v‖ ≤ ‖v‖ := by
              calc ‖s1 • v_p + s2 • v‖ ≤ s1 * ‖v_p‖ + s2 * ‖v‖ := by
                    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs2]
                _ ≤ s1 * ‖v‖ + s2 * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp_mem]) hs1) le_rfl
                _ = ‖v‖ := by rw [← add_mul, hs12, one_mul]
            exact ⟨h1.trans (mem_closedBall_zero_iff.mp hv_mem), max_le (by linarith) (by linarith)⟩
          have hg_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, x))))
              (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (q_u, w))).comp childBAnnInr4)) w := fun w hw => by
            have hmem : euc2ProdToEuc4 (q_u, w) ∈ W_tr :=
              Est.hBox ⟨(q_u, w), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqu_mem,
                mem_closedBall_zero_iff.mpr (by linarith [(hseg_w w hw).1, Est.hε])⟩, rfl⟩
            exact euc4FstCLM.hasFDerivAt.comp w
              ((((hT_cd.contDiffAt (hWtr_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp w (childBAnn_hasFDerivAt_prod_inr q_u w))
          have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw => (hg_d w hw).differentiableAt)
            (fun w hw => by
              rw [(hg_d w hw).fderiv]
              exact ((Est.hTaylor q_u hqu_mem w (mem_closedBall_zero_iff.mpr (hseg_w w hw).1)).1).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg_w w hw).2) (by linarith)))
            (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
          rwa [hdv_p] at hm
        have hdecomp : q_u - p₀ = (-h) • e0 + ψ • e1 := by
          ext i; fin_cases i <;> simp [q_u, p₀, e0, e1, h]
        have hLin_inn : inner ℝ (euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))) z.1 ≤
            -κ_sec * h := by
          rw [hdecomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
            inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          change (-h) * f_in v_p + ψ * inner ℝ (s31cSeamBlockU Ttr (euc2ProdToEuc4 (p₀, v_p)) e1) z.1 ≤ -κ_sec * h
          rw [(hT0_jac v_p (mem_closedBall_zero_iff.mp hvp_mem)).2.2.1, mul_zero, add_zero]
          nlinarith [hκ_ge v_p hvp_mem, hh0]
        set Δ := euc4FstCLM (Ttr q) - a
        have hErr_inn : inner ℝ Δ z.1 ≤ -(κ_sec / 2) * h := by
          have htri := norm_add_le (euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v))) - euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))))
            ((euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))) - a) -
              euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀))))
          have hrew : (euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v))) - euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p)))) +
              ((euc4FstCLM (Ttr (euc2ProdToEuc4 (q_u, v_p))) - a) -
                euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))) =
              Δ - euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀))) := by
            dsimp only [Δ, q]; abel
          rw [hrew] at htri
          have hbd1 : Est.M_T * ‖q_u - p₀‖ ^ 2 ≤ 4 * Est.M_T * h ^ 2 := by
            have : ‖q_u - p₀‖ ^ 2 ≤ (2 * h) ^ 2 := by nlinarith [hqu_2h, norm_nonneg (q_u - p₀), hh0]
            nlinarith
          have hbd2 : Est.M_T * (‖q_u - p₀‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ 1088 * Est.M_T ^ 3 * h ^ 2 := by
            have h1 : ‖q_u - p₀‖ + (‖v‖ - 1) ≤ 34 * Est.M_T * h := by nlinarith
            have h2 : (‖q_u - p₀‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ (34 * Est.M_T * h) * (32 * Est.M_T * h) :=
              mul_le_mul h1 hv_32 (by linarith) (by positivity)
            nlinarith
          have hMT_le : Est.M_T ≤ Est.M_T ^ 3 := by nlinarith
          have htot : ‖Δ - euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))‖ ≤
              1100 * Est.M_T ^ 3 * h ^ 2 := by nlinarith
          have hcs := abs_real_inner_le_norm (Δ - euc4FstCLM (fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v_p)) (childBAnnInl4 (q_u - p₀)))) z.1
          rw [norm_eq_one_of_boundaryS1 z, mul_one, inner_sub_left] at hcs
          have hh_κ : 1100 * Est.M_T ^ 3 * h ≤ κ_sec / 2 := by
            have hle : δ_z4 ≤ κ_sec / (2200 * Est.M_T ^ 3) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            calc 1100 * Est.M_T ^ 3 * h ≤ 1100 * Est.M_T ^ 3 * (κ_sec / (2200 * Est.M_T ^ 3)) :=
                  mul_le_mul_of_nonneg_left (hh_le.trans hle) (by positivity)
              _ = κ_sec / 2 := by field_simp [show Est.M_T ≠ 0 by linarith]; ring
          nlinarith [(abs_le.mp hcs).2, hLin_inn, htot, hh_κ, hh0]
        have hΔ_bd : ‖Δ‖ ≤ 68 * Est.M_T ^ 2 * h := by
          have hv_le1 : ‖v‖ - 1 ≤ 1 := by linarith
          have hv_sq : (‖v‖ - 1) ^ 2 ≤ 32 * Est.M_T * h := by nlinarith [hv_lo, hv_le1, hv_32]
          have hMT_sq : Est.M_T ≤ Est.M_T ^ 2 := by nlinarith
          nlinarith [hTay.2.2.1, hqu_2h, hv_sq, hMT_sq, hh0]
        have hsq : ‖euc4FstCLM (Ttr q) - (S1.C k).u j‖ ^ 2 =
            ((S1.δ k).1 j) ^ 2 + 2 * (S1.δ k).1 j * inner ℝ Δ z.1 + ‖Δ‖ ^ 2 := by
          rw [show euc4FstCLM (Ttr q) - (S1.C k).u j = (S1.δ k).1 j • z.1 + Δ by dsimp only [Δ, a]; abel,
            norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z,
            mul_one, inner_smul_left, real_inner_comm z.1 Δ]
          simp; ring
        have hΔ_sq : ‖Δ‖ ^ 2 < (S1.δ k).1 j * κ_sec * h := by
          have hle : δ_z4 ≤ (S1.δ k).1 j * κ_sec / (10000 * Est.M_T ^ 4) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have h1 : ‖Δ‖ ^ 2 ≤ 4624 * Est.M_T ^ 4 * h ^ 2 := by
            have := mul_le_mul hΔ_bd hΔ_bd (norm_nonneg Δ) (by positivity)
            linarith [show (68 * Est.M_T ^ 2 * h) * (68 * Est.M_T ^ 2 * h) = 4624 * Est.M_T ^ 4 * h ^ 2 by ring]
          have h2 : 4624 * Est.M_T ^ 4 * h < (S1.δ k).1 j * κ_sec := by
            have h3 : 10000 * Est.M_T ^ 4 * h ≤ (S1.δ k).1 j * κ_sec := by
              calc 10000 * Est.M_T ^ 4 * h ≤ 10000 * Est.M_T ^ 4 * ((S1.δ k).1 j * κ_sec / (10000 * Est.M_T ^ 4)) :=
                    mul_le_mul_of_nonneg_left (hh_le.trans hle) (by positivity)
                _ = (S1.δ k).1 j * κ_sec := by field_simp [show Est.M_T ≠ 0 by linarith]
            nlinarith [show 0 < Est.M_T ^ 4 * h by positivity]
          nlinarith
        nlinarith [hsq, hErr_inn, hΔ_sq, hH2, hδj0, norm_nonneg (euc4FstCLM (Ttr q) - (S1.C k).u j)]
    · -- Avoids `(S1.t k).torusMap j '' modelPuncturedTorus4D`:
      rintro ⟨y, hy_mod, hEq⟩
      have hchart := hVinj_inj hq_Wtr.1.1.1.2 (hMod_Vinj hy_mod) hEq.symm
      exact swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ
        (by linarith) (by linarith [hq_Wtr.2, show euc4SndCLM q = v from childBAnn_euc4Snd_mk q_u v])
        (hchart ▸ hy_mod)

end SeamTransitionAndInv

#print axioms swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one
#print axioms swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_cone
#print axioms swSeamAlt_sin_seamAngle_gt_eighth
#print axioms swSeamAlt_arc4_subset_lowDescentFoot
#print axioms swSeamAlt_far4_strictQ
#print axioms swSeamAlt_seamTransition_inv_and_hull_clear

end Poincare4DModern.Core
