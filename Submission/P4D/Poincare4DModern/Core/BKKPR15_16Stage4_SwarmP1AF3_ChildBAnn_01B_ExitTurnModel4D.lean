import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B0_ExitTurnHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01B: Exit-Turn & Straightening Model
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D`)

Connects the horizontal variable-radius exit of `ChildBAnn_01A_BaseTurnModel4D`,
`(Ψ_adj(-1/4, y + δ_w * w₁), (R_base - δ_w * w₀) • u)`, smoothly, regularly, and injectively to
a flat fixed-radius vertical downward collar `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)`
at a point `a_exit = Ψ_adj p_turn` inside the `d_exit`-box around `(-1/4, y)`, while keeping:
- `(Ψ_adj⁻¹ x) 0 ≤ -1/4` and `R_out ≤ ‖v‖ ≤ R_base + δ_w` everywhere (disjoint from `ChildBAnn_01A`),
- `R_out < ‖v‖` strictly on `cdx25B_openAnnulus` (disjoint from downward seam-crossing bridges).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExitTurnModel

set_option maxHeartbeats 1500000 in
/-- **3D Exit-Turn & Straightening Model (`childBAnn_model_exitTurn3D`)**:
Turns the horizontal base strip `(Ψ_adj(-1/4, y + δ_w * w₁), R_base - δ_w * w₀)` at `s = 1`
downward by 90° and Taylor+GL2-straightens it to the flat vertical exit
`(a_exit + δ_out • tgReflY2D flipW w, R_out)` at `s = 3/2`. -/
theorem childBAnn_model_exitTurn3D
    (Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {d_exit R_base R_out δ_w ρ_max : ℝ}
    (hd : 0 < d_exit) (hδw0 : 0 < δ_w)
    (hRout1 : 1 < R_out) (hRgap : R_out + 2 * δ_w < R_base) (hρmax : 0 < ρ_max)
    (flipW : Bool)
    (hdet_pos : 0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])).comp
      (tgReflY2D flipW)).toLinearMap) :
    ∃ (p_turn : Euc 2) (δ_out c_out : ℝ) (U_3 : Set (Euc 3)) (G : Euc 3 → Euc 3),
      |p_turn 0 + 1 / 4| ≤ d_exit / 2 ∧ p_turn 1 = y ∧
      0 < δ_out ∧ δ_out ≤ min δ_w ρ_max ∧ 0 < c_out ∧
      IsOpen U_3 ∧
      {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 ∧
      ContDiffOn ℝ ∞ G U_3 ∧
      (∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p)) ∧
      Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ∧
      (∀ p ∈ U_3, 0 < (G p) 2) ∧
      (∀ w : ClosedD2,
        G (WithLp.toLp 2 ![1, w.1 0, w.1 1]) =
          WithLp.toLp 2 ![(Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * w.1 1])) 0,
                          (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * w.1 1])) 1,
                          R_base - δ_w * w.1 0]) ∧
      (∀ w : ClosedD2,
        G (WithLp.toLp 2 ![3 / 2, w.1 0, w.1 1]) =
          WithLp.toLp 2 ![(Ψ_adj.toEquiv p_turn + δ_out • tgReflY2D flipW w.1) 0,
                          (Ψ_adj.toEquiv p_turn + δ_out • tgReflY2D flipW w.1) 1,
                          R_out]) ∧
      (∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
        -(1 / 4 : ℝ) - d_exit ≤ (Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G p) 0, (G p) 1])) 0 ∧
        (Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G p) 0, (G p) 1])) 0 ≤ -(1 / 4 : ℝ) ∧
        |(Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G p) 0, (G p) 1])) 1 - y| ≤ δ_w ∧
        R_out ≤ (G p) 2 ∧ (G p) 2 ≤ R_base + δ_w ∧ (p 0 < 3 / 2 → R_out < (G p) 2)) := by
  let L_pre : ℝ := d_exit / 4
  have hLpre0 : 0 < L_pre := by positivity
  let L_q : ℝ := min (d_exit / 4) ((R_base - R_out - δ_w) / 4)
  have hLq0 : 0 < L_q := lt_min (by positivity) (by linarith)
  have hLq_d : L_q ≤ d_exit / 4 := min_le_left _ _
  have hLq_R : L_q ≤ (R_base - R_out - δ_w) / 4 := min_le_right _ _
  let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - 0) / L_q)
  let α_q : ℝ → ℝ := fun t => (0 : ℝ) + ∫ s in (0 : ℝ)..t, Real.cos (θ_q s)
  let r_q : ℝ → ℝ := fun t => (0 : ℝ) + ∫ s in (0 : ℝ)..t, Real.sin (θ_q s)
  obtain ⟨M_q, hMq0, hθq_cd, _, _, _, _, _, _, hq_le0, hq_geLq, hαq_end, hrq_end, hq_tube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hLq0
  let α_1 : ℝ := α_q L_q
  let r_1 : ℝ := r_q L_q
  have hα1_bd : 0 ≤ α_1 ∧ α_1 ≤ L_q := by simpa [α_1, α_q, θ_q] using hαq_end
  have hr1_bd : 0 ≤ r_1 ∧ r_1 ≤ L_q := by simpa [r_1, r_q, θ_q] using hrq_end
  have hcos_nn : ∀ t, 0 ≤ Real.cos (θ_q t) := fun t => by
    dsimp only [θ_q]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith only [Real.pi_pos, Real.smoothTransition.nonneg ((t - 0) / L_q)],
       by nlinarith only [Real.pi_pos, Real.smoothTransition.le_one ((t - 0) / L_q)]⟩
  have hsin_nn : ∀ t, 0 ≤ Real.sin (θ_q t) := fun t => by
    dsimp only [θ_q]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith only [Real.pi_pos, Real.smoothTransition.nonneg ((t - 0) / L_q)])
      (by nlinarith only [Real.pi_pos, Real.smoothTransition.le_one ((t - 0) / L_q)])
  have hα_le_1 : ∀ t, α_q t ≤ α_1 := fun t => by
    by_cases ht : t ≤ L_q
    · have hcont : Continuous (fun s => Real.cos (θ_q s)) := Real.continuous_cos.comp hθq_cd.continuous
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t L_q)
      have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht (fun s _ => hcos_nn s)
      dsimp only [α_1, α_q]; linarith
    · have hge := (hq_geLq t (by linarith)).2.1
      exact (show α_q t = α_1 by simpa [α_1, α_q, θ_q] using hge).le
  have hr_le_1 : ∀ t, t ≤ L_q → r_q t ≤ r_1 := fun t ht => by
    have hcont : Continuous (fun s => Real.sin (θ_q s)) := Real.continuous_sin.comp hθq_cd.continuous
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t L_q)
    have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht (fun s _ => hsin_nn s)
    dsimp only [r_1, r_q]; linarith
  let p_turn : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre - α_1, y]
  let a_exit : Euc 2 := Ψ_adj.toEquiv p_turn
  have hR_bij_refl : Function.Bijective (tgReflY2D flipW) :=
    Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
  have hdet_turn : 0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv p_turn).comp (tgReflY2D flipW)).toLinearMap :=
    childBAnn_smoothEucDiffeo_det_pos_of_pos Ψ_adj (tgReflY2D flipW) hR_bij_refl _ p_turn hdet_pos
  obtain ⟨A, C_A, hCA1, hA_cd, hA_0, hA_1, hA_bij, hA_bd⟩ := childBAnn_exists_gl2_pos_path
    ((fderiv ℝ Ψ_adj.toEquiv p_turn).comp (tgReflY2D flipW)) hdet_turn
  obtain ⟨δ_tay, hδtay0, hTay⟩ := childBAnn_taylor_homotopy_regular Ψ_adj p_turn
  obtain ⟨r_symm, hrsymm0, hrsymm⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_invFun.continuous.continuousAt (min (d_exit / 4) (min (L_pre / 2) δ_w))
    (lt_min (by positivity) (lt_min (by positivity) hδw0))
  obtain ⟨r_ball, hrball0, hrball⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_toFun.continuous.continuousAt (r_symm / 2) (half_pos hrsymm0)
  let L_drop : ℝ := (R_base - r_1 - R_out) / 2
  have hLdrop0 : 0 < L_drop := by dsimp only [L_drop]; linarith [hr1_bd.2, hLq_R, hRgap]
  let R_mid : ℝ := R_base - r_1 - L_drop
  have hRmid_eq : R_mid = (R_base - r_1 + R_out) / 2 := by dsimp only [R_mid, L_drop]; ring
  have hRmid_gt : R_out < R_mid := by rw [hRmid_eq]; linarith [hr1_bd.2, hLq_R, hRgap]
  have hRmid_lt : R_mid < R_base - δ_w := by rw [hRmid_eq]; linarith [hr1_bd.1, hRgap]
  let c_in : ℝ := 8 * L_pre
  have hcin0 : 0 < c_in := by positivity
  let L_tot : ℝ := L_q + L_drop
  have hLtot0 : 0 < L_tot := by positivity
  obtain ⟨η_2, c_mid, τ, hη20, _, hcmid0, hτ_cd, hτ_dpos, hτ_mono, hτ_left, hτ_right⟩ :=
    childBAnn_speedReparam (a := 9 / 8) (b := 11 / 8) (by norm_num) hcin0 hLtot0
  obtain ⟨η_3, c_out, σ, hη30, _, hcout0, hσ_cd, hσ_dpos, hσ_mono, hσ_left, hσ_right⟩ :=
    childBAnn_speedReparam (a := 11 / 8) (b := 3 / 2) (by norm_num) hcmid0 (sub_pos.mpr hRmid_gt)
  let δ_out : ℝ := min δ_w (min ρ_max (min (1 / (4 * M_q)) (min δ_tay (min (d_exit / 8)
    (min (L_pre / 4) (min (L_drop / 4) (min (r_symm / (4 * C_A)) (r_ball / 4))))))))
  have hδout0 : 0 < δ_out := lt_min hδw0 (lt_min hρmax (lt_min (by positivity) (lt_min hδtay0
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))))))
  have hδ_w : δ_out ≤ δ_w := min_le_left _ _
  have hδ_ρ : δ_out ≤ ρ_max := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_Mq : δ_out ≤ 1 / (4 * M_q) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_tay : δ_out ≤ δ_tay := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_d : δ_out ≤ d_exit / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_Ldrop : δ_out ≤ L_drop / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδ_symm : δ_out ≤ r_symm / (4 * C_A) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hδ_ball : δ_out ≤ r_ball / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  obtain ⟨hFq_cd, hFq_bij, hFq_inj, hFq_gt0⟩ := hq_tube hδout0 hδ_Mq
  let χ₀ (s : ℝ) : ℝ := Real.smoothTransition (16 * (s - (1 + 1 / 32)))
  let χ₁ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - (11 / 8 + 1 / 128)))
  let χ₂ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - (11 / 8 + 4 / 128)))
  have hχ₀_cd : ContDiff ℝ ∞ χ₀ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let ρ₀ (s : ℝ) : ℝ := (1 - χ₀ s) * δ_w + χ₀ s * δ_out
  have hρ₀_cd : ContDiff ℝ ∞ ρ₀ :=
    ((contDiff_const.sub hχ₀_cd).mul contDiff_const).add (hχ₀_cd.mul contDiff_const)
  have hρ₀_pos : ∀ s, 0 < ρ₀ s := fun s => by
    have h0 : 0 ≤ χ₀ s := Real.smoothTransition.nonneg _
    have h1 : χ₀ s ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [ρ₀]; by_cases hz : χ₀ s = 0
    · rw [hz]; linarith
    · have hpos : 0 < χ₀ s := lt_of_le_of_ne h0 (Ne.symm hz); nlinarith only [h0, h1, hpos, hδw0, hδout0]
  have hρ₀_le : ∀ s, ρ₀ s ≤ δ_w := fun s => by
    have h0 : 0 ≤ χ₀ s := Real.smoothTransition.nonneg _
    have h1 : χ₀ s ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [ρ₀]; nlinarith only [h0, h1, hδ_w]
  let G₁ (p : Euc 3) : Euc 3 :=
    let pt := Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ) - c_in * (p 0 - 1), y + ρ₀ (p 0) * p 2])
    WithLp.toLp 2 ![pt 0, pt 1, R_base - ρ₀ (p 0) * p 1]
  let F_q : Euc 2 → Euc 2 := fun q =>
    WithLp.toLp 2 ![α_q (q 0) - δ_out * (q 1) * Real.sin (θ_q (q 0)),
                    r_q (q 0) + δ_out * (q 1) * Real.cos (θ_q (q 0))]
  let G₂ (p : Euc 3) : Euc 3 :=
    let fq := F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])
    let pt := Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre - fq 0, y + δ_out * p 2])
    WithLp.toLp 2 ![pt 0, pt 1, R_base - fq 1]
  let H₃ (s : ℝ) (w : Euc 2) : Euc 2 :=
    (1 - χ₁ s) • Ψ_adj.toEquiv (p_turn + δ_out • w) +
      χ₁ s • (a_exit + δ_out • A (1 - χ₂ s) (tgReflY2D flipW w))
  let G₃ (p : Euc 3) : Euc 3 :=
    let w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
    WithLp.toLp 2 ![(H₃ (p 0) w) 0, (H₃ (p 0) w) 1, R_mid - σ (p 0)]
  let G (p : Euc 3) : Euc 3 := if p 0 ≤ 9 / 8 then G₁ p else if p 0 ≤ 11 / 8 then G₂ p else G₃ p
  have hOv12 : ∀ p : Euc 3, 1 + 3 / 32 < p 0 → p 0 ≤ 9 / 8 → G₁ p = G₂ p := fun p hlo hhi => by
    have hχ₀1 : χ₀ (p 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hρ1 : ρ₀ (p 0) = δ_out := by simp [ρ₀, hχ₀1]
    have hτeq : τ (p 0) = c_in * (p 0 - 9 / 8) := hτ_left (p 0) (by linarith)
    obtain ⟨hθ0, hα0, hr0⟩ := hq_le0 (τ (p 0)) (by rw [hτeq]; nlinarith only [hcin0, hhi])
    have hθ0' : θ_q (τ (p 0)) = 0 := hθ0
    have hα0' : α_q (τ (p 0)) = τ (p 0) := by simpa [α_q, θ_q] using hα0
    have hr0' : r_q (τ (p 0)) = 0 := by simpa [r_q, θ_q] using hr0
    have hfq0 : (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0 = c_in * (p 0 - 9 / 8) := by
      change α_q (τ (p 0)) - δ_out * ((1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) = _
      rw [hα0', hθ0', Real.sin_zero, hτeq]; ring
    have hfq1 : (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1 = δ_out * p 1 := by
      change r_q (τ (p 0)) + δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) = _
      rw [hr0', hθ0', Real.cos_zero]; ring
    have hpt : (WithLp.toLp 2 ![-(1 / 4 : ℝ) - c_in * (p 0 - 1), y + ρ₀ (p 0) * p 2] : Euc 2) =
        WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0,
          y + δ_out * p 2] := by
      rw [hfq0, hρ1]; ext i; fin_cases i
      · change -(1 / 4 : ℝ) - c_in * (p 0 - 1) = -(1 / 4 : ℝ) - L_pre - c_in * (p 0 - 9 / 8)
        dsimp only [c_in]; ring
      · rfl
    ext i; fin_cases i
    · change (Ψ_adj.toEquiv _) 0 = (Ψ_adj.toEquiv _) 0; rw [hpt]
    · change (Ψ_adj.toEquiv _) 1 = (Ψ_adj.toEquiv _) 1; rw [hpt]
    · change R_base - ρ₀ (p 0) * p 1 = R_base - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1
      rw [hρ1, hfq1]
  let η_ov23 : ℝ := min (1 / 256 : ℝ) (min η_2 (min η_3 (L_drop / (2 * c_mid))))
  have hηov23 : 0 < η_ov23 := lt_min (by norm_num) (lt_min hη20 (lt_min hη30 (by positivity)))
  have hOv23 : ∀ p : Euc 3, 11 / 8 - η_ov23 < p 0 → p 0 ≤ 11 / 8 → G₂ p = G₃ p := fun p hlo hhi => by
    have hη2_le : η_ov23 ≤ η_2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3_le : η_ov23 ≤ η_3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηd_le : η_ov23 ≤ L_drop / (2 * c_mid) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hτeq : τ (p 0) = L_tot + c_mid * (p 0 - 11 / 8) := hτ_right (p 0) (by linarith)
    have hσeq : σ (p 0) = c_mid * (p 0 - 11 / 8) := hσ_left (p 0) (by linarith)
    have hge : 0 + L_q ≤ τ (p 0) := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c_mid)).mp hηd_le
      rw [hτeq]; dsimp only [L_tot]; nlinarith only [h1, hlo, hcmid0, hLdrop0]
    obtain ⟨hθ1, hα1, hr1⟩ := hq_geLq (τ (p 0)) hge
    have hθ1' : θ_q (τ (p 0)) = Real.pi / 2 := hθ1
    have hα1' : α_q (τ (p 0)) = α_1 := by simpa [α_1, α_q, θ_q] using hα1
    have hr1' : r_q (τ (p 0)) = r_1 + (τ (p 0) - L_q) := by simpa [r_1, r_q, θ_q] using hr1
    have hfq0 : (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0 = α_1 - δ_out * p 1 := by
      change α_q (τ (p 0)) - δ_out * ((1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) = _
      rw [hα1', hθ1', Real.sin_pi_div_two]; ring
    have hfq1 : (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1 = r_1 + L_drop + c_mid * (p 0 - 11 / 8) := by
      change r_q (τ (p 0)) + δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) = _
      rw [hr1', hθ1', Real.cos_pi_div_two, hτeq]; dsimp only [L_tot]; ring
    have hχ₁0 : χ₁ (p 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hpt : (WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0,
        y + δ_out * p 2] : Euc 2) = p_turn + δ_out • WithLp.toLp 2 ![p 1, p 2] := by
      rw [hfq0]; ext i; fin_cases i
      · change -(1 / 4 : ℝ) - L_pre - (α_1 - δ_out * p 1) = (-(1 / 4 : ℝ) - L_pre - α_1) + δ_out * p 1; ring
      · rfl
    ext i; fin_cases i
    · change (Ψ_adj.toEquiv _) 0 = (H₃ (p 0) _) 0; rw [hpt]; simp [H₃, hχ₁0]
    · change (Ψ_adj.toEquiv _) 1 = (H₃ (p 0) _) 1; rw [hpt]; simp [H₃, hχ₁0]
    · change R_base - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1 = R_mid - σ (p 0)
      rw [hfq1, hσeq]; dsimp only [R_mid]; ring
  obtain ⟨hG₁_cd, hG₁_bij, hG₁_inj⟩ :=
    childBAnn_horizShrink3D_regular Ψ_adj (-(1 / 4 : ℝ)) y R_base c_in ρ₀ hcin0 hρ₀_cd hρ₀_pos
  obtain ⟨hG₂_cd, hG₂_bij, hG₂_inj⟩ :=
    childBAnn_turnStrip3D_regular Ψ_adj F_q τ (-(1 / 4 : ℝ) - L_pre) y R_base δ_out 1 hδout0
      one_ne_zero hFq_cd hFq_bij hFq_inj hτ_cd hτ_dpos hτ_mono true
  obtain ⟨hG₃_cd, hG₃_bij, hG₃_inj⟩ :=
    childBAnn_exitStage3_regular Ψ_adj p_turn flipW A hA_cd hA_1 hA_bij
      hδout0 hδ_tay hTay σ hσ_cd hσ_dpos hσ_mono (R_mid := R_mid)
  let η_dom : ℝ := min (1 / 128 : ℝ) (min η_3 ((R_out - 1) / (4 * c_out + 4)))
  have hηdom0 : 0 < η_dom := lt_min (by norm_num) (lt_min hη30 (div_pos (by linarith) (by positivity)))
  let U_3 : Set (Euc 3) := {p : Euc 3 | 1 - η_dom < p 0 ∧ p 0 < 3 / 2 + η_dom ∧ (p 1) ^ 2 + (p 2) ^ 2 < 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.pow 2)) continuous_const))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 :=
    fun p hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hG_eq_1 : ∀ p : Euc 3, p 0 < 9 / 8 → G =ᶠ[𝓝 p] G₁ := fun p hp =>
    Filter.eventually_of_mem ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      continuous_const).mem_nhds hp) fun q hq => by dsimp only [G]; exact ite_eq_left hq.le
  have hG_eq_2 : ∀ p : Euc 3, 1 + 3 / 32 < p 0 → p 0 < 11 / 8 → G =ᶠ[𝓝 p] G₂ := fun p h1 h2 =>
    Filter.eventually_of_mem (((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)).mem_nhds ⟨h1, h2⟩)
      fun q hq => by
        have hq1 : 1 + 3 / 32 < q 0 := hq.1
        have hq2 : q 0 < 11 / 8 := hq.2
        dsimp only [G]; split_ifs with hle1 hle2
        · exact hOv12 q hq1 hle1
        · rfl
        · exfalso; linarith
  have hG_eq_3 : ∀ p : Euc 3, 11 / 8 - η_ov23 < p 0 → G =ᶠ[𝓝 p] G₃ := fun p hp =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hp) fun q hq => by
      have hq' : 11 / 8 - η_ov23 < q 0 := hq
      have hηle : η_ov23 ≤ 1 / 256 := min_le_left _ _
      dsimp only [G]; split_ifs with hle1 hle2
      · exfalso; linarith
      · exact hOv23 q hq' hle2
      · rfl
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := fun p _ => by
    by_cases h1 : p 0 < 9 / 8
    · exact (hG₁_cd.contDiffAt.congr_of_eventuallyEq (hG_eq_1 p h1)).contDiffWithinAt
    · by_cases h2 : p 0 < 11 / 8
      · exact (hG₂_cd.contDiffAt.congr_of_eventuallyEq (hG_eq_2 p (by linarith) h2)).contDiffWithinAt
      · exact (hG₃_cd.contDiffAt.congr_of_eventuallyEq (hG_eq_3 p (by linarith))).contDiffWithinAt
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hp => by
    by_cases h1 : p 0 < 9 / 8
    · rw [(hG_eq_1 p h1).fderiv_eq]; exact hG₁_bij p
    · by_cases h2 : p 0 < 11 / 8
      · rw [(hG_eq_2 p (by linarith) h2).fderiv_eq]
        refine hG₂_bij p ?_
        rw [one_mul]; nlinarith only [hp.2.2, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
      · rw [(hG_eq_3 p (by linarith)).fderiv_eq]; exact hG₃_bij p hp.2.2
  have hfq1_le_G2 : ∀ p : Euc 3, 9 / 8 ≤ p 0 → p 0 ≤ 11 / 8 → ∀ B : ℝ, 0 < B → |p 1| ≤ B →
      (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1 ≤
        if τ (p 0) ≤ L_q then r_1 + B * δ_out else r_1 + L_drop := by
    intro p _ hp2 B hB0 hp1a
    have hτle : τ (p 0) ≤ L_tot := by
      have h1 : τ (11 / 8) = L_tot := by rw [hτ_right (11 / 8) (by linarith)]; ring
      rw [← h1]; exact hτ_mono.monotone hp2
    change r_q (τ (p 0)) + δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) ≤ _
    by_cases ht : τ (p 0) ≤ L_q
    · rw [ite_eq_left ht]
      have hterm : |δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0)))| ≤ B * δ_out := by
        rw [abs_mul, abs_mul, abs_of_pos hδout0, one_mul]
        calc δ_out * |p 1| * |Real.cos (θ_q (τ (p 0)))| ≤ δ_out * B * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp1a hδout0.le) (Real.abs_cos_le_one (θ_q (τ (p 0))))
                (abs_nonneg _) (by positivity)
          _ = B * δ_out := by ring
      linarith [hr_le_1 (τ (p 0)) ht, (abs_le.mp hterm).2]
    · rw [ite_eq_right ht]
      have hge := hq_geLq (τ (p 0)) (by linarith)
      have hθ1 : θ_q (τ (p 0)) = Real.pi / 2 := hge.1
      have hreq : r_q (τ (p 0)) = r_1 + (τ (p 0) - L_q) := by simpa [r_1, r_q, θ_q] using hge.2.2
      rw [hθ1, Real.cos_pi_div_two, mul_zero, add_zero, hreq]; dsimp only [L_tot] at hτle; linarith
  have hG2_ge_Rmid : ∀ p : Euc 3, 9 / 8 ≤ p 0 → p 0 ≤ 11 / 8 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      R_mid ≤ (G₂ p) 2 := fun p hp1 hp2 hw => by
    have hp1a : |p 1| ≤ 1 := by nlinarith only [hw, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
    have h := hfq1_le_G2 p hp1 hp2 1 zero_lt_one hp1a
    change R_mid ≤ R_base - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1
    split_ifs at h <;> (dsimp only [R_mid]; linarith [hδ_Ldrop, hLdrop0])
  have hG3_lt_Rmid : ∀ p : Euc 3, 11 / 8 < p 0 → (G₃ p) 2 < R_mid := fun p hgt => by
    have hσ0 : σ (11 / 8) = 0 := by rw [hσ_left (11 / 8) (by linarith)]; ring
    have hpos : 0 < σ (p 0) := by rw [← hσ0]; exact hσ_mono hgt
    change R_mid - σ (p 0) < R_mid; linarith
  have hG1_gt_Rmid : ∀ p : Euc 3, (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 → R_mid < (G₁ p) 2 := fun p hw => by
    have hp1a : |p 1| ≤ 1 := by nlinarith only [hw, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
    change R_mid < R_base - ρ₀ (p 0) * p 1
    have hprod : ρ₀ (p 0) * p 1 ≤ δ_w :=
      (mul_le_mul_of_nonneg_left (abs_le.mp hp1a).2 (hρ₀_pos _).le).trans (by linarith [hρ₀_le (p 0)])
    linarith [hRmid_lt]
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    have hG1_vs_G2 : ∀ a b : Euc 3, 1 ≤ a 0 → a 0 ≤ 9 / 8 → 9 / 8 < b 0 →
        (b 1) ^ 2 + (b 2) ^ 2 ≤ 1 → G₁ a ≠ G₂ b := fun a b ha1 ha2 hb1 hbw hEq => by
      have hτpos : 0 < τ (b 0) := by
        have h0 : τ (9 / 8) = 0 := by rw [hτ_left (9 / 8) (by linarith)]; ring
        rw [← h0]; exact hτ_mono hb1
      have hbp1 : |(1 : ℝ) * b 1| ≤ 1 := by
        rw [one_mul]; nlinarith only [hbw, sq_abs (b 1), abs_nonneg (b 1), sq_nonneg (b 2)]
      have hfq_pos : 0 < (F_q (WithLp.toLp 2 ![τ (b 0), (1 : ℝ) * b 1])) 0 :=
        hFq_gt0 (τ (b 0)) ((1 : ℝ) * b 1) hτpos hbp1
      have h01 : (WithLp.toLp 2 ![(G₁ a) 0, (G₁ a) 1] : Euc 2) = WithLp.toLp 2 ![(G₂ b) 0, (G₂ b) 1] := by
        rw [hEq]
      have hinv := congrArg (fun v : Euc 2 => (Ψ_adj.toEquiv.symm v) 0) h01
      rw [show (WithLp.toLp 2 ![(G₁ a) 0, (G₁ a) 1] : Euc 2) =
            Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ) - c_in * (a 0 - 1), y + ρ₀ (a 0) * a 2]) by
          ext j; fin_cases j <;> rfl,
        show (WithLp.toLp 2 ![(G₂ b) 0, (G₂ b) 1] : Euc 2) =
            Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre -
              (F_q (WithLp.toLp 2 ![τ (b 0), (1 : ℝ) * b 1])) 0, y + δ_out * b 2]) by
          ext j; fin_cases j <;> rfl,
        Ψ_adj.toEquiv.symm_apply_apply, Ψ_adj.toEquiv.symm_apply_apply] at hinv
      change -(1 / 4 : ℝ) - c_in * (a 0 - 1) =
        -(1 / 4 : ℝ) - L_pre - (F_q (WithLp.toLp 2 ![τ (b 0), (1 : ℝ) * b 1])) 0 at hinv
      dsimp only [c_in] at hinv; nlinarith only [hinv, ha2, hLpre0, hfq_pos]
    intro a ha b hb hEq
    by_cases ha1 : a 0 ≤ 9 / 8
    · by_cases hb1 : b 0 ≤ 9 / 8
      · exact hG₁_inj (by dsimp only [G] at hEq; rwa [ite_eq_left ha1, ite_eq_left hb1] at hEq)
      · by_cases hb2 : b 0 ≤ 11 / 8
        · exact False.elim (hG1_vs_G2 a b ha.1 ha1 (lt_of_not_ge hb1) hb.2.2
            (by dsimp only [G] at hEq; rwa [ite_eq_left ha1, ite_eq_right hb1, ite_eq_left hb2] at hEq))
        · exfalso
          have h1 := hG1_gt_Rmid a ha.2.2
          have h2 := hG3_lt_Rmid b (lt_of_not_ge hb2)
          have hEq' : (G₁ a) 2 = (G₃ b) 2 := by
            have h := congrArg (fun v : Euc 3 => v 2) hEq
            dsimp only [G] at h; rwa [ite_eq_left ha1, ite_eq_right hb1, ite_eq_right hb2] at h
          linarith
    · by_cases ha2 : a 0 ≤ 11 / 8
      · by_cases hb1 : b 0 ≤ 9 / 8
        · exact False.elim (hG1_vs_G2 b a hb.1 hb1 (lt_of_not_ge ha1) ha.2.2
            (by dsimp only [G] at hEq; rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_left hb1] at hEq; exact hEq.symm))
        · by_cases hb2 : b 0 ≤ 11 / 8
          · refine hG₂_inj ?_ ?_
              (by dsimp only [G] at hEq; rwa [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb1, ite_eq_left hb2] at hEq)
            · change |(1 : ℝ) * a 1| ≤ 1; rw [one_mul]; nlinarith only [ha.2.2, sq_abs (a 1), abs_nonneg (a 1), sq_nonneg (a 2)]
            · change |(1 : ℝ) * b 1| ≤ 1; rw [one_mul]; nlinarith only [hb.2.2, sq_abs (b 1), abs_nonneg (b 1), sq_nonneg (b 2)]
          · exfalso
            have h1 := hG2_ge_Rmid a (le_of_not_ge ha1) ha2 ha.2.2
            have h2 := hG3_lt_Rmid b (lt_of_not_ge hb2)
            have hEq' : (G₂ a) 2 = (G₃ b) 2 := by
              have h := congrArg (fun v : Euc 3 => v 2) hEq
              dsimp only [G] at h; rwa [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb1, ite_eq_right hb2] at h
            linarith
      · by_cases hb1 : b 0 ≤ 9 / 8
        · exfalso
          have h1 := hG1_gt_Rmid b hb.2.2
          have h2 := hG3_lt_Rmid a (lt_of_not_ge ha2)
          have hEq' : (G₃ a) 2 = (G₁ b) 2 := by
            have h := congrArg (fun v : Euc 3 => v 2) hEq
            dsimp only [G] at h; rwa [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left hb1] at h
          linarith
        · by_cases hb2 : b 0 ≤ 11 / 8
          · exfalso
            have h1 := hG2_ge_Rmid b (le_of_not_ge hb1) hb2 hb.2.2
            have h2 := hG3_lt_Rmid a (lt_of_not_ge ha2)
            have hEq' : (G₃ a) 2 = (G₂ b) 2 := by
              have h := congrArg (fun v : Euc 3 => v 2) hEq
              dsimp only [G] at h; rwa [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb1, ite_eq_left hb2] at h
            linarith
          · exact hG₃_inj ha.2.2 hb.2.2
              (by dsimp only [G] at hEq; rwa [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb1, ite_eq_right hb2] at hEq)
  have hG_pos : ∀ p ∈ U_3, 0 < (G p) 2 := fun p hp => by
    have hp1a : |p 1| < 3 / 2 := by nlinarith only [hp.2.2, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
    dsimp only [G]; split_ifs with h1 h2
    · change 0 < R_base - ρ₀ (p 0) * p 1
      have hprod : ρ₀ (p 0) * p 1 ≤ (3 / 2) * δ_w := by
        nlinarith only [(abs_le.mp hp1a.le).2, hρ₀_pos (p 0), hρ₀_le (p 0)]
      linarith [hRout1, hRgap]
    · change 0 < R_base - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 1
      have hle := hfq1_le_G2 p (le_of_not_ge h1) h2 (3 / 2) (by norm_num) hp1a.le
      split_ifs at hle <;> (dsimp only [R_mid] at hRmid_gt; linarith [hRout1, hRmid_gt, hδ_Ldrop, hLdrop0])
    · change 0 < R_mid - σ (p 0)
      by_cases hle : p 0 ≤ 3 / 2
      · have hσend : σ (3 / 2) = R_mid - R_out := by rw [hσ_right (3 / 2) (by linarith)]; ring
        have hσle : σ (p 0) ≤ R_mid - R_out := by rw [← hσend]; exact hσ_mono.monotone hle
        linarith [hRout1]
      · have hη_le : η_dom ≤ η_3 := (min_le_right _ _).trans (min_le_left _ _)
        have hη_r : η_dom ≤ (R_out - 1) / (4 * c_out + 4) := (min_le_right _ _).trans (min_le_right _ _)
        have hσeq : σ (p 0) = (R_mid - R_out) + c_out * (p 0 - 3 / 2) := hσ_right (p 0) (by linarith)
        have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c_out + 4)).mp hη_r
        rw [hσeq]; nlinarith only [h1', hp.2.1, hle, hcout0, hRout1]
  refine ⟨p_turn, δ_out, c_out, U_3, G, ?_, rfl, hδout0, le_min hδ_w hδ_ρ, hcout0,
    hU3_open, hU3_sub, hG_cd, hG_bij, hG_inj, hG_pos, ?_, ?_, ?_⟩
  · change |-(1 / 4 : ℝ) - L_pre - α_1 + 1 / 4| ≤ d_exit / 2
    rw [show -(1 / 4 : ℝ) - L_pre - α_1 + 1 / 4 = -(L_pre + α_1) by ring, abs_neg,
      abs_of_nonneg (by linarith [hLpre0, hα1_bd.1])]
    dsimp only [L_pre]; linarith [hα1_bd.2, hLq_d]
  · intro w
    have hχ₀0 : χ₀ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hρ1 : ρ₀ 1 = δ_w := by simp [ρ₀, hχ₀0]
    ext i; fin_cases i
    · change (if (1 : ℝ) ≤ 9 / 8 then G₁ _ else _) 0 = _; rw [ite_eq_left (by norm_num)]; simp [G₁, hρ1]
    · change (if (1 : ℝ) ≤ 9 / 8 then G₁ _ else _) 1 = _; rw [ite_eq_left (by norm_num)]; simp [G₁, hρ1]
    · change (if (1 : ℝ) ≤ 9 / 8 then G₁ _ else _) 2 = _; rw [ite_eq_left (by norm_num)]; simp [G₁, hρ1]
  · intro w
    have hχ₁1 : χ₁ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hχ₂1 : χ₂ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hA0 : A (1 - χ₂ (3 / 2)) = ContinuousLinearMap.id ℝ (Euc 2) := by rw [hχ₂1, sub_self]; exact hA_0 0 le_rfl
    have hσend : σ (3 / 2) = R_mid - R_out := by rw [hσ_right (3 / 2) (by linarith)]; ring
    have hw_eq : (WithLp.toLp 2 ![w.1 0, w.1 1] : Euc 2) = w.1 := by ext i; fin_cases i <;> rfl
    ext i; fin_cases i
    · change (if (3 / 2 : ℝ) ≤ 9 / 8 then _ else if (3 / 2 : ℝ) ≤ 11 / 8 then _ else G₃ _) 0 = _
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; simp [G₃, H₃, hχ₁1, hA0, hw_eq, a_exit]
    · change (if (3 / 2 : ℝ) ≤ 9 / 8 then _ else if (3 / 2 : ℝ) ≤ 11 / 8 then _ else G₃ _) 1 = _
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; simp [G₃, H₃, hχ₁1, hA0, hw_eq, a_exit]
    · change (if (3 / 2 : ℝ) ≤ 9 / 8 then _ else if (3 / 2 : ℝ) ≤ 11 / 8 then _ else G₃ _) 2 = _
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; simp [G₃, hσend]
  · intro p hp1 hp2 hw
    have hp1a : |p 1| ≤ 1 := by nlinarith only [hw, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
    have hp2a : |p 2| ≤ 1 := by nlinarith only [hw, sq_abs (p 2), abs_nonneg (p 2), sq_nonneg (p 1)]
    by_cases h1 : p 0 ≤ 9 / 8
    · have hGp : G p = G₁ p := by dsimp only [G]; exact ite_eq_left h1
      rw [hGp]
      have huv : Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G₁ p) 0, (G₁ p) 1]) =
          WithLp.toLp 2 ![-(1 / 4 : ℝ) - c_in * (p 0 - 1), y + ρ₀ (p 0) * p 2] := by
        rw [show (WithLp.toLp 2 ![(G₁ p) 0, (G₁ p) 1] : Euc 2) = Ψ_adj.toEquiv _ by ext j; fin_cases j <;> rfl,
          Ψ_adj.toEquiv.symm_apply_apply]
      rw [huv]
      have hR1 : R_mid < (G₁ p) 2 := hG1_gt_Rmid p hw
      have hR2 : (G₁ p) 2 ≤ R_base + δ_w := by
        change R_base - ρ₀ (p 0) * p 1 ≤ R_base + δ_w
        have : -δ_w ≤ ρ₀ (p 0) * p 1 := by
          have h := mul_le_mul_of_nonneg_left (abs_le.mp hp1a).1 (hρ₀_pos (p 0)).le
          linarith [hρ₀_le (p 0)]
        linarith
      refine ⟨by change -(1 / 4 : ℝ) - d_exit ≤ -(1 / 4 : ℝ) - c_in * (p 0 - 1); dsimp only [c_in, L_pre]; nlinarith only [h1, hd],
        by change -(1 / 4 : ℝ) - c_in * (p 0 - 1) ≤ -(1 / 4 : ℝ); nlinarith only [hcin0, hp1],
        by change |y + ρ₀ (p 0) * p 2 - y| ≤ δ_w; rw [add_sub_cancel_left, abs_mul, abs_of_pos (hρ₀_pos _)]
           exact (mul_le_of_le_one_right (hρ₀_pos _).le hp2a).trans (hρ₀_le (p 0)),
        by linarith [hRmid_gt], hR2, fun _ => by linarith [hRmid_gt]⟩
    · by_cases h2 : p 0 ≤ 11 / 8
      · have hGp : G p = G₂ p := by dsimp only [G]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hGp]
        have huv : Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G₂ p) 0, (G₂ p) 1]) =
            WithLp.toLp 2 ![-(1 / 4 : ℝ) - L_pre - (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0,
              y + δ_out * p 2] := by
          rw [show (WithLp.toLp 2 ![(G₂ p) 0, (G₂ p) 1] : Euc 2) = Ψ_adj.toEquiv _ by ext j; fin_cases j <;> rfl,
            Ψ_adj.toEquiv.symm_apply_apply]
        rw [huv]
        have hτpos : 0 < τ (p 0) := by
          have h0 : τ (9 / 8) = 0 := by rw [hτ_left (9 / 8) (by linarith)]; ring
          rw [← h0]; exact hτ_mono (lt_of_not_ge h1)
        have hfq0_pos : 0 < (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0 :=
          hFq_gt0 (τ (p 0)) ((1 : ℝ) * p 1) hτpos (by rw [one_mul]; exact hp1a)
        have hfq0_hi : (F_q (WithLp.toLp 2 ![τ (p 0), (1 : ℝ) * p 1])) 0 ≤ α_1 + δ_out := by
          change α_q (τ (p 0)) - δ_out * ((1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) ≤ α_1 + δ_out
          have hterm : |δ_out * ((1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0)))| ≤ δ_out := by
            rw [abs_mul, abs_mul, abs_of_pos hδout0, one_mul]
            calc δ_out * |p 1| * |Real.sin (θ_q (τ (p 0)))| ≤ δ_out * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hp1a hδout0.le) (Real.abs_sin_le_one (θ_q (τ (p 0))))
                    (abs_nonneg _) (by positivity)
              _ = δ_out := by ring
          linarith [hα_le_1 (τ (p 0)), (abs_le.mp hterm).1]
        have hR1 : R_mid ≤ (G₂ p) 2 := hG2_ge_Rmid p (le_of_not_ge h1) h2 hw
        have hR2 : (G₂ p) 2 ≤ R_base + δ_w := by
          change R_base - (r_q (τ (p 0)) + δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0)))) ≤ R_base + δ_w
          have hr_nn : 0 ≤ r_q (τ (p 0)) := by
            dsimp only [r_q]; rw [zero_add]
            exact intervalIntegral.integral_nonneg hτpos.le (fun t _ => hsin_nn t)
          have hterm : |δ_out * ((1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0)))| ≤ δ_out := by
            rw [abs_mul, abs_mul, abs_of_pos hδout0, one_mul]
            calc δ_out * |p 1| * |Real.cos (θ_q (τ (p 0)))| ≤ δ_out * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hp1a hδout0.le) (Real.abs_cos_le_one (θ_q (τ (p 0))))
                    (abs_nonneg _) (by positivity)
              _ = δ_out := by ring
          linarith [hr_nn, (abs_le.mp hterm).1, hδ_w]
        refine ⟨by change -(1 / 4 : ℝ) - d_exit ≤ -(1 / 4 : ℝ) - L_pre - _; dsimp only [L_pre]; linarith [hα1_bd.2, hLq_d, hδ_d],
          by change -(1 / 4 : ℝ) - L_pre - _ ≤ -(1 / 4 : ℝ); linarith [hLpre0, hfq0_pos],
          by change |y + δ_out * p 2 - y| ≤ δ_w; rw [add_sub_cancel_left, abs_mul, abs_of_pos hδout0]
             exact (mul_le_of_le_one_right hδout0.le hp2a).trans hδ_w,
          by linarith [hRmid_gt], hR2, fun _ => by linarith [hRmid_gt]⟩
      · have hGp : G p = G₃ p := by dsimp only [G]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hGp]
        set w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
        have hw1 : ‖w‖ ≤ 1 := by
          have hsq : ‖w‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w, Real.norm_eq_abs, sq_abs]
          nlinarith only [hsq, hw, norm_nonneg w]
        have hpt : (WithLp.toLp 2 ![(G₃ p) 0, (G₃ p) 1] : Euc 2) = H₃ (p 0) w := by ext i; fin_cases i <;> rfl
        have hdist : dist (H₃ (p 0) w) a_exit < r_symm := by
          rw [dist_eq_norm]
          have hsub : H₃ (p 0) w - a_exit =
              (1 - χ₁ (p 0)) • (Ψ_adj.toEquiv (p_turn + δ_out • w) - a_exit) +
                χ₁ (p 0) • (δ_out • A (1 - χ₂ (p 0)) (tgReflY2D flipW w)) := by
            dsimp only [H₃]; rw [smul_add, smul_sub]; module
          rw [hsub]
          have h10 : 0 ≤ χ₁ (p 0) := Real.smoothTransition.nonneg _
          have h11 : χ₁ (p 0) ≤ 1 := Real.smoothTransition.le_one _
          have ht1 : ‖Ψ_adj.toEquiv (p_turn + δ_out • w) - a_exit‖ < r_symm / 2 := by
            have hd' : dist (p_turn + δ_out • w) p_turn < r_ball := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδout0.le]
              nlinarith only [hδout0, hδ_ball, hw1, hrball0]
            simpa [a_exit, dist_eq_norm] using hrball hd'
          have ht2 : ‖δ_out • A (1 - χ₂ (p 0)) (tgReflY2D flipW w)‖ ≤ r_symm / 4 := by
            rw [norm_smul, Real.norm_of_nonneg hδout0.le]
            have h1' : ‖A (1 - χ₂ (p 0)) (tgReflY2D flipW w)‖ ≤ C_A := by
              calc ‖A (1 - χ₂ (p 0)) (tgReflY2D flipW w)‖ ≤ ‖A (1 - χ₂ (p 0))‖ * ‖tgReflY2D flipW w‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ C_A * 1 := by rw [tgReflY2D_norm]; exact mul_le_mul (hA_bd _) hw1 (norm_nonneg w) (by linarith)
                _ = C_A := mul_one C_A
            have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_A)).mp hδ_symm
            calc δ_out * ‖A (1 - χ₂ (p 0)) (tgReflY2D flipW w)‖ ≤ δ_out * C_A :=
                  mul_le_mul_of_nonneg_left h1' hδout0.le
              _ ≤ r_symm / 4 := by linarith
          have htri : ‖(1 - χ₁ (p 0)) • (Ψ_adj.toEquiv (p_turn + δ_out • w) - a_exit) +
                χ₁ (p 0) • (δ_out • A (1 - χ₂ (p 0)) (tgReflY2D flipW w))‖ ≤
              (1 - χ₁ (p 0)) * ‖Ψ_adj.toEquiv (p_turn + δ_out • w) - a_exit‖ +
                χ₁ (p 0) * ‖δ_out • A (1 - χ₂ (p 0)) (tgReflY2D flipW w)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul (1 - χ₁ (p 0)), norm_smul (χ₁ (p 0)), Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg h10]
          nlinarith only [htri, h10, h11, ht1, ht2, hrsymm0]
        have hclose := hrsymm hdist
        rw [show Ψ_adj.toEquiv.symm a_exit = p_turn from Ψ_adj.toEquiv.symm_apply_apply p_turn, dist_eq_norm] at hclose
        have hc0 : |(Ψ_adj.toEquiv.symm (H₃ (p 0) w)) 0 - p_turn 0| < min (d_exit / 4) (min (L_pre / 2) δ_w) :=
          (show |(Ψ_adj.toEquiv.symm (H₃ (p 0) w) - p_turn) 0| ≤ ‖Ψ_adj.toEquiv.symm (H₃ (p 0) w) - p_turn‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans_lt hclose
        have hc1 : |(Ψ_adj.toEquiv.symm (H₃ (p 0) w)) 1 - y| < min (d_exit / 4) (min (L_pre / 2) δ_w) :=
          (show |(Ψ_adj.toEquiv.symm (H₃ (p 0) w) - p_turn) 1| ≤ ‖Ψ_adj.toEquiv.symm (H₃ (p 0) w) - p_turn‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans_lt hclose
        have hσend : σ (3 / 2) = R_mid - R_out := by rw [hσ_right (3 / 2) (by linarith)]; ring
        have hσ0 : σ (11 / 8) = 0 := by rw [hσ_left (11 / 8) (by linarith)]; ring
        have hσ_nn : 0 ≤ σ (p 0) := by rw [← hσ0]; exact hσ_mono.monotone (le_of_not_ge h2)
        have hσ_le : σ (p 0) ≤ R_mid - R_out := by rw [← hσend]; exact hσ_mono.monotone hp2
        have hm1 : min (d_exit / 4) (min (L_pre / 2) δ_w) ≤ d_exit / 4 := min_le_left _ _
        have hm2 : min (d_exit / 4) (min (L_pre / 2) δ_w) ≤ L_pre / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hm3 : min (d_exit / 4) (min (L_pre / 2) δ_w) ≤ δ_w := (min_le_right _ _).trans (min_le_right _ _)
        have hpt0_eq : p_turn 0 = -(1 / 4 : ℝ) - L_pre - α_1 := rfl
        have hLpre_eq : L_pre = d_exit / 4 := rfl
        rw [hpt]
        refine ⟨by linarith [(abs_lt.mp hc0).1, hpt0_eq, hLpre_eq, hm1, hα1_bd.2, hLq_d],
          by linarith [(abs_lt.mp hc0).2, hpt0_eq, hm2, hα1_bd.1, hLpre0],
          by exact hc1.le.trans hm3,
          by change R_out ≤ R_mid - σ (p 0); linarith,
          by change R_mid - σ (p 0) ≤ R_base + δ_w; linarith [hRmid_lt, hδw0],
          fun hlt => by
            have hσlt : σ (p 0) < R_mid - R_out := by rw [← hσend]; exact hσ_mono hlt
            change R_out < R_mid - σ (p 0); linarith⟩

end ExitTurnModel

#print axioms childBAnn_model_exitTurn3D

end Poincare4DModern.Core
