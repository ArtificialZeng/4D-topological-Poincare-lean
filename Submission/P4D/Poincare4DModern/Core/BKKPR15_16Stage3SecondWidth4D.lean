import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CompactCapture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local two-width intersection pairs on a self-intersecting Whitney disc. -/
noncomputable section
open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
namespace Poincare4DModern.Core

/-- If `p₀ ∈ parabLensInt2D` and `r_loc ≤ min ((1 - |p₀ 0|) / 4) ((1 - p₀ 0 ^ 2 - p₀ 1) / 4)`, then
ANY `p : Euc 2` with `whitneyMovedCoreVar δ ε_fun p ∈ Metric.ball (0, p₀ 0, p₀ 1, 0) r_loc` MUST
lie strictly in the moving strip (`|p 0| < ε_fun (p 1)`, `p 1 ^ 2 < 1 + δ`, `|p 1 - p₀ 0| < r_loc`)! -/
lemma whitneyMovedCoreVar_mem_ball_implies_strip
    {δ r_loc : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ} (hε_pos : ∀ s, 0 < ε_fun s)
    {p₀ p : Euc 2} (hp₀ : p₀ ∈ parabLensInt2D)
    (hr_s : r_loc ≤ (1 - |p₀ 0|) / 4) (hr_y : r_loc ≤ (1 - p₀ 0 ^ 2 - p₀ 1) / 4)
    (hmem : whitneyMovedCoreVar δ ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc) :
    |p 0| < ε_fun (p 1) ∧ p 1 ^ 2 < 1 + δ ∧ |p 1 - p₀ 0| < r_loc := by
  have hd : ‖whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]‖ < r_loc := by
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have h1 : |p 1 - p₀ 0| < r_loc := by
    have := (Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) (1 : Fin 4))
    simpa [whitneyMovedCoreVar] using this.trans_lt hd
  have h2 : |whitneyMovedHeightVar δ ε_fun (p 0) (p 1) - p₀ 1| < r_loc := by
    have := (Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) (2 : Fin 4))
    simpa [whitneyMovedCoreVar] using this.trans_lt hd
  have hnot_out : ¬ (ε_fun (p 1) ≤ |p 0| ∨ 1 + δ ≤ p 1 ^ 2) := by
    intro hout
    have hht : whitneyMovedHeightVar δ ε_fun (p 0) (p 1) = 1 - p 1 ^ 2 := by
      have hsh := whitneyShearMove4D_eq_self_of_out hδ hε_pos (z := parabSheetG p) (by simpa [parabSheetG] using hout)
      rw [whitneyShearMove4D_parabSheetG] at hsh
      exact congrArg (fun w : Euc4 => w 2) hsh
    rw [hht] at h2
    have hp1_lt1 : |p 1| < 1 := by
      have htri : |p 1| ≤ |p₀ 0| + |p 1 - p₀ 0| := by
        simpa only [add_sub_cancel] using abs_add_le (p₀ 0) (p 1 - p₀ 0)
      linarith [hp₀.1]
    have hsum_lt2 : |p 1 + p₀ 0| < 2 := (abs_add_le (p 1) (p₀ 0)).trans_lt (by linarith [hp₀.1])
    have hsq_diff : |p 1 ^ 2 - p₀ 0 ^ 2| < 2 * r_loc := by
      rw [show p 1 ^ 2 - p₀ 0 ^ 2 = (p 1 + p₀ 0) * (p 1 - p₀ 0) by ring, abs_mul]
      calc |p 1 + p₀ 0| * |p 1 - p₀ 0| ≤ 2 * |p 1 - p₀ 0| := mul_le_mul_of_nonneg_right hsum_lt2.le (abs_nonneg _)
        _ < 2 * r_loc := by linarith
    have hgap : 1 - p₀ 0 ^ 2 - p₀ 1 = ((1 - p 1 ^ 2) - p₀ 1) + (p 1 ^ 2 - p₀ 0 ^ 2) := by ring
    linarith [(abs_lt.mp h2).2, (abs_lt.mp hsq_diff).2, hgap, hr_y, h1, abs_nonneg (p 1 - p₀ 0)]
  push Not at hnot_out
  exact ⟨hnot_out.1, hnot_out.2, h1⟩

private lemma manifoldTransverseSign4D_congr_nhds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient α' β' x y := by
  have hαx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hαx]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  have h1 : fderiv ℝ (chartAt Euc4 (α' x) ∘ α) x = fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x :=
    (hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  have h2 : fderiv ℝ (chartAt Euc4 (α' x) ∘ β) y = fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y :=
    (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  rw [h1, h2]

/-- Smoothness of the two-width moved core before composing into the
ambient regular chart. -/
private theorem stage3_movedCore_contDiff
    (δ : ℝ) (ε_fun : ℝ → ℝ) (hεcd : ContDiff ℝ ∞ ε_fun)
    (hεpos : ∀ s, 0 < ε_fun s) :
    ContDiff ℝ ∞ (whitneyMovedCoreVar δ ε_fun) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hp0
  · exact hp1
  · exact whitneyMovedHeightVar_contDiff δ hεcd hεpos
  · exact contDiff_const

set_option maxHeartbeats 6000000 in
/-- Resolve the two transverse coincidences on a frozen outer strip into four pairs using a second, narrower strip. -/
theorem stage3_second_width_pairs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {m_dp : ℕ}
    (Ψ_W : Euc4 → M)
    (a_dp b_dp p_b_pos p_b_neg q_a_pos q_a_neg : Fin m_dp → Euc 2)
    (wCore_at_a : Fin m_dp → Euc 2 → M)
    (r_a r_a_y r_loc_b δ_s_b : Fin m_dp → ℝ)
    (r_W2 δ_mv ε_outer δ_s_step d_y_min r_loc0 t_0 s_0 : ℝ)
    (hrW2_pos : 0 < r_W2) (hδmv_pos : 0 < δ_mv) (hεout_pos : 0 < ε_outer)
    (hδstep_pos : 0 < δ_s_step) (hdy_min_pos : 0 < d_y_min)
    (hrloc_le_step : r_loc0 ≤ δ_s_step / 2) (hrloc_le_dy : r_loc0 ≤ d_y_min / 2)
    (hΨW_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W2 parabLens4D))
    (hΨW_bij : ∀ z ∈ Metric.thickening r_W2 parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z))
    (ha_int : ∀ r, a_dp r ∈ parabLensInt2D)
    (hb_int : ∀ r, b_dp r ∈ parabLensInt2D)
    (hdy_a : ∀ r, d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4)
      (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4) (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)))
    (hdy_b : ∀ r, d_y_min ≤ min ((1 - |(b_dp r) 0|) / 4)
      (min ((1 - (b_dp r) 0 ^ 2 - (b_dp r) 1) / 4) (((b_dp r) 1 - ((b_dp r) 0 ^ 2 - 1)) / 4)))
    (hwa_eq_near : ∀ r p, ‖p - a_dp r‖ ≤ d_y_min / 4 →
      wCore_at_a r p = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hra_pos : ∀ r, 0 < r_a r)
    (hra_le : ∀ r, r_a r ≤ min r_loc0 (d_y_min / 4))
    (hba_th : ∀ r, Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) ⊆ Metric.thickening r_W2 parabLens4D)
    (hray_pos : ∀ r, 0 < r_a_y r)
    (hray_le : ∀ r, r_a_y r ≤ min (r_a r / 2) (d_y_min / 8))
    (hrlb_le : ∀ r, r_loc_b r ≤ r_loc0)
    (hδsb_pos : ∀ r, 0 < δ_s_b r)
    (hδsb_le : ∀ r, δ_s_b r ≤ r_loc_b r)
    (hbb_th : ∀ r, Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ⊆ Metric.thickening r_W2 parabLens4D)
    (hp_bp0 : ∀ r, 0 < p_b_pos r 0) (hp_bplt : ∀ r, p_b_pos r 0 < ε_outer)
    (hp_bngt : ∀ r, -ε_outer < p_b_neg r 0) (hp_bn0 : ∀ r, p_b_neg r 0 < 0)
    (hp_bps : ∀ r, |p_b_pos r 1 - (b_dp r) 0| < δ_s_b r)
    (hp_bns : ∀ r, |p_b_neg r 1 - (b_dp r) 0| < δ_s_b r)
    (hp_bp_ball : ∀ r, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r) ∈
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r))
    (hp_bn_ball : ∀ r, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r) ∈
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r))
    (hq_ap_ball : ∀ r, q_a_pos r ∈ Metric.ball (a_dp r) (r_a_y r))
    (hq_an_ball : ∀ r, q_a_neg r ∈ Metric.ball (a_dp r) (r_a_y r))
    (hpb_ne : ∀ r, p_b_pos r ≠ p_b_neg r) (hqa_ne : ∀ r, q_a_pos r ≠ q_a_neg r)
    (hEq_bp : ∀ r, Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r)) = wCore_at_a r (q_a_pos r))
    (hEq_bn : ∀ r, Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r)) = wCore_at_a r (q_a_neg r))
    (hsgn_bp : ∀ r, manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer))
      (wCore_at_a r) (p_b_pos r) (q_a_pos r) ≠ 0)
    (hsgn_bn : ∀ r, manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer))
      (wCore_at_a r) (p_b_neg r) (q_a_neg r) ≠ 0)
    (hb_uniq : ∀ r, ∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) (r_a_y r),
      |p 0| ≤ ε_outer → |p 1 - (b_dp r) 0| ≤ δ_s_b r →
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p ∈
        Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) →
      Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p) = wCore_at_a r y →
      (p = p_b_pos r ∧ y = q_a_pos r) ∨ (p = p_b_neg r ∧ y = q_a_neg r))
    (hqa_int : ∀ r q, q ∈ Metric.ball (a_dp r) (r_a_y r) → q ∈ parabLensInt2D) :
∀ (r : Fin m_dp),
      ∃ (ε_in_r r_yb_p r_yb_n : ℝ),
        0 < ε_in_r ∧ ε_in_r ≤ ε_outer ∧ 0 < r_yb_p ∧ 0 < r_yb_n ∧
        Disjoint (Metric.closedBall (p_b_pos r) r_yb_p) (Metric.closedBall (p_b_neg r) r_yb_n) ∧
        (∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)) ∧
        (∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)) ∧
        (∀ (ε_fun : ℝ → ℝ) (ε_in : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε_in → ε_in ≤ ε_in_r →
          (∀ s, |s - (a_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_in) →
          (∀ s, |s - (b_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer) →
          ∃ (p_pp p_pm q_pp q_pm p_mp p_mm q_mp q_mm : Euc 2),
            |p_pp 0| < ε_in ∧ |p_pp 1 - (a_dp r) 0| < r_a r ∧
            |p_pm 0| < ε_in ∧ |p_pm 1 - (a_dp r) 0| < r_a r ∧
            |p_mp 0| < ε_in ∧ |p_mp 1 - (a_dp r) 0| < r_a r ∧
            |p_mm 0| < ε_in ∧ |p_mm 1 - (a_dp r) 0| < r_a r ∧
            q_pp ∈ Metric.ball (p_b_pos r) r_yb_p ∧ q_pm ∈ Metric.ball (p_b_pos r) r_yb_p ∧
            q_mp ∈ Metric.ball (p_b_neg r) r_yb_n ∧ q_mm ∈ Metric.ball (p_b_neg r) r_yb_n ∧
            p_pp ≠ p_pm ∧ q_pp ≠ q_pm ∧ p_mp ≠ p_mm ∧ q_mp ≠ q_mm ∧
            p_pp ≠ p_mp ∧ p_pp ≠ p_mm ∧ p_pm ≠ p_mp ∧ p_pm ≠ p_mm ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pp) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_pp) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pm) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_pm) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_mp) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_mp) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_mm) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_mm) ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pp q_pp ≠ 0 ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pp q_pp =
              -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pm q_pm ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mp q_mp ≠ 0 ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mp q_mp =
              -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mm q_mm ∧
            (∀ p q : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 → |q 0| ≤ t_0 → |q 1| ≤ s_0 →
              whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2) →
              whitneyMovedCoreVar δ_mv ε_fun q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (δ_s_b r / 2) →
              Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) →
              (p = p_pp ∧ q = q_pp) ∨ (p = p_pm ∧ q = q_pm) ∨ (p = p_mp ∧ q = q_mp) ∨ (p = p_mm ∧ q = q_mm))) := by
    intro r
    let wCore : Euc 2 → M := fun p => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
    have hWout_cd : ContDiff ℝ ∞ (whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) :=
      stage3_movedCore_contDiff δ_mv (fun _ : ℝ => ε_outer) contDiff_const (fun _ => hεout_pos)
    let U_b_open : Set (Euc 2) := {q : Euc 2 | |q 0| < ε_outer ∧ |q 1 - (b_dp r) 0| < δ_s_b r} ∩
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) ⁻¹' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)
    have hUb_open : IsOpen U_b_open :=
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)).inter
        (Metric.isOpen_ball.preimage hWout_cd.continuous)
    have hpbp_Ub : p_b_pos r ∈ U_b_open := ⟨⟨by rw [abs_of_pos (hp_bp0 r)]; exact hp_bplt r, hp_bps r⟩, hp_bp_ball r⟩
    have hpbn_Ub : p_b_neg r ∈ U_b_open := ⟨⟨by rw [abs_of_neg (hp_bn0 r)]; linarith [hp_bngt r], hp_bns r⟩, hp_bn_ball r⟩
    obtain ⟨rc_p, hrcp_pos, hrcp_sub⟩ := Metric.isOpen_iff.mp hUb_open (p_b_pos r) hpbp_Ub
    obtain ⟨rc_n, hrcn_pos, hrcn_sub⟩ := Metric.isOpen_iff.mp hUb_open (p_b_neg r) hpbn_Ub
    let r_sep_b : ℝ := ‖p_b_pos r - p_b_neg r‖ / 4
    have hrsepb_pos : 0 < r_sep_b := by have := norm_sub_pos_iff.mpr (hpb_ne r); positivity
    let r_c_p : ℝ := min (rc_p / 4) (r_sep_b / 2)
    let r_c_n : ℝ := min (rc_n / 4) (r_sep_b / 2)
    have hrcp'_pos : 0 < r_c_p := lt_min (by positivity) (by positivity)
    have hrcn'_pos : 0 < r_c_n := lt_min (by positivity) (by positivity)
    let S_bp : Euc 2 → M := fun q => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r + smoothClamp2DR r_c_p (q - p_b_pos r)))
    let S_bn : Euc 2 → M := fun q => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r + smoothClamp2DR r_c_n (q - p_b_neg r)))
    have hSbp_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S_bp := by
      have h1 : ContDiff ℝ ∞ (fun q : Euc 2 => whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r + smoothClamp2DR r_c_p (q - p_b_pos r))) :=
        hWout_cd.comp (contDiff_const.add ((smoothClamp2DR_contDiff r_c_p).comp (contDiff_id.sub contDiff_const)))
      refine hΨW_sm.comp_contMDiff h1.contMDiff fun q => hbb_th r (hrcp_sub (Metric.mem_ball.mpr ?_)).2
      rw [dist_eq_norm, add_sub_cancel_left]
      have hlt := smoothClamp2DR_norm_lt hrcp'_pos (q - p_b_pos r)
      have hle : r_c_p ≤ rc_p / 4 := min_le_left _ _; linarith
    have hSbn_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S_bn := by
      have h1 : ContDiff ℝ ∞ (fun q : Euc 2 => whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r + smoothClamp2DR r_c_n (q - p_b_neg r))) :=
        hWout_cd.comp (contDiff_const.add ((smoothClamp2DR_contDiff r_c_n).comp (contDiff_id.sub contDiff_const)))
      refine hΨW_sm.comp_contMDiff h1.contMDiff fun q => hbb_th r (hrcn_sub (Metric.mem_ball.mpr ?_)).2
      rw [dist_eq_norm, add_sub_cancel_left]
      have hlt := smoothClamp2DR_norm_lt hrcn'_pos (q - p_b_neg r)
      have hle : r_c_n ≤ rc_n / 4 := min_le_left _ _; linarith
    have hSbp_eq : ∀ q ∈ Metric.closedBall (p_b_pos r) r_c_p, S_bp q = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) := fun q hq => by
      dsimp only [S_bp]; rw [smoothClamp2DR_eq_self hrcp'_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq), add_sub_cancel]
    have hSbn_eq : ∀ q ∈ Metric.closedBall (p_b_neg r) r_c_n, S_bn q = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) := fun q hq => by
      dsimp only [S_bn]; rw [smoothClamp2DR_eq_self hrcn'_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq), add_sub_cancel]
    have hqap_eq : wCore (q_a_pos r) = S_bp (p_b_pos r) := by
      rw [hSbp_eq _ (Metric.mem_closedBall_self hrcp'_pos.le), hEq_bp r]
      have hle : ‖q_a_pos r - a_dp r‖ ≤ d_y_min / 4 :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hq_ap_ball r : ‖q_a_pos r - a_dp r‖ < r_a_y r).le.trans
          ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
      exact (hwa_eq_near r (q_a_pos r) hle).symm
    have hqan_eq : wCore (q_a_neg r) = S_bn (p_b_neg r) := by
      rw [hSbn_eq _ (Metric.mem_closedBall_self hrcn'_pos.le), hEq_bn r]
      have hle : ‖q_a_neg r - a_dp r‖ ≤ d_y_min / 4 :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hq_an_ball r : ‖q_a_neg r - a_dp r‖ < r_a_y r).le.trans
          ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
      exact (hwa_eq_near r (q_a_neg r) hle).symm
    have htr_ap : IsManifoldTransverseAt 4 wCore S_bp (q_a_pos r) (p_b_pos r) := by
      have h1 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq_bp r)).mp (hsgn_bp r) (hEq_bp r)
      intro _
      have hev_a : wCore_at_a r =ᶠ[𝓝 (q_a_pos r)] wCore := by
        have hlt : ‖q_a_pos r - a_dp r‖ < d_y_min / 4 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq_ap_ball r)
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))] with q hq
        exact hwa_eq_near r q (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hev_b : S_bp =ᶠ[𝓝 (p_b_pos r)] (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrcp'_pos))
          fun q hq => hSbp_eq q (Metric.ball_subset_closedBall hq)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_pos r)) ∘ wCore) (q_a_pos r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_pos r)) ∘ S_bp) (p_b_pos r)).toLinearMap = ⊤
      rw [hqap_eq, hSbp_eq _ (Metric.mem_closedBall_self hrcp'_pos.le),
        (hev_b.fun_comp _).fderiv_eq, ← (hev_a.fun_comp _).fderiv_eq, sup_comm]
      exact h1
    have htr_an : IsManifoldTransverseAt 4 wCore S_bn (q_a_neg r) (p_b_neg r) := by
      have h1 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq_bn r)).mp (hsgn_bn r) (hEq_bn r)
      intro _
      have hev_a : wCore_at_a r =ᶠ[𝓝 (q_a_neg r)] wCore := by
        have hlt : ‖q_a_neg r - a_dp r‖ < d_y_min / 4 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq_an_ball r)
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))] with q hq
        exact hwa_eq_near r q (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hev_b : S_bn =ᶠ[𝓝 (p_b_neg r)] (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrcn'_pos))
          fun q hq => hSbn_eq q (Metric.ball_subset_closedBall hq)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_neg r)) ∘ wCore) (q_a_neg r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_neg r)) ∘ S_bn) (p_b_neg r)).toLinearMap = ⊤
      rw [hqan_eq, hSbn_eq _ (Metric.mem_closedBall_self hrcn'_pos.le),
        (hev_b.fun_comp _).fderiv_eq, ← (hev_a.fun_comp _).fderiv_eq, sup_comm]
      exact h1
    have hq_dist_ra : ∀ q ∈ Metric.ball (a_dp r) (r_a_y r), ‖q - a_dp r‖ < r_a r / 2 := fun q hq =>
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq) ((hray_le r).trans (min_le_left _ _))
    let r_qa_sep : ℝ := ‖q_a_pos r - q_a_neg r‖ / 4
    have hrqasep_pos : 0 < r_qa_sep := by have := norm_sub_pos_iff.mpr (hqa_ne r); positivity
    let r_loc_a0 : ℝ := min (r_a r / 4) (min r_qa_sep (δ_s_step / 8))
    have hrla0_pos : 0 < r_loc_a0 := lt_min (div_pos (hra_pos r) (by norm_num)) (lt_min hrqasep_pos (div_pos hδstep_pos (by norm_num)))
    obtain ⟨r_loc_ap, r_yb_p, δ_s_ap, hrlap_pos, hrlap_le, hrybp_pos, hrybp_le, hδsap_pos, hδsap_le,
      _, _, _, hap_pair⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij
        (hqa_int r (q_a_pos r) (hq_ap_ball r)) hSbp_sm hqap_eq htr_ap hrla0_pos hrcp'_pos
    obtain ⟨r_loc_an, r_yb_n, δ_s_an, hrlan_pos, hrlan_le, hrybn_pos, hrybn_le, hδsan_pos, hδsan_le,
      _, _, _, han_pair⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij
        (hqa_int r (q_a_neg r) (hq_an_ball r)) hSbn_sm hqan_eq htr_an hrla0_pos hrcn'_pos
    obtain ⟨ε_ap, hεap_pos, hap_exec⟩ := hap_pair δ_mv hδmv_pos
    obtain ⟨ε_an, hεan_pos, han_exec⟩ := han_pair δ_mv hδmv_pos
    -- Compactness on `closedBall z_{a_dp r} (r_a_y r / 2) × K_b_box`!
    let K_b_box : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r / 2 ∧
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (δ_s_b r / 2)}
    have hKbbox_cpt : IsCompact K_b_box := (isCompact_closedBall (0 : Euc 2) (ε_outer + |(b_dp r) 0| + δ_s_b r + 1)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
          (Metric.isClosed_closedBall.preimage hWout_cd.continuous)))
      (fun q hq => by
        rw [mem_closedBall_zero_iff]
        have h1 : |q 1| ≤ |(b_dp r) 0| + δ_s_b r :=
          (by simpa only [add_sub_cancel] using abs_add_le ((b_dp r) 0) (q 1 - (b_dp r) 0) :
            |q 1| ≤ |(b_dp r) 0| + |q 1 - (b_dp r) 0|).trans (by linarith [hq.2.1, hδsb_pos r])
        have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0' : q 0 ^ 2 ≤ ε_outer ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1, hεout_pos]
        have h1' : q 1 ^ 2 ≤ (|(b_dp r) 0| + δ_s_b r) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), h1, abs_nonneg ((b_dp r) 0), hδsb_pos r]
        nlinarith [norm_nonneg q, hεout_pos, abs_nonneg ((b_dp r) 0), hδsb_pos r])
    have hKbox_in_rb : ∀ q ∈ K_b_box, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈
        Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq =>
      Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (hδsb_pos r)) (hδsb_le r)) hq.2.2
    have hcomp_r : ∃ ε_c > 0,
        ∀ z ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2),
        ∀ q ∈ K_b_box, |z 0| ≤ ε_c → z 3 = 0 →
        Ψ_W z = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) →
        (z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) δ_s_ap ∧ q ∈ Metric.ball (p_b_pos r) r_yb_p) ∨
        (z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) δ_s_an ∧ q ∈ Metric.ball (p_b_neg r) r_yb_n) := by
      let A₀ := Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0] : Euc4) (r_a_y r / 2)
      let U : Set (Euc4 × Euc 2) :=
        (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) δ_s_ap ×ˢ Metric.ball (p_b_pos r) r_yb_p) ∪
        (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) δ_s_an ×ˢ Metric.ball (p_b_neg r) r_yb_n)
      have hU : IsOpen U := (Metric.isOpen_ball.prod Metric.isOpen_ball).union (Metric.isOpen_ball.prod Metric.isOpen_ball)
      have hA₀ : A₀ ⊆ Metric.thickening r_W2 parabLens4D := by
        refine (Metric.closedBall_subset_ball ?_).trans (hba_th r)
        have h1 : r_a_y r ≤ r_a r / 2 := (hray_le r).trans (min_le_left _ _)
        linarith [hray_pos r]
      have hcontG : ContinuousOn (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) K_b_box :=
        hΨW_sm.continuousOn.comp hWout_cd.continuous.continuousOn (fun q hq => hbb_th r (hKbox_in_rb q hq))
      refine stage3_compact_capture (A := A₀) (B := K_b_box) (f := Ψ_W)
        (g := Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer))
        (φ := fun z => z 0) (ψ := fun z => z 3) (U := U)
        (isCompact_closedBall _ _) hKbbox_cpt (hΨW_sm.continuousOn.mono hA₀) hcontG
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousOn
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.continuousOn hU ?_
      intro zstar hzs_cl qstar hqs_box hzs0 hzs3 hEq_star
      change Ψ_W zstar = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) qstar) at hEq_star
      let ystar : Euc 2 := WithLp.toLp 2 ![zstar 1, zstar 2]
      have hzs_eq : zstar = WithLp.toLp 2 ![(0 : ℝ), ystar 0, ystar 1, 0] := by
        ext k; fin_cases k <;> simp [ystar, hzs0, hzs3]
      have hy_cl : ystar ∈ Metric.closedBall (a_dp r) (r_a_y r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖ystar - a_dp r‖ ^ 2 = ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
          simp [ystar, hzs0, hzs3, Real.norm_eq_abs, sq_abs]
        have hnorm_eq : ‖ystar - a_dp r‖ = ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ := by
          nlinarith [norm_nonneg (ystar - a_dp r), norm_nonneg (zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]), hsq]
        have hle : ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ ≤ r_a_y r / 2 := by
          simpa [A₀, Metric.mem_closedBall, dist_eq_norm] using hzs_cl
        linarith [hray_pos r]
      have hwa_ystar : wCore_at_a r ystar = Ψ_W zstar := by
        have hle : ‖ystar - a_dp r‖ ≤ d_y_min / 4 :=
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cl : ‖ystar - a_dp r‖ ≤ r_a_y r).trans
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        rw [hwa_eq_near r ystar hle, hzs_eq]
      rcases hb_uniq r qstar ystar hy_cl hqs_box.1 (hqs_box.2.1.trans (half_le_self (hδsb_pos r).le))
          (hKbox_in_rb qstar hqs_box) (hEq_star.symm.trans hwa_ystar.symm) with ⟨hqs_p, hys_p⟩ | ⟨hqs_n, hys_n⟩
      · have hzs_p : zstar = WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] := by rw [← hys_p]; exact hzs_eq
        exact Or.inl ⟨hzs_p ▸ Metric.mem_ball_self hδsap_pos, hqs_p ▸ Metric.mem_ball_self hrybp_pos⟩
      · have hzs_n : zstar = WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0] := by rw [← hys_n]; exact hzs_eq
        exact Or.inr ⟨hzs_n ▸ Metric.mem_ball_self hδsan_pos, hqs_n ▸ Metric.mem_ball_self hrybn_pos⟩
    obtain ⟨ε_c, hεc_pos, hcomp_prop⟩ := hcomp_r
    let ε_in_r : ℝ := min ε_outer (min ε_ap (min ε_an ε_c))
    have hεinr_pos : 0 < ε_in_r := lt_min hεout_pos (lt_min hεap_pos (lt_min hεan_pos hεc_pos))
    have hdisj_b : Disjoint (Metric.closedBall (p_b_pos r) r_yb_p) (Metric.closedBall (p_b_neg r) r_yb_n) := by
      rw [Set.disjoint_left]; intro q hq1 hq2
      have hd1 : ‖q - p_b_pos r‖ ≤ r_sep_b / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1 : ‖q - p_b_pos r‖ ≤ r_yb_p).trans
          (hrybp_le.trans (min_le_right _ _))
      have hd2 : ‖q - p_b_neg r‖ ≤ r_sep_b / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq2 : ‖q - p_b_neg r‖ ≤ r_yb_n).trans
          (hrybn_le.trans (min_le_right _ _))
      have htri : ‖p_b_pos r - p_b_neg r‖ ≤ ‖q - p_b_pos r‖ + ‖q - p_b_neg r‖ := by
        calc ‖p_b_pos r - p_b_neg r‖ = ‖(q - p_b_neg r) - (q - p_b_pos r)‖ := by congr 1; abel
          _ ≤ ‖q - p_b_neg r‖ + ‖q - p_b_pos r‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      dsimp [r_sep_b] at hd1 hd2; linarith [norm_sub_pos_iff.mpr (hpb_ne r)]
    have hbp_prop : ∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq => by
      have hq_rc : q ∈ Metric.ball (p_b_pos r) rc_p :=
        Metric.closedBall_subset_ball (lt_of_le_of_lt (hrybp_le.trans (min_le_left _ _)) (by linarith)) hq
      have hu := hrcp_sub hq_rc
      exact ⟨hu.1.1.le, hu.1.2.le, hu.2⟩
    have hbn_prop : ∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq => by
      have hq_rc : q ∈ Metric.ball (p_b_neg r) rc_n :=
        Metric.closedBall_subset_ball (lt_of_le_of_lt (hrybn_le.trans (min_le_left _ _)) (by linarith)) hq
      have hu := hrcn_sub hq_rc
      exact ⟨hu.1.1.le, hu.1.2.le, hu.2⟩
    refine ⟨ε_in_r, r_yb_p, r_yb_n, hεinr_pos, min_le_left _ _, hrybp_pos, hrybn_pos, hdisj_b, hbp_prop, hbn_prop, ?_⟩
    intro ε_fun ε_in hεf_cd hεf_pos hεin_pos hεin_le hεf_a hεf_b
    have hqa_s_dist : ∀ q ∈ Metric.ball (a_dp r) (r_a_y r), |q 0 - (a_dp r) 0| < r_a r / 2 := fun q hq =>
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (0 : Fin 2))).trans_lt (hq_dist_ra q hq)
    have hra_le_step : r_a r ≤ δ_s_step / 2 := (hra_le r).trans ((min_le_left _ _).trans hrloc_le_step)
    have hεf_ap : ∀ s, |s - (q_a_pos r) 0| ≤ δ_s_ap → ε_fun s = ε_in := fun s hs => by
      refine hεf_a s ?_
      have h1 := hqa_s_dist (q_a_pos r) (hq_ap_ball r)
      have h2 : δ_s_ap ≤ δ_s_step / 8 := hδsap_le.trans (hrlap_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htri : |s - (a_dp r) 0| ≤ |s - (q_a_pos r) 0| + |(q_a_pos r) 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - (q_a_pos r) 0) ((q_a_pos r) 0 - (a_dp r) 0)
      linarith
    have hεf_an : ∀ s, |s - (q_a_neg r) 0| ≤ δ_s_an → ε_fun s = ε_in := fun s hs => by
      refine hεf_a s ?_
      have h1 := hqa_s_dist (q_a_neg r) (hq_an_ball r)
      have h2 : δ_s_an ≤ δ_s_step / 8 := hδsan_le.trans (hrlan_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htri : |s - (a_dp r) 0| ≤ |s - (q_a_neg r) 0| + |(q_a_neg r) 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - (q_a_neg r) 0) ((q_a_neg r) 0 - (a_dp r) 0)
      linarith
    obtain ⟨p_pp, p_pm, q_pp, q_pm, hpp0, hpp_lt, hpm_gt, hpm0, hpp_s, hpm_s, hpp_b, hpm_b, hqpp_b, hqpm_b,
      hp_pne, hq_pne, hEq_pp, hEq_pm, hsgn_pp, hsgn_popp, huniq_ap⟩ :=
      hap_exec ε_fun ε_in hεf_cd hεf_pos hεin_pos (hεin_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hεf_ap
    obtain ⟨p_mp, p_mm, q_mp, q_mm, hmp0, hmp_lt, hmm_gt, hmm0, hmp_s, hmm_s, hmp_b, hmm_b, hqmp_b, hqmm_b,
      hp_mne, hq_mne, hEq_mp, hEq_mm, hsgn_mp, hsgn_mopp, huniq_an⟩ :=
      han_exec ε_fun ε_in hεf_cd hεf_pos hεin_pos (hεin_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hεf_an
    -- On `ball (p_b_± r) r_yb_±`, `Σ_b± =ᶠ Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun`!
    have hδsb_le_step : δ_s_b r ≤ δ_s_step / 2 :=
      (hδsb_le r).trans ((hrlb_le r).trans hrloc_le_step)
    have hSbp_eq_f : ∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p,
        S_bp q = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) := fun q hq => by
      rw [hSbp_eq q (Metric.closedBall_subset_closedBall hrybp_le hq)]
      congr 1; ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar]
      rw [hεf_b (q 1) ((hbp_prop q hq).2.1.trans hδsb_le_step)]
      simp
    have hSbn_eq_f : ∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n,
        S_bn q = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) := fun q hq => by
      rw [hSbn_eq q (Metric.closedBall_subset_closedBall hrybn_le hq)]
      congr 1; ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar]
      rw [hεf_b (q 1) ((hbn_prop q hq).2.1.trans hδsb_le_step)]
      simp
    have hSbp_ev : ∀ q ∈ Metric.ball (p_b_pos r) r_yb_p, S_bp =ᶠ[𝓝 q] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun q hq =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun x hx => hSbp_eq_f x (Metric.ball_subset_closedBall hx)
    have hSbn_ev : ∀ q ∈ Metric.ball (p_b_neg r) r_yb_n, S_bn =ᶠ[𝓝 q] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun q hq =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun x hx => hSbn_eq_f x (Metric.ball_subset_closedBall hx)
    have hne_cross : ∀ p₁ p₂ : Euc 2,
        whitneyMovedCoreVar δ_mv ε_fun p₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) r_loc_ap →
        whitneyMovedCoreVar δ_mv ε_fun p₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) r_loc_an →
        p₁ ≠ p₂ := fun p₁ p₂ h1 h2 hEq => by
      subst hEq
      have hd1 : dist (whitneyMovedCoreVar δ_mv ε_fun p₁) (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) < r_qa_sep :=
        lt_of_lt_of_le (Metric.mem_ball.mp h1) (hrlap_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hd2 : dist (whitneyMovedCoreVar δ_mv ε_fun p₁) (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) < r_qa_sep :=
        lt_of_lt_of_le (Metric.mem_ball.mp h2) (hrlan_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have htri := dist_triangle_left (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0])
        (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) (whitneyMovedCoreVar δ_mv ε_fun p₁)
      have hdeq : dist (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4)
          (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) = ‖q_a_pos r - q_a_neg r‖ := by
        rw [dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4) -
            WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]‖ ^ 2 = ‖q_a_pos r - q_a_neg r‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4) -
          WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]), norm_nonneg (q_a_pos r - q_a_neg r), hsq]
      rw [hdeq] at htri; dsimp [r_qa_sep] at hd1 hd2; linarith [norm_sub_pos_iff.mpr (hqa_ne r)]
    have hs_in_ra : ∀ (p q : Euc 2) (δs : ℝ), q ∈ Metric.ball (a_dp r) (r_a_y r) →
        δs ≤ r_a r / 4 → |p 1 - q 0| < δs → |p 1 - (a_dp r) 0| < r_a r := fun p q δs hq hδ hps => by
      have h1 := hqa_s_dist q hq
      have htri : |p 1 - (a_dp r) 0| ≤ |p 1 - q 0| + |q 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (p 1 - q 0) (q 0 - (a_dp r) 0)
      linarith [hra_pos r]
    refine ⟨p_pp, p_pm, q_pp, q_pm, p_mp, p_mm, q_mp, q_mm,
      by rw [abs_of_pos hpp0]; exact hpp_lt, hs_in_ra p_pp (q_a_pos r) δ_s_ap (hq_ap_ball r) (hδsap_le.trans (hrlap_le.trans (min_le_left _ _))) hpp_s,
      by rw [abs_of_neg hpm0]; linarith, hs_in_ra p_pm (q_a_pos r) δ_s_ap (hq_ap_ball r) (hδsap_le.trans (hrlap_le.trans (min_le_left _ _))) hpm_s,
      by rw [abs_of_pos hmp0]; exact hmp_lt, hs_in_ra p_mp (q_a_neg r) δ_s_an (hq_an_ball r) (hδsan_le.trans (hrlan_le.trans (min_le_left _ _))) hmp_s,
      by rw [abs_of_neg hmm0]; linarith, hs_in_ra p_mm (q_a_neg r) δ_s_an (hq_an_ball r) (hδsan_le.trans (hrlan_le.trans (min_le_left _ _))) hmm_s,
      hqpp_b, hqpm_b, hqmp_b, hqmm_b, hp_pne, hq_pne, hp_mne, hq_mne,
      hne_cross p_pp p_mp hpp_b hmp_b, hne_cross p_pp p_mm hpp_b hmm_b,
      hne_cross p_pm p_mp hpm_b hmp_b, hne_cross p_pm p_mm hpm_b hmm_b,
      hEq_pp.trans (hSbp_eq_f q_pp (Metric.ball_subset_closedBall hqpp_b)),
      hEq_pm.trans (hSbp_eq_f q_pm (Metric.ball_subset_closedBall hqpm_b)),
      hEq_mp.trans (hSbn_eq_f q_mp (Metric.ball_subset_closedBall hqmp_b)),
      hEq_mm.trans (hSbn_eq_f q_mm (Metric.ball_subset_closedBall hqmm_b)),
      by rwa [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pp hqpp_b)],
      by rw [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pp hqpp_b),
             ← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pm hqpm_b)]; exact hsgn_popp,
      by rwa [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mp hqmp_b)],
      by rw [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mp hqmp_b),
             ← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mm hqmm_b)]; exact hsgn_mopp,
      ?_⟩
    -- Uniqueness on `(ball z_{a_dp r} (r_a_y r / 2), ball z_{b_dp r} (δ_s_b r / 2))`!
    intro p q _ _ _ _ hp_ba hq_bb hEq_pq
    have hstrip_p := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεf_pos (ha_int r)
      (by have h1 := (hray_le r).trans (min_le_right _ _); have h2 := (hdy_a r).trans (min_le_left _ _); linarith [hdy_min_pos])
      (by have h1 := (hray_le r).trans (min_le_right _ _); have h2 := (hdy_a r).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
      hp_ba
    have hstrip_q := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεf_pos (hb_int r)
      (by have h1 := (hδsb_le r).trans ((hrlb_le r).trans hrloc_le_dy); have h2 := (hdy_b r).trans (min_le_left _ _); linarith [hdy_min_pos])
      (by have h1 := (hδsb_le r).trans ((hrlb_le r).trans hrloc_le_dy); have h2 := (hdy_b r).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
      hq_bb
    have hp_s_le : |p 1 - (a_dp r) 0| ≤ δ_s_step / 2 :=
      hstrip_p.2.2.le.trans (by have := (hray_le r).trans (min_le_left _ _); linarith [hra_le_step, hray_pos r])
    have hq_s_le : |q 1 - (b_dp r) 0| ≤ δ_s_step / 2 :=
      hstrip_q.2.2.le.trans (by linarith [hδsb_le_step, hδsb_pos r])
    have hp0_lt : |p 0| < ε_in := by
      have h := hstrip_p.1
      rwa [hεf_a (p 1) hp_s_le] at h
    have hq0_lt : |q 0| < ε_outer := by
      have h := hstrip_q.1
      rwa [hεf_b (q 1) hq_s_le] at h
    have hwq_eq : whitneyMovedCoreVar δ_mv ε_fun q = whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q := by
      ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar, hεf_b (q 1) hq_s_le]
    have hq_Kbox : q ∈ K_b_box := ⟨hq0_lt.le, hstrip_q.2.2.le, hwq_eq ▸ Metric.ball_subset_closedBall hq_bb⟩
    have hwp_0_le : |(whitneyMovedCoreVar δ_mv ε_fun p) 0| ≤ ε_c := by
      change |p 0| ≤ ε_c
      exact hp0_lt.le.trans (hεin_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rcases hcomp_prop (whitneyMovedCoreVar δ_mv ε_fun p) (Metric.ball_subset_closedBall hp_ba) q hq_Kbox
        hwp_0_le rfl (by rw [← hwq_eq]; exact hEq_pq) with ⟨hp_box, hq_box⟩ | ⟨hp_box, hq_box⟩
    · have hp_s_ap : |p 1 - (q_a_pos r) 0| ≤ δ_s_ap := by
        have hd := Metric.mem_ball.mp hp_box; rw [dist_eq_norm] at hd
        have h1 := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (whitneyMovedCoreVar δ_mv ε_fun p - WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) (1 : Fin 4))
        exact (by simpa [whitneyMovedCoreVar] using h1.trans_lt hd : |p 1 - (q_a_pos r) 0| < δ_s_ap).le
      rcases huniq_ap p q (Metric.ball_subset_closedBall hq_box) hp0_lt.le hp_s_ap
          (Metric.ball_subset_ball hδsap_le hp_box) (hEq_pq.trans (hSbp_eq_f q (Metric.ball_subset_closedBall hq_box)).symm) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hp_s_an : |p 1 - (q_a_neg r) 0| ≤ δ_s_an := by
        have hd := Metric.mem_ball.mp hp_box; rw [dist_eq_norm] at hd
        have h1 := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (whitneyMovedCoreVar δ_mv ε_fun p - WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) (1 : Fin 4))
        exact (by simpa [whitneyMovedCoreVar] using h1.trans_lt hd : |p 1 - (q_a_neg r) 0| < δ_s_an).le
      rcases huniq_an p q (Metric.ball_subset_closedBall hq_box) hp0_lt.le hp_s_an
          (Metric.ball_subset_ball hδsan_le hp_box) (hEq_pq.trans (hSbn_eq_f q (Metric.ball_subset_closedBall hq_box)).symm) with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))

#print axioms stage3_second_width_pairs
end Poincare4DModern.Core
