import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A1_TaylorAndSpeed4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01A2: 3D Framing-Turn + Base-Strip Model
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A2_BaseTurn3D`)

Resolves the endpoint framing gap (`Cdx25B_27_EndpointFramingGap4D`) at the Euclidean 3D tube level:
`childBAnn_model_framingBridge3D` constructs a smooth, `fderiv`-bijective, globally injective 3D
tube connecting the fixed-radius vertical arrival frame `(x_hit + ρ_punc • tgReflY2D flipW w, R_top)`
on `[1, 1 + 1/128]` to the variable-radius horizontal base strip
`(Ψ_adj(-1/4 - c_end * (s - 3/2), y + δ_w * w₁), R_base - δ_w * w₀)` on `[3/2 - η_end, 3/2]`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FramingBridgeModel3D

set_option maxHeartbeats 1200000 in
/-- **Complete 3D Euclidean Framing-Turn + Base-Strip Model (`childBAnn_model_framingBridge3D`)**:
Connects `(x_hit + ρ_punc • tgReflY2D flipW w, R_top)` at `s = 1` smoothly, injectively, and
regularly to `(Ψ_adj (-1/4, y + δ_w * w₁), R_base - δ_w * w₀)` at `s = 3/2`, with exact linear
collar tails at both endpoints (`[1, 1 + 1/128]` and `[3/2 - η_end, 3/2]`). -/
theorem childBAnn_model_framingBridge3D
    (Ψ : SmoothEucDiffeo 2) (y : ℝ) {d ρ_punc R_base R_top ε_band : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ_punc) (hε : 0 < ε_band)
    (hRlo : 1 < R_base - ε_band) (hRhi : R_base + 2 * ε_band < R_top)
    (flipW : Bool) :
    let x_hit := Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (δ_w c_in c_end η_end : ℝ) (U_3 : Set (Euc 3)) (G : Euc 3 → Euc 3),
      0 < δ_w ∧ δ_w ≤ min (d / 4) (ε_band / 4) ∧ 0 < c_in ∧ 0 < c_end ∧
      0 < η_end ∧ η_end < 1 / 16 ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) =
        Ψ.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y]) = x_hit ∧
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])).comp
        (tgReflY2D flipW)).toLinearMap ∧
      IsOpen U_3 ∧
      {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 ∧
      ContDiffOn ℝ ∞ G U_3 ∧
      (∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p)) ∧
      Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ∧
      (∀ p ∈ U_3, 0 < (G p) 2) ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 1 + 1 / 128 → ∀ w : ClosedD2,
        G (WithLp.toLp 2 ![s, w.1 0, w.1 1]) =
          WithLp.toLp 2 ![(x_hit + ρ_punc • tgReflY2D flipW w.1) 0,
                          (x_hit + ρ_punc • tgReflY2D flipW w.1) 1,
                          R_top - c_in * (s - 1)]) ∧
      (∀ s : ℝ, 3 / 2 - η_end ≤ s → s ≤ 3 / 2 → ∀ w : ClosedD2,
        G (WithLp.toLp 2 ![s, w.1 0, w.1 1]) =
          WithLp.toLp 2 ![(Ψ_adj.toEquiv (WithLp.toLp 2
                            ![-(1 / 4 : ℝ) - c_end * (s - 3 / 2), y + δ_w * w.1 1])) 0,
                          (Ψ_adj.toEquiv (WithLp.toLp 2
                            ![-(1 / 4 : ℝ) - c_end * (s - 3 / 2), y + δ_w * w.1 1])) 1,
                          R_base - δ_w * w.1 0]) ∧
      (∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 9 / 8 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
        (WithLp.toLp 2 ![(G p) 0, (G p) 1] : Euc 2) ∈ Metric.closedBall x_hit ρ_punc ∧
        R_base + 2 * δ_w < (G p) 2 ∧ (G p) 2 ≤ R_top) ∧
      (∀ p : Euc 3, 9 / 8 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
        (WithLp.toLp 2 ![(G p) 0, (G p) 1] : Euc 2) ∈
          Ψ.toEquiv '' {v : Euc 2 | |v 0| ≤ 1 / 4 + d ∧ |v 1 - y| ≤ d} ∧
        R_base - ε_band ≤ (G p) 2 ∧ (G p) 2 ≤ R_base + ε_band ∧
        (p 0 < 3 / 2 → -(1 / 4 : ℝ) <
          (Ψ_adj.toEquiv.symm (WithLp.toLp 2 ![(G p) 0, (G p) 1])) 0)) := by
  intro x_hit
  obtain ⟨Ψ_adj, hΨa, hΨb, hΨbox, hdet_pos⟩ := childBAnn_orient_strip_diffeo Ψ y flipW
  let p_hit : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), y]
  let DΨ : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ Ψ_adj.toEquiv p_hit
  let M : Euc 2 →L[ℝ] Euc 2 := DΨ.comp (tgReflY2D flipW)
  obtain ⟨A, C_A, hCA1, hA_cd, hA_0, hA_1, hA_bij, hA_bd⟩ := childBAnn_exists_gl2_pos_path M hdet_pos
  obtain ⟨δ_tay, hδtay0, hTay⟩ := childBAnn_taylor_homotopy_regular Ψ_adj p_hit
  obtain ⟨r_ball, hrball0, hrball⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_toFun.continuous.continuousAt (ρ_punc / 2) (half_pos hρ)
  let L_q : ℝ := min (ε_band / 2) (min (d / 4) (min (1 / 8 : ℝ) (r_ball / 4)))
  have hLq0 : 0 < L_q :=
    lt_min (half_pos hε) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hLq_ε : L_q ≤ ε_band / 2 := min_le_left _ _
  have hLq_8 : L_q ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - 0) / L_q)
  let α_q : ℝ → ℝ := fun t => (0 : ℝ) + ∫ s in (0 : ℝ)..t, Real.cos (θ_q s)
  let r_q : ℝ → ℝ := fun t => (0 : ℝ) + ∫ s in (0 : ℝ)..t, Real.sin (θ_q s)
  obtain ⟨M_q, hMq0, hθq_cd, _, _, _, _, _, _, hq_le0, hq_geLq, hαq_end, hrq_end, hq_tube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hLq0
  have hα1_bd : 0 ≤ α_q L_q ∧ α_q L_q ≤ L_q := by simpa [α_q, θ_q] using hαq_end
  have hr1_bd : 0 ≤ r_q L_q ∧ r_q L_q ≤ L_q := by simpa [r_q, θ_q] using hrq_end
  let α_1 : ℝ := α_q L_q
  let r_1 : ℝ := r_q L_q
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
  have hα1_pos : 0 < α_1 := by
    have hcont : Continuous (fun s => Real.cos (θ_q s)) := Real.continuous_cos.comp hθq_cd.continuous
    have h0pos : 0 < Real.cos (θ_q 0) := by
      dsimp only [θ_q]
      rw [sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, Real.cos_zero]; norm_num
    dsimp only [α_1, α_q]; rw [zero_add]
    exact intervalIntegral.integral_pos hLq0 hcont.continuousOn
      (fun s _ => hcos_nn s) ⟨0, Set.left_mem_Icc.mpr hLq0.le, h0pos⟩
  let R_turn : ℝ := R_base + α_1
  have hRturn_hi : R_turn < R_top := by dsimp only [R_turn, α_1]; linarith [hα1_bd.2]
  have hRturn_ge : R_base ≤ R_turn := by dsimp only [R_turn, α_1]; linarith [hα1_bd.1]
  let c₁ : ℝ := 8 * (R_top - R_turn)
  have hc₁0 : 0 < c₁ := by dsimp only [c₁]; linarith
  let L_tot : ℝ := L_q + (1 / 2 - r_1)
  have hLtot0 : 0 < L_tot := by dsimp only [L_tot, r_1]; linarith [hr1_bd.2]
  obtain ⟨η_s, c_end, τ, hηs0, h4ηs, hcend0, hτ_cd, hτ_dpos, hτ_mono, hτ_left, hτ_right⟩ :=
    childBAnn_speedReparam (a := 9 / 8) (b := 3 / 2) (by norm_num) hc₁0 hLtot0
  let ρ_mid : ℝ := min ρ_punc (ρ_punc / (2 * C_A))
  have hρmid0 : 0 < ρ_mid := lt_min hρ (by positivity)
  have hρmid_le : ρ_mid * C_A ≤ ρ_punc / 2 := by
    have h1 : ρ_mid ≤ ρ_punc / (2 * C_A) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_A)).mp h1
    linarith
  let δ_w : ℝ := min (1 / (4 * M_q)) (min δ_tay (min (d / 4) (min (ε_band / 4)
    (min ρ_mid (min (r_ball / 4) (min (1 / 16 : ℝ) (α_1 / 4)))))))
  have hδw0 : 0 < δ_w := lt_min (by positivity) (lt_min hδtay0 (lt_min (by positivity)
    (lt_min (by positivity) (lt_min hρmid0 (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))))))
  have hδw_Mq : δ_w ≤ 1 / (4 * M_q) := min_le_left _ _
  have hδw_tay : δ_w ≤ δ_tay := (min_le_right _ _).trans (min_le_left _ _)
  have hδw_d : δ_w ≤ d / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδw_ε : δ_w ≤ ε_band / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδw_ρmid : δ_w ≤ ρ_mid :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδw_rball : δ_w ≤ r_ball / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδw_16 : δ_w ≤ 1 / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδw_α1 : δ_w ≤ α_1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨hFq_cd, hFq_bij, hFq_inj, hFq_gt0⟩ := hq_tube hδw0 hδw_Mq
  let χ₁ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - (1 + 1 / 128)))
  let χ₂ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - (33 / 32 + 1 / 128)))
  let χ₃ (s : ℝ) : ℝ := Real.smoothTransition (64 * (s - (34 / 32 + 1 / 128)))
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let ρ_s (s : ℝ) : ℝ := (1 - χ₁ s) * ρ_punc + χ₁ s * ((1 - χ₂ s) * ρ_mid + χ₂ s * δ_w)
  have hρs_cd : ContDiff ℝ ∞ ρ_s :=
    ((contDiff_const.sub hχ₁_cd).mul contDiff_const).add
      (hχ₁_cd.mul (((contDiff_const.sub hχ₂_cd).mul contDiff_const).add (hχ₂_cd.mul contDiff_const)))
  have hρs_pos : ∀ s, 0 < ρ_s s := fun s => by
    have hcvx : ∀ {t a b : ℝ}, 0 ≤ t → t ≤ 1 → 0 < a → 0 < b → 0 < (1 - t) * a + t * b :=
      fun {t a b} ht0 ht1 ha hb => by
        by_cases h0 : t = 0
        · subst h0; linarith
        · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0); nlinarith
    have hm : 0 < (1 - χ₂ s) * ρ_mid + χ₂ s * δ_w :=
      hcvx (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hρmid0 hδw0
    exact hcvx (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hρ hm
  let H₁ (s : ℝ) (w : Euc 2) : Euc 2 :=
    (1 - χ₃ s) • (x_hit + ρ_s s • (A (χ₂ s) (tgReflY2D flipW w))) +
      χ₃ s • Ψ_adj.toEquiv (p_hit + δ_w • w)
  let r₁ (s : ℝ) : ℝ := R_turn - c₁ * (s - 9 / 8)
  let G₁ (p : Euc 3) : Euc 3 :=
    let w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
    WithLp.toLp 2 ![(H₁ (p 0) w) 0, (H₁ (p 0) w) 1, r₁ (p 0)]
  let F_q : Euc 2 → Euc 2 := fun q =>
    WithLp.toLp 2 ![α_q (q 0) - δ_w * (q 1) * Real.sin (θ_q (q 0)),
                    r_q (q 0) + δ_w * (q 1) * Real.cos (θ_q (q 0))]
  let G₂₃ (p : Euc 3) : Euc 3 :=
    let fq := F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])
    let pt := Ψ_adj.toEquiv (WithLp.toLp 2 ![1 / 4 - fq 1, y + δ_w * p 2])
    WithLp.toLp 2 ![pt 0, pt 1, R_turn - fq 0]
  let G (p : Euc 3) : Euc 3 := if p 0 ≤ 9 / 8 then G₁ p else G₂₃ p
  have hOverlap : ∀ p : Euc 3, 35 / 32 < p 0 → p 0 ≤ 9 / 8 → G₁ p = G₂₃ p := fun p hlo hhi => by
    have hχ₃1 : χ₃ (p 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hτ_eq : τ (p 0) = c₁ * (p 0 - 9 / 8) := hτ_left (p 0) (by linarith)
    obtain ⟨hθ0, hα0, hr0⟩ := hq_le0 (τ (p 0)) (by rw [hτ_eq]; nlinarith)
    have hθ0' : θ_q (τ (p 0)) = 0 := hθ0
    have hα0' : α_q (τ (p 0)) = τ (p 0) := by simpa [α_q, θ_q] using hα0
    have hr0' : r_q (τ (p 0)) = 0 := by simpa [r_q, θ_q] using hr0
    have hfq0 : (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0 = c₁ * (p 0 - 9 / 8) := by
      change α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) = _
      rw [hα0', hθ0', Real.sin_zero, hτ_eq]; ring
    have hfq1 : (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1 = -(δ_w * p 1) := by
      change r_q (τ (p 0)) + δ_w * ((-1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) = _
      rw [hr0', hθ0', Real.cos_zero]; ring
    have hpt_eq : (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1,
        y + δ_w * p 2] : Euc 2) = p_hit + δ_w • WithLp.toLp 2 ![p 1, p 2] := by
      rw [hfq1]; ext i; fin_cases i
      · change 1 / 4 - -(δ_w * p 1) = 1 / 4 + δ_w * p 1; ring
      · rfl
    ext i; fin_cases i
    · change (H₁ (p 0) _) 0 = (Ψ_adj.toEquiv _) 0
      rw [hpt_eq]; simp [H₁, hχ₃1]
    · change (H₁ (p 0) _) 1 = (Ψ_adj.toEquiv _) 1
      rw [hpt_eq]; simp [H₁, hχ₃1]
    · change R_turn - c₁ * (p 0 - 9 / 8) =
        R_turn - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0
      rw [hfq0]
  have hG₁_cd : ContDiff ℝ ∞ G₁ := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hw : ContDiff ℝ ∞ (fun p : Euc 3 => (WithLp.toLp 2 ![p 1, p 2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
        exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hA_app : ContDiff ℝ ∞ (fun p : Euc 3 =>
        A (χ₂ (p 0)) (tgReflY2D flipW (WithLp.toLp 2 ![p 1, p 2]))) :=
      (hA_cd.comp (hχ₂_cd.comp hp0)).clm_apply ((tgReflY2D flipW).contDiff.comp hw)
    have hH₁_cd : ContDiff ℝ ∞ (fun p : Euc 3 => H₁ (p 0) (WithLp.toLp 2 ![p 1, p 2])) :=
      ((contDiff_const.sub (hχ₃_cd.comp hp0)).smul
        (contDiff_const.add ((hρs_cd.comp hp0).smul hA_app))).add
        ((hχ₃_cd.comp hp0).smul
          (Ψ_adj.contDiff_toFun.comp (contDiff_const.add (hw.const_smul δ_w))))
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hH₁_cd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hH₁_cd
    · exact contDiff_const.sub (contDiff_const.mul (hp0.sub contDiff_const))
  obtain ⟨hG₂₃_cd, hG₂₃_bij, hG₂₃_inj⟩ :=
    childBAnn_turnStrip3D_regular Ψ_adj F_q τ (1 / 4) y R_turn δ_w (-1) hδw0
      (by norm_num) hFq_cd hFq_bij hFq_inj hτ_cd hτ_dpos hτ_mono false
  have hRb1 : 0 < R_base - 1 := by linarith [hRlo, hε]
  let η_dom : ℝ := min (1 / 128 : ℝ) (min (η_s / 2) ((R_base - 1) / (4 * c_end + 4 * c₁ + 4)))
  have hηdom0 : 0 < η_dom := lt_min (by norm_num) (lt_min (half_pos hηs0) (div_pos hRb1 (by positivity)))
  let U_3 : Set (Euc 3) :=
    {p : Euc 3 | 1 - η_dom < p 0 ∧ p 0 < 3 / 2 + η_dom ∧ (p 1) ^ 2 + (p 2) ^ 2 < 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.pow 2)) continuous_const))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 :=
    fun p hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hG_eq_G1_nhds : ∀ p : Euc 3, p 0 < 9 / 8 → G =ᶠ[𝓝 p] G₁ := fun p hp =>
    Filter.eventually_of_mem ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      continuous_const).mem_nhds hp) fun q hq => by dsimp only [G]; exact ite_eq_left hq.le
  have hG_eq_G23_nhds : ∀ p : Euc 3, 35 / 32 < p 0 → G =ᶠ[𝓝 p] G₂₃ := fun p hp =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hp) fun q hq => by
      dsimp only [G]; split_ifs with hle; exact hOverlap q hq hle; rfl
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := fun p _ => by
    by_cases hp : p 0 < 9 / 8
    · exact (hG₁_cd.contDiffAt.congr_of_eventuallyEq (hG_eq_G1_nhds p hp)).contDiffWithinAt
    · exact (hG₂₃_cd.contDiffAt.congr_of_eventuallyEq (hG_eq_G23_nhds p (by linarith))).contDiffWithinAt
  have hH₁_slice : ∀ s : ℝ, s ≤ 9 / 8 →
      (∀ w : Euc 2, ‖w‖ < 3 / 2 → Function.Bijective (fderiv ℝ (H₁ s) w)) ∧
      Set.InjOn (H₁ s) ClosedD2 := fun s _ => by
    by_cases h3 : s ≤ 34 / 32 + 1 / 128
    · have hχ₃0 : χ₃ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hH_eq : H₁ s = fun w => x_hit + (ρ_s s • (A (χ₂ s)).comp (tgReflY2D flipW)) w := by
        funext w; simp [H₁, hχ₃0]
      have hL_bij : Function.Bijective (ρ_s s • (A (χ₂ s)).comp (tgReflY2D flipW)) := by
        have hR := Function.bijective_iff_has_inverse.mpr
          ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
        have hS : Function.Bijective (fun v : Euc 2 => ρ_s s • v) :=
          Function.bijective_iff_has_inverse.mpr ⟨fun v => (ρ_s s)⁻¹ • v,
            fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ (hρs_pos s).ne', one_smul],
            fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ (hρs_pos s).ne', one_smul]⟩
        exact hS.comp ((hA_bij (χ₂ s)).comp hR)
      refine ⟨fun w _ => ?_, fun w₁ _ w₂ _ hEq => ?_⟩
      · rw [hH_eq, ((ρ_s s • (A (χ₂ s)).comp (tgReflY2D flipW)).hasFDerivAt.const_add x_hit).fderiv]
        exact hL_bij
      · rw [hH_eq] at hEq; exact hL_bij.1 (add_left_cancel hEq)
    · have hχ₁1 : χ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hχ₂1 : χ₂ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hρ_eq : ρ_s s = δ_w := by simp [ρ_s, hχ₁1, hχ₂1]
      have hA_eq : ∀ w : Euc 2, A (χ₂ s) (tgReflY2D flipW w) = DΨ w := fun w => by
        rw [hA_1 _ hχ₂1.ge]; change DΨ (tgReflY2D flipW (tgReflY2D flipW w)) = DΨ w
        rw [tgReflY2D_invol]
      have hH_eq : H₁ s = fun w =>
          (1 - χ₃ s) • (x_hit + δ_w • DΨ w) + χ₃ s • Ψ_adj.toEquiv (p_hit + δ_w • w) := by
        funext w; simp [H₁, hρ_eq, hA_eq]
      obtain ⟨_, htbij, htinj⟩ :=
        hTay hδw0 hδw_tay (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      rw [hΨb] at htbij htinj
      rw [hH_eq]; exact ⟨htbij, htinj⟩
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hp => by
    by_cases hlt : p 0 < 9 / 8
    · rw [(hG_eq_G1_nhds p hlt).fderiv_eq]
      have hwnorm : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ < 3 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [hp.2.2, norm_nonneg (WithLp.toLp 2 ![p 1, p 2] : Euc 2)]
      have hr1_d : HasDerivAt r₁ (-c₁) (p 0) :=
        (((hasDerivAt_id (p 0)).sub_const (9 / 8 : ℝ)).const_mul c₁).const_sub R_turn |>.congr_deriv
          (by ring)
      have hH_diff : DifferentiableAt ℝ (H₁ (p 0)) (WithLp.toLp 2 ![p 1, p 2]) := by
        have hH_cd : ContDiff ℝ ∞ (H₁ (p 0)) :=
          ((contDiff_const.add (((A (χ₂ (p 0))).contDiff.comp
            (tgReflY2D flipW).contDiff).const_smul (ρ_s (p 0)))).const_smul (1 - χ₃ (p 0))).add
            ((Ψ_adj.contDiff_toFun.comp
              (contDiff_const.add (contDiff_id.const_smul δ_w))).const_smul (χ₃ (p 0)))
        exact hH_cd.differentiable (by simp) _
      exact childBAnn_verticalDrop3D_bij (hG₁_cd.differentiable (by simp) p) hr1_d
        (neg_ne_zero.mpr hc₁0.ne') hH_diff ((hH₁_slice (p 0) hlt.le).1 _ hwnorm)
    · rw [(hG_eq_G23_nhds p (by linarith)).fderiv_eq]
      refine hG₂₃_bij p ?_
      rw [neg_one_mul, abs_neg]
      nlinarith [hp.2.2, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
  have hG_r_lt : ∀ p : Euc 3, 9 / 8 < p 0 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 → (G p) 2 < R_turn :=
    fun p hgt hw => by
      have hτpos : 0 < τ (p 0) := by
        have h0 : τ (9 / 8) = 0 := by rw [hτ_left (9 / 8) (by linarith)]; ring
        rw [← h0]; exact hτ_mono hgt
      have hp1 : |(-1 : ℝ) * p 1| ≤ 1 := by
        rw [neg_one_mul, abs_neg]; nlinarith [sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
      change (if p 0 ≤ 9 / 8 then G₁ p else G₂₃ p) 2 < R_turn
      rw [ite_eq_right (not_le_of_gt hgt)]
      change R_turn - (α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0)))) < R_turn
      have hpos : 0 < α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) :=
        hFq_gt0 (τ (p 0)) ((-1 : ℝ) * p 1) hτpos hp1
      linarith
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro a ha b hb hEq
    by_cases ha1 : a 0 ≤ 9 / 8
    · by_cases hb1 : b 0 ≤ 9 / 8
      · have hEq' : G₁ a = G₁ b := by simpa [G, ha1, hb1] using hEq
        have hr_eq : r₁ (a 0) = r₁ (b 0) := by
          simpa [G₁] using congrArg (fun v : Euc 3 => v 2) hEq'
        have hs_eq : a 0 = b 0 := by dsimp only [r₁] at hr_eq; nlinarith
        have hmemD2 : ∀ v : Euc 3, (v 1) ^ 2 + (v 2) ^ 2 ≤ 1 →
            (WithLp.toLp 2 ![v 1, v 2] : Euc 2) ∈ ClosedD2 := fun v hv => by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![v 1, v 2] : Euc 2)‖ ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith only [hsq, hv, norm_nonneg (WithLp.toLp 2 ![v 1, v 2] : Euc 2)]
        have hHeq : H₁ (a 0) (WithLp.toLp 2 ![a 1, a 2]) = H₁ (a 0) (WithLp.toLp 2 ![b 1, b 2]) := by
          ext i; fin_cases i
          · simpa [G₁, hs_eq] using congrArg (fun v : Euc 3 => v 0) hEq'
          · simpa [G₁, hs_eq] using congrArg (fun v : Euc 3 => v 1) hEq'
        have hw_eq := (hH₁_slice (a 0) ha1).2 (hmemD2 a ha.2.2) (hmemD2 b hb.2.2) hHeq
        ext i; fin_cases i
        · exact hs_eq
        · simpa using congrArg (fun v : Euc 2 => v 0) hw_eq
        · simpa using congrArg (fun v : Euc 2 => v 1) hw_eq
      · exfalso
        have hlt := hG_r_lt b (lt_of_not_ge hb1) hb.2.2
        have hge : R_turn ≤ (G a) 2 := by
          change R_turn ≤ (if a 0 ≤ 9 / 8 then G₁ a else G₂₃ a) 2
          rw [ite_eq_left ha1]; change R_turn ≤ R_turn - c₁ * (a 0 - 9 / 8); nlinarith only [hc₁0, ha1]
        rw [hEq] at hge; linarith
    · by_cases hb1 : b 0 ≤ 9 / 8
      · exfalso
        have hlt := hG_r_lt a (lt_of_not_ge ha1) ha.2.2
        have hge : R_turn ≤ (G b) 2 := by
          change R_turn ≤ (if b 0 ≤ 9 / 8 then G₁ b else G₂₃ b) 2
          rw [ite_eq_left hb1]; change R_turn ≤ R_turn - c₁ * (b 0 - 9 / 8); nlinarith only [hc₁0, hb1]
        rw [← hEq] at hge; linarith
      · have hEq' : G₂₃ a = G₂₃ b := by simpa [G, ha1, hb1] using hEq
        refine hG₂₃_inj ?_ ?_ hEq'
        · change |(-1 : ℝ) * a 1| ≤ 1; rw [neg_one_mul, abs_neg]
          nlinarith [ha.2.2, sq_abs (a 1), abs_nonneg (a 1), sq_nonneg (a 2)]
        · change |(-1 : ℝ) * b 1| ≤ 1; rw [neg_one_mul, abs_neg]
          nlinarith [hb.2.2, sq_abs (b 1), abs_nonneg (b 1), sq_nonneg (b 2)]
  have hG_pos : ∀ p ∈ U_3, 0 < (G p) 2 := fun p hp => by
    dsimp only [G]; split_ifs with hle
    · change 0 < R_turn - c₁ * (p 0 - 9 / 8); nlinarith only [hle, hc₁0, hRlo, hε, hRturn_ge]
    · change 0 < R_turn - (α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))))
      have hα_le : α_q (τ (p 0)) ≤ α_1 := hα_le_1 (τ (p 0))
      have hp1 : |p 1| < 3 / 2 := by nlinarith only [hp.2.2, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
      have hprod : |δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0)))| ≤ (3 / 2) * δ_w := by
        rw [abs_mul, abs_mul, abs_of_pos hδw0, neg_one_mul, abs_neg]
        have h1 : δ_w * |p 1| ≤ δ_w * (3 / 2) := mul_le_mul_of_nonneg_left hp1.le hδw0.le
        have h2 := mul_le_mul h1 (Real.abs_sin_le_one (θ_q (τ (p 0)))) (abs_nonneg _) (by positivity)
        linarith
      dsimp only [R_turn]; linarith [(abs_le.mp hprod).1, hRlo, hδw_ε]
  let η_end : ℝ := min (1 / 32 : ℝ) (min η_s ((1 / 2 - r_1) / (2 * c_end)))
  have hηend0 : 0 < η_end :=
    lt_min (by norm_num) (lt_min hηs0 (div_pos (by dsimp only [r_1]; linarith [hr1_bd.2]) (by positivity)))
  have hηend_lt : η_end < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨Ψ_adj, δ_w, c₁, c_end, η_end, U_3, G, hδw0, le_min hδw_d hδw_ε, hc₁0, hcend0,
    hηend0, hηend_lt, hΨa, hΨb, hdet_pos, hU3_open, hU3_sub, hG_cd, hG_bij, hG_inj, hG_pos,
    ?_, ?_, ?_, ?_⟩
  · intro s _ hs2 w
    have hχ₁0 : χ₁ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hχ₂0 : χ₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hχ₃0 : χ₃ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hρs : ρ_s s = ρ_punc := by simp [ρ_s, hχ₁0]
    have hA0 : A (χ₂ s) = ContinuousLinearMap.id ℝ (Euc 2) := by rw [hχ₂0]; exact hA_0 0 le_rfl
    have hw_eq : (WithLp.toLp 2 ![w.1 0, w.1 1] : Euc 2) = w.1 := by ext i; fin_cases i <;> rfl
    ext i; fin_cases i
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 0 = _
      rw [ite_eq_left (by linarith)]; simp [G₁, H₁, hχ₃0, hρs, hA0, hw_eq]
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 1 = _
      rw [ite_eq_left (by linarith)]; simp [G₁, H₁, hχ₃0, hρs, hA0, hw_eq]
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 2 = _
      rw [ite_eq_left (by linarith)]; simp [G₁, r₁, c₁]; ring
  · intro s hs1 hs2 w
    have hη_s_le : η_end ≤ η_s := (min_le_right _ _).trans (min_le_left _ _)
    have hη_r_le : η_end ≤ (1 / 2 - r_1) / (2 * c_end) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hτs : τ s = L_tot + c_end * (s - 3 / 2) := hτ_right s (by linarith)
    have hge : 0 + L_q ≤ τ s := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c_end)).mp hη_r_le
      rw [hτs]; dsimp only [L_tot, r_1] at h1 ⊢; nlinarith only [h1, hs1, hcend0, hr1_bd.2, hLq_8]
    obtain ⟨hθ1, hα1, hr1⟩ := hq_geLq (τ s) hge
    have hθ1' : θ_q (τ s) = Real.pi / 2 := hθ1
    have hα1' : α_q (τ s) = α_1 := by simpa [α_1, α_q, θ_q] using hα1
    have hr1' : r_q (τ s) = r_1 + (τ s - L_q) := by simpa [r_1, r_q, θ_q] using hr1
    have hfq0 : (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 0 = α_1 + δ_w * w.1 0 := by
      change α_q (τ s) - δ_w * ((-1 : ℝ) * w.1 0) * Real.sin (θ_q (τ s)) = _
      rw [hα1', hθ1', Real.sin_pi_div_two]; ring
    have hfq1 : (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 1 = 1 / 2 + c_end * (s - 3 / 2) := by
      change r_q (τ s) + δ_w * ((-1 : ℝ) * w.1 0) * Real.cos (θ_q (τ s)) = _
      rw [hr1', hθ1', Real.cos_pi_div_two, hτs]; dsimp only [L_tot]; ring
    have hgt : ¬ s ≤ 9 / 8 := by linarith
    have hpt_eq : (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 1,
        y + δ_w * w.1 1] : Euc 2) =
        WithLp.toLp 2 ![-(1 / 4 : ℝ) - c_end * (s - 3 / 2), y + δ_w * w.1 1] := by
      rw [hfq1]; ext j; fin_cases j <;> (simp; try ring)
    ext i; fin_cases i
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 0 = _
      rw [ite_eq_right hgt]
      change (Ψ_adj.toEquiv (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 1,
        y + δ_w * w.1 1])) 0 = _
      rw [hpt_eq]; rfl
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 1 = _
      rw [ite_eq_right hgt]
      change (Ψ_adj.toEquiv (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 1,
        y + δ_w * w.1 1])) 1 = _
      rw [hpt_eq]; rfl
    · change (if s ≤ 9 / 8 then G₁ _ else G₂₃ _) 2 = _
      rw [ite_eq_right hgt]
      change R_turn - (F_q (WithLp.toLp 2 ![τ s, (-1 : ℝ) * w.1 0])) 0 = R_base - δ_w * w.1 0
      rw [hfq0]; dsimp only [R_turn]; ring
  · intro p hp1 hp2 hw
    have hw1 : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, hw, norm_nonneg (WithLp.toLp 2 ![p 1, p 2] : Euc 2)]
    have hGp : G p = G₁ p := by dsimp only [G]; exact ite_eq_left hp2
    rw [hGp]; refine ⟨?_, ?_, ?_⟩
    · have hpt : (WithLp.toLp 2 ![(G₁ p) 0, (G₁ p) 1] : Euc 2) =
          H₁ (p 0) (WithLp.toLp 2 ![p 1, p 2]) := by ext i; fin_cases i <;> rfl
      rw [hpt, Metric.mem_closedBall, dist_eq_norm]
      set w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
      have hterm1 : ‖ρ_s (p 0) • A (χ₂ (p 0)) (tgReflY2D flipW w)‖ ≤ ρ_punc := by
        by_cases h1 : p 0 ≤ 33 / 32 + 1 / 128
        · have hχ₂0 : χ₂ (p 0) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hχ₂0, hA_0 0 le_rfl, ContinuousLinearMap.id_apply, norm_smul,
            Real.norm_of_nonneg (hρs_pos _).le, tgReflY2D_norm]
          have hρle : ρ_s (p 0) ≤ ρ_punc := by
            dsimp only [ρ_s]; rw [hχ₂0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
            have h0' : 0 ≤ χ₁ (p 0) := Real.smoothTransition.nonneg _
            have h1' : χ₁ (p 0) ≤ 1 := Real.smoothTransition.le_one _
            have h2' : ρ_mid ≤ ρ_punc := min_le_left _ _
            nlinarith only [h0', h1', h2']
          exact (mul_le_mul_of_nonneg_left hw1 (hρs_pos _).le).trans (by linarith)
        · have hχ₁1 : χ₁ (p 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
          have hρle : ρ_s (p 0) ≤ ρ_mid := by
            dsimp only [ρ_s]; rw [hχ₁1]; simp only [sub_self, zero_mul, one_mul, zero_add]
            have h0' : 0 ≤ χ₂ (p 0) := Real.smoothTransition.nonneg _
            have h1' : χ₂ (p 0) ≤ 1 := Real.smoothTransition.le_one _
            nlinarith only [h0', h1', hδw_ρmid]
          rw [norm_smul, Real.norm_of_nonneg (hρs_pos _).le]
          calc ρ_s (p 0) * ‖A (χ₂ (p 0)) (tgReflY2D flipW w)‖
              ≤ ρ_mid * (C_A * 1) := by
                refine mul_le_mul hρle ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
                  (norm_nonneg _) hρmid0.le
                rw [tgReflY2D_norm]
                exact mul_le_mul (hA_bd _) hw1 (norm_nonneg w) (by linarith)
            _ ≤ ρ_punc := by linarith
      have hterm2 : ‖Ψ_adj.toEquiv (p_hit + δ_w • w) - x_hit‖ ≤ ρ_punc := by
        have hd : dist (p_hit + δ_w • w) p_hit < r_ball := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδw0.le]
          nlinarith only [hδw0, hδw_rball, hw1, hrball0]
        have := hrball hd; rw [hΨb, dist_eq_norm] at this; linarith
      have hsub : H₁ (p 0) w - x_hit =
          (1 - χ₃ (p 0)) • (ρ_s (p 0) • A (χ₂ (p 0)) (tgReflY2D flipW w)) +
            χ₃ (p 0) • (Ψ_adj.toEquiv (p_hit + δ_w • w) - x_hit) := by
        dsimp only [H₁]; rw [smul_add, smul_sub]; module
      rw [hsub]
      have h30 : 0 ≤ χ₃ (p 0) := Real.smoothTransition.nonneg _
      have h31 : χ₃ (p 0) ≤ 1 := Real.smoothTransition.le_one _
      calc ‖(1 - χ₃ (p 0)) • (ρ_s (p 0) • A (χ₂ (p 0)) (tgReflY2D flipW w)) +
              χ₃ (p 0) • (Ψ_adj.toEquiv (p_hit + δ_w • w) - x_hit)‖
          ≤ (1 - χ₃ (p 0)) * ‖ρ_s (p 0) • A (χ₂ (p 0)) (tgReflY2D flipW w)‖ +
              χ₃ (p 0) * ‖Ψ_adj.toEquiv (p_hit + δ_w • w) - x_hit‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul (1 - χ₃ (p 0)), norm_smul (χ₃ (p 0)), Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg h30]
        _ ≤ (1 - χ₃ (p 0)) * ρ_punc + χ₃ (p 0) * ρ_punc :=
            add_le_add (mul_le_mul_of_nonneg_left hterm1 (by linarith))
              (mul_le_mul_of_nonneg_left hterm2 h30)
        _ = ρ_punc := by ring
    · change R_base + 2 * δ_w < R_turn - c₁ * (p 0 - 9 / 8)
      dsimp only [R_turn]; nlinarith only [hα1_pos, hδw_α1, hc₁0, hp2]
    · change R_turn - c₁ * (p 0 - 9 / 8) ≤ R_top; dsimp only [c₁]; nlinarith only [hp1, hRturn_hi]
  · intro p hp1 hp2 hw
    have hGp : G p = G₂₃ p := by
      dsimp only [G]; split_ifs with hle; exact hOverlap p (by linarith) hle; rfl
    rw [hGp]
    have hp1a : |p 1| ≤ 1 := by nlinarith only [hw, sq_abs (p 1), abs_nonneg (p 1), sq_nonneg (p 2)]
    have hp2a : |p 2| ≤ 1 := by nlinarith only [hw, sq_abs (p 2), abs_nonneg (p 2), sq_nonneg (p 1)]
    have hτ_nn : 0 ≤ τ (p 0) := by
      have h0 : τ (9 / 8) = 0 := by rw [hτ_left (9 / 8) (by linarith)]; ring
      rw [← h0]; exact hτ_mono.monotone hp1
    have hτ_le : τ (p 0) ≤ L_tot := by
      have h1 : τ (3 / 2) = L_tot := by rw [hτ_right (3 / 2) (by linarith)]; ring
      rw [← h1]; exact hτ_mono.monotone hp2
    have hfq0_bd : -δ_w ≤ (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0 ∧
        (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0 ≤ α_1 + δ_w := by
      have hα_nn : 0 ≤ α_q (τ (p 0)) := by
        dsimp only [α_q]; rw [zero_add]
        exact intervalIntegral.integral_nonneg hτ_nn (fun t _ => hcos_nn t)
      have hterm : |δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0)))| ≤ δ_w := by
        rw [abs_mul, abs_mul, abs_of_pos hδw0, neg_one_mul, abs_neg]
        calc δ_w * |p 1| * |Real.sin (θ_q (τ (p 0)))| ≤ δ_w * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp1a hδw0.le) (Real.abs_sin_le_one (θ_q (τ (p 0))))
                (abs_nonneg _) (by positivity)
          _ = δ_w := by ring
      change -δ_w ≤ α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) ∧
        α_q (τ (p 0)) - δ_w * ((-1 : ℝ) * p 1) * Real.sin (θ_q (τ (p 0))) ≤ α_1 + δ_w
      exact ⟨by linarith [(abs_le.mp hterm).2, hα_nn], by linarith [(abs_le.mp hterm).1, hα_le_1 (τ (p 0))]⟩
    have hterm_cos : |δ_w * ((-1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0)))| ≤ δ_w := by
      rw [abs_mul, abs_mul, abs_of_pos hδw0, neg_one_mul, abs_neg]
      calc δ_w * |p 1| * |Real.cos (θ_q (τ (p 0)))| ≤ δ_w * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1a hδw0.le) (Real.abs_cos_le_one (θ_q (τ (p 0))))
              (abs_nonneg _) (by positivity)
        _ = δ_w := by ring
    have hr_le_Lq : τ (p 0) ≤ L_q → r_q (τ (p 0)) ≤ L_q := fun ht => by
      have hcont : Continuous (fun s => Real.sin (θ_q s)) := Real.continuous_sin.comp hθq_cd.continuous
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable 0 (τ (p 0))) (hcont.intervalIntegrable (τ (p 0)) L_q)
      have hnn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht (fun t _ => hsin_nn t)
      dsimp only [r_q] at hsp ⊢; linarith [hr1_bd.2]
    have hfq1_bd : -δ_w ≤ (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1 ∧
        (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1 ≤ 1 / 2 + δ_w := by
      have hr_bd : 0 ≤ r_q (τ (p 0)) ∧ r_q (τ (p 0)) ≤ 1 / 2 := by
        refine ⟨by dsimp only [r_q]; rw [zero_add]; exact intervalIntegral.integral_nonneg hτ_nn (fun t _ => hsin_nn t), ?_⟩
        by_cases ht : τ (p 0) ≤ L_q
        · linarith [hr_le_Lq ht, hLq_8]
        · have hge := (hq_geLq (τ (p 0)) (by linarith)).2.2
          have hreq : r_q (τ (p 0)) = r_1 + (τ (p 0) - L_q) := by simpa [r_1, r_q, θ_q] using hge
          dsimp only [L_tot] at hτ_le; linarith
      change -δ_w ≤ r_q (τ (p 0)) + δ_w * ((-1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) ∧
        r_q (τ (p 0)) + δ_w * ((-1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))) ≤ 1 / 2 + δ_w
      exact ⟨by linarith [(abs_le.mp hterm_cos).1], by linarith [(abs_le.mp hterm_cos).2]⟩
    have hpt : (WithLp.toLp 2 ![(G₂₃ p) 0, (G₂₃ p) 1] : Euc 2) =
        Ψ_adj.toEquiv (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1,
          y + δ_w * p 2]) := by ext i; fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpt]
      obtain ⟨v', hv0, hv1, heq⟩ := hΨbox d
        (WithLp.toLp 2 ![1 / 4 - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 1, y + δ_w * p 2])
        (by change |1 / 4 - _| ≤ 1 / 4 + d; rw [abs_le]; constructor <;> linarith [hfq1_bd.1, hfq1_bd.2])
        (by change |y + δ_w * p 2 - y| ≤ d; rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
            exact (mul_le_of_le_one_right hδw0.le hp2a).trans (by linarith))
      exact ⟨v', ⟨hv0, hv1⟩, heq.symm⟩
    · change R_base - ε_band ≤ R_turn - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0
      dsimp only [R_turn]; linarith [hfq0_bd.2]
    · change R_turn - (F_q (WithLp.toLp 2 ![τ (p 0), (-1 : ℝ) * p 1])) 0 ≤ R_base + ε_band
      dsimp only [R_turn, α_1]; linarith [hfq0_bd.1, hα1_bd.2]
    · intro hlt
      rw [hpt, Ψ_adj.toEquiv.symm_apply_apply]
      change -(1 / 4 : ℝ) < 1 / 4 - (r_q (τ (p 0)) + δ_w * ((-1 : ℝ) * p 1) * Real.cos (θ_q (τ (p 0))))
      by_cases ht : τ (p 0) ≤ L_q
      · linarith [hr_le_Lq ht, hLq_8, hδw_16, (abs_le.mp hterm_cos).2]
      · have hge := hq_geLq (τ (p 0)) (by linarith)
        have hθ1 : θ_q (τ (p 0)) = Real.pi / 2 := hge.1
        have hreq : r_q (τ (p 0)) = r_1 + (τ (p 0) - L_q) := by simpa [r_1, r_q, θ_q] using hge.2.2
        have hτlt : τ (p 0) < L_tot := by
          have h1 : τ (3 / 2) = L_tot := by rw [hτ_right (3 / 2) (by linarith)]; ring
          rw [← h1]; exact hτ_mono hlt
        rw [hθ1, Real.cos_pi_div_two, mul_zero, add_zero, hreq]; dsimp only [L_tot] at hτlt; linarith

end FramingBridgeModel3D

#print axioms childBAnn_model_framingBridge3D

end Poincare4DModern.Core
