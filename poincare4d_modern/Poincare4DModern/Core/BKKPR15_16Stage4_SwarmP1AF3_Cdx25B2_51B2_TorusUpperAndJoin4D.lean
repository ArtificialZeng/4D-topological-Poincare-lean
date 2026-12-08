import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50B2_TorusTopExitFlatToPolar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_51B1_TorusMidToVert4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D

/-! Upper torus legs, radial taper-twist transport, and full torus corridor join in `Euc4`
(`Cdx25B2_51B2_TorusUpperAndJoin4D`):
1. `cdx25B2_torus_upper_legs_euc4`: joins `T_mid (51B1) → G_flat (50B2) → G_pol (50B1)` in `Euc4`
   and postcomposes ONCE with `cdxUltra25_radialTaperTwist (Real.pi/2 + 1/8) (1 + μ/4) (1 + μ/2)`.
2. `cdx25B2_torus_full_corridor_euc4`: joins `T_low (51A)` + `T_high` at `(2 - Q₂.α₁, 0, r_3)`
   into ONE single `T_tor_euc : Cdx25B2RegularAnnulus Euc4` from the seam exit `C_seam` all the
   way to `E_exit`'s inner face, with full region containment and `openAnnulus` separation from `E_exit`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Upper Torus Legs + Taper-Twist (`cdx25B2_torus_upper_legs_euc4`)**:
joins `T_mid (51B1) → G_flat (50B2) → G_pol (50B1)` in `Euc4` and applies
`cdxUltra25_radialTaperTwist (Real.pi/2 + 1/8) (1 + μ/4) (1 + μ/2)` once. -/
theorem cdx25B2_torus_upper_legs_euc4
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 τm μ L_q₂ d' σ_max : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hτm0 : 0 < τm) (hτm_le : τm ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τm < τ_star) (hτ_hi : τ_star ≤ 1 / 16)
    (hφ_le : |φ_star| ≤ 1 / 16) (hεt1 : ε_t1 < τm / 64)
    (hμ0 : 0 < μ) (hμ_le_es : μ ≤ ε_s - ε_t0)
    (Q₂ : Cdx25B2QuarterTurnData L_q₂) (hLq2_le : L_q₂ ≤ min (μ / 64) (1 / 64))
    (hd0 : 0 < d') (hd_le : d' ≤ min (1 / 16) ((ε_s - ε_t0 - μ / 2) / (4 * ε_t0)))
    (hσm0 : 0 < σ_max) (hσm1 : σ_max ≤ 1) :
    let c_sgn : ℝ := cdx25B2_shellSgn sgn
    let α_3 : ℝ := 2 - Q₂.α₁
    let b' : ℝ := 1 + ε_s - ε_t0 * (1 + d' / 2)
    ∃ (r_3 δ_h σ' : ℝ) (T_high : Cdx25B2RegularAnnulus Euc4),
      1 + μ / 8 < r_3 ∧ r_3 < 1 + (3 / 16 : ℝ) * μ ∧
      0 < δ_h ∧ δ_h ≤ min (1 / 64) (min (μ / 64) (Q₂.α₁ / 4)) ∧
      0 < σ' ∧ σ' ≤ σ_max ∧
      (∀ q : attachingRegion, T_high.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_3 + c_sgn * δ_h * q.1.2.1 1, δ_h * q.1.2.1 0], r_3 • q.1.1.1))) ∧
      (∀ q : attachingRegion, T_high.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8)
          (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0) q.1.1.1
              ((1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0)))) ∧
      (∀ z ∈ cdx25B_annulus,
        T_high.F z ∈ torusThickOpenDom ∧ r_3 ≤ ‖torusThickInvV (T_high.F z)‖ ∧
        (T_high.F z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
         T_high.F z ∈ cdx25B2_torusBox4D (τm / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
         T_high.F z ∈ cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
           cdxUltra25_radialDescentBand τ_star φ_star (τm / 64) (1 + μ / 4) b')) ∧
      Disjoint (T_high.F '' cdx25B_openAnnulus)
        (cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8) ''
          (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ''
            (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d'}))) := by
  intro c_sgn α_3 b'
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hεt0 : 0 < ε_t0 := hp.hεt0_pos
  have hεt1_0 : 0 < ε_t1 := hp.hεt1_pos
  have hμ_le16 : μ ≤ 1 / 16 := hμ_le_es.trans (by linarith [hp.hεs_le])
  have hd_16 : d' ≤ 1 / 16 := hd_le.trans (min_le_left _ _)
  have hd_es : 4 * ε_t0 * d' ≤ ε_s - ε_t0 - μ / 2 := by
    have h := hd_le.trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 4 * ε_t0 by positivity)).mp h; linarith
  let Δ : ℝ := d' / 4
  have hΔ0 : 0 < Δ := by dsimp [Δ]; linarith
  let R₁ : ℝ := 1 + d' + Δ
  let r_bot : ℝ := 1 + ε_s - ε_t0 * (R₁ + Δ)
  have hrbot_gt : 1 + μ / 2 < r_bot := by dsimp [r_bot, R₁, Δ]; nlinarith
  have hrbot_hi : r_bot < 5 / 4 := by dsimp [r_bot, R₁, Δ]; nlinarith [hp.hεs_le]
  let σ_cap : ℝ := min σ_max (min (τm / 64) (min (μ / 64) (min 1 (4 * d'))))
  have hσcap0 : 0 < σ_cap := lt_min hσm0 (lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (by positivity))))
  have hσcap1 : σ_cap ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσcap_τ : σ_cap ≤ τm / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hσcap_4d : σ_cap ≤ 4 * d' :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Step 1: Build `G_flat` (`50B2`), `G_pol` (`50B1`), and `T_mid` (`51B1`)
  obtain ⟨σ', hσ'0, hσ'_cap, G_flat, hGf_in, hGf_out, hGf_bd⟩ :=
    cdx25B2_topExit_flat_to_polar_tube4D hp sgn hd0 hΔ0 hσcap0 hσcap1
      (by dsimp [R₁, Δ]; nlinarith [hp.hεt1_le])
      (by dsimp [R₁, Δ]; nlinarith [hp.hεt1_le])
      (by linarith) (by dsimp [r_bot, R₁, Δ] at hrbot_gt; linarith)
      (by linarith [hp.hεs_le]) (by dsimp [Δ]; linarith)
  have hσ'_le_max : σ' ≤ σ_max := hσ'_cap.trans (min_le_left _ _)
  have hσ'_le1 : σ' ≤ 1 := hσ'_cap.trans hσcap1
  have hσ'_le_τ : σ' ≤ τm / 64 := hσ'_cap.trans hσcap_τ
  have hσ'_le_4d : σ' ≤ 4 * d' := hσ'_cap.trans hσcap_4d
  let δ_v : ℝ := ε_t1 * R₁ * ((1 / 8 : ℝ) * σ')
  have hδv0 : 0 < δ_v := by dsimp [δ_v, R₁, Δ]; positivity
  have hδv_le : δ_v ≤ τm / 64 := by dsimp [δ_v, R₁, Δ]; nlinarith
  obtain ⟨G_pol, hGp_in, hGp_out, hGp_bd⟩ :=
    cdx25B2_topExit_polar_tube4D hp sgn hd0 (by linarith) hΔ0 hσ'0 hσ'_le1
      (by dsimp [R₁, Δ]; nlinarith [hp.hεt1_le])
      (by dsimp [R₁, Δ]; nlinarith [hp.hεt1_le])
      (by linarith) (by dsimp [r_bot, R₁, Δ] at hrbot_gt; nlinarith)
      (by linarith [hp.hεs_le])
  obtain ⟨r_3, δ_h, T_mid, hr3_lo, hr3_hi, hδh0, hδh_le, hTm_in, hTm_out, hTm_bd⟩ :=
    cdx25B2_torus_midToVert_euc4 (cdx25B2_shellSgn_abs sgn) hτm0 hτm_le hτ_lo hτ_hi hφ_le
      hμ0 hμ_le16 Q₂ hLq2_le hrbot_gt hrbot_hi hδv0 hδv_le
  -- Cosine lower bound: `(1 + d') * cos (σ'/8) > 1 + d'/2`, hence `1 + ε_s - ε_t0 * R₁ * cos (σ'/8) < b'`
  have hcos_gt : 1 + d' / 2 < (1 + d') * Real.cos ((1 / 8 : ℝ) * σ') := by
    have h1 : 1 - Real.cos ((1 / 8 : ℝ) * σ') ≤ ((1 / 8 : ℝ) * σ') ^ 2 / 2 := by
      have hc := Real.cos_two_mul (((1 / 8 : ℝ) * σ') / 2)
      rw [show 2 * (((1 / 8 : ℝ) * σ') / 2) = (1 / 8 : ℝ) * σ' by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (((1 / 8 : ℝ) * σ') / 2)
      have hs : |Real.sin (((1 / 8 : ℝ) * σ') / 2)| ≤ |((1 / 8 : ℝ) * σ') / 2| := Real.abs_sin_le_abs
      have hsq : Real.sin (((1 / 8 : ℝ) * σ') / 2) ^ 2 ≤ (((1 / 8 : ℝ) * σ') / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs (((1 / 8 : ℝ) * σ') / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      linarith
    have h2 : ((1 / 8 : ℝ) * σ') ^ 2 / 2 ≤ d' / 32 := by nlinarith
    nlinarith
  have hcosR1_lt : 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ') < b' := by
    have hc_pos : 0 < Real.cos ((1 / 8 : ℝ) * σ') :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    dsimp [b', R₁, Δ]; nlinarith
  have hcosD_le : 1 + ε_s - ε_t0 * (1 + d') * Real.cos ((1 / 8 : ℝ) * σ') ≤ b' := by
    dsimp [b']; nlinarith
  -- Step 2: Join `T_mid + G_flat` in `V_d`
  let V_d := cdx25B2_torusOpenBox (τ_star - 2 * δ_v) (τ_star + 2 * δ_v)
    (φ_star - 2 * δ_v) (φ_star + 2 * δ_v) (r_bot - ε_t0 * Δ / 4) (r_bot + ε_t0 * Δ / 4)
  have hSeamD : ∀ q : attachingRegion,
      T_mid.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = G_flat.F (handleToEuc4 q.1) :=
    fun q => (hTm_out q).trans (hGf_in q).symm
  have hSepD : Disjoint (T_mid.F '' cdx25B_openAnnulus) (G_flat.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, hα1lo, hα1hi, hψ1, _, hr1hi, hr1open, hF1, _⟩ :=
      hTm_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, hr2lo, hr2hi, _, hF2⟩ := hGf_bd z₂ hz₂
    have hi1 := cdx25B2_merChart_eval_inv (by linarith) (by linarith) (by linarith) (by linarith)
    have hi2 := cdx25B2_merChart_eval_inv
      (by dsimp [R₁, Δ] at hα2; linarith [(abs_le.mp hα2).1])
      (by dsimp [R₁, Δ] at hα2; linarith [(abs_le.mp hα2).2])
      (by have hm : max δ_v ((1 / 8 : ℝ) * σ') ≤ τm / 64 := max_le hδv_le (by linarith)
          have := abs_add_le (ψ₂ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
      (by dsimp [b'] at hcosR1_lt; linarith [hp.hεs_le])
    have hrad1 : cdx25B2_torusRad (T_mid.F z₁) < r_bot := by rw [hF1, hi1.2.2.2.2.2.2]; exact hr1open hz₁
    have hrad2 : r_bot ≤ cdx25B2_torusRad (G_flat.F z₂) := by rw [hF2, hi2.2.2.2.2.2.2]; exact hr2lo
    rw [hEq] at hrad1; linarith
  have hRoomD : ∀ q : attachingRegion, G_flat.F (handleToEuc4 q.1) ∈ V_d := fun q => by
    rw [hGf_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab : |c_sgn * δ_v * q.1.2.1 1| ≤ δ_v := by
      rw [abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul, abs_of_pos hδv0]
      exact mul_le_of_le_one_right hδv0.le hw1
    have hrn : ‖r_bot • rotAngle2D s_star (s2bPinch2D q.1.1.1)‖ = r_bot := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_s2bPinch2D,
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdx25B2_mem_torusOpenBox
      (by linarith [(abs_le.mp hab).1]) (by linarith [(abs_le.mp hab).2])
      (by have := abs_add_le φ_star (δ_v * q.1.2.1 0); rw [abs_mul, abs_of_pos hδv0] at this; linarith [mul_le_of_le_one_right hδv0.le hw0])
      (by rw [hrn]; linarith)
      (by linarith [(abs_le.mp hab).1]) (by linarith [(abs_le.mp hab).2])
      (by nlinarith [(abs_le.mp hw0).1]) (by nlinarith [(abs_le.mp hw0).2])
      (by rw [hrn]; nlinarith) (by rw [hrn]; nlinarith)
  obtain ⟨U₁, hU1_in, hU1_out, hU1_sub, hU1_open⟩ :=
    cdx25B2_join_annuli T_mid G_flat (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hSeamD hSepD hRoomD
  -- Step 3: Join `U₁ + G_pol` in `V_e := openBox ∩ {(1 + d' + Δ/2)^2 < exitPolarSq}`
  let V_e_box := cdx25B2_torusOpenBox (τ_star - τm / 64) (τ_star + τm / 64)
    (φ_star - τm / 64) (φ_star + τm / 64) (1 + μ / 2) b'
  let V_e : Set Euc4 := V_e_box ∩ {y : Euc4 |
    (1 + d' + Δ / 2) ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 (cdx25B2_torusAlpha y) (cdx25B2_torusRad y)}
  have hVe_open : IsOpen V_e := by
    have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom :=
      continuous_fst.comp_continuousOn contDiffOn_torusThickInv.continuousOn
    have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
      (continuous_snd.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
    have hcα : ContinuousOn cdx25B2_torusAlpha torusThickOpenDom :=
      Real.continuous_arccos.comp_continuousOn ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθ_c).neg
    have hcr : ContinuousOn cdx25B2_torusRad torusThickOpenDom := hv_c.norm
    have hcPol : ContinuousOn (fun y => cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1
        (cdx25B2_torusAlpha y) (cdx25B2_torusRad y)) torusThickOpenDom :=
      (((hcα.sub continuousOn_const).div_const ε_t1).pow 2).add
        (((continuousOn_const.sub hcr).div_const ε_t0).pow 2)
    have hoPol := hcPol.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (1 + d' + Δ / 2) ^ 2))
    have hEq : V_e = V_e_box ∩ (torusThickOpenDom ∩ (fun y => cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1
        (cdx25B2_torusAlpha y) (cdx25B2_torusRad y)) ⁻¹' Ioi ((1 + d' + Δ / 2) ^ 2)) := by
      ext y; simp [V_e, V_e_box, cdx25B2_torusOpenBox, mem_Ioi]; tauto
    rw [hEq]; exact (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _).inter hoPol
  have hSeamE : ∀ q : attachingRegion,
      U₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = G_pol.F (handleToEuc4 q.1) :=
    fun q => (hU1_out q).trans ((hGf_out q).trans (hGp_in q).symm)
  have hPol_of_r_le (α r : ℝ) (hr : r ≤ r_bot + ε_t0 * Δ / 4) :
      R₁ ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α r := by
    unfold cdx25B2_exitPolarSq
    have h2 : R₁ + (3 / 4 : ℝ) * Δ ≤ (1 + ε_s - r) / ε_t0 := by
      rw [le_div_iff₀ hεt0]; dsimp [r_bot] at hr; linarith
    have hsq1 : 0 ≤ ((α - τ_star) / ε_t1) ^ 2 := sq_nonneg _
    have hsq2 : (R₁ + (3 / 4 : ℝ) * Δ) ^ 2 ≤ ((1 + ε_s - r) / ε_t0) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [R₁, Δ]; linarith) h2 2
    nlinarith [show (0 : ℝ) < R₁ by dsimp [R₁, Δ]; linarith]
  have hSepE : Disjoint (U₁.F '' cdx25B_openAnnulus) (G_pol.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α₂, ψ₂, v₂, hα2, hψ2, _, hr2hi, hpol2, _, _, hF2⟩ := hGp_bd z₂ hz₂
    have hi2 := cdx25B2_merChart_eval_inv
      (by dsimp [R₁, Δ] at hα2; linarith [(abs_le.mp hα2).1])
      (by dsimp [R₁, Δ] at hα2; linarith [(abs_le.mp hα2).2])
      (by have := abs_add_le (ψ₂ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
      (by linarith [hcosD_le, hp.hεs_le, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
    have hP2 : cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 (cdx25B2_torusAlpha (G_pol.F z₂))
        (cdx25B2_torusRad (G_pol.F z₂)) ≤ R₁ ^ 2 := by
      rw [hF2, hi2.2.2.2.1, hi2.2.2.2.2.2]; exact hpol2
    rcases hU1_open ⟨z₁, hz₁, rfl⟩ with (⟨w₁, hw₁, hE1⟩ | hV) | ⟨w₂, hw₂, hE2⟩
    · obtain ⟨α₁, ψ₁, v₁, hα1lo, hα1hi, hψ1, _, hr1hi, _, hF1, _⟩ := hTm_bd w₁ hw₁
      have hi1 := cdx25B2_merChart_eval_inv (by linarith) (by linarith) (by linarith) (by linarith)
      have hP1 := hPol_of_r_le α₁ ‖v₁‖ (by nlinarith)
      rw [← hi1.2.2.2.1, ← hi1.2.2.2.2.2, ← hF1, ← hE1, hEq] at hP1; linarith
    · have hP1 := hPol_of_r_le (cdx25B2_torusAlpha (U₁.F z₁)) (cdx25B2_torusRad (U₁.F z₁)) hV.2.2.2.2.2.2.2.2.le
      rw [hEq] at hP1; linarith
    · obtain ⟨α₁, ψ₁, v₁, hα1, hψ1, _, hr1hi, hpol1, hF1⟩ :=
        hGf_bd w₂ ⟨hw₂.1, hw₂.2.1.le, hw₂.2.2⟩
      have hi1 := cdx25B2_merChart_eval_inv
        (by dsimp [R₁, Δ] at hα1; linarith [(abs_le.mp hα1).1])
        (by dsimp [R₁, Δ] at hα1; linarith [(abs_le.mp hα1).2])
        (by have hm : max δ_v ((1 / 8 : ℝ) * σ') ≤ τm / 64 := max_le hδv_le (by linarith)
            have := abs_add_le (ψ₁ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
        (by linarith [hcosR1_lt, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
      have hP1 := hpol1 hw₂
      rw [← hi1.2.2.2.1, ← hi1.2.2.2.2.2, ← hF1, ← hE2, hEq] at hP1; linarith
  have hRoomE : ∀ q : attachingRegion, G_pol.F (handleToEuc4 q.1) ∈ V_e := fun q => by
    rw [hGp_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    let θ := (1 / 8 : ℝ) * σ' * q.1.2.1 1
    have hθ_le : |θ| ≤ (1 / 8 : ℝ) * σ' := by
      dsimp [θ]; rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hw1
    have hsin_le : |Real.sin θ| ≤ (1 / 8 : ℝ) * σ' := Real.abs_sin_le_abs.trans hθ_le
    have hcos_ge : Real.cos ((1 / 8 : ℝ) * σ') ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.two_le_pi]⟩
        ⟨by positivity, by linarith [Real.two_le_pi]⟩ hθ_le
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one _
    have hα_abs : |c_sgn * ε_t1 * R₁ * Real.sin θ| < τm / 64 := by
      rw [abs_mul, abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul,
        abs_of_pos hεt1_0, abs_of_pos (by dsimp [R₁, Δ]; linarith)]
      have h1 : ε_t1 * R₁ * |Real.sin θ| ≤ ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') :=
        mul_le_mul_of_nonneg_left hsin_le (by dsimp [R₁, Δ]; positivity)
      dsimp [R₁, Δ] at h1; nlinarith
    have hψ_abs : |((1 / 8 : ℝ) * σ') * q.1.2.1 0| < τm / 64 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := mul_le_of_le_one_right (show 0 ≤ (1 / 8 : ℝ) * σ' by positivity) hw0; linarith
    have hrn : ‖(1 + ε_s - ε_t0 * R₁ * Real.cos θ) • rotAngle2D s_star (s2bPinch2D q.1.1.1)‖ =
        1 + ε_s - ε_t0 * R₁ * Real.cos θ := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_bot, R₁, Δ] at hrbot_gt ⊢; nlinarith),
        norm_rotAngle2D, norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hbox := cdx25B2_mem_torusOpenBox
      (α_lo := τ_star - τm / 64) (α_hi := τ_star + τm / 64)
      (ψ_lo := φ_star - τm / 64) (ψ_hi := φ_star + τm / 64) (r_lo := 1 + μ / 2) (r_hi := b')
      (by linarith [(abs_lt.mp hα_abs).1]) (by linarith [(abs_lt.mp hα_abs).2])
      (by have := abs_add_le φ_star (((1 / 8 : ℝ) * σ') * q.1.2.1 0); linarith)
      (by rw [hrn]; dsimp [b'] at hcosR1_lt ⊢; nlinarith [hp.hεs_le])
      (by linarith [(abs_lt.mp hα_abs).1]) (by linarith [(abs_lt.mp hα_abs).2])
      (by linarith [(abs_lt.mp hψ_abs).1]) (by linarith [(abs_lt.mp hψ_abs).2])
      (by rw [hrn]; dsimp [r_bot, R₁, Δ] at hrbot_gt ⊢; nlinarith)
      (by rw [hrn]; dsimp [R₁, Δ] at hcosR1_lt ⊢; nlinarith)
    refine ⟨hbox, ?_⟩
    have hi := cdx25B2_merChart_eval_inv
      (by linarith [(abs_lt.mp hα_abs).1]) (by linarith [(abs_lt.mp hα_abs).2])
      (by have := abs_add_le φ_star (((1 / 8 : ℝ) * σ') * q.1.2.1 0); linarith)
      (by rw [hrn]; dsimp [b'] at hcosR1_lt ⊢; nlinarith [hp.hεs_le])
    rw [hi.2.2.2.1, hi.2.2.2.2.2.2, hrn]
    have hpol_eq : cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1
        (τ_star + c_sgn * ε_t1 * R₁ * Real.sin θ) (1 + ε_s - ε_t0 * R₁ * Real.cos θ) = R₁ ^ 2 := by
      unfold cdx25B2_exitPolarSq
      have hc2 : c_sgn ^ 2 = 1 := by have := sq_abs c_sgn; rw [cdx25B2_shellSgn_abs sgn] at this; linarith
      have h1 : (τ_star + c_sgn * ε_t1 * R₁ * Real.sin θ - τ_star) / ε_t1 = c_sgn * R₁ * Real.sin θ := by
        field_simp [hεt1_0.ne']; ring
      have h2 : (1 + ε_s - (1 + ε_s - ε_t0 * R₁ * Real.cos θ)) / ε_t0 = R₁ * Real.cos θ := by
        field_simp [hεt0.ne']; ring
      rw [h1, h2]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg R₁, sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
    rw [hpol_eq]; dsimp [R₁, Δ]; nlinarith
  obtain ⟨T_raw, hTr_in, hTr_out, hTr_sub, hTr_open⟩ :=
    cdx25B2_join_annuli U₁ G_pol hVe_open hSeamE hSepE hRoomE
  -- Step 4: Analyze `T_raw '' annulus` and `T_raw '' openAnnulus` before applying `cdxUltra25_radialTaperTwist`
  have hRaw_eval : ∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
      0 < α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ r_3 ≤ ‖v‖ ∧ ‖v‖ < 2 ∧
      T_raw.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
      (z ∈ cdx25B_openAnnulus → (1 + d') ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖) ∧
      ((1 / 4 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
       (τm / 2 ≤ α ∧ α ≤ 1 / 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
       (|α - τ_star| ≤ τm / 64 ∧ |ψ - φ_star| ≤ τm / 64 ∧ 1 + μ / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ b')) := by
    have hU1_eval : ∀ y ∈ U₁.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        0 < α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ r_3 ≤ ‖v‖ ∧ ‖v‖ < 2 ∧
        (1 + d') ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖ ∧
        y = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
        ((1 / 4 ≤ α ∧ α ≤ 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
         (τm / 2 ≤ α ∧ α ≤ 1 / 2 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4) ∨
         (|α - τ_star| ≤ τm / 64 ∧ |ψ - φ_star| ≤ τm / 64 ∧ 1 + μ / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ b')) := by
      rintro y hy
      rcases hU1_sub hy with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
      · obtain ⟨α, ψ, v, hα1, hα2, hψ, hr1, hr2, _, hF, hreg⟩ := hTm_bd z₁ hz₁
        have hP := (hPol_of_r_le α ‖v‖ (by nlinarith)).trans' (by dsimp [R₁, Δ]; nlinarith)
        refine ⟨α, ψ, v, by linarith, by linarith, by linarith, hr1, by linarith, hP, hF, ?_⟩
        exact hreg.imp_right (fun h => h.imp_right fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, by dsimp [r_bot, b', R₁, Δ] at a4 ⊢; nlinarith⟩)
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV
        have hP := (hPol_of_r_le α ‖v‖ hr2.le).trans' (by dsimp [R₁, Δ]; nlinarith)
        refine ⟨α, ψ, v, by linarith, by linarith, abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩,
          by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith, by linarith [hp.hεs_le], hP, hF,
          Or.inr (Or.inr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
            by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith, by dsimp [r_bot, b', R₁, Δ] at hr2 ⊢; nlinarith⟩)⟩
      · obtain ⟨α, ψ, v, hα, hψ, hr1, hr2, _, hF⟩ := hGf_bd z₂ hz₂
        have hm : max δ_v ((1 / 8 : ℝ) * σ') ≤ τm / 64 := max_le hδv_le (by linarith)
        -- `G_flat` has `exitPolarSq ≥ R₁² > (1 + d')²` everywhere (since on `openAnnulus` it's `> R₁²` and at `‖u‖ = 3/2` it's `= R₁²`)!
        have hP : (1 + d') ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖ := by
          by_cases ho2 : z₂ ∈ cdx25B_openAnnulus
          · exact (by dsimp [R₁, Δ]; nlinarith : (1 + d') ^ 2 < R₁ ^ 2).trans ((hGf_bd z₂ hz₂).2.2.2.2.2.2.1 ho2 |> fun _ => by
              obtain ⟨α', ψ', v', hα', hψ', _, hr2', hpo', hF'⟩ := hGf_bd z₂ hz₂
              have hEq := cdx25B2_merChart_eq_coords
                (by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).1])
                (by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).2])
                (by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
                (by linarith [hcosR1_lt, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
                (by dsimp [R₁, Δ] at hα'; linarith [(abs_le.mp hα').1])
                (by dsimp [R₁, Δ] at hα'; linarith [(abs_le.mp hα').2])
                (by have := abs_add_le (ψ' - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
                (by linarith [hcosR1_lt, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
                (hF.symm.trans hF')
              rw [hEq.1, hEq.2.2]; exact hpo' ho2)
          · have hu32 : ‖(euc4ToEuc2Prod z₂).1‖ = 3 / 2 := le_antisymm hz₂.2.1 (le_of_not_gt fun hlt => ho2 ⟨hz₂.1, hlt, hz₂.2.2⟩)
            let q : attachingRegion := ⟨(⟨(3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu32]; norm_num)⟩,
              ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2.2⟩),
              mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu32]; norm_num)⟩
            have hz2_eq : z₂ = euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
              have h1 : (3 / 2 : ℝ) • q.1.1.1 = (euc4ToEuc2Prod z₂).1 := by
                change (3 / 2 : ℝ) • ((3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z₂).1) = _; rw [smul_smul]; norm_num
              rw [h1]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z₂).symm
            have hFq := hGf_out q
            rw [← hz2_eq, hF] at hFq
            have hθn : |c_sgn * ε_t1 * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1)| < τm / 64 := by
              have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
              have hs : |Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1)| ≤ (1 / 8 : ℝ) * σ' :=
                Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hw1)
              rw [abs_mul, abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul,
                abs_of_pos hεt1_0, abs_of_pos (by dsimp [R₁, Δ]; linarith)]
              have := mul_le_mul_of_nonneg_left hs (by dsimp [R₁, Δ]; positivity : 0 ≤ ε_t1 * R₁)
              dsimp [R₁, Δ] at this; nlinarith
            have hψn : |((1 / 8 : ℝ) * σ') * q.1.2.1 0| < τm / 64 := by
              have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
              rw [abs_mul, abs_of_pos (by positivity)]
              have := mul_le_of_le_one_right (show 0 ≤ (1 / 8 : ℝ) * σ' by positivity) hw0; linarith
            have hrnq : ‖(1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1)) •
                rotAngle2D s_star (s2bPinch2D q.1.1.1)‖ = 1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1) := by
              rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_bot, R₁, Δ] at hrbot_gt ⊢; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * σ' * q.1.2.1 1)]),
                norm_rotAngle2D, norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp q.2, mul_one]
            have hc := cdx25B2_merChart_eq_coords
              (by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).1])
              (by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).2])
              (by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith)
              (by linarith [hcosR1_lt, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
              (by linarith [(abs_lt.mp hθn).1]) (by linarith [(abs_lt.mp hθn).2])
              (by have := abs_add_le φ_star (((1 / 8 : ℝ) * σ') * q.1.2.1 0); linarith)
              (by rw [hrnq]; dsimp [R₁, Δ]; nlinarith [Real.neg_one_le_cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1), hp.hεs_le])
              hFq
            rw [hc.1, hc.2.2, hrnq]
            unfold cdx25B2_exitPolarSq
            have hc2 : c_sgn ^ 2 = 1 := by have := sq_abs c_sgn; rw [cdx25B2_shellSgn_abs sgn] at this; linarith
            have h1 : (τ_star + c_sgn * ε_t1 * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1) - τ_star) / ε_t1 =
                c_sgn * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1) := by field_simp [hεt1_0.ne']; ring
            have h2 : (1 + ε_s - (1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1))) / ε_t0 =
                R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1) := by field_simp [hεt0.ne']; ring
            rw [h1, h2]
            have hsc := Real.sin_sq_add_cos_sq ((1 / 8 : ℝ) * σ' * q.1.2.1 1)
            have hEqR1 : (c_sgn * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1)) ^ 2 +
                (R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1)) ^ 2 = R₁ ^ 2 := by
              nlinarith [sq_nonneg R₁, sq_nonneg (Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1)),
                sq_nonneg (Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1))]
            rw [hEqR1]; dsimp [R₁, Δ]; nlinarith
        refine ⟨α, ψ, v, by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).1],
          by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).2],
          by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith,
          by linarith, by linarith [hcosR1_lt, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]], hP, hF,
          Or.inr (Or.inr ⟨by dsimp [δ_v] at hδv_le; linarith, hψ.trans hm, by linarith, by linarith⟩)⟩
    intro z hz
    by_cases ho : z ∈ cdx25B_openAnnulus
    · rcases hTr_open ⟨z, ho, rfl⟩ with (h1 | hV) | ⟨z₂, hz₂, hEq⟩
      · obtain ⟨α, ψ, v, a1, a2, a3, a4, a5, a6, hF, hreg⟩ := hU1_eval _ h1
        exact ⟨α, ψ, v, a1, a2, a3, a4, a5, hF, fun _ => a6, hreg⟩
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV.1
        have hi := cdx25B2_merChart_eval_inv (by linarith) (by linarith)
          (abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩)
          (by linarith [show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]])
        have hP : (1 + d') ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖ := by
          have := hV.2; rw [hF, hi.2.2.2.1, hi.2.2.2.2.2.2] at this; dsimp [Δ] at this; nlinarith
        exact ⟨α, ψ, v, by linarith, by linarith, abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩,
          by linarith, by linarith [show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]], hF, fun _ => hP,
          Or.inr (Or.inr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, hr2.le⟩)⟩
      · obtain ⟨α, ψ, v, hα, hψ, hr1, hr2, _, _, hpol, hF⟩ := hGp_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩
        exact ⟨α, ψ, v, by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).1],
          by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).2],
          by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith,
          by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith,
          by linarith [hcosD_le, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]],
          hEq.symm.trans hF, fun _ => hpol hz₂,
          Or.inr (Or.inr ⟨by dsimp [δ_v] at hδv_le; linarith, by linarith,
            by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith, hr2.trans hcosD_le⟩)⟩
    · rcases hTr_sub ⟨z, hz, rfl⟩ with (h1 | hV) | ⟨z₂, hz₂, hEq⟩
      · obtain ⟨α, ψ, v, a1, a2, a3, a4, a5, _, hF, hreg⟩ := hU1_eval _ h1
        exact ⟨α, ψ, v, a1, a2, a3, a4, a5, hF, fun h => (ho h).elim, hreg⟩
      · obtain ⟨α, ψ, v, ha1, ha2, hp1, hp2, hr1, hr2, hF⟩ := cdx25B2_torusOpenBox_elim hV.1
        exact ⟨α, ψ, v, by linarith, by linarith, abs_lt.mpr ⟨by linarith [(abs_le.mp hφ_le).1], by linarith [(abs_le.mp hφ_le).2]⟩,
          by linarith, by linarith [show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]], hF, fun h => (ho h).elim,
          Or.inr (Or.inr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, hr2.le⟩)⟩
      · obtain ⟨α, ψ, v, hα, hψ, hr1, hr2, _, _, _, hF⟩ := hGp_bd z₂ hz₂
        exact ⟨α, ψ, v, by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).1],
          by dsimp [R₁, Δ] at hα; linarith [(abs_le.mp hα).2],
          by have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith,
          by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith,
          by linarith [hcosD_le, show b' < 5 / 4 by dsimp [b']; nlinarith [hp.hεs_le]],
          hEq.symm.trans hF, fun h => (ho h).elim,
          Or.inr (Or.inr ⟨by dsimp [δ_v] at hδv_le; linarith, by linarith,
            by dsimp [r_bot, R₁, Δ] at hrbot_gt hr1; nlinarith, hr2.trans hcosD_le⟩)⟩
  -- Step 5: Postcompose ONCE with `cdxUltra25_radialTaperTwist (Real.pi/2 + 1/8) (1 + μ/4) (1 + μ/2)`
  let Tw : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hTw_sub : T_raw.F '' cdx25B_annulus ⊆ torusThickOpenDom := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, a1, a2, a3, _, a5, hF, _, _⟩ := hRaw_eval z hz
    rw [hF]; exact (cdx25B2_merChart_eval_inv a1 a2 a3 a5).1
  let T_high : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular T_raw isOpen_torusThickOpenDom
      (contMDiffOn_iff_contDiffOn.mpr (cdxUltra25_radialTaperTwist_smooth _ _ _))
      (fun p hp => by simpa [chartAt, Function.comp_def] using cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hp)
      (fun p _ q _ h => (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective h)
      hTw_sub
  refine ⟨r_3, δ_h, σ', T_high, hr3_lo, hr3_hi, hδh0, hδh_le, hσ'0, hσ'_le_max, ?_, ?_, ?_, ?_⟩
  · intro q
    change Tw (T_raw.F (handleToEuc4 q.1)) = _
    rw [hTr_in q, hU1_in q, hTm_in q]
    have hhw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hhw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrn : ‖r_3 • q.1.1.1‖ = r_3 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hi := cdx25B2_merChart_eval_inv
      (by dsimp [α_3]; have hab : |c_sgn * δ_h * q.1.2.1 1| ≤ δ_h := by
            rw [abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hhw1
          linarith [(abs_le.mp hab).1, Q₂.hα1_le, hLq2_le.trans (min_le_right _ _), hδh_le.trans (min_le_left _ _)])
      (by dsimp [α_3]; have hab : |c_sgn * δ_h * q.1.2.1 1| ≤ δ_h := by
            rw [abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hhw1
          linarith [(abs_le.mp hab).2, Q₂.hα1_pos, hδh_le.trans (min_le_left _ _)])
      (by rw [abs_mul, abs_of_pos hδh0]; linarith [mul_le_of_le_one_right hδh0.le hhw0, hδh_le.trans (min_le_left _ _)])
      (by rw [hrn]; linarith)
    exact cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
      (by rw [hi.2.2.2.2.2.1, hrn]; linarith)
  · intro q
    change Tw (T_raw.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTr_out q, hGp_out q]
    have hq_mem := cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 3 / 2) le_rfl q
    obtain ⟨α, ψ, v, a1, a2, a3, _, a5, hF, _, _⟩ := hRaw_eval _ hq_mem
    have hrad_ge : 1 + μ / 2 ≤ ‖torusThickInvV (T_raw.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))‖ := by
      rw [hTr_out q, hGp_out q]
      let y0 := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0) q.1.1.1
        ((1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0)
      have hv_n : ‖(1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0‖ = 1 + d' := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
      have hvc (i : Fin 2) : |((1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0) i| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_eq hv_n).trans_lt (by linarith)
      have hI := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (mem_sphere_zero_iff_norm.mp q.2) (hvc 0) (hvc 1)
      have hB := cdx25B2_shellPinched_radial_and_polar_bounds hp sgn (by linarith : 0 < 1 + d') (by linarith)
        (by nlinarith [hp.hεt1_le]) (by nlinarith [hp.hεt1_le]) hI.2.2.2 (by rw [hI.2.2.1, hv_n])
      dsimp [r_bot, R₁, Δ] at hrbot_gt; nlinarith [hB.1]
    rw [← hGp_out q, ← hTr_out q]
    exact (cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) hrad_ge).trans
      (by rw [hTr_out q, hGp_out q])
  · intro z hz
    obtain ⟨α, ψ, v, a1, a2, a3, a4, a5, hF, _, hreg⟩ := hRaw_eval z hz
    have hi := cdx25B2_merChart_eval_inv a1 a2 a3 a5
    have hrad : ‖torusThickInvV (T_high.F z)‖ = ‖v‖ := by
      change ‖torusThickInvV (Tw (T_raw.F z))‖ = ‖v‖
      rw [cdxUltra25_radialTaperTwist_radial, hF, hi.2.2.2.2.2.1]
    refine ⟨cdxUltra25_radialTaperTwist_mapsTo _ _ _ (hF ▸ hi.1), by rw [hrad]; exact a4, ?_⟩
    rcases hreg with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩
    · refine Or.inl ?_
      change Tw (T_raw.F z) ∈ _
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hF, hi.2.2.2.2.2.1]; exact b5), hF]
      exact ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v), ⟨b1, b2, b3, by simpa [euc4SndCLM_euc2ProdToEuc4] using b4,
        by simpa [euc4SndCLM_euc2ProdToEuc4] using b5⟩, rfl⟩
    · refine Or.inr (Or.inl ?_)
      change Tw (T_raw.F z) ∈ _
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hF, hi.2.2.2.2.2.1]; exact b5), hF]
      exact ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v), ⟨b1, b2, b3, by simpa [euc4SndCLM_euc2ProdToEuc4] using b4,
        by simpa [euc4SndCLM_euc2ProdToEuc4] using b5⟩, rfl⟩
    · refine Or.inr (Or.inr ⟨T_raw.F z, ⟨α, ψ, v, b1, b2, b3, b4, ?_⟩, rfl⟩)
      rw [hF]; simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w_sh, ⟨y, ⟨hy_dom, hy_v⟩, rfl⟩, hEq⟩
    obtain ⟨α, ψ, v, a1, a2, a3, _, a5, hF, hpol, _⟩ := hRaw_eval z ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have hi := cdx25B2_merChart_eval_inv a1 a2 a3 a5
    have hB := cdx25B2_shellPinched_radial_and_polar_bounds hp sgn (by linarith : 0 < 1 + d') (by linarith)
      (by nlinarith [hp.hεt1_le]) (by nlinarith [hp.hεt1_le]) hy_dom hy_v
    have hrad_raw : ‖torusThickInvV (T_raw.F z)‖ = ‖torusThickInvV (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y)‖ := by
      have h1 := congrArg (fun x => ‖torusThickInvV x‖) hEq.symm
      change ‖torusThickInvV (Tw (T_raw.F z))‖ = _ at h1
      rwa [cdxUltra25_radialTaperTwist_radial, cdxUltra25_wideAngularTwist_radial] at h1
    have hge_hi : 1 + μ / 2 ≤ ‖torusThickInvV (T_raw.F z)‖ := by
      rw [hrad_raw]; dsimp [r_bot, R₁, Δ] at hrbot_gt; nlinarith [hB.1]
    have hTw_eq : cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8) (T_raw.F z) =
        cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8)
          (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y) := by
      rw [← cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) hge_hi]
      exact hEq.symm
    have hraw_eq : T_raw.F z = s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y :=
      (cdxUltra25_wideAngularTwist_leftInverse _).injective hTw_eq
    exact hB.2 (by linarith) a2 (by linarith) a5 (hpol hz) (hraw_eq.symm.trans hF)

#print axioms cdx25B2_torus_upper_legs_euc4

end Poincare4DModern.Core
