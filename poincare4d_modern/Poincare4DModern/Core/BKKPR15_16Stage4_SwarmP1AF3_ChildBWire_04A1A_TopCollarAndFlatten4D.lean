import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A0_Torus3DHelpers4D

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Piece 1 (`T_col`) — Polar Shell-Exit Collar -/

section TopCollar

theorem childBWire_topCollar_piece4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hLo : 1 + μ / 2 < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < min (d / 4) (d_ex * d / 4)) :
    let R_bot : ℝ := 1 + (1 + d_ex) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1),
                             φ + (σ / 8) * q.1.2.1 0],
             (1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1)) • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        1 + ε_s - ε_t0 * R_bot ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ < 1 + ε_s - ε_t0 ∧
        ∃ α : ℝ, |α - τ| < δ_desc ∧ torusThickInvTheta z = rotAngle2D α torusAntiE0 ∧
          ((α - τ) / ε_t1) ^ 2 + ((1 + ε_s - ‖torusThickInvV z‖) / ε_t0) ^ 2 ≤ R_bot ^ 2) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus,
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  let Rfun : ℝ → ℝ := fun t => 1 + d + (3 / 2 - t) * (2 * d_ex * d)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * Rfun (p 0) * Real.sin ((σ / 8) * p 2),
                    φ + (σ / 8) * p 1,
                    1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos ((σ / 8) * p 2)]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 3 / 4 < p 0 ∧ p 0 < 7 / 4 ∧ |p 1| < 3 / 2 ∧ |p 2| < 3 / 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
       (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hp
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hp.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hp.2.2]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩
  have hR_cd : ContDiff ℝ ∞ Rfun :=
    contDiff_const.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact contDiff_const.sub
        ((contDiff_const.mul (hR_cd.comp hp0)).mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))
    · exact contDiff_const.add (contDiff_const.mul hp1)
    · exact contDiff_const.sub
        ((contDiff_const.mul (hR_cd.comp hp0)).mul (Real.contDiff_cos.comp (contDiff_const.mul hp2)))
  have hR_pos_U3 : ∀ p ∈ U_3, 0 < Rfun (p 0) ∧ Rfun (p 0) < 3 / 2 := fun p hpU => by
    have hdexd : 0 < d_ex * d := mul_pos hdex0 hd0
    have hdexd_le : d_ex * d ≤ 1 / 64 := by nlinarith only [hd0, hd16, hdex0, hdex4]
    dsimp only [Rfun]; constructor <;> nlinarith only [hpU.1, hpU.2.1, hd0, hd16, hdexd, hdexd_le]
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hpU => by
    have hR0 : 0 < Rfun (p 0) := (hR_pos_U3 p hpU).1
    have hRd : HasFDerivAt (fun x : Euc 3 => Rfun (x 0))
        ((-(2 * d_ex * d)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
      have h0 := (childBWire_proj3_hasFDerivAt 0 p).const_sub (3 / 2 : ℝ)
      have h1 := (h0.mul_const (2 * d_ex * d)).const_add (1 + d)
      refine h1.congr_fderiv ?_; ext v; simp [smul_apply]
    have hθd : HasFDerivAt (fun x : Euc 3 => (σ / 8) * x 2)
        ((σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (childBWire_proj3_hasFDerivAt 2 p).const_mul (σ / 8)
    have hsind : HasFDerivAt (fun x : Euc 3 => Real.sin ((σ / 8) * x 2))
        ((Real.cos ((σ / 8) * p 2) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_sin ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    have hcosd : HasFDerivAt (fun x : Euc 3 => Real.cos ((σ / 8) * x 2))
        ((-(Real.sin ((σ / 8) * p 2)) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_cos ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    set a_v : ℝ := childBWireSgnVal sgn * ε_t1 * (2 * d_ex * d) * Real.sin ((σ / 8) * p 2)
    set b_v : ℝ := -(childBWireSgnVal sgn * ε_t1 * Rfun (p 0) * (σ / 8) * Real.cos ((σ / 8) * p 2))
    set c_v : ℝ := ε_t0 * (2 * d_ex * d) * Real.cos ((σ / 8) * p 2)
    set d_v : ℝ := ε_t0 * Rfun (p 0) * (σ / 8) * Real.sin ((σ / 8) * p 2)
    have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
        (a_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         b_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have hm := (hRd.const_mul (childBWireSgnVal sgn * ε_t1)).mul hsind
      have hsub := hm.const_sub τ
      refine hsub.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, a_v, b_v]; ring
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have h := ((childBWire_proj3_hasFDerivAt 1 p).const_mul (σ / 8)).const_add φ
      refine h.congr_fderiv ?_; ext v; simp [smul_apply]
    have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
        (c_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         d_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have hm := (hRd.const_mul ε_t0).mul hcosd
      have hsub := hm.const_sub (1 + ε_s)
      refine hsub.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, c_v, d_v]; ring
    have hdet : a_v * d_v - b_v * c_v ≠ 0 := by
      have heq : a_v * d_v - b_v * c_v =
          childBWireSgnVal sgn * ε_t1 * ε_t0 * (2 * d_ex * d) * Rfun (p 0) * (σ / 8) := by
        dsimp only [a_v, b_v, c_v, d_v]
        have hsc := Real.sin_sq_add_cos_sq ((σ / 8) * p 2)
        linear_combination (childBWireSgnVal sgn * ε_t1 * ε_t0 * (2 * d_ex * d) * Rfun (p 0) * (σ / 8)) * hsc
      rw [heq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (childBWireSgnVal_ne_zero sgn) hp.hεt1_pos.ne') hp.hεt0_pos.ne')
        (by positivity)) hR0.ne') (by positivity)
    exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hpU)).differentiableAt (by simp))
      h0d h1d h2d (by positivity) hdet
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hpD q hq hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp1 : p 1 = q 1 := mul_left_cancel₀ (by positivity : σ / 8 ≠ 0) (by linarith)
    have hsin_eq : Rfun (p 0) * Real.sin ((σ / 8) * p 2) = Rfun (q 0) * Real.sin ((σ / 8) * q 2) :=
      mul_left_cancel₀ (mul_ne_zero (childBWireSgnVal_ne_zero sgn) hp.hεt1_pos.ne') (by linarith)
    have hcos_eq : Rfun (p 0) * Real.cos ((σ / 8) * p 2) = Rfun (q 0) * Real.cos ((σ / 8) * q 2) :=
      mul_left_cancel₀ hp.hεt0_pos.ne' (by linarith)
    have hRp_pos : 0 < Rfun (p 0) := (hR_pos_U3 p (hU3_sub hpD)).1
    have hRq_pos : 0 < Rfun (q 0) := (hR_pos_U3 q (hU3_sub hq)).1
    have hRsq : Rfun (p 0) ^ 2 = Rfun (q 0) ^ 2 := by
      have hsc_p := Real.sin_sq_add_cos_sq ((σ / 8) * p 2)
      have hsc_q := Real.sin_sq_add_cos_sq ((σ / 8) * q 2)
      linear_combination -(Rfun (p 0) ^ 2) * hsc_p + (Rfun (q 0) ^ 2) * hsc_q +
        (Rfun (p 0) * Real.sin ((σ / 8) * p 2) + Rfun (q 0) * Real.sin ((σ / 8) * q 2)) * hsin_eq +
        (Rfun (p 0) * Real.cos ((σ / 8) * p 2) + Rfun (q 0) * Real.cos ((σ / 8) * q 2)) * hcos_eq
    have hReq : Rfun (p 0) = Rfun (q 0) := by nlinarith only [hRsq, hRp_pos, hRq_pos]
    have hp0 : p 0 = q 0 := by
      dsimp only [Rfun] at hReq
      have := (mul_eq_zero.mp (show (p 0 - q 0) * (2 * d_ex * d) = 0 by linarith)).resolve_right (by positivity)
      linarith
    have hsin' : Real.sin ((σ / 8) * p 2) = Real.sin ((σ / 8) * q 2) := by
      rw [hReq] at hsin_eq; exact mul_left_cancel₀ hRq_pos.ne' hsin_eq
    have hp2_abs : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
    have hq2_abs : |q 2| ≤ 1 := by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hq.2.2]
    have hpi := Real.two_le_pi
    have harg_p : (σ / 8) * p 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith only [(abs_le.mp hp2_abs).1, hσ0, hσ1, hpi],
       by nlinarith only [(abs_le.mp hp2_abs).2, hσ0, hσ1, hpi]⟩
    have harg_q : (σ / 8) * q 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith only [(abs_le.mp hq2_abs).1, hσ0, hσ1, hpi],
       by nlinarith only [(abs_le.mp hq2_abs).2, hσ0, hσ1, hpi]⟩
    have hp2 : p 2 = q 2 := mul_left_cancel₀ (by positivity : σ / 8 ≠ 0) (by
      rw [← Real.arcsin_sin harg_p.1 harg_p.2, ← Real.arcsin_sin harg_q.1 harg_q.2, hsin'])
    ext i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hp' => by
    have ⟨hR0, hR32⟩ := hR_pos_U3 p hp'
    have hs1 : |Real.sin ((σ / 8) * p 2)| ≤ 1 := Real.abs_sin_le_one _
    have hc1 : |Real.cos ((σ / 8) * p 2)| ≤ 1 := Real.abs_cos_le_one _
    have hε1 : ε_t1 ≤ 1 / 64 := by linarith [hp.hεt1_le, hp.hεs_le]
    have hε0 : ε_t0 ≤ 1 / 64 := by linarith [hp.hεt0_le, hε1]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hprod1 : |childBWireSgnVal sgn * ε_t1 * Rfun (p 0) * Real.sin ((σ / 8) * p 2)| ≤ 1 / 16 := by
      rw [abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hp.hεt1_pos, abs_of_pos hR0]
      calc ε_t1 * Rfun (p 0) * |Real.sin ((σ / 8) * p 2)|
          ≤ (1 / 64) * (3 / 2) * 1 := by gcongr
        _ ≤ 1 / 16 := by norm_num
    have hprod2 : |ε_t0 * Rfun (p 0) * Real.cos ((σ / 8) * p 2)| ≤ 1 / 16 := by
      rw [abs_mul, abs_mul, abs_of_pos hp.hεt0_pos, abs_of_pos hR0]
      calc ε_t0 * Rfun (p 0) * |Real.cos ((σ / 8) * p 2)|
          ≤ (1 / 64) * (3 / 2) * 1 := by gcongr
        _ ≤ 1 / 16 := by norm_num
    refine ⟨by linarith [(abs_le.mp hτ).1, (abs_le.mp hprod1).2],
      by linarith [(abs_le.mp hτ).2, (abs_le.mp hprod1).1, Real.two_le_pi],
      abs_lt.mpr ⟨by nlinarith only [(abs_le.mp hφ).1, (abs_lt.mp hp'.2.2.1).1, hσ0, hσ1],
                  by nlinarith only [(abs_le.mp hφ).2, (abs_lt.mp hp'.2.2.1).2, hσ0, hσ1]⟩,
      by linarith [hp.hεs0, (abs_le.mp hprod2).2], by linarith [hp.hεs_le, (abs_le.mp hprod2).1]⟩
  let A := childBWire_regAnn_of_3D s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ (by norm_num : (0 : ℝ) < 3 / 2) q.1.1.1 q.1.2.1 hu]
    rw [childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu (by linarith) (by linarith)]
    have hR32 : Rfun (3 / 2) = 1 + d := by dsimp only [Rfun]; ring
    have h0 : (1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0 = (σ / 8) * q.1.2.1 0 := by simp; ring
    have h1 : (1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1 = (σ / 8) * q.1.2.1 1 := by simp; ring
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hR32, h0, h1]
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hq : handleToEuc4 q.1 = euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) := by
      simp [handleToEuc4]
    rw [hq, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ zero_lt_one q.1.1.1 q.1.2.1 hu]
    have hR1 : Rfun 1 = R_bot := by dsimp only [Rfun, R_bot]; ring
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hR1]
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u ≤ 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set α_z : ℝ := τ - childBWireSgnVal sgn * ε_t1 * Rfun r_u * Real.sin ((σ / 8) * w 1)
    set ψ_z : ℝ := φ + (σ / 8) * w 0
    set rad_z : ℝ := 1 + ε_s - ε_t0 * Rfun r_u * Real.cos ((σ / 8) * w 1)
    have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw1
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have hdexd : 0 < d_ex * d := mul_pos hdex0 hd0
    have hR_lo : 1 + d ≤ Rfun r_u := by dsimp only [Rfun]; nlinarith only [hdexd, hru32]
    have hR_hi : Rfun r_u ≤ R_bot := by dsimp only [Rfun, R_bot]; nlinarith only [hdexd, hru1]
    have hR_pos : 0 < Rfun r_u := by linarith
    have hcos_hi : Real.cos ((σ / 8) * w 1) ≤ 1 := Real.cos_le_one _
    have hcos_lo : 1 - d / 4 < Real.cos ((σ / 8) * w 1) := by
      have h1 := childBWire_one_sub_cos_le ((σ / 8) * w 1)
      have hsq : ((σ / 8) * w 1) ^ 2 ≤ (σ / 8) ^ 2 := by
        have hle : |w 1| ^ 2 ≤ 1 := by nlinarith only [abs_nonneg (w 1), hw1_abs]
        rw [sq_abs] at hle; nlinarith only [hle, sq_nonneg (σ / 8)]
      have hc1 : (σ / 8) ^ 2 / 2 < d / 4 := lt_of_lt_of_le hCos (min_le_left _ _)
      linarith
    have hrad_bot : 1 + ε_s - ε_t0 * R_bot ≤ rad_z := by
      dsimp only [rad_z]
      have hrc : Rfun r_u * Real.cos ((σ / 8) * w 1) ≤ R_bot := by nlinarith only [hR_pos, hR_hi, hcos_hi]
      nlinarith only [hrc, hp.hεt0_pos]
    have hrad_lo : 1 + μ / 2 < rad_z := lt_of_lt_of_le hLo hrad_bot
    have hrad_hi : rad_z < 1 + ε_s - ε_t0 := by
      dsimp only [rad_z]
      have hrc : 1 < Rfun r_u * Real.cos ((σ / 8) * w 1) := by nlinarith only [hR_lo, hcos_lo, hd0, hd16]
      nlinarith only [hrc, hp.hεt0_pos]
    have hrad_lt2 : rad_z < 2 := by linarith [hp.hεs_le, hp.hεt0_pos]
    have hrad_pos : 0 < rad_z := by linarith
    have hdir_n : ‖s31cCircleIso false s 1 θ_u‖ = 1 := by rw [s31cCircleIso_norm, hθu]
    have hInv := childBWire_merTubeChart4D_false_inv (α := α_z) (ψ := ψ_z) (r := rad_z) hrad_pos hrad_lt2 hdir_n
    have hα_lt : |α_z - τ| < δ_desc := by
      have hsub : α_z - τ = -(childBWireSgnVal sgn * ε_t1 * Rfun r_u * Real.sin ((σ / 8) * w 1)) := by
        dsimp only [α_z]; ring
      rw [hsub, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hR_pos]
      have hs : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have hεt1_nn : 0 ≤ ε_t1 := hp.hεt1_pos.le
      calc ε_t1 * Rfun r_u * |Real.sin ((σ / 8) * w 1)|
          ≤ ε_t1 * R_bot * (σ / 8) := by gcongr
        _ < δ_desc := hAng
    have hψ_lt : |ψ_z - φ| < δ_desc := by
      have hsub : ψ_z - φ = (σ / 8) * w 0 := by dsimp only [ψ_z]; ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hGval : G (WithLp.toLp 2 ![r_u, w 0, w 1]) = WithLp.toLp 2 ![α_z, ψ_z, rad_z] := rfl
    change _ ∧ _ ∧ _ ∧ _
    simp only [hGval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, ?_, ?_, α_z, hα_lt, hInv.1, ?_⟩
    · refine ⟨α_z, ψ_z, rad_z • s31cCircleIso false s 1 θ_u, hα_lt.le, hψ_lt.le, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]; exact hrad_lo.le
      · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]; exact hrad_hi.le
      · rw [s31cMerTubeChart4D_apply]; rfl
    · rw [hInv.2.2.2]; exact hrad_bot
    · rw [hInv.2.2.2]; exact hrad_hi
    · rw [hInv.2.2.2]
      have h1 : (α_z - τ) / ε_t1 = -(childBWireSgnVal sgn) * Rfun r_u * Real.sin ((σ / 8) * w 1) := by
        dsimp only [α_z]; field_simp [hp.hεt1_pos.ne']; ring
      have h2 : (1 + ε_s - rad_z) / ε_t0 = Rfun r_u * Real.cos ((σ / 8) * w 1) := by
        dsimp only [rad_z]; field_simp [hp.hεt0_pos.ne']; ring
      rw [h1, h2]
      have hsc := Real.sin_sq_add_cos_sq ((σ / 8) * w 1)
      have hsq : (-(childBWireSgnVal sgn) * Rfun r_u * Real.sin ((σ / 8) * w 1)) ^ 2 +
          (Rfun r_u * Real.cos ((σ / 8) * w 1)) ^ 2 = Rfun r_u ^ 2 := by
        have hs1 := childBWireSgnVal_sq sgn
        linear_combination (Rfun r_u ^ 2 * Real.sin ((σ / 8) * w 1) ^ 2) * hs1 + (Rfun r_u ^ 2) * hsc
      rw [hsq]
      nlinarith only [hR_pos, hR_hi]
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u < 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hdexd : 0 < d_ex * d := mul_pos hdex0 hd0
    have hR_gt : 1 + d < Rfun r_u := by dsimp only [Rfun]; nlinarith only [hdexd, hru32]
    have hR_le : Rfun r_u ≤ R_bot := by dsimp only [Rfun, R_bot]; nlinarith only [hdexd, hru1]
    have hR_lt2 : Rfun r_u < 2 := by dsimp only [R_bot] at hR_le; nlinarith only [hR_le, hd0, hd16, hdex0, hdex4]
    refine ⟨θ_u, w, Rfun r_u, hθu, hw1, hR_gt, hR_le, ?_⟩
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    rw [childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hθu (by linarith) hR_lt2]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

end TopCollar

/-! ## Section 2: Piece 2 (`T_flatten`) — Triangular Radial Flattening Below the `R_bot` Ellipse -/

section TopFlatten

theorem childBWire_topFlatten_piece4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc r_mid_f : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hrmid_lo : 1 + μ / 2 < r_mid_f)
    (hrmid_hi : r_mid_f < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < min (d / 4) (d_ex * d / 4)) :
    let R_bot : ℝ := 1 + (1 + d_ex) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1),
                             φ + (σ / 8) * q.1.2.1 0],
             (1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1)) • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1),
                             φ + (σ / 8) * q.1.2.1 0],
             r_mid_f • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        r_mid_f ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus,
        ∀ α : ℝ, |α - τ| < δ_desc → torusThickInvTheta z = rotAngle2D α torusAntiE0 →
          R_bot ^ 2 < ((α - τ) / ε_t1) ^ 2 + ((1 + ε_s - ‖torusThickInvV z‖) / ε_t0) ^ 2) := by
  intro R_bot
  let r_bot : ℝ → ℝ := fun w1 => 1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * w1)
  have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
  have hRbot_lt2 : R_bot < 3 / 2 := by dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4]
  have hrbot_gt : ∀ w1 : ℝ, r_mid_f < r_bot w1 := fun w1 => by
    dsimp only [r_bot]
    have hrc : R_bot * Real.cos ((σ / 8) * w1) ≤ R_bot := by nlinarith only [hRbot_pos, Real.cos_le_one ((σ / 8) * w1)]
    nlinarith only [hrc, hp.hεt0_pos, hrmid_hi]
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2),
                    φ + (σ / 8) * p 1,
                    (3 - 2 * p 0) * r_mid_f + (2 * p 0 - 2) * r_bot (p 2)]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 7 / 8 < p 0 ∧ p 0 < 13 / 8 ∧ |p 1| < 3 / 2 ∧ |p 2| < 3 / 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
       (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hp
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hp.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hp.2.2]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩
  have hrbot_cd : ContDiff ℝ ∞ r_bot :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))
    · exact contDiff_const.add (contDiff_const.mul hp1)
    · exact ((contDiff_const.sub (contDiff_const.mul hp0)).mul contDiff_const).add
        (((contDiff_const.mul hp0).sub contDiff_const).mul (hrbot_cd.comp hp2))
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hpU => by
    have hθd : HasFDerivAt (fun x : Euc 3 => (σ / 8) * x 2)
        ((σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (childBWire_proj3_hasFDerivAt 2 p).const_mul (σ / 8)
    have hsind : HasFDerivAt (fun x : Euc 3 => Real.sin ((σ / 8) * x 2))
        ((Real.cos ((σ / 8) * p 2) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_sin ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    have hcosd : HasFDerivAt (fun x : Euc 3 => Real.cos ((σ / 8) * x 2))
        ((-(Real.sin ((σ / 8) * p 2)) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_cos ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    set b_v : ℝ := -(childBWireSgnVal sgn * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2))
    set c_v : ℝ := 2 * (r_bot (p 2) - r_mid_f)
    set d_v : ℝ := (2 * p 0 - 2) * (ε_t0 * R_bot * (σ / 8) * Real.sin ((σ / 8) * p 2))
    have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
        ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         b_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have h := (hsind.const_mul (childBWireSgnVal sgn * ε_t1 * R_bot)).const_sub τ
      refine h.congr_fderiv ?_
      ext v; simp [smul_apply, b_v]; ring
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have h := ((childBWire_proj3_hasFDerivAt 1 p).const_mul (σ / 8)).const_add φ
      refine h.congr_fderiv ?_; ext v; simp [smul_apply]
    have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
        (c_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         d_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have hp0_d := childBWire_proj3_hasFDerivAt 0 p
      have ht1 := ((hp0_d.const_mul 2).const_sub 3).mul_const r_mid_f
      have ht2a := (hp0_d.const_mul 2).sub_const 2
      have ht2b := (hcosd.const_mul (ε_t0 * R_bot)).const_sub (1 + ε_s)
      have hsum := ht1.add (ht2a.mul ht2b)
      refine hsum.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, c_v, d_v, r_bot]; ring
    have hcos_pos : 0 < Real.cos ((σ / 8) * p 2) := by
      have hpi := Real.two_le_pi
      exact Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith only [(abs_lt.mp hpU.2.2.2).1, hσ0, hσ1, hpi],
         by nlinarith only [(abs_lt.mp hpU.2.2.2).2, hσ0, hσ1, hpi]⟩
    have hbv : b_v ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (childBWireSgnVal_ne_zero sgn) hp.hεt1_pos.ne') hRbot_pos.ne') (by positivity)) hcos_pos.ne')
    have hcv : c_v ≠ 0 := by dsimp only [c_v]; linarith [hrbot_gt (p 2)]
    have hdet : (0 : ℝ) * d_v - b_v * c_v ≠ 0 := by
      rw [zero_mul, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero hbv hcv)
    exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hpU)).differentiableAt (by simp))
      h0d h1d h2d (by positivity) hdet
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hpD q hq hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp1 : p 1 = q 1 := mul_left_cancel₀ (by positivity : σ / 8 ≠ 0) (by linarith)
    have hsin' : Real.sin ((σ / 8) * p 2) = Real.sin ((σ / 8) * q 2) :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (childBWireSgnVal_ne_zero sgn) hp.hεt1_pos.ne') hRbot_pos.ne')
        (by linarith)
    have hp2_abs : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
    have hq2_abs : |q 2| ≤ 1 := by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hq.2.2]
    have hpi := Real.two_le_pi
    have harg_p : (σ / 8) * p 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith only [(abs_le.mp hp2_abs).1, hσ0, hσ1, hpi],
       by nlinarith only [(abs_le.mp hp2_abs).2, hσ0, hσ1, hpi]⟩
    have harg_q : (σ / 8) * q 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith only [(abs_le.mp hq2_abs).1, hσ0, hσ1, hpi],
       by nlinarith only [(abs_le.mp hq2_abs).2, hσ0, hσ1, hpi]⟩
    have hp2 : p 2 = q 2 := mul_left_cancel₀ (by positivity : σ / 8 ≠ 0) (by
      rw [← Real.arcsin_sin harg_p.1 harg_p.2, ← Real.arcsin_sin harg_q.1 harg_q.2, hsin'])
    rw [hp2] at h2
    have hdiff : 0 < r_bot (q 2) - r_mid_f := sub_pos.mpr (hrbot_gt (q 2))
    have hp0 : p 0 = q 0 := by
      have : (2 * (p 0 - q 0)) * (r_bot (q 2) - r_mid_f) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hdiff.ne'
      linarith
    ext i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hp' => by
    have hs1 : |Real.sin ((σ / 8) * p 2)| ≤ 1 := Real.abs_sin_le_one _
    have hc1 : |Real.cos ((σ / 8) * p 2)| ≤ 1 := Real.abs_cos_le_one _
    have hε1 : ε_t1 ≤ 1 / 64 := by linarith [hp.hεt1_le, hp.hεs_le]
    have hε0 : ε_t0 ≤ 1 / 64 := by linarith [hp.hεt0_le, hε1]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hRbot_le2 : R_bot ≤ 2 := by linarith only [hRbot_lt2]
    have hεt1_nn : 0 ≤ ε_t1 := hp.hεt1_pos.le
    have hεt0_nn : 0 ≤ ε_t0 := hp.hεt0_pos.le
    have hprod1 : |childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤ 1 / 16 := by
      rw [abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * p 2)|
          ≤ (1 / 64) * 2 * 1 := by gcongr
        _ ≤ 1 / 16 := by norm_num
    have hrbot_le : r_bot (p 2) ≤ 1 + ε_s + 1 / 16 := by
      dsimp only [r_bot]
      have : |ε_t0 * R_bot * Real.cos ((σ / 8) * p 2)| ≤ 1 / 16 := by
        rw [abs_mul, abs_mul, abs_of_pos hp.hεt0_pos, abs_of_pos hRbot_pos]
        calc ε_t0 * R_bot * |Real.cos ((σ / 8) * p 2)|
            ≤ (1 / 64) * 2 * 1 := by gcongr
          _ ≤ 1 / 16 := by norm_num
      linarith [(abs_le.mp this).1]
    have hdiff_le : r_bot (p 2) - r_mid_f ≤ 1 / 8 := by linarith [hp.hεs_le, hrmid_lo, hμ]
    have hdiff_pos : 0 < r_bot (p 2) - r_mid_f := sub_pos.mpr (hrbot_gt (p 2))
    have hg2_eq : (3 - 2 * p 0) * r_mid_f + (2 * p 0 - 2) * r_bot (p 2) =
        r_mid_f + (2 * p 0 - 2) * (r_bot (p 2) - r_mid_f) := by ring
    refine ⟨by linarith [(abs_le.mp hτ).1, (abs_le.mp hprod1).2],
      by linarith [(abs_le.mp hτ).2, (abs_le.mp hprod1).1, Real.two_le_pi],
      abs_lt.mpr ⟨by nlinarith only [(abs_le.mp hφ).1, (abs_lt.mp hp'.2.2.1).1, hσ0, hσ1],
                  by nlinarith only [(abs_le.mp hφ).2, (abs_lt.mp hp'.2.2.1).2, hσ0, hσ1]⟩,
      by rw [hg2_eq]; nlinarith only [hp'.1, hp'.2.1, hrmid_lo, hμ, hdiff_le, hdiff_pos],
      by rw [hg2_eq]; nlinarith only [hp'.1, hp'.2.1, hrmid_hi, hp.hεs_le, hp.hεt0_pos, hRbot_pos, hdiff_le, hdiff_pos]⟩
  let A := childBWire_regAnn_of_3D s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ (by norm_num : (0 : ℝ) < 3 / 2) q.1.1.1 q.1.2.1 hu]
    dsimp only [G, r_bot]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    congr 2; congr 1; ring
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hq : handleToEuc4 q.1 = euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) := by
      simp [handleToEuc4]
    rw [hq, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ zero_lt_one q.1.1.1 q.1.2.1 hu]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    congr 2; congr 1; ring
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u ≤ 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu]
    set α_z : ℝ := τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)
    set ψ_z : ℝ := φ + (σ / 8) * w 0
    set rad_z : ℝ := (3 - 2 * r_u) * r_mid_f + (2 * r_u - 2) * r_bot (w 1)
    have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw1
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have hcos_lo : 1 - d_ex * d / 4 < Real.cos ((σ / 8) * w 1) := by
      have h1 := childBWire_one_sub_cos_le ((σ / 8) * w 1)
      have hsq : ((σ / 8) * w 1) ^ 2 ≤ (σ / 8) ^ 2 := by
        have hle : |w 1| ^ 2 ≤ 1 := by nlinarith only [abs_nonneg (w 1), hw1_abs]
        rw [sq_abs] at hle; nlinarith only [hle, sq_nonneg (σ / 8)]
      have hc2 : (σ / 8) ^ 2 / 2 < d_ex * d / 4 := lt_of_lt_of_le hCos (min_le_right _ _)
      linarith
    have hrbot_lt : r_bot (w 1) < 1 + ε_s - (1 + d) * ε_t0 := by
      dsimp only [r_bot, R_bot]
      have hdexd : 0 < d_ex * d := mul_pos hdex0 hd0
      have hdexd_le : d_ex * d ≤ 1 / 64 := by nlinarith only [hd0, hd16, hdex0, hdex4]
      have h1 : (1 + (1 + d_ex) * d) * (1 - d_ex * d / 4) > 1 + d := by
        nlinarith only [hd0, hd16, hdex0, hdex4, hdexd, hdexd_le]
      have h2 : (1 + (1 + d_ex) * d) * (1 - d_ex * d / 4) < (1 + (1 + d_ex) * d) * Real.cos ((σ / 8) * w 1) :=
        mul_lt_mul_of_pos_left hcos_lo (by linarith)
      have : 1 + d < (1 + (1 + d_ex) * d) * Real.cos ((σ / 8) * w 1) := h1.trans h2
      nlinarith only [this, hp.hεt0_pos]
    have hrad_ge : r_mid_f ≤ rad_z := by
      have hre : rad_z = r_mid_f + (2 * r_u - 2) * (r_bot (w 1) - r_mid_f) := by dsimp only [rad_z]; ring
      rw [hre]; nlinarith only [hru1, hrbot_gt (w 1)]
    have hrad_le : rad_z ≤ r_bot (w 1) := by
      have hre : r_bot (w 1) - rad_z = (3 - 2 * r_u) * (r_bot (w 1) - r_mid_f) := by dsimp only [rad_z]; ring
      nlinarith only [hre, hru32, hrbot_gt (w 1)]
    have hrad_hi : rad_z < 1 + ε_s - (1 + d) * ε_t0 := lt_of_le_of_lt hrad_le hrbot_lt
    have hrad_pos : 0 < rad_z := by linarith
    have hrad_lt2 : rad_z < 2 := by nlinarith only [hrad_hi, hp.hεs_le, hp.hεt0_pos, hd0]
    have hdir_n : ‖s31cCircleIso false s 1 θ_u‖ = 1 := by rw [s31cCircleIso_norm, hθu]
    have hInv := childBWire_merTubeChart4D_false_inv (α := α_z) (ψ := ψ_z) (r := rad_z) hrad_pos hrad_lt2 hdir_n
    have hα_lt : |α_z - τ| < δ_desc := by
      have hsub : α_z - τ = -(childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)) := by
        dsimp only [α_z]; ring
      rw [hsub, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have hεt1R_nn : 0 ≤ ε_t1 * R_bot := mul_nonneg hp.hεt1_pos.le hRbot_pos.le
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * w 1)|
          ≤ ε_t1 * R_bot * (σ / 8) := by gcongr
        _ < δ_desc := hAng
    have hψ_lt : |ψ_z - φ| < δ_desc := by
      have hsub : ψ_z - φ = (σ / 8) * w 0 := by dsimp only [ψ_z]; ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hGval : G (WithLp.toLp 2 ![r_u, w 0, w 1]) = WithLp.toLp 2 ![α_z, ψ_z, rad_z] := rfl
    change _ ∧ _ ∧ _
    simp only [hGval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, by rw [hInv.2.2.2]; exact hrad_ge, by rw [hInv.2.2.2]; exact hrad_hi⟩
    refine ⟨α_z, ψ_z, rad_z • s31cCircleIso false s 1 θ_u, hα_lt.le, hψ_lt.le, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]; linarith
    · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]; nlinarith only [hrad_hi, hp.hεt0_pos, hd0]
    · rw [s31cMerTubeChart4D_apply]; rfl
  · rintro _ ⟨z, hz, rfl⟩ α hα_lt hθ_eq
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u < 3 / 2 := hz.2.1
    have hw1 : ‖w‖ ≤ 1 := hz.2.2
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      contDiff_const _ hru0 θ_u w hθu] at hθ_eq ⊢
    set α_z : ℝ := τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)
    set ψ_z : ℝ := φ + (σ / 8) * w 0
    set rad_z : ℝ := (3 - 2 * r_u) * r_mid_f + (2 * r_u - 2) * r_bot (w 1)
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have hrad_ge : r_mid_f ≤ rad_z := by
      have hre : rad_z = r_mid_f + (2 * r_u - 2) * (r_bot (w 1) - r_mid_f) := by dsimp only [rad_z]; ring
      rw [hre]; nlinarith only [hru1, hrbot_gt (w 1)]
    have hrad_lt_bot : rad_z < r_bot (w 1) := by
      have hre : r_bot (w 1) - rad_z = (3 - 2 * r_u) * (r_bot (w 1) - r_mid_f) := by dsimp only [rad_z]; ring
      nlinarith only [hre, hru32, hrbot_gt (w 1)]
    have hrad_pos : 0 < rad_z := by linarith
    have hrad_lt2 : rad_z < 2 := by
      have hc : Real.cos ((σ / 8) * w 1) ≥ 0 := Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith only [(abs_le.mp hw1_abs).1, hσ0, hσ1, Real.two_le_pi],
         by nlinarith only [(abs_le.mp hw1_abs).2, hσ0, hσ1, Real.two_le_pi]⟩
      have hprod_nn : 0 ≤ ε_t0 * R_bot * Real.cos ((σ / 8) * w 1) :=
        mul_nonneg (mul_nonneg hp.hεt0_pos.le hRbot_pos.le) hc
      dsimp only [r_bot] at hrad_lt_bot
      linarith only [hrad_lt_bot, hp.hεs_le, hprod_nn]
    have hdir_n : ‖s31cCircleIso false s 1 θ_u‖ = 1 := by rw [s31cCircleIso_norm, hθu]
    have hInv := childBWire_merTubeChart4D_false_inv (α := α_z) (ψ := ψ_z) (r := rad_z) hrad_pos hrad_lt2 hdir_n
    have hGval : G (WithLp.toLp 2 ![r_u, w 0, w 1]) = WithLp.toLp 2 ![α_z, ψ_z, rad_z] := rfl
    simp only [hGval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hθ_eq ⊢
    rw [hInv.1] at hθ_eq
    have hα_z_lt : |α_z - τ| < δ_desc := by
      have hsub : α_z - τ = -(childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)) := by
        dsimp only [α_z]; ring
      rw [hsub, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have hεt1R_nn : 0 ≤ ε_t1 * R_bot := mul_nonneg hp.hεt1_pos.le hRbot_pos.le
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * w 1)|
          ≤ ε_t1 * R_bot * (σ / 8) := by gcongr
        _ < δ_desc := hAng
    have hα_eq : α = α_z := by
      have hsin : Real.sin α_z = Real.sin α := by
        have := congrArg (fun v : Euc 2 => -v 1) hθ_eq
        simpa [rotAngle2D_torusAntiE0] using this
      have hpi := Real.two_le_pi
      have h1 : α_z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [(abs_le.mp hτ).1, (abs_lt.mp hα_z_lt).1],
         by linarith [(abs_le.mp hτ).2, (abs_lt.mp hα_z_lt).2]⟩
      have h2 : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [(abs_le.mp hτ).1, (abs_lt.mp hα_lt).1],
         by linarith [(abs_le.mp hτ).2, (abs_lt.mp hα_lt).2]⟩
      rw [← Real.arcsin_sin h1.1 h1.2, ← Real.arcsin_sin h2.1 h2.2, hsin]
    rw [hα_eq, hInv.2.2.2]
    have h1 : (α_z - τ) / ε_t1 = -(childBWireSgnVal sgn) * R_bot * Real.sin ((σ / 8) * w 1) := by
      dsimp only [α_z]; field_simp [hp.hεt1_pos.ne']; ring
    have hcos_pos : 0 < Real.cos ((σ / 8) * w 1) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith only [(abs_le.mp hw1_abs).1, hσ0, hσ1, Real.two_le_pi],
         by nlinarith only [(abs_le.mp hw1_abs).2, hσ0, hσ1, Real.two_le_pi]⟩
    have h2 : R_bot * Real.cos ((σ / 8) * w 1) < (1 + ε_s - rad_z) / ε_t0 := by
      rw [lt_div_iff₀ hp.hεt0_pos]; dsimp only [r_bot] at hrad_lt_bot; linarith
    have hsc := Real.sin_sq_add_cos_sq ((σ / 8) * w 1)
    have hsq : (-(childBWireSgnVal sgn) * R_bot * Real.sin ((σ / 8) * w 1)) ^ 2 +
        (R_bot * Real.cos ((σ / 8) * w 1)) ^ 2 = R_bot ^ 2 := by
      have hs1 := childBWireSgnVal_sq sgn
      linear_combination (R_bot ^ 2 * Real.sin ((σ / 8) * w 1) ^ 2) * hs1 + (R_bot ^ 2) * hsc
    rw [h1]
    nlinarith only [hsq, h2, mul_pos hRbot_pos hcos_pos]

end TopFlatten


#print axioms childBWire_topCollar_piece4D
#print axioms childBWire_topFlatten_piece4D

end Poincare4DModern.Core
