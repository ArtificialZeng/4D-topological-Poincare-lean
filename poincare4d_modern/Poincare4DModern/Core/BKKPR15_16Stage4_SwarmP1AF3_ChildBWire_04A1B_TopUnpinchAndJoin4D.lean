import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1A_TopCollarAndFlatten4D

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 3: Piece 3 (`T_unpinch`) — Flat-`r` Triangular Frame Straightening & `s31cCircleIso` Unpinch -/

section TopUnpinch

theorem childBWire_topUnpinch_piece4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc δ_top r_flat r_mid_f : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hδtop0 : 0 < δ_top) (hδtop_lt : δ_top < δ_desc)
    (hrflat_lo : 1 + μ / 2 < r_flat)
    (hrflat_lt : r_flat < r_mid_f)
    (hrmid_hi : r_mid_f < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc) :
    let R_bot : ℝ := 1 + (1 + d_ex) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1),
                             φ + (σ / 8) * q.1.2.1 0],
             r_mid_f • s31cCircleIso false s 1 q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * δ_top * q.1.2.1 1,
                             φ + δ_top * q.1.2.1 0],
             r_flat • q.1.1.1))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        r_flat ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_mid_f) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus, ‖torusThickInvV z‖ < r_mid_f) := by
  intro R_bot
  have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
  have hRbot_lt2 : R_bot < 3 / 2 := by dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4]
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - 1))
  have hχ_cd : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ_01 : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_1 : χ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hχ_32 : χ (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ - childBWireSgnVal sgn *
                      ((1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)),
                    φ + ((1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)) * p 1,
                    (3 - 2 * p 0) * r_flat + (2 * p 0 - 2) * r_mid_f]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 7 / 8 < p 0 ∧ p 0 < 13 / 8 ∧ |p 1| < 3 / 2 ∧ |p 2| < 3 / 2}
  have hU3_open : IsOpen U_3 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const).inter
       (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)))
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    intro p hpD
    have h1 : |p 1| ≤ 1 := by nlinarith only [sq_abs (p 1), sq_nonneg (p 2), hpD.2.2]
    have h2 : |p 2| ≤ 1 := by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2]
    exact ⟨by linarith [hpD.1], by linarith [hpD.2.1], by linarith, by linarith⟩
  have hG_cd : ContDiffOn ℝ ∞ G U_3 := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hχ0 : ContDiff ℝ ∞ (fun p : Euc 3 => χ (p 0)) := hχ_cd.comp hp0
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contDiffOn
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul
        ((((contDiff_const.sub hχ0).mul contDiff_const).mul hp2).add
         (((hχ0.mul contDiff_const).mul contDiff_const).mul (Real.contDiff_sin.comp (contDiff_const.mul hp2)))))
    · exact contDiff_const.add
        ((((contDiff_const.sub hχ0).mul contDiff_const).add (hχ0.mul contDiff_const)).mul hp1)
    · exact ((contDiff_const.sub (contDiff_const.mul hp0)).mul contDiff_const).add
        (((contDiff_const.mul hp0).sub contDiff_const).mul contDiff_const)
  have hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p) := fun p hpU => by
    have hχd : HasFDerivAt (fun x : Euc 3 => χ (x 0))
        ((deriv χ (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
      have h1 : HasDerivAt χ (deriv χ (p 0)) (p 0) := (hχ_cd.differentiable (by simp) (p 0)).hasDerivAt
      exact h1.comp_hasFDerivAt p (childBWire_proj3_hasFDerivAt 0 p)
    have hθd : HasFDerivAt (fun x : Euc 3 => (σ / 8) * x 2)
        ((σ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
      (childBWire_proj3_hasFDerivAt 2 p).const_mul (σ / 8)
    have hsind : HasFDerivAt (fun x : Euc 3 => Real.sin ((σ / 8) * x 2))
        ((Real.cos ((σ / 8) * p 2) * (σ / 8)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      refine ((Real.hasDerivAt_sin ((σ / 8) * p 2)).comp_hasFDerivAt p hθd).congr_fderiv ?_
      ext v; simp [smul_apply]; ring
    set a_v : ℝ := -(childBWireSgnVal sgn * deriv χ (p 0) *
      (ε_t1 * R_bot * Real.sin ((σ / 8) * p 2) - δ_top * p 2))
    set b_v : ℝ := -(childBWireSgnVal sgn *
      ((1 - χ (p 0)) * δ_top + χ (p 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)))
    set e_v : ℝ := deriv χ (p 0) * (σ / 8 - δ_top) * p 1
    set f_v : ℝ := (1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)
    set c_v : ℝ := 2 * (r_mid_f - r_flat)
    have h0d : HasFDerivAt (fun x : Euc 3 => (G x) 0)
        (a_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         b_v • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have ht1 := ((hχd.const_sub 1).mul_const δ_top).mul (childBWire_proj3_hasFDerivAt 2 p)
      have ht2 := ((hχd.mul_const ε_t1).mul_const R_bot).mul hsind
      have hsub := ((ht1.add ht2).const_mul (childBWireSgnVal sgn)).const_sub τ
      refine hsub.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, a_v, b_v]; ring
    have h1d : HasFDerivAt (fun x : Euc 3 => (G x) 1)
        (e_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         f_v • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) p := by
      have hcoef := ((hχd.const_sub 1).mul_const δ_top).add (hχd.mul_const (σ / 8))
      have h := (hcoef.mul (childBWire_proj3_hasFDerivAt 1 p)).const_add φ
      refine h.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, e_v, f_v]; ring
    have h2d : HasFDerivAt (fun x : Euc 3 => (G x) 2)
        (c_v • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
      have hp0_d := childBWire_proj3_hasFDerivAt 0 p
      have h := (((hp0_d.const_mul 2).const_sub 3).mul_const r_flat).add
        (((hp0_d.const_mul 2).sub_const 2).mul_const r_mid_f)
      refine h.congr_fderiv ?_
      ext v; simp [smul_apply, add_apply, c_v]; ring
    have hcos_pos : 0 < Real.cos ((σ / 8) * p 2) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith only [(abs_lt.mp hpU.2.2.2).1, hσ0, hσ1, Real.two_le_pi],
         by nlinarith only [(abs_lt.mp hpU.2.2.2).2, hσ0, hσ1, Real.two_le_pi]⟩
    have ⟨hχ0, hχ1⟩ := hχ_01 (p 0)
    have hfv_pos : 0 < f_v := by
      dsimp only [f_v]
      have hmin : 0 < min δ_top (σ / 8) := lt_min hδtop0 (by positivity)
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (σ / 8), min_le_right δ_top (σ / 8)]
    have hbv_in_pos : 0 < (1 - χ (p 0)) * δ_top + χ (p 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) := by
      have h2pos : 0 < ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2) :=
        mul_pos (mul_pos (mul_pos hp.hεt1_pos hRbot_pos) (by positivity)) hcos_pos
      have hmin : 0 < min δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)) := lt_min hδtop0 h2pos
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2)),
        min_le_right δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * p 2))]
    have hbv : b_v ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (childBWireSgnVal_ne_zero sgn) hbv_in_pos.ne')
    have hcv : c_v ≠ 0 := by dsimp only [c_v]; linarith
    have hdet : a_v * (0 : ℝ) - b_v * c_v ≠ 0 := by
      rw [mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero hbv hcv)
    exact childBWire_bij3D_of_block ((hG_cd.contDiffAt (hU3_open.mem_nhds hpU)).differentiableAt (by simp))
      h0d h1d h2d hfv_pos.ne' hdet
  have hG_inj : Set.InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hpD q hq hEq
    have h0 := congrArg (fun v : Euc 3 => v 0) hEq
    have h1 := congrArg (fun v : Euc 3 => v 1) hEq
    have h2 := congrArg (fun v : Euc 3 => v 2) hEq
    dsimp only [G] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp0 : p 0 = q 0 := by
      have : (2 * (p 0 - q 0)) * (r_mid_f - r_flat) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right (by linarith)
      linarith
    rw [hp0] at h0 h1
    have ⟨hχ0, hχ1⟩ := hχ_01 (q 0)
    have hfv_pos : 0 < (1 - χ (q 0)) * δ_top + χ (q 0) * (σ / 8) := by
      have hmin : 0 < min δ_top (σ / 8) := lt_min hδtop0 (by positivity)
      nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (σ / 8), min_le_right δ_top (σ / 8)]
    have hp1 : p 1 = q 1 := mul_left_cancel₀ hfv_pos.ne' (by linarith)
    let g_w : ℝ → ℝ := fun w =>
      (1 - χ (q 0)) * δ_top * w + χ (q 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * w)
    have hgw_eq : g_w (p 2) = g_w (q 2) := mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) (by
      dsimp only [g_w]; linarith)
    have hgw_mono : StrictMonoOn g_w (Set.Icc (-1 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) ?_ ?_
      · exact ((continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
      · intro w hw
        have hderiv : HasDerivAt g_w
            ((1 - χ (q 0)) * δ_top + χ (q 0) * ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * w)) w := by
          have h1' := ((hasDerivAt_id w).const_mul ((1 - χ (q 0)) * δ_top))
          have h2' := ((Real.hasDerivAt_sin ((σ / 8) * w)).comp w ((hasDerivAt_id w).const_mul (σ / 8))).const_mul
            (χ (q 0) * ε_t1 * R_bot)
          exact (h1'.add h2').congr_deriv (by ring)
        rw [hderiv.deriv]
        have hw' : w ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hw
        have hcos_pos : 0 < Real.cos ((σ / 8) * w) :=
          Real.cos_pos_of_mem_Ioo
            ⟨by nlinarith only [hw'.1, hσ0, hσ1, Real.two_le_pi],
             by nlinarith only [hw'.2, hσ0, hσ1, Real.two_le_pi]⟩
        have h2pos : 0 < ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * w) :=
          mul_pos (mul_pos (mul_pos hp.hεt1_pos hRbot_pos) (by positivity)) hcos_pos
        have hmin : 0 < min δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * w)) := lt_min hδtop0 h2pos
        nlinarith only [hmin, hχ0, hχ1, min_le_left δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * w)),
          min_le_right δ_top (ε_t1 * R_bot * (σ / 8) * Real.cos ((σ / 8) * w))]
    have hp2_mem : p 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by nlinarith only [sq_abs (p 2), sq_nonneg (p 1), hpD.2.2])
    have hq2_mem : q 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by nlinarith only [sq_abs (q 2), sq_nonneg (q 1), hq.2.2])
    have hp2 : p 2 = q 2 := hgw_mono.injOn hp2_mem hq2_mem hgw_eq
    ext i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  have hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2 := fun p hp' => by
    have ⟨hχ0, hχ1⟩ := hχ_01 (p 0)
    have hs1 : |Real.sin ((σ / 8) * p 2)| ≤ 1 := Real.abs_sin_le_one _
    have hε1 : ε_t1 ≤ 1 / 64 := by linarith [hp.hεt1_le, hp.hεs_le]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hp2_lt : |p 2| < 3 / 2 := hp'.2.2.2
    have hterm1 : |(1 - χ (p 0)) * δ_top * p 2| ≤ 3 / 32 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hδtop0]
      have h1 : (1 - χ (p 0)) * δ_top ≤ 1 / 16 := by nlinarith only [hχ0, hχ1, hδtop0, hδtop_lt, hδdesc16]
      calc (1 - χ (p 0)) * δ_top * |p 2| ≤ (1 / 16) * (3 / 2) := by gcongr
        _ = 3 / 32 := by norm_num
    have hterm2 : |χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2)| ≤ 1 / 16 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hRbot_le2 : R_bot ≤ 2 := by linarith only [hRbot_lt2]
      have hεt1_nn : 0 ≤ ε_t1 := hp.hεt1_pos.le
      calc χ (p 0) * ε_t1 * R_bot * |Real.sin ((σ / 8) * p 2)|
          ≤ 1 * (1 / 64) * 2 * 1 := by gcongr
        _ ≤ 1 / 16 := by norm_num
    have hcomb0 : |childBWireSgnVal sgn *
        ((1 - χ (p 0)) * δ_top * p 2 + χ (p 0) * ε_t1 * R_bot * Real.sin ((σ / 8) * p 2))| ≤ 3 / 16 := by
      rw [abs_mul, childBWireSgnVal_abs, one_mul]
      exact (abs_add_le _ _).trans (by linarith)
    have hcomb1 : |((1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)) * p 1| ≤ 3 / 16 := by
      have hcoef_nn : 0 ≤ (1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8) := by nlinarith only [hδtop0, hσ0, hχ0, hχ1]
      have hcoef_le : (1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8) ≤ 1 / 8 := by
        nlinarith only [hδtop_lt, hδdesc16, hσ1, hχ0, hχ1]
      rw [abs_mul, abs_of_nonneg hcoef_nn]
      calc ((1 - χ (p 0)) * δ_top + χ (p 0) * (σ / 8)) * |p 1|
          ≤ (1 / 8) * (3 / 2) := by gcongr; exact hp'.2.2.1.le
        _ = 3 / 16 := by norm_num
    have hdiff_le : r_mid_f - r_flat ≤ 1 / 16 := by
      have hpos_prod : 0 ≤ ε_t0 * (1 + (1 + d_ex) * d) := mul_nonneg hp.hεt0_pos.le hRbot_pos.le
      linarith only [hrmid_hi, hp.hεs_le, hpos_prod, hrflat_lo, hμ]
    have hdiff_pos : 0 < r_mid_f - r_flat := sub_pos.mpr hrflat_lt
    have hg2_eq : (3 - 2 * p 0) * r_flat + (2 * p 0 - 2) * r_mid_f =
        r_flat + (2 * p 0 - 2) * (r_mid_f - r_flat) := by ring
    refine ⟨by linarith [(abs_le.mp hτ).1, (abs_le.mp hcomb0).2],
      by linarith [(abs_le.mp hτ).2, (abs_le.mp hcomb0).1, Real.two_le_pi],
      abs_lt.mpr ⟨by linarith [(abs_le.mp hφ).1, (abs_le.mp hcomb1).1],
                  by linarith [(abs_le.mp hφ).2, (abs_le.mp hcomb1).2]⟩,
      by rw [hg2_eq]; nlinarith only [hp'.1, hp'.2.1, hrflat_lo, hμ, hdiff_le, hdiff_pos],
      by rw [hg2_eq]; nlinarith only [hp'.1, hp'.2.1, hrmid_hi, hp.hεs_le, hp.hεt0_pos, hRbot_pos, hdiff_le, hdiff_pos]⟩
  let A := childBWire_regAnn_of_3D s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box hχ_cd hχ_01
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      hχ_cd hχ_01 (by norm_num : (0 : ℝ) < 3 / 2) q.1.1.1 q.1.2.1 hu]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hχ_32]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp <;> ring
    · congr 1; ring
  · intro q
    have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hq : handleToEuc4 q.1 = euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) := by
      simp [handleToEuc4]
    rw [hq, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      hχ_cd hχ_01 zero_lt_one q.1.1.1 q.1.2.1 hu]
    dsimp only [G]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hχ_1, s31cCircleIso_zero]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp <;> ring
    · congr 1; ring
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
      hχ_cd hχ_01 hru0 θ_u w hθu]
    set α_z : ℝ := τ - childBWireSgnVal sgn *
      ((1 - χ r_u) * δ_top * w 1 + χ r_u * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1))
    set ψ_z : ℝ := φ + ((1 - χ r_u) * δ_top + χ r_u * (σ / 8)) * w 0
    set rad_z : ℝ := (3 - 2 * r_u) * r_flat + (2 * r_u - 2) * r_mid_f
    have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 2)).trans hw1
    have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw1
    have ⟨hχ0, hχ1⟩ := hχ_01 r_u
    have hrad_ge : r_flat ≤ rad_z := by
      have hre : rad_z = r_flat + (2 * r_u - 2) * (r_mid_f - r_flat) := by dsimp only [rad_z]; ring
      rw [hre]; nlinarith only [hru1, hrflat_lt]
    have hrad_le : rad_z ≤ r_mid_f := by
      have hre : r_mid_f - rad_z = (3 - 2 * r_u) * (r_mid_f - r_flat) := by dsimp only [rad_z]; ring
      nlinarith only [hre, hru32, hrflat_lt]
    have hrad_pos : 0 < rad_z := by linarith
    have hrad_lt2 : rad_z < 2 := by nlinarith only [hrad_le, hrmid_hi, hp.hεs_le, hp.hεt0_pos, hRbot_pos]
    have hdir_n : ‖s31cCircleIso false s (χ r_u) θ_u‖ = 1 := by rw [s31cCircleIso_norm, hθu]
    have hInv := childBWire_merTubeChart4D_false_inv (α := α_z) (ψ := ψ_z) (r := rad_z) hrad_pos hrad_lt2 hdir_n
    have hα_lt : |α_z - τ| < δ_desc := by
      have hsub : α_z - τ = -(childBWireSgnVal sgn *
          ((1 - χ r_u) * δ_top * w 1 + χ r_u * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1))) := by
        dsimp only [α_z]; ring
      rw [hsub, abs_neg, abs_mul, childBWireSgnVal_abs, one_mul]
      have hs : |Real.sin ((σ / 8) * w 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have ht1 : |(1 - χ r_u) * δ_top * w 1| ≤ (1 - χ r_u) * δ_top := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hδtop0]
        exact mul_le_of_le_one_right (by nlinarith only [hχ1, hδtop0]) hw1_abs
      have ht2 : |χ r_u * ε_t1 * R_bot * Real.sin ((σ / 8) * w 1)| ≤ χ r_u * (ε_t1 * R_bot * (σ / 8)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos,
          mul_assoc (χ r_u), mul_assoc (χ r_u)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (mul_pos hp.hεt1_pos hRbot_pos).le) hχ0
      have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hmax : (1 - χ r_u) * δ_top + χ r_u * (ε_t1 * R_bot * (σ / 8)) < δ_desc := by
        have hmx : max δ_top (ε_t1 * R_bot * (σ / 8)) < δ_desc := max_lt hδtop_lt hAng
        nlinarith only [hmx, hχ0, hχ1, le_max_left δ_top (ε_t1 * R_bot * (σ / 8)),
          le_max_right δ_top (ε_t1 * R_bot * (σ / 8))]
      linarith
    have hψ_lt : |ψ_z - φ| < δ_desc := by
      have hsub : ψ_z - φ = ((1 - χ r_u) * δ_top + χ r_u * (σ / 8)) * w 0 := by dsimp only [ψ_z]; ring
      rw [hsub, abs_mul, abs_of_nonneg (by nlinarith only [hδtop0, hσ0, hχ0, hχ1])]
      have hmx : max δ_top (σ / 8) < δ_desc := max_lt hδtop_lt hPhi
      have hc : (1 - χ r_u) * δ_top + χ r_u * (σ / 8) < δ_desc := by
        nlinarith only [hmx, hχ0, hχ1, le_max_left δ_top (σ / 8), le_max_right δ_top (σ / 8)]
      calc ((1 - χ r_u) * δ_top + χ r_u * (σ / 8)) * |w 0|
          ≤ ((1 - χ r_u) * δ_top + χ r_u * (σ / 8)) * 1 :=
            mul_le_mul_of_nonneg_left hw0_abs (by nlinarith only [hδtop0, hσ0, hχ0, hχ1])
        _ < δ_desc := by linarith only [hc]
    have hGval : G (WithLp.toLp 2 ![r_u, w 0, w 1]) = WithLp.toLp 2 ![α_z, ψ_z, rad_z] := rfl
    change _ ∧ _ ∧ _
    simp only [hGval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨?_, by rw [hInv.2.2.2]; exact hrad_ge, by rw [hInv.2.2.2]; exact hrad_le⟩
    refine ⟨α_z, ψ_z, rad_z • s31cCircleIso false s (χ r_u) θ_u, hα_lt.le, hψ_lt.le, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]; linarith
    · rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hdir_n, mul_one]
      have : 1 + ε_s - ε_t0 * R_bot < 1 + ε_s - ε_t0 := by
        have h1R : 1 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
        nlinarith only [hp.hεt0_pos, h1R]
      linarith
    · rw [s31cMerTubeChart4D_apply]; rfl
  · rintro _ ⟨z, hz, rfl⟩
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r_u := ‖u‖
    let θ_u := r_u⁻¹ • u
    have hru1 : 1 ≤ r_u := hz.1
    have hru32 : r_u < 3 / 2 := hz.2.1
    have hru0 : 0 < r_u := by linarith
    have hθu : ‖θ_u‖ = 1 := by
      dsimp only [θ_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hru0.le), inv_mul_cancel₀ hru0.ne']
    have hEqz : z = euc2ProdToEuc4 (r_u • θ_u, w) := by
      dsimp only [θ_u]
      rw [smul_smul, mul_inv_cancel₀ hru0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEqz, childBWire_regAnn_of_3D_apply s hU3_open hU3_sub hG_cd hG_bij hG_inj hG_box
      hχ_cd hχ_01 hru0 θ_u w hθu]
    set rad_z : ℝ := (3 - 2 * r_u) * r_flat + (2 * r_u - 2) * r_mid_f
    have hrad_lt : rad_z < r_mid_f := by
      have hre : r_mid_f - rad_z = (3 - 2 * r_u) * (r_mid_f - r_flat) := by dsimp only [rad_z]; ring
      nlinarith only [hre, hru32, hrflat_lt]
    have hrad_ge : r_flat ≤ rad_z := by
      have hre : rad_z = r_flat + (2 * r_u - 2) * (r_mid_f - r_flat) := by dsimp only [rad_z]; ring
      rw [hre]; nlinarith only [hru1, hrflat_lt]
    have hrad_pos : 0 < rad_z := by linarith
    have hrad_lt2 : rad_z < 2 := by nlinarith only [hrad_lt, hrmid_hi, hp.hεs_le, hp.hεt0_pos, hRbot_pos]
    have hdir_n : ‖s31cCircleIso false s (χ r_u) θ_u‖ = 1 := by rw [s31cCircleIso_norm, hθu]
    have hInv := childBWire_merTubeChart4D_false_inv
      (α := (G (WithLp.toLp 2 ![r_u, w 0, w 1])) 0)
      (ψ := (G (WithLp.toLp 2 ![r_u, w 0, w 1])) 1) (r := rad_z) hrad_pos hrad_lt2 hdir_n
    change ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4
      (WithLp.toLp 2 ![(G (WithLp.toLp 2 ![r_u, w 0, w 1])) 0, (G (WithLp.toLp 2 ![r_u, w 0, w 1])) 1],
       rad_z • s31cCircleIso false s (χ r_u) θ_u)))‖ < r_mid_f
    rw [hInv.2.2.2]; exact hrad_lt

end TopUnpinch

/-! ## Section 4: Combined Top Adapter (`childBWire_torus_topAdapter4D`) -/

section TopAdapterJoin

/-- **Combined Stage-1 Torus Top Adapter (`childBWire_torus_topAdapter4D`)**:
Joins `T_unpinch`, `T_flatten`, and `T_col` inside `childBWire_descentOpenBox` via
`cdx25B2_join_annuli`, producing a single `Cdx25B2RegularAnnulus Euc4` connecting the flat
staircase top `(τ - sgnVal * δ_top * w 1, φ + δ_top * w 0, r_flat • u)` at `‖u‖ = 1` to the
thinned inner face of `Cdx25B_92`'s wide shell departure at `‖u‖ = 3/2`. -/
theorem childBWire_torus_topAdapter4D
    {τ φ s ε_s ε_t0 ε_t1 μ d σ d_ex δ_desc δ_top r_flat : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ : 0 < μ) (hτ : |τ| ≤ 1 / 16) (hφ : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hdex0 : 0 < d_ex) (hdex4 : d_ex ≤ 1 / 4)
    (hδdesc0 : 0 < δ_desc) (hδdesc16 : δ_desc ≤ 1 / 16)
    (hδtop0 : 0 < δ_top) (hδtop_lt : δ_top < δ_desc)
    (hrflat_lo : 1 + μ / 2 < r_flat)
    (hrflat_hi : r_flat < 1 + ε_s - ε_t0 * (1 + (1 + d_ex) * d))
    (hAng : ε_t1 * (1 + (1 + d_ex) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < min (d / 4) (d_ex * d / 4)) :
    let R_bot : ℝ := 1 + (1 + d_ex) * d
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![τ - childBWireSgnVal sgn * δ_top * q.1.2.1 1,
                             φ + δ_top * q.1.2.1 0],
             r_flat • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ z ∈ A.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
        r_flat ≤ ‖torusThickInvV z‖) ∧
      (∀ z ∈ A.F '' cdx25B_openAnnulus,
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  let r_mid_f : ℝ := (r_flat + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrmid_gt : r_flat < r_mid_f := by dsimp only [r_mid_f, R_bot]; linarith
  have hrmid_lt : r_mid_f < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_mid_f, R_bot]; linarith
  have hLo : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := lt_trans hrflat_lo hrflat_hi
  have hrmid_lo : 1 + μ / 2 < r_mid_f := lt_trans hrflat_lo hrmid_gt
  obtain ⟨A_col, hCol_out, hCol_in, hCol_ann, hCol_open⟩ :=
    childBWire_topCollar_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 hLo hAng hPhi hCos
  obtain ⟨A_fl, hFl_out, hFl_in, hFl_ann, hFl_open⟩ :=
    childBWire_topFlatten_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 hrmid_lo hrmid_lt hAng hPhi hCos
  obtain ⟨A_un, hUn_out, hUn_in, hUn_ann, hUn_open⟩ :=
    childBWire_topUnpinch_piece4D hp sgn hμ hτ hφ hd0 hd16 hσ0 hσ1 hdex0 hdex4
      hδdesc0 hδdesc16 hδtop0 hδtop_lt hrflat_lo hrmid_gt hrmid_lt hAng hPhi
  let V_room1 : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - ε_t0 * R_bot)
  let V_room2 : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc r_flat (1 + ε_s - (1 + d) * ε_t0)
  have hV1_open : IsOpen V_room1 := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hV2_open : IsOpen V_room2 := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hRbot_pos : 0 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
  have hRbot_lt2 : R_bot < 3 / 2 := by dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4]
  have hBound1_lt2 : 1 + ε_s - ε_t0 * R_bot ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hRbot_pos]
  have hBound2_lt2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
  have hSeam1_in_V1 : ∀ q : attachingRegion, A_fl.F (handleToEuc4 q.1) ∈ V_room1 := fun q => by
    rw [hFl_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have hεt1R_nn : 0 ≤ ε_t1 * R_bot := mul_nonneg hp.hεt1_pos.le hRbot_pos.le
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)|
          ≤ ε_t1 * R_bot * (σ / 8) := by gcongr
        _ < δ_desc := hAng
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hdir_n : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 := by
      rw [s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hdir_n hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hrmid_gt hrmid_lt hBound1_lt2
  have hSeam2_in_V2 : ∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) ∈ V_room2 := fun q => by
    rw [hCol_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRbot_pos]
      have hs : |Real.sin ((σ / 8) * q.1.2.1 1)| ≤ σ / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]; nlinarith only [hw1_abs, hσ0])
      have hεt1R_nn : 0 ≤ ε_t1 * R_bot := mul_nonneg hp.hεt1_pos.le hRbot_pos.le
      calc ε_t1 * R_bot * |Real.sin ((σ / 8) * q.1.2.1 1)|
          ≤ ε_t1 * R_bot * (σ / 8) := by gcongr
        _ < δ_desc := hAng
    have hψ_lt : |(φ + (σ / 8) * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < σ / 8)]
      nlinarith only [hw0_abs, hσ0, hPhi]
    have hα_abs : |τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * ε_t1 * R_bot * Real.sin ((σ / 8) * q.1.2.1 1)) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + (σ / 8) * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + (σ / 8) * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have hdir_n : ‖s31cCircleIso false s 1 q.1.1.1‖ = 1 := by
      rw [s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2]
    have hcos_lo : 1 - d_ex * d / 4 < Real.cos ((σ / 8) * q.1.2.1 1) := by
      have h1 := childBWire_one_sub_cos_le ((σ / 8) * q.1.2.1 1)
      have hsq : ((σ / 8) * q.1.2.1 1) ^ 2 ≤ (σ / 8) ^ 2 := by
        have hle : |q.1.2.1 1| ^ 2 ≤ 1 := by nlinarith only [abs_nonneg (q.1.2.1 1), hw1_abs]
        rw [sq_abs] at hle; nlinarith only [hle, sq_nonneg (σ / 8)]
      have hc2 : (σ / 8) ^ 2 / 2 < d_ex * d / 4 := lt_of_lt_of_le hCos (min_le_right _ _)
      linarith
    have hr_lo : r_flat < 1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1) := by
      have hrc : R_bot * Real.cos ((σ / 8) * q.1.2.1 1) ≤ R_bot := by
        nlinarith only [hRbot_pos, Real.cos_le_one ((σ / 8) * q.1.2.1 1)]
      nlinarith only [hrc, hp.hεt0_pos, hrflat_hi]
    have hr_hi : 1 + ε_s - ε_t0 * R_bot * Real.cos ((σ / 8) * q.1.2.1 1) < 1 + ε_s - (1 + d) * ε_t0 := by
      have hdexd : 0 < d_ex * d := mul_pos hdex0 hd0
      have hdexd_le : d_ex * d ≤ 1 / 64 := by nlinarith only [hd0, hd16, hdex0, hdex4]
      have h1 : 1 + d < R_bot * (1 - d_ex * d / 4) := by
        dsimp only [R_bot]; nlinarith only [hd0, hd16, hdex0, hdex4, hdexd, hdexd_le]
      have h2 : R_bot * (1 - d_ex * d / 4) < R_bot * Real.cos ((σ / 8) * q.1.2.1 1) :=
        mul_lt_mul_of_pos_left hcos_lo hRbot_pos
      have : 1 + d < R_bot * Real.cos ((σ / 8) * q.1.2.1 1) := h1.trans h2
      nlinarith only [this, hp.hεt0_pos]
    exact childBWire_merTubeChart4D_mem_descentOpenBox hdir_n hα_abs hψ_abs hα_lt hψ_lt
      (by linarith) hr_lo hr_hi hBound2_lt2
  have hSep1 : Disjoint (A_un.F '' cdx25B_openAnnulus) (A_fl.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    linarith [hUn_open z hz1, (hFl_ann z hz2).2.1]
  obtain ⟨A_12, h12_in, h12_out, h12_ann, h12_open⟩ :=
    cdx25B2_join_annuli A_un A_fl hV1_open (fun q => (hUn_out q).trans (hFl_in q).symm) hSep1 hSeam1_in_V1
  have hSep2 : Disjoint (A_12.F '' cdx25B_openAnnulus) (A_col.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hcol := hCol_ann z hz2
    rcases h12_open hz1 with (hz_un | hz_v1) | hz_fl
    · linarith [(hUn_ann z hz_un).2.2, hrmid_lt, hcol.2.1]
    · linarith [(childBWire_descentOpenBox_subset hz_v1).2.2, hcol.2.1]
    · obtain ⟨α, hα, hθ, hell⟩ := hcol.2.2.2
      linarith [hFl_open z hz_fl α hα hθ]
  obtain ⟨A_all, hall_in, hall_out, hall_ann, hall_open⟩ :=
    cdx25B2_join_annuli A_12 A_col hV2_open (fun q => (h12_out q).trans ((hFl_out q).trans (hCol_in q).symm)) hSep2 hSeam2_in_V2
  have hBand_mono : ∀ {a' b' : ℝ}, 1 + μ / 2 ≤ a' → b' ≤ 1 + ε_s - ε_t0 →
      cdxUltra25_radialDescentBand τ φ δ_desc a' b' ⊆
        cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) := by
    intro a' b' ha' hb' z ⟨α, ψ, v, hα, hψ, hva, hvb, hEq⟩
    exact ⟨α, ψ, v, hα, hψ, ha'.trans hva, hvb.trans hb', hEq⟩
  have hV1_sub : ∀ z ∈ V_room1,
      z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
      r_flat ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 := by
    intro z hz
    obtain ⟨hb, hlo, hhi⟩ := childBWire_descentOpenBox_subset hz
    have hlt_top : 1 + ε_s - ε_t0 * R_bot < 1 + ε_s - (1 + d) * ε_t0 := by
      have hdR : 1 + d < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
      nlinarith only [hp.hεt0_pos, hdR]
    have hlt_sh : 1 + ε_s - ε_t0 * R_bot ≤ 1 + ε_s - ε_t0 := by
      have h1R : 1 < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
      nlinarith only [hp.hεt0_pos, h1R]
    exact ⟨hBand_mono hrflat_lo.le hlt_sh hb, hlo.le, hhi.trans hlt_top⟩
  have hV2_sub : ∀ z ∈ V_room2,
      z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 2) (1 + ε_s - ε_t0) ∧
      r_flat ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0 := by
    intro z hz
    obtain ⟨hb, hlo, hhi⟩ := childBWire_descentOpenBox_subset hz
    have hlt_sh : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
    exact ⟨hBand_mono hrflat_lo.le hlt_sh hb, hlo.le, hhi⟩
  refine ⟨A_all, fun q => (hall_in q).trans ((h12_in q).trans (hUn_in q)),
    fun q => (hall_out q).trans (hCol_out q), ?_, ?_⟩
  · intro z hz
    rcases hall_ann hz with (hz12 | hzV2) | hzCol
    · rcases h12_ann hz12 with (hzUn | hzV1) | hzFl
      · exact ⟨(hUn_ann z hzUn).1, (hUn_ann z hzUn).2.1⟩
      · exact ⟨(hV1_sub z hzV1).1, (hV1_sub z hzV1).2.1⟩
      · exact ⟨(hFl_ann z hzFl).1, hrmid_gt.le.trans (hFl_ann z hzFl).2.1⟩
    · exact ⟨(hV2_sub z hzV2).1, (hV2_sub z hzV2).2.1⟩
    · exact ⟨(hCol_ann z hzCol).1, hrflat_hi.le.trans (hCol_ann z hzCol).2.1⟩
  · intro z hz
    rcases hall_open hz with (hz12 | hzV2) | hzCol
    · rcases h12_ann hz12 with (hzUn | hzV1) | hzFl
      · left
        have hlt_top : 1 + ε_s - ε_t0 * R_bot < 1 + ε_s - (1 + d) * ε_t0 := by
          have hdR : 1 + d < R_bot := by dsimp only [R_bot]; nlinarith only [hd0, hdex0]
          nlinarith only [hp.hεt0_pos, hdR]
        linarith [(hUn_ann z hzUn).2.2, hrmid_lt, hlt_top]
      · exact Or.inl (hV1_sub z hzV1).2.2
      · exact Or.inl (hFl_ann z hzFl).2.2
    · exact Or.inl (hV2_sub z hzV2).2.2
    · exact Or.inr (hCol_open z hzCol)

end TopAdapterJoin

#print axioms childBWire_topCollar_piece4D
#print axioms childBWire_topFlatten_piece4D
#print axioms childBWire_topUnpinch_piece4D
#print axioms childBWire_torus_topAdapter4D

end Poincare4DModern.Core
