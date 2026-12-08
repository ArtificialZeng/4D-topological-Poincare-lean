import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_65A_DescentFramedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D

/-! Top exit frame adapter (`G_flat` + `G_pol`) in `s31cMerTubeChart4D false`
coordinates (with `lam ≡ 1`, i.e., `rotAngle2D s_star (s2bPinch2D u)`):
connects a flat product cross-section `(τ_star + c_sgn * δ_v * w₁, φ_star + δ_v * w₀, r_bot)`
smoothly onto the exact inner attaching face of `Cdx25B_92`'s wide shell departure
(before applying `cdxUltra25_radialTaperTwist` and `torusMap`), with strict
polar-radius separation from `E_exit` and strict lower-radius separation from the
vertical ascent leg! -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Shell orientation sign `+1` (`sgn = true`) or `-1` (`sgn = false`), matching `tgReflY2D (!sgn)` on `rotAngle2D θ torusAntiE0`. -/
def cdx25B2_shellSgn (sgn : Bool) : ℝ := if sgn then 1 else -1

lemma cdx25B2_shellSgn_abs (sgn : Bool) : |cdx25B2_shellSgn sgn| = 1 := by
  cases sgn <;> simp [cdx25B2_shellSgn]

/-- Polar-radius functional separating `G_flat` (`> R₁²`), `G_pol` (`∈ [(1+d)², R₁²]`),
and `E_exit` (`≤ (1+d)²`). -/
def cdx25B2_exitPolarSq (τ_star ε_s ε_t0 ε_t1 α r : ℝ) : ℝ :=
  ((α - τ_star) / ε_t1) ^ 2 + ((1 + ε_s - r) / ε_t0) ^ 2

lemma cdx25B2_abs_sub_sin_le_cube {x : ℝ} (hx : |x| ≤ 1) :
    |x - Real.sin x| ≤ |x| ^ 3 := by
  by_cases h0 : 0 ≤ x
  · have hlo : x - x ^ 3 / 6 ≤ Real.sin x := by
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · simp
      · exact (Real.sin_gt_sub_cube hpos).le
    have hhi : Real.sin x ≤ x := Real.sin_le h0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    nlinarith [pow_nonneg h0 3]
  · have hneg : 0 < -x := by linarith
    have hlo : (-x) - (-x) ^ 3 / 6 ≤ Real.sin (-x) := (Real.sin_gt_sub_cube hneg).le
    have hhi : Real.sin (-x) ≤ -x := Real.sin_le hneg.le
    rw [Real.sin_neg] at hlo hhi
    rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
    nlinarith [pow_nonneg hneg.le 3]

lemma cdx25B2_abs_convex_sin_ge {x χ : ℝ} (hx : |x| ≤ 1) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    |Real.sin x| ≤ |(1 - χ) * x + χ * Real.sin x| := by
  by_cases h0 : 0 ≤ x
  · have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.two_le_pi, (abs_le.mp hx).2])
    have hsle : Real.sin x ≤ x := Real.sin_le h0
    rw [abs_of_nonneg hs0, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hneg : 0 < -x := by linarith
    have hs0 : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi hneg.le (by linarith [Real.two_le_pi, (abs_le.mp hx).1])
    have hsle : Real.sin (-x) ≤ -x := Real.sin_le hneg.le
    rw [Real.sin_neg] at hs0 hsle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
    nlinarith

/-- **Step 1 (Polar continuation `G_pol`)**: connects the curved arc at radius `1 + d + Δ`
(at `‖u‖ = 1`) smoothly onto the exact inner attaching face at radius `1 + d` (at `‖u‖ = 3/2`),
with polar-radius squared strictly `> (1 + d)²` on `openAnnulus`! -/
theorem cdx25B2_topExit_polar_tube4D
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 d Δ σ' : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hd0 : 0 < d) (hd1 : d < 1) (hΔ0 : 0 < Δ) (hσ'0 : 0 < σ') (hσ'1 : σ' ≤ 1)
    (hα_lo : -(1 / 2 : ℝ) < τ_star - ε_t1 * (1 + d + Δ))
    (hα_hi : τ_star + ε_t1 * (1 + d + Δ) < Real.pi)
    (hψ_bd : |φ_star| + (1 / 8 : ℝ) * σ' < 1 / 2)
    (hr_lo : 1 / 2 < 1 + ε_s - ε_t0 * (1 + d + Δ))
    (hr_hi : 1 + ε_s < 2) :
    let c_sgn : ℝ := cdx25B2_shellSgn sgn
    let R₁ : ℝ := 1 + d + Δ
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![τ_star + c_sgn * ε_t1 * R₁ * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1),
                           φ_star + ((1 / 8 : ℝ) * σ') * q.1.2.1 0],
           (1 + ε_s - ε_t0 * R₁ * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1)) •
             rotAngle2D s_star (s2bPinch2D q.1.1.1)))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
        |α - τ_star| ≤ ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ∧
        |ψ - φ_star| ≤ (1 / 8 : ℝ) * σ' ∧
        1 + ε_s - ε_t0 * R₁ ≤ ‖v‖ ∧
        ‖v‖ ≤ 1 + ε_s - ε_t0 * (1 + d) * Real.cos ((1 / 8 : ℝ) * σ') ∧
        (1 + d) ^ 2 ≤ cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖ ∧
        cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖ ≤ R₁ ^ 2 ∧
        (z ∈ cdx25B_openAnnulus → (1 + d) ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α ‖v‖) ∧
        A.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
  intro c_sgn R₁
  have hc_abs : |c_sgn| = 1 := cdx25B2_shellSgn_abs sgn
  have hc_ne : c_sgn ≠ 0 := fun h => by rw [h, abs_zero] at hc_abs; norm_num at hc_abs
  have hc_sq : c_sgn ^ 2 = 1 := by
    have := sq_abs c_sgn; rw [hc_abs] at this; linarith
  let Rfun : ℝ → ℝ := fun t => 1 + d + 2 * Δ * (3 / 2 - t)
  let G : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![τ_star + c_sgn * ε_t1 * Rfun (p 0) * Real.sin ((1 / 8 : ℝ) * σ' * p 2),
      φ_star + ((1 / 8 : ℝ) * σ') * p 1,
      1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2)]
  let U_3 : Set (Euc 3) := {p : Euc 3 | 0 < Rfun (p 0) ∧
    -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
    |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2}
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 3 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : Euc 3 => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hRf_cd : ContDiff ℝ ∞ (fun p : Euc 3 => Rfun (p 0)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub hp0))
  have hG_cd : ContDiff ℝ ∞ G :=
    cdx25B2_euc3_mk_contDiff
      (contDiff_const.add ((contDiff_const.mul hRf_cd).mul (Real.contDiff_sin.comp (contDiff_const.mul hp2))))
      (contDiff_const.add (contDiff_const.mul hp1))
      (contDiff_const.sub ((contDiff_const.mul hRf_cd).mul (Real.contDiff_cos.comp (contDiff_const.mul hp2))))
  have hU3_open : IsOpen U_3 := by
    have hg0 : Continuous (fun p => (G p) 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hG_cd.continuous
    have hg1 : Continuous (fun p => (G p) 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hG_cd.continuous
    have hg2 : Continuous (fun p => (G p) 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hG_cd.continuous
    exact (isOpen_lt continuous_const hRf_cd.continuous).inter
      ((isOpen_lt continuous_const hg0).inter
        ((isOpen_lt hg0 continuous_const).inter
          ((isOpen_lt hg1.abs continuous_const).inter
            ((isOpen_lt continuous_const hg2).inter (isOpen_lt hg2 continuous_const)))))
  have hEval : ∀ p : Euc 3, 1 ≤ p 0 → p 0 ≤ 3 / 2 → (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 →
      1 + d ≤ Rfun (p 0) ∧ Rfun (p 0) ≤ R₁ ∧
      |(G p) 0 - τ_star| ≤ ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ∧
      |(G p) 1 - φ_star| ≤ (1 / 8 : ℝ) * σ' ∧
      1 + ε_s - ε_t0 * R₁ ≤ (G p) 2 ∧
      (G p) 2 ≤ 1 + ε_s - ε_t0 * (1 + d) * Real.cos ((1 / 8 : ℝ) * σ') ∧
      cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 ((G p) 0) ((G p) 2) = (Rfun (p 0)) ^ 2 := fun p h0a h0b h12 => by
    have h1 : |p 1| ≤ 1 := by nlinarith [sq_abs (p 1), sq_nonneg (p 2), abs_nonneg (p 1)]
    have h2 : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2)]
    have hRlo : 1 + d ≤ Rfun (p 0) := by dsimp [Rfun]; nlinarith
    have hRhi : Rfun (p 0) ≤ R₁ := by dsimp [Rfun, R₁]; nlinarith
    have hRpos : 0 < Rfun (p 0) := by linarith
    have hAng : |(1 / 8 : ℝ) * σ' * p 2| ≤ (1 / 8 : ℝ) * σ' := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h2
    have hSin : |Real.sin ((1 / 8 : ℝ) * σ' * p 2)| ≤ (1 / 8 : ℝ) * σ' :=
      Real.abs_sin_le_abs.trans hAng
    have hCosLo : Real.cos ((1 / 8 : ℝ) * σ') ≤ Real.cos ((1 / 8 : ℝ) * σ' * p 2) := by
      rw [← Real.cos_abs ((1 / 8 : ℝ) * σ' * p 2)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
        ⟨by positivity, by linarith [Real.pi_gt_three]⟩ hAng
    have hCosPos : 0 < Real.cos ((1 / 8 : ℝ) * σ') :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    refine ⟨hRlo, hRhi, ?_, ?_, ?_, ?_, ?_⟩
    · change |τ_star + c_sgn * ε_t1 * Rfun (p 0) * Real.sin _ - τ_star| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_mul, hc_abs, one_mul,
        abs_of_pos hp.hεt1_pos, abs_of_pos hRpos]
      have hSin : |Real.sin ((1 / 8 : ℝ) * σ' * p 2)| ≤ (1 / 8 : ℝ) * σ' := Real.abs_sin_le_abs.trans hAng
      have h1' : Rfun (p 0) * |Real.sin ((1 / 8 : ℝ) * σ' * p 2)| ≤ R₁ * ((1 / 8 : ℝ) * σ') :=
        mul_le_mul hRhi hSin (abs_nonneg _) (by dsimp [R₁]; linarith)
      nlinarith [hp.hεt1_pos]
    · change |φ_star + (1 / 8 : ℝ) * σ' * p 1 - φ_star| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h1
    · change 1 + ε_s - ε_t0 * R₁ ≤ 1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos _
      have hRc : Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2) ≤ R₁ := by
        nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * σ' * p 2), hRpos, hRhi]
      nlinarith [hp.hεt0_pos]
    · change 1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos _ ≤ 1 + ε_s - ε_t0 * (1 + d) * Real.cos _
      have hRc : (1 + d) * Real.cos ((1 / 8 : ℝ) * σ') ≤ Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2) :=
        mul_le_mul hRlo hCosLo hCosPos.le hRpos.le
      nlinarith [hp.hεt0_pos]
    · unfold cdx25B2_exitPolarSq
      change ((τ_star + c_sgn * ε_t1 * Rfun (p 0) * Real.sin _ - τ_star) / ε_t1) ^ 2 +
        ((1 + ε_s - (1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos _)) / ε_t0) ^ 2 = (Rfun (p 0)) ^ 2
      have hA : (τ_star + c_sgn * ε_t1 * Rfun (p 0) * Real.sin ((1 / 8 : ℝ) * σ' * p 2) - τ_star) / ε_t1 =
          c_sgn * Rfun (p 0) * Real.sin ((1 / 8 : ℝ) * σ' * p 2) := by
        field_simp [hp.hεt1_pos.ne']; ring
      have hB : (1 + ε_s - (1 + ε_s - ε_t0 * Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2))) / ε_t0 =
          Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2) := by
        field_simp [hp.hεt0_pos.ne']; ring
      rw [hA, hB]
      calc (c_sgn * Rfun (p 0) * Real.sin ((1 / 8 : ℝ) * σ' * p 2)) ^ 2 +
            (Rfun (p 0) * Real.cos ((1 / 8 : ℝ) * σ' * p 2)) ^ 2
          = (Rfun (p 0)) ^ 2 * (c_sgn ^ 2 * Real.sin ((1 / 8 : ℝ) * σ' * p 2) ^ 2 +
              Real.cos ((1 / 8 : ℝ) * σ' * p 2) ^ 2) := by ring
        _ = (Rfun (p 0)) ^ 2 * (Real.sin ((1 / 8 : ℝ) * σ' * p 2) ^ 2 +
              Real.cos ((1 / 8 : ℝ) * σ' * p 2) ^ 2) := by rw [hc_sq, one_mul]
        _ = (Rfun (p 0)) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hU3_sub : {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3 := by
    rintro p ⟨h0a, h0b, h12⟩
    obtain ⟨hRlo, _, h1, h2, h3, h4, _⟩ := hEval p h0a h0b h12
    have hψabs : |(G p) 1| < 1 / 2 := by
      have ht := abs_add_le ((G p) 1 - φ_star) φ_star; rw [sub_add_cancel] at ht; linarith
    have hα_s : ε_t1 * R₁ * ((1 / 8 : ℝ) * σ') ≤ ε_t1 * R₁ := by
      have hR10 : (0 : ℝ) < R₁ := by dsimp [R₁]; linarith
      exact mul_le_of_le_one_right (mul_pos hp.hεt1_pos hR10).le (by linarith)
    have hCosPos : 0 < Real.cos ((1 / 8 : ℝ) * σ') :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hProdPos : 0 < ε_t0 * (1 + d) * Real.cos ((1 / 8 : ℝ) * σ') := by
      have := hp.hεt0_pos; positivity
    exact ⟨by linarith, by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2],
      hψabs, by linarith, by linarith⟩
  have hG_bij : ∀ p ∈ U_3, Bijective (fderiv ℝ G p) := fun p hpU => by
    refine ⟨?_, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ?_⟩
    all_goals
      refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
      have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)
      have hγ : HasDerivAt (fun t : ℝ => G (p + t • v)) 0 0 := by
        have h1 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
          simpa using (hG_cd.differentiable (by simp) p).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => G (p + t • v)) (fderiv ℝ G p v) 0 := h1.comp_hasDerivAt 0 hline
        rwa [show (fderiv ℝ G p) v = 0 from hv] at h2
      have hv1 : v 1 = 0 := by
        have h1d : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 :=
          (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)
        have ha : HasDerivAt (fun t : ℝ => φ_star + (1 / 8 : ℝ) * σ' * (p 1 + t * v 1)) ((1 / 8 : ℝ) * σ' * v 1) 0 :=
          (h1d.const_mul ((1 / 8 : ℝ) * σ')).const_add φ_star
        have hb : HasDerivAt (fun t : ℝ => φ_star + (1 / 8 : ℝ) * σ' * (p 1 + t * v 1)) 0 0 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => by simp [G])
        exact (mul_eq_zero.mp (ha.unique hb)).resolve_left (by positivity)
      let θ := (1 / 8 : ℝ) * σ' * p 2
      let R0 := Rfun (p 0)
      let dR := -(2 * Δ) * v 0
      let dθ := (1 / 8 : ℝ) * σ' * v 2
      have hR_d : HasDerivAt (fun t : ℝ => Rfun (p 0 + t * v 0)) dR 0 := by
        have h0d : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
          (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
        exact (((h0d.const_sub (3 / 2 : ℝ)).const_mul (2 * Δ)).const_add (1 + d)).congr_deriv (by dsimp [dR]; ring)
      have hθ_d : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * σ' * (p 2 + t * v 2)) dθ 0 := by
        have h2d : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 :=
          (((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv (one_mul _)
        exact h2d.const_mul ((1 / 8 : ℝ) * σ')
      have hsin_d : HasDerivAt (fun t : ℝ => Real.sin ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2))) (Real.cos θ * dθ) 0 := by
        have h0 : (1 / 8 : ℝ) * σ' * (p 2 + (0 : ℝ) * v 2) = θ := by simp [θ]
        rw [← h0]; exact (Real.hasDerivAt_sin _).comp 0 hθ_d
      have hcos_d : HasDerivAt (fun t : ℝ => Real.cos ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2))) (-Real.sin θ * dθ) 0 := by
        have h0 : (1 / 8 : ℝ) * σ' * (p 2 + (0 : ℝ) * v 2) = θ := by simp [θ]
        rw [← h0]; exact (Real.hasDerivAt_cos _).comp 0 hθ_d
      have ha0 : HasDerivAt (fun t : ℝ => τ_star + c_sgn * ε_t1 * Rfun (p 0 + t * v 0) *
          Real.sin ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2)))
          (c_sgn * ε_t1 * (dR * Real.sin θ + R0 * (Real.cos θ * dθ))) 0 := by
        have hm := (hR_d.mul hsin_d).const_mul (c_sgn * ε_t1)
        exact ((hm.const_add τ_star).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            change _ = τ_star + c_sgn * ε_t1 * (Rfun _ * Real.sin _); rw [mul_assoc])).congr_deriv
            (by simp only [zero_mul, add_zero]; rfl)
      have hb0 : HasDerivAt (fun t : ℝ => τ_star + c_sgn * ε_t1 * Rfun (p 0 + t * v 0) *
          Real.sin ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2))) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G])
      have ha2 : HasDerivAt (fun t : ℝ => 1 + ε_s - ε_t0 * Rfun (p 0 + t * v 0) *
          Real.cos ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2)))
          (-(ε_t0 * (dR * Real.cos θ + R0 * (-Real.sin θ * dθ)))) 0 := by
        have hm := (hR_d.mul hcos_d).const_mul ε_t0
        exact ((hm.const_sub (1 + ε_s)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            change _ = 1 + ε_s - ε_t0 * (Rfun _ * Real.cos _); rw [mul_assoc])).congr_deriv
            (by simp only [zero_mul, add_zero]; rfl)
      have hb2 : HasDerivAt (fun t : ℝ => 1 + ε_s - ε_t0 * Rfun (p 0 + t * v 0) *
          Real.cos ((1 / 8 : ℝ) * σ' * (p 2 + t * v 2))) 0 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp [G])
      have heq0 : dR * Real.sin θ + R0 * Real.cos θ * dθ = 0 := by
        have h := ha0.unique hb0
        have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne hp.hεt1_pos.ne')
        linarith
      have heq2 : dR * Real.cos θ - R0 * Real.sin θ * dθ = 0 := by
        have h := ha2.unique hb2
        have := (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hp.hεt0_pos.ne'
        linarith
      have hdR0 : dR = 0 := by
        have hcs := Real.sin_sq_add_cos_sq θ
        have hs1 : (dR * Real.sin θ + R0 * Real.cos θ * dθ) * Real.sin θ = 0 := by rw [heq0, zero_mul]
        have hs2 : (dR * Real.cos θ - R0 * Real.sin θ * dθ) * Real.cos θ = 0 := by rw [heq2, zero_mul]
        nlinarith [hs1, hs2, hcs]
      have hdθ0 : dθ = 0 := by
        have hR0_pos : 0 < R0 := hpU.1
        have hcs := Real.sin_sq_add_cos_sq θ
        have hc1 : (dR * Real.sin θ + R0 * Real.cos θ * dθ) * Real.cos θ = 0 := by rw [heq0, zero_mul]
        have hc2 : (dR * Real.cos θ - R0 * Real.sin θ * dθ) * Real.sin θ = 0 := by rw [heq2, zero_mul]
        have hR0dθ : R0 * dθ = 0 := by nlinarith
        exact (mul_eq_zero.mp hR0dθ).resolve_left hR0_pos.ne'
      have hv0 : v 0 = 0 := by dsimp [dR] at hdR0; nlinarith
      have hv2 : v 2 = 0 := by dsimp [dθ] at hdθ0; exact (mul_eq_zero.mp hdθ0).resolve_left (by positivity)
      ext i; fin_cases i <;> assumption
  have hG_inj : InjOn G {p : Euc 3 | 1 ≤ p 0 ∧ p 0 ≤ 3 / 2 ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
    intro p hp' q hq' hEq
    have h0 : (G p) 0 = (G q) 0 := congrArg (fun x : Euc 3 => x 0) hEq
    have h1 : (G p) 1 = (G q) 1 := congrArg (fun x : Euc 3 => x 1) hEq
    have h2 : (G p) 2 = (G q) 2 := congrArg (fun x : Euc 3 => x 2) hEq
    have hEp := hEval p hp'.1 hp'.2.1 hp'.2.2
    have hEq' := hEval q hq'.1 hq'.2.1 hq'.2.2
    have hRsq : (Rfun (p 0)) ^ 2 = (Rfun (q 0)) ^ 2 := by
      rw [← hEp.2.2.2.2.2.2, ← hEq'.2.2.2.2.2.2, h0, h2]
    have hReq : Rfun (p 0) = Rfun (q 0) := by nlinarith [hEp.1, hEq'.1]
    have hp0_eq : p 0 = q 0 := by dsimp [Rfun] at hReq; nlinarith
    have hp1_eq : p 1 = q 1 := by
      simp only [G, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact mul_left_cancel₀ (show (1 / 8 : ℝ) * σ' ≠ 0 by positivity) (by linarith)
    have hsin_eq : Real.sin ((1 / 8 : ℝ) * σ' * p 2) = Real.sin ((1 / 8 : ℝ) * σ' * q 2) := by
      simp only [G, Matrix.cons_val_zero] at h0
      rw [hReq] at h0
      have hne : c_sgn * ε_t1 * Rfun (q 0) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc_ne hp.hεt1_pos.ne') (by linarith [hEq'.1])
      exact mul_left_cancel₀ hne (by linarith)
    have hp2_le : |p 2| ≤ 1 := by nlinarith [sq_abs (p 2), sq_nonneg (p 1), abs_nonneg (p 2), hp'.2.2]
    have hq2_le : |q 2| ≤ 1 := by nlinarith [sq_abs (q 2), sq_nonneg (q 1), abs_nonneg (q 2), hq'.2.2]
    have hAng_eq : (1 / 8 : ℝ) * σ' * p 2 = (1 / 8 : ℝ) * σ' * q 2 := by
      have ha : |(1 / 8 : ℝ) * σ' * p 2| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) hp2_le).trans (by linarith [Real.pi_gt_three])
      have hb : |(1 / 8 : ℝ) * σ' * q 2| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) hq2_le).trans (by linarith [Real.pi_gt_three])
      rw [← Real.arcsin_sin (abs_le.mp ha).1 (abs_le.mp ha).2,
          ← Real.arcsin_sin (abs_le.mp hb).1 (abs_le.mp hb).2, hsin_eq]
    have hp2_eq : p 2 = q 2 := mul_left_cancel₀ (show (1 / 8 : ℝ) * σ' ≠ 0 by positivity) hAng_eq
    ext i; fin_cases i <;> assumption
  obtain ⟨A, hAF⟩ := cdx25B2_lift_3D_to_regularAnnulus s_star hU3_open hU3_sub hG_cd.contDiffOn
    hG_bij hG_inj (fun _ hp => hp.2) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hRf1 : Rfun 1 = R₁ := by dsimp [Rfun, R₁]; ring
    simp only [h1, h2, hnq, inv_one, one_smul, s31cCircleIso_one, Bool.false_eq_true, ↓reduceIte,
      G, hRf1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · intro q
    rw [hAF]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hun : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by rw [smul_smul]; norm_num
    have hRf32 : Rfun (3 / 2) = 1 + d := by dsimp [Rfun]; ring
    simp only [h1, h2, hnq, hun, s31cCircleIso_one, Bool.false_eq_true, ↓reduceIte,
      G, hRf32, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s31cMerTubeChart4D_apply]
    -- Match `s2bShellPinched` directly via `s2bPinchTorus_on_thick` and `s2bShellMidA_on_thick`!
    let ev_w : Euc 2 := (1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0
    have hev_norm : ‖ev_w‖ = 1 + d := by
      dsimp [ev_w]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hv2 (i : Fin 2) : |ev_w i| < 2 := by
      have hle : |ev_w i| ≤ ‖ev_w‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ev_w i
      rw [hev_norm] at hle
      have : 1 + d < 2 := by linarith
      linarith
    have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hφ : ‖s2bPinch2D q.1.1.1‖ = 1 := by rw [norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp q.2]
    have hThetaFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    symm
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick (hv2 1)]
    change s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0) (s2bPinch2D q.1.1.1) ev_w) = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ hφ (hv2 0) (hv2 1),
      hThetaFlip, ← rotAngle2D_add φ_star ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0)]
    have hθ_eq : (1 / 8 : ℝ) * (σ' • q.1.2.1) 1 = (1 / 8 : ℝ) * σ' * q.1.2.1 1 := by
      simp [PiLp.smul_apply]; ring
    have h0_eq : (tgReflY2D (!sgn) ev_w) 0 = -(1 + d) * Real.cos ((1 / 8 : ℝ) * σ' * q.1.2.1 1) := by
      dsimp [ev_w]; rw [← mul_assoc]; cases sgn <;>
        (simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, tgReflY2D, rotAngle2D_torusAntiE0]; ring)
    have h1_eq : (tgReflY2D (!sgn) ev_w) 1 = c_sgn * (1 + d) * Real.sin ((1 / 8 : ℝ) * σ' * q.1.2.1 1) := by
      dsimp [ev_w, c_sgn, cdx25B2_shellSgn]; rw [← mul_assoc]; cases sgn <;>
        (simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, tgReflY2D, rotAngle2D_torusAntiE0]; try ring)
    have hψ_eq : φ_star + (1 / 8 : ℝ) * (σ' • q.1.2.1) 0 = φ_star + (1 / 8 : ℝ) * σ' * q.1.2.1 0 := by
      simp [PiLp.smul_apply]; ring
    simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, h0_eq, h1_eq, hψ_eq]
    congr 1
    · congr 1; ring
    · congr 1; ring
  · intro z hz
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let p : Euc 3 := WithLp.toLp 2 ![‖u‖, w 0, w 1]
    have hp12 : (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := by
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hle : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hz.2.2, norm_nonneg w]
      change (w 0) ^ 2 + (w 1) ^ 2 ≤ 1; linarith
    obtain ⟨hRlo, hRhi, hb1, hb2, hb3, hb4, hbPol⟩ := hEval p hz.1 hz.2.1 hp12
    have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz.1])), inv_mul_cancel₀ (by linarith [hz.1])]
    let v := (G p) 2 • s31cCircleIso false s_star 1 (‖u‖⁻¹ • u)
    have hvn : ‖v‖ = (G p) 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_lo, hb3]), s31cCircleIso_norm, hθ, mul_one]
    refine ⟨(G p) 0, (G p) 1, v, hb1, hb2, hvn ▸ hb3, hvn ▸ hb4, ?_, ?_, fun ho => ?_, ?_⟩
    · rw [hvn, hbPol]; nlinarith
    · rw [hvn, hbPol]; nlinarith [show (0 : ℝ) < 1 + d by linarith]
    · rw [hvn, hbPol]
      have hlt : 1 + d < Rfun ‖u‖ := by dsimp [Rfun]; nlinarith [ho.2.1]
      have hp0 : p 0 = ‖u‖ := rfl
      rw [hp0]; nlinarith
    · rw [hAF]

/-- For any `y ∈ swarmParTorusOpenDom` with `‖torusThickInvV y‖ ≤ R` (`R ≤ 5/4`), its image under
`s2bShellPinched false` has radial norm `≥ 1 + ε_s - ε_t0 * R` AND cannot equal any
`s31cMerTubeChart4D false (α', ψ', v')` with `-(1/2) < α' < π`, `1/2 < ‖v'‖ < 2`, and
`R² < cdx25B2_exitPolarSq τ ε_s ε_t0 ε_t1 α' ‖v'‖`. -/
theorem cdx25B2_shellPinched_radial_and_polar_bounds
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 R : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hR0 : 0 < R) (hRle : R ≤ 5 / 4)
    (hτ_lo : -(1 / 2 : ℝ) < τ_star - ε_t1 * R) (hτ_hi : τ_star + ε_t1 * R < Real.pi)
    {y : Euc4} (hy : y ∈ swarmParTorusOpenDom) (hvy : ‖torusThickInvV y‖ ≤ R) :
    let w := s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y
    1 + ε_s - ε_t0 * R ≤ ‖torusThickInvV w‖ ∧
    ∀ (α' ψ' : ℝ) (v' : Euc 2),
      -(1 / 2 : ℝ) < α' → α' < Real.pi → 1 / 2 < ‖v'‖ → ‖v'‖ < 2 →
      R ^ 2 < cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α' ‖v'‖ →
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α', ψ'], v')) ≠ w := by
  intro w
  let θ := torusThickInvTheta y
  let φ := torusThickInvPhi y
  let v := torusThickInvV y
  have hy_eq : torusThickMap θ φ v = y := torusThickMap_torusThickInv hy.1
  have hθ : ‖θ‖ = 1 := by
    dsimp [θ]; unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hy.1.1])),
      inv_mul_cancel₀ (by linarith [hy.1.1])]
  have hφ : ‖φ‖ = 1 := by
    dsimp [φ]; unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hy.1.2.2.1])),
      inv_mul_cancel₀ (by linarith [hy.1.2.2.1])]
  have hv_lt (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (by linarith)
  let vr := tgReflY2D (!sgn) v
  have hvr_norm : ‖vr‖ = ‖v‖ := by
    dsimp [vr]; cases !sgn <;> simp [tgReflY2D, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hvr_bd (i : Fin 2) : |vr i| ≤ R :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vr i).trans (by rw [hvr_norm]; exact hvy)
  let α := τ_star + ε_t1 * vr 1
  let r := 1 + ε_s + ε_t0 * vr 0
  have hr_ge : 1 + ε_s - ε_t0 * R ≤ r := by
    dsimp [r]; nlinarith [hp.hεt0_pos, (abs_le.mp (hvr_bd 0)).1]
  have hr_pos : 0 < r := by
    have h1 := hp.hεt0_le.trans hp.hεt1_le
    nlinarith [hp.hεs0, hp.hεt0_pos, hRle]
  have hr_lt2 : r < 2 := by
    dsimp [r]; nlinarith [hp.hεs_le, hp.hεt0_le, hp.hεt1_le, hp.hεt0_pos, (abs_le.mp (hvr_bd 0)).2, hRle]
  have hw_eq : w = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D φ_star (-θ))
      (r • rotAngle2D s_star (s2bPinch2D φ)) := by
    dsimp [w]; rw [← hy_eq]; unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick (hv_lt 1)]
    exact s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ (by rw [norm_s2bPinch2D, hφ]) (hv_lt 0) (hv_lt 1)
  have hvw_norm : ‖r • rotAngle2D s_star (s2bPinch2D φ)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, norm_s2bPinch2D, hφ, mul_one]
  have hvw_lt (i : Fin 2) : |(r • rotAngle2D s_star (s2bPinch2D φ)) i| < 2 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r • rotAngle2D s_star (s2bPinch2D φ)) i :
      |(r • rotAngle2D s_star (s2bPinch2D φ)) i| ≤ ‖r • rotAngle2D s_star (s2bPinch2D φ)‖).trans_lt
      (by rw [hvw_norm]; exact hr_lt2)
  have hinv_w := torusThickInv_leftInverse_open
    (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D φ_star (-θ))
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_neg, hθ]) (hvw_lt 0) (hvw_lt 1)
  refine ⟨by rw [hw_eq, hinv_w.2.2.1, hvw_norm]; exact hr_ge, fun α' ψ' v' hα'0 hα'1 hv'0 hv'1 hPol hEq => ?_⟩
  have hv'_lt (i : Fin 2) : |v' i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans_lt hv'1
  have hinv_m := torusThickInv_leftInverse_open
    (θ := rotAngle2D α' torusAntiE0) (φ := rotAngle2D ψ' torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv'_lt 0) (hv'_lt 1)
  have hθ_eq : rotAngle2D α' torusAntiE0 = rotAngle2D α torusAntiE0 := by
    have h1 := congrArg torusThickInvTheta hEq
    rw [s31cMerTubeChart4D_apply] at h1
    simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte] at h1
    rw [hw_eq, hinv_m.1, hinv_w.1] at h1
    exact h1
  have hr_eq : ‖v'‖ = r := by
    have h1 := congrArg (fun z => ‖torusThickInvV z‖) hEq
    rw [s31cMerTubeChart4D_apply] at h1
    simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte] at h1
    rw [hw_eq, hinv_m.2.2.1, hinv_w.2.2.1, hvw_norm] at h1
    exact h1
  have hα_lo : -(1 / 2 : ℝ) < α := by
    dsimp [α]; nlinarith [hp.hεt1_pos, (abs_le.mp (hvr_bd 1)).1]
  have hα_hi : α < Real.pi := by
    dsimp [α]; nlinarith [hp.hεt1_pos, (abs_le.mp (hvr_bd 1)).2]
  have hα_eq : α' = α := by
    have hc : Real.cos α' = Real.cos α := by
      have h0 := congrArg (fun u : Euc 2 => u 0) hθ_eq
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at h0; linarith
    have hs : Real.sin α' = Real.sin α := by
      have h1 := congrArg (fun u : Euc 2 => u 1) hθ_eq
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; linarith
    have hsin0 : Real.sin (α' - α) = 0 := by rw [Real.sin_sub, hs, hc]; ring
    have hcos1 : Real.cos (α' - α) = 1 := by
      rw [Real.cos_sub, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq α
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk_bd : |((k : ℝ))| < 2 := by
      have h1 : |α' - α| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]
      rw [← hk, abs_mul, abs_of_pos Real.pi_pos] at h1
      nlinarith [Real.pi_pos]
    have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : (-(2 : ℝ)) < (k : ℝ) ∧ (k : ℝ) < 2 := abs_lt.mp hk_bd
      have hlo : -2 < k := by exact_mod_cast h1.1
      have hhi : k < 2 := by exact_mod_cast h1.2
      omega
    rcases hk_int with rfl | rfl | rfl
    · simp at hk; rw [← hk] at hcos1; simp at hcos1; norm_num at hcos1
    · simp at hk; linarith
    · simp at hk; rw [← hk] at hcos1; simp at hcos1; norm_num at hcos1
  have hPol_eq : cdx25B2_exitPolarSq τ_star ε_s ε_t0 ε_t1 α' ‖v'‖ = ‖v‖ ^ 2 := by
    rw [hα_eq, hr_eq]; unfold cdx25B2_exitPolarSq
    have h1 : (α - τ_star) / ε_t1 = vr 1 := by dsimp [α]; field_simp [hp.hεt1_pos.ne']; ring
    have h2 : (1 + ε_s - r) / ε_t0 = -vr 0 := by dsimp [r]; field_simp [hp.hεt0_pos.ne']; ring
    rw [h1, h2, neg_sq, ← hvr_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  rw [hPol_eq] at hPol
  nlinarith [norm_nonneg v]

#print axioms cdx25B2_topExit_polar_tube4D
#print axioms cdx25B2_shellPinched_radial_and_polar_bounds

end Poincare4DModern.Core
