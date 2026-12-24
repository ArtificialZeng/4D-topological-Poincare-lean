import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorKeep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 3b): Unique Hit & 4D Transversality Against `S_B`
(`OAI_SwarmP1BDirect_Step1_ExteriorHit4D`)

Proves that for any normal shift `s ∈ [-1/8, 1/8]` of `D_ext` (including `D_ext` itself and all
iterated parallel `subCap` copies), `D_ext.disc.framing (·, (0, s))` intersects `S_B`s outer collar
at the unique explicit point `extMeridHitPt ε Λ_B ρ s`, and is 4D manifold-transverse (`IsManifoldTransverseAt 4`)!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section ExtMeridTransverseB

/-- Exact hit radius on `S_B`s outer collar for normal-shift `s ∈ [-1/8, 1/8]` of `D_ext`. -/
def extMeridHitRadius (ε Λ_B ρ s : ℝ) : ℝ :=
  1 - (ε / (2 * Λ_B)) * (1 - (1 / 2) * ρ * s)
/-- Exact unique hit point `u_hit(s) ∈ OpenD2` on `S_B`'s outer collar. -/
def extMeridHitPt (ε Λ_B ρ s : ℝ) : Euc2 :=
  extMeridHitRadius ε Λ_B ρ s • torusAntiE0

lemma extMeridHitRadius_bounds {ε Λ_B ρ s : ℝ} (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B)
    (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (hs : |s| ≤ 1 / 8) :
    1 - ε / Λ_B < extMeridHitRadius ε Λ_B ρ s ∧ extMeridHitRadius ε Λ_B ρ s < 1 := by
  have hρs : |ρ * s| ≤ 1 / 256 := by
    rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg s]
  have ⟨hlo, hhi⟩ := abs_le.mp hρs
  have hεΛ : 0 < ε / Λ_B := div_pos hε0 hΛB0
  dsimp only [extMeridHitRadius]
  rw [show ε / (2 * Λ_B) = (ε / Λ_B) / 2 by ring]
  constructor <;> nlinarith

lemma norm_extMeridHitPt {ε Λ_B ρ s : ℝ} (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B)
    (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (hs : |s| ≤ 1 / 8) (hεΛ : ε / Λ_B ≤ 1 / 2) :
    ‖extMeridHitPt ε Λ_B ρ s‖ = extMeridHitRadius ε Λ_B ρ s := by
  have hb := extMeridHitRadius_bounds hε0 hΛB0 hρ0 hρ32 hs
  dsimp only [extMeridHitPt]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_torusAntiE0, mul_one]

lemma extLinkAnn_subShift_hit_eq {ε α ρ Λ_B s : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hs : |s| ≤ 1 / 8) (hεΛ : ε / Λ_B ≤ 1 / 2) :
    extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))) =
      torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) ∧
    extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (extMeridHitPt ε Λ_B ρ s, 0))) =
      torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) := by
  have hb := extMeridHitRadius_bounds hε0 hΛB0 hρ0 hρ32 hs
  have hru_pos : 0 < extMeridHitRadius ε Λ_B ρ s := by linarith
  have hnorm_u : ‖extMeridHitPt ε Λ_B ρ s‖ = extMeridHitRadius ε Λ_B ρ s :=
    norm_extMeridHitPt hε0 hΛB0 hρ0 hρ32 hs hεΛ
  have hρs : |ρ * s| ≤ 1 / 256 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg s]
  constructor
  · have haff0 : extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])) =
        euc2ProdToEuc4 (torusAntiE0, WithLp.toLp 2 ![0, s]) := by
      simp only [extAffMerid, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [show flipV2 (0 : Euc2) = 0 from flipV2CLM.map_zero, smul_zero, add_zero]
    rw [haff0]
    have hrot : rotAngle2D Real.pi torusBaseE0 = torusAntiE0 := by
      rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [torusAntiE0, Real.cos_pi, Real.sin_pi]
    let rad0 : ℝ := 1 - (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * ρ * s)
    have hrad0_pos : 0 < rad0 := by dsimp [rad0]; linarith [(abs_le.mp hρs).2]
    have hrad0_lt2 : rad0 < 2 := by dsimp [rad0]; linarith [(abs_le.mp hρs).1]
    have hM0 : modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 (torusAntiE0, WithLp.toLp 2 ![0, s])) =
        torusThickMap torusAntiE0 torusAntiE0 (rad0 • torusAntiE0) := by
      dsimp only [modelLinkingAnnulus4D, rad0]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusAntiE0, inv_one, one_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 / 8 : ℝ) * (2 * (1 - 1)) * (Real.sin α + ρ * s) = 0 by ring,
        show Real.pi * (1 - 2 * (1 - 1)) - 1 / 8 * ρ * 0 = Real.pi by ring,
        show (1 : ℝ) - 1 / 4 * (1 - (2 * (1 - 1)) ^ 2) * (1 + 1 / 2 * ρ * s) =
          1 - 1 / 4 * (1 + 1 / 2 * ρ * s) by ring, rotAngle2D_zero, hrot]
    rw [extLinkingAnnulus4D, hM0]
    have hvn : ‖rad0 • torusAntiE0‖ = rad0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad0_pos, norm_torusAntiE0, mul_one]
    have hinv := torusThickMap_wide_inv_ext norm_torusAntiE0 norm_torusAntiE0 (by rw [hvn]; linarith)
    unfold extRadShift4D; dsimp only; rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2, hvn, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hrad0_pos.ne', mul_one]
    congr 1; congr 1; dsimp [rad0]; ring
  · have hcl : collarLinMap Λ_B (euc2ProdToEuc4 (extMeridHitPt ε Λ_B ρ s, 0)) =
        euc2ProdToEuc4 ((1 - Λ_B * (1 - extMeridHitRadius ε Λ_B ρ s)) • torusAntiE0, 0) := by
      unfold collarLinMap; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_u]
      dsimp only [extMeridHitPt]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ hru_pos.ne', mul_one]
    have h1m_pos : 0 < 1 - Λ_B * (1 - extMeridHitRadius ε Λ_B ρ s) := by nlinarith
    have hnu : ‖(1 - Λ_B * (1 - extMeridHitRadius ε Λ_B ρ s)) • torusAntiE0‖ =
        1 - Λ_B * (1 - extMeridHitRadius ε Λ_B ρ s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, norm_torusAntiE0, mul_one]
    rw [hcl]; unfold extBasisModel4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, PiLp.zero_apply, zero_div, rotAngle2D_zero, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]
    congr 1; congr 1; dsimp only [extMeridHitRadius]; field_simp [hΛB0.ne']; ring

set_option maxHeartbeats 800000 in
lemma extLinkAnn_subShift_unique_hit {ε α ρ Λ_B s : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2) (hs : |s| ≤ 1 / 8) (hεΛ : ε / Λ_B ≤ 1 / 2)
    {x u_B : Euc2} (hx : ‖x‖ ≤ 1) (hu_lo : 1 / 2 ≤ ‖u_B‖) (hu_hi : ‖u_B‖ ≤ 1)
    (hEq : extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s]))) =
      extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u_B, 0)))) :
    x = 0 ∧ u_B = extMeridHitPt ε Λ_B ρ s := by
  let u := torusAntiE0 + (1 / 4 : ℝ) • flipV2 x
  have hfx_norm : ‖flipV2 x‖ = ‖x‖ := by
    have hsq : ‖flipV2 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV2]
    nlinarith [norm_nonneg (flipV2 x), norm_nonneg x]
  have hu1 : 1 / 2 ≤ ‖u‖ := by
    have h2 := norm_sub_norm_le torusAntiE0 ((-(1 / 4 : ℝ)) • flipV2 x)
    have hsub : torusAntiE0 - (-(1 / 4 : ℝ)) • flipV2 x = u := by
      ext i; fin_cases i <;> simp [u] <;> ring
    have hneg : ‖(-(1 / 4 : ℝ)) • flipV2 x‖ = (1 / 4 : ℝ) * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), hfx_norm]
    rw [hsub, norm_torusAntiE0, hneg] at h2; linarith
  have hu2 : ‖u‖ ≤ 3 / 2 := by
    calc ‖u‖ ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 x‖ := norm_add_le _ _
      _ = 1 + (1 / 4 : ℝ) * ‖x‖ := by rw [norm_torusAntiE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hfx_norm]
      _ ≤ 3 / 2 := by linarith
  have hw_norm : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
    have hs1 : s ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]
  set zA := extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s]))
  set zB := collarLinMap Λ_B (euc2ProdToEuc4 (u_B, 0))
  have hzA1 : (euc4ToEuc2Prod zA).1 = u := by simp [zA, extAffMerid, u]
  have hzA2 : (euc4ToEuc2Prod zA).2 = WithLp.toLp 2 ![0, s] := by simp [zA, extAffMerid]
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 (hzA1 ▸ hu1) (hzA1 ▸ hu2) (hzA2 ▸ hw_norm)
  have hinvA := extRadShift4D_torusInv hε0 hε8 hm.1
  have hzB_nu : ‖(euc4ToEuc2Prod zB).1‖ = 1 - Λ_B * (1 - ‖u_B‖) := by
    dsimp only [zB]
    rw [collarLinMap_norm_fst (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith only [hu_lo, hu_hi, hΛB0, hΛB2]),
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hzB_snd : (euc4ToEuc2Prod zB).2 = 0 := by dsimp only [zB]; rw [collarLinMap_snd]; simp
  have hzB_dom : zB ∈ extBasisDom := by
    refine extBasisDom_of_band ?_ ?_ (by rw [hzB_snd, norm_zero]; norm_num)
    · rw [hzB_nu]; nlinarith only [hu_lo, hu_hi, hΛB0, hΛB2]
    · rw [hzB_nu]; nlinarith only [hu_lo, hu_hi, hΛB0, hΛB2]
  have hinvB := extBasisModel4D_torusInv true hzB_dom
  have hθ_eq := congrArg torusThickInvTheta hEq
  rw [extLinkingAnnulus4D, hinvA.2.1, hinvB.2.1] at hθ_eq
  simp only [↓reduceIte, hzB_snd, PiLp.zero_apply, zero_div, rotAngle2D_zero] at hθ_eq
  let t : ℝ := 2 * (‖u‖ - 1)
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - t ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)
  have hρs : |ρ * s| ≤ 1 / 256 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ32, hs, abs_nonneg s]
  have hrad_pos : 0 < rad := by
    dsimp [rad, t]; have hss : 0 ≤ 1 - (2 * (‖u‖ - 1)) ^ 2 ∧ 1 - (2 * (‖u‖ - 1)) ^ 2 ≤ 1 :=
      ⟨by nlinarith only [hu1, hu2], by nlinarith only [sq_nonneg (2 * (‖u‖ - 1))]⟩
    nlinarith only [hss.1, hss.2, (abs_le.mp hρs).2]
  have hrad_le1 : rad ≤ 1 := by
    dsimp [rad, t]; have hss : 0 ≤ 1 - (2 * (‖u‖ - 1)) ^ 2 := by nlinarith only [hu1, hu2]
    nlinarith only [hss, (abs_le.mp hρs).1]
  have hM_eq : modelLinkingAnnulus4D α ρ zA =
      torusThickMap (‖u‖⁻¹ • u) (rotAngle2D ((1 / 8 : ℝ) * t * (Real.sin α + ρ * s)) torusAntiE0)
        (rad • rotAngle2D (Real.pi * (1 - t)) torusBaseE0) := by
    dsimp only [modelLinkingAnnulus4D, t, rad]; rw [hzA1, hzA2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  have hinvM := torusThickMap_wide_inv_ext
    (θ := ‖u‖⁻¹ • u)
    (φ := rotAngle2D ((1 / 8 : ℝ) * t * (Real.sin α + ρ * s)) torusAntiE0)
    (v := rad • rotAngle2D (Real.pi * (1 - t)) torusBaseE0)
    (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith)
  rw [hM_eq, hinvM.2.1] at hθ_eq
  have hx1_zero : x 1 = 0 := by
    have h1 := congrArg (fun v : Euc2 => v 1) hθ_eq
    have h1' : ‖u‖⁻¹ * (-(1 / 4 : ℝ) * x 1) = 0 := by
      simpa [u, torusAntiE0, flipV2] using h1
    have hinv_pos : 0 < ‖u‖⁻¹ := inv_pos.mpr (by linarith only [hu1])
    nlinarith only [h1', hinv_pos]
  have hu0_neg : u 0 < 0 := by
    have hx0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx
    have : u 0 = -1 + (1 / 4 : ℝ) * x 0 := by simp [u, torusAntiE0, flipV2]
    linarith only [this, (abs_le.mp hx0).2]
  have hu_norm_eq : ‖u‖ = 1 - (1 / 4 : ℝ) * x 0 := by
    have hu1_0 : u 1 = 0 := by simp [u, torusAntiE0, flipV2, hx1_zero]
    have hu0_eq : u 0 = -1 + (1 / 4 : ℝ) * x 0 := by simp [u, torusAntiE0, flipV2]
    have hsq : ‖u‖ ^ 2 = (1 - (1 / 4 : ℝ) * x 0) ^ 2 := by rw [euc2_norm_sq_expand, hu0_eq, hu1_0]; ring
    nlinarith only [hsq, norm_nonneg u, hu0_neg, hu0_eq]
  have ht_eq : t = -(1 / 2 : ℝ) * x 0 := by dsimp [t]; linarith
  have hv_dir_eq : rotAngle2D (Real.pi * (1 - t)) torusBaseE0 = torusAntiE0 := by
    have hrA_pos : 0 < (1 - ε) + 2 * ε * ‖torusThickInvV (modelLinkingAnnulus4D α ρ zA)‖ := by nlinarith only [hε0, hε8, hm.2.1]
    have hA_v : ‖torusThickInvV (extLinkingAnnulus4D ε α ρ zA)‖⁻¹ • torusThickInvV (extLinkingAnnulus4D ε α ρ zA) =
        rotAngle2D (Real.pi * (1 - t)) torusBaseE0 := by
      change ‖torusThickInvV (extRadShift4D ε (modelLinkingAnnulus4D α ρ zA))‖⁻¹ •
        torusThickInvV (extRadShift4D ε (modelLinkingAnnulus4D α ρ zA)) = _
      rw [hinvA.2.2.2.2, hinvA.2.2.2.1, smul_smul, inv_mul_cancel₀ hrA_pos.ne', one_smul,
        hM_eq, hinvM.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D,
        norm_torusBaseE0, mul_one, smul_smul, inv_mul_cancel₀ hrad_pos.ne', one_smul]
    have hrB_pos : 0 < 2 - ‖(euc4ToEuc2Prod zB).1‖ := by
      rw [hzB_nu]; nlinarith only [hu_lo, hu_hi, hΛB0, hΛB2]
    have hB_v : ‖torusThickInvV (extBasisModel4D true zB)‖⁻¹ •
        torusThickInvV (extBasisModel4D true zB) = torusAntiE0 := by
      rw [hinvB.2.2.2.2, hinvB.2.2.2.1]
      simp only [↓reduceIte, hzB_snd, PiLp.zero_apply, zero_div, rotAngle2D_zero]
      rw [smul_smul, inv_mul_cancel₀ hrB_pos.ne', one_smul]
    rw [← hA_v, hEq, hB_v]
  have hx0_zero : x 0 = 0 := by
    have hsin0 : Real.sin (Real.pi * (1 - t)) = 0 := by
      have h1 := congrArg (fun v : Euc2 => v 1) hv_dir_eq
      rw [rotAngle2D_torusBaseE0] at h1; simpa [torusAntiE0] using h1
    have hsin_eq : Real.sin (Real.pi * t) = 0 := by
      rw [mul_sub, mul_one, Real.sin_pi_sub] at hsin0; exact hsin0
    have hx0_bd : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx
    have hpt_bd : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [ht_eq, abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [Real.pi_pos]
    have h0 : Real.pi * t = 0 := Real.strictMonoOn_sin.injOn
      ⟨(abs_le.mp hpt_bd).1, (abs_le.mp hpt_bd).2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using hsin_eq)
    have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_left Real.pi_ne_zero
    linarith
  have hx_eq : x = 0 := by ext i; fin_cases i <;> simp [hx0_zero, hx1_zero]
  refine ⟨hx_eq, ?_⟩
  have ht0 : t = 0 := by rw [ht_eq, hx0_zero]; ring
  have hphi_eq := congrArg torusThickInvPhi hEq
  rw [extLinkingAnnulus4D, hinvA.2.2.1, hinvB.2.2.1, hM_eq, hinvM.2.2.1, ht0] at hphi_eq
  simp only [mul_zero, zero_mul, rotAngle2D_zero, ↓reduceIte] at hphi_eq
  have hu_dir : ‖u_B‖⁻¹ • u_B = torusAntiE0 := by
    have hcl_u : (euc4ToEuc2Prod zB).1 = ((1 - Λ_B * (1 - ‖u_B‖)) * ‖u_B‖⁻¹) • u_B := by simp [zB, collarLinMap]
    rw [hzB_nu, hcl_u, smul_smul] at hphi_eq
    have h1m_pos : 0 < 1 - Λ_B * (1 - ‖u_B‖) := by nlinarith only [hu_lo, hu_hi, hΛB0, hΛB2]
    rw [← mul_assoc, inv_mul_cancel₀ h1m_pos.ne', one_mul] at hphi_eq
    exact hphi_eq.symm
  have hnv_eq := congrArg (fun w => ‖torusThickInvV w‖) hEq
  rw [extLinkingAnnulus4D, hinvA.2.2.2.2, hinvB.2.2.2.2, hM_eq, hinvM.2.2.2,
    norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one, hzB_nu] at hnv_eq
  have hrad_val : rad = 1 - (1 / 4 : ℝ) * (1 + (1 / 2 : ℝ) * ρ * s) := by dsimp [rad]; rw [ht0]; ring
  rw [hrad_val] at hnv_eq
  have hu_norm_hit : ‖u_B‖ = extMeridHitRadius ε Λ_B ρ s := by
    dsimp only [extMeridHitRadius]; field_simp [hΛB0.ne']; linarith
  calc u_B = ‖u_B‖ • (‖u_B‖⁻¹ • u_B) := by rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    _ = extMeridHitPt ε Λ_B ρ s := by rw [hu_dir, hu_norm_hit]; rfl

set_option maxHeartbeats 800000 in
/-- Explicit 4D transversality of `D_ext` (and every parallel copy at normal shift `|s| ≤ 1/8`)
against `S_B`'s standardized outer collar at `(0, extMeridHitPt ε Λ_B ρ s)` via the 4-coordinate
map `ψ_loc(w) = ((torusThickInvTheta w) 1, (torusThickInvPhi w) 1, (torusThickInvV w) 0, (torusThickInvV w) 1)`. -/
theorem step1_extLinkAnn_transverse_extBasisB
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {ε α ρ Λ_B s : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hΛB0 : 0 < Λ_B) (hΛB2 : Λ_B ≤ 1 / 2)
    (hs : |s| ≤ 1 / 8) (hεΛ : ε / Λ_B ≤ 1 / 4)
    (hdom : torusThickMap torusAntiE0 torusAntiE0
      ((1 + ε / 2 - (ε / 4) * ρ * s) • torusAntiE0) ∈ S.torusOpenDom j) :
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S.torusMap j (extBasisModel4D true
        (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))))
      0 (extMeridHitPt ε Λ_B ρ s) := by
  intro _
  let fD : Euc2 → Euc4 := fun x =>
    extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))
  let fB : Euc2 → Euc4 := fun u =>
    extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))
  let u_hit : Euc2 := extMeridHitPt ε Λ_B ρ s
  let r_u : ℝ := extMeridHitRadius ε Λ_B ρ s
  let r_D0 : ℝ := 1 + ε / 2 - (ε / 4) * ρ * s
  let w₀ : Euc4 := torusThickMap torusAntiE0 torusAntiE0 (r_D0 • torusAntiE0)
  have hhit := extLinkAnn_subShift_hit_eq (α := α) hε0 hε8 hΛB0 hΛB2 hρ0 hρ32 hs (by linarith)
  have hfD0 : fD 0 = w₀ := hhit.1
  have hfB0 : fB u_hit = w₀ := hhit.2
  have hru_bd := extMeridHitRadius_bounds hε0 hΛB0 hρ0 hρ32 hs
  have hru_gt : 3 / 4 < r_u := by dsimp [r_u]; linarith
  have hru_pos : 0 < r_u := by linarith
  have hρs : |ρ * s| ≤ 1 / 256 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg s]
  have hrD0_pos : 0 < r_D0 := by dsimp [r_D0]; nlinarith [(abs_le.mp hρs).2]
  have hrD0_lt2 : r_D0 < 2 := by dsimp [r_D0]; nlinarith [(abs_le.mp hρs).1]
  have hw0_tdom : w₀ ∈ torusThickOpenDom :=
    (torusThickMap_wide_inv_ext norm_torusAntiE0 norm_torusAntiE0
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrD0_pos, norm_torusAntiE0, mul_one]; exact hrD0_lt2)).1
  -- Differentiability of `fD` at `0`, `fB` at `u_hit`, and `ψ_loc` at `w₀`.
  have hfD_diff : DifferentiableAt ℝ fD 0 := by
    have haff : ContDiff ℝ ∞ (fun x : Euc2 => extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s]))) := by
      have h0 : ContDiff ℝ ∞ (fun x : Euc2 => euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])) :=
        contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      have h1 : ContDiff ℝ ∞ extAffMerid :=
        contDiff_euc2ProdToEuc4.comp
          ((contDiff_const.add ((flipV2CLM.contDiff.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).const_smul (1 / 4 : ℝ))).prodMk
            (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
      exact h1.comp h0
    have hA0_u : (euc4ToEuc2Prod (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))).1 = torusAntiE0 := by
      simp [extAffMerid, show flipV2 (0 : Euc2) = 0 from flipV2CLM.map_zero]
    have hA0_v : ‖(euc4ToEuc2Prod (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))).2‖ ≤ 1 := by
      simp only [extAffMerid, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
      nlinarith only [hsq, (abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]
    have hm0 := (modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32
      (by rw [hA0_u, norm_torusAntiE0]; norm_num) (by rw [hA0_u, norm_torusAntiE0]; norm_num) hA0_v).1
    have hM_diff : DifferentiableAt ℝ (modelLinkingAnnulus4D α ρ) (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s]))) :=
      ((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
        (((isOpen_lt continuous_const (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous.norm).mem_nhds
          (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))).1‖
              rw [hA0_u, norm_torusAntiE0]; norm_num)))).differentiableAt (by simp)
    have hR_diff : DifferentiableAt ℝ (extRadShift4D ε) (modelLinkingAnnulus4D α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s])))) :=
      ((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hm0)).differentiableAt (by simp)
    change DifferentiableAt ℝ ((extRadShift4D ε ∘ modelLinkingAnnulus4D α ρ) ∘ fun x : Euc2 => extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s]))) 0
    exact (hR_diff.comp _ hM_diff).comp 0 ((haff.differentiable (by simp)) 0)
  have hfB_diff : DifferentiableAt ℝ fB u_hit := by
    have huh_norm : ‖u_hit‖ = r_u := norm_extMeridHitPt hε0 hΛB0 hρ0 hρ32 hs (by linarith)
    have h0 : ContDiff ℝ ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) :=
      contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
    have hu_nz : (euc4ToEuc2Prod (euc2ProdToEuc4 (u_hit, 0))).1 ≠ 0 := by
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0'
      have := congrArg norm h0'; rw [huh_norm, norm_zero] at this; linarith
    have hcl_cd : ContDiffOn ℝ ∞ (collarLinMap Λ_B) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
      have hf1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
      have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
        fun z hz => ((contDiffAt_id.norm ℝ hz).comp z (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).contDiffWithinAt
      have hsc : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 - Λ_B * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹)
          {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
        (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_const.sub hn))).mul
          (hn.inv fun z hz => norm_ne_zero_iff.mpr hz)
      exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hsc.smul hf1).prodMk (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn)
    have hcl_diff : DifferentiableAt ℝ (collarLinMap Λ_B) (euc2ProdToEuc4 (u_hit, 0)) :=
      (hcl_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hu_nz)).differentiableAt (by simp)
    have hcl_mem : collarLinMap Λ_B (euc2ProdToEuc4 (u_hit, 0)) ∈ extBasisDom := by
      have hnu_h : ‖(euc4ToEuc2Prod (collarLinMap Λ_B (euc2ProdToEuc4 (u_hit, 0)))).1‖ = 1 - Λ_B * (1 - r_u) := by
        rw [collarLinMap_norm_fst (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]; exact hru_pos)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2]),
          euc4ToEuc2Prod_euc2ProdToEuc4, huh_norm]
      refine extBasisDom_of_band ?_ ?_ (by rw [collarLinMap_snd]; simp)
      · rw [hnu_h]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2]
      · rw [hnu_h]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2]
    have hE_diff : DifferentiableAt ℝ (extBasisModel4D true) (collarLinMap Λ_B (euc2ProdToEuc4 (u_hit, 0))) :=
      ((contDiffOn_extBasisModel4D true).contDiffAt (isOpen_extBasisDom.mem_nhds hcl_mem)).differentiableAt (by simp)
    change DifferentiableAt ℝ ((extBasisModel4D true ∘ collarLinMap Λ_B) ∘ fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u_hit
    exact (hE_diff.comp _ hcl_diff).comp u_hit ((h0.differentiable (by simp)) u_hit)
  -- Reduce manifold transversality to `S_sub := range (fderiv fD 0) ⊔ range (fderiv fB u_hit) = ⊤`!
  let S_sub : Submodule ℝ Euc4 :=
    LinearMap.range (fderiv ℝ fD 0).toLinearMap ⊔ LinearMap.range (fderiv ℝ fB u_hit).toLinearMap
  have hS_top : S_sub = ⊤ := by
    let ψ_loc : Euc4 → Euc4 := fun w =>
      WithLp.toLp 2 ![(torusThickInvTheta w) 1, (torusThickInvPhi w) 1, (torusThickInvV w) 0, (torusThickInvV w) 1]
    have hψ_diff : DifferentiableAt ℝ ψ_loc w₀ := by
      have hinv : ContDiffAt ℝ ∞ (fun w => (torusThickInvTheta w, torusThickInvPhi w, torusThickInvV w)) w₀ :=
        contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hw0_tdom)
      have hθ := contDiffAt_fst.comp w₀ hinv
      have hφ := (contDiffAt_fst.comp _ contDiffAt_snd).comp w₀ hinv
      have hv := (contDiffAt_snd.comp _ contDiffAt_snd).comp w₀ hinv
      have hpi : ContDiffAt ℝ ∞ (fun w => fun i : Fin 4 =>
          ![(torusThickInvTheta w) 1, (torusThickInvPhi w) 1, (torusThickInvV w) 0, (torusThickInvV w) 1] i) w₀ :=
        contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w₀ hθ
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w₀ hφ
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp w₀ hv
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w₀ hv
      exact (((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt).comp w₀ hpi).differentiableAt (by simp)
    -- Helper: if `ψ_loc (F (γ h))` equals `g h` near `0` with `HasDerivAt (fun h => g h i) (v i) 0`,
    -- then `v ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap`!
    have hvec_of_curve : ∀ {F : Euc2 → Euc4} {p dir : Euc2} (hFp : F p = w₀) (hF : DifferentiableAt ℝ F p)
        (hF_sub : LinearMap.range (fderiv ℝ F p).toLinearMap ≤ S_sub) (v : Euc4),
        (∀ i : Fin 4, HasDerivAt (fun h : ℝ => ψ_loc (F (p + h • dir)) i) (v i) 0) →
        v ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap := by
      intro F p dir hFp hF hF_sub v hderiv
      have hγ : HasDerivAt (fun h : ℝ => p + h • dir) dir 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add p
      have hcomp : HasDerivAt (fun h : ℝ => ψ_loc (F (p + h • dir)))
          ((fderiv ℝ ψ_loc w₀) ((fderiv ℝ F p) dir)) 0 := by
        have hψ' : HasFDerivAt ψ_loc (fderiv ℝ ψ_loc w₀) (F p) := by rw [hFp]; exact hψ_diff.hasFDerivAt
        have h1 : HasFDerivAt (ψ_loc ∘ F) ((fderiv ℝ ψ_loc w₀).comp (fderiv ℝ F p)) (p + (0 : ℝ) • dir) := by
          simpa using hψ'.comp p hF.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hγ
      have hv_eq : v = (fderiv ℝ ψ_loc w₀) ((fderiv ℝ F p) dir) := by
        ext i
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp)
        exact (hderiv i).unique h1
      rw [hv_eq]
      exact ⟨(fderiv ℝ F p) dir, hF_sub ⟨dir, rfl⟩, rfl⟩
    let e₀ : Euc2 := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : Euc2 := EuclideanSpace.single (1 : Fin 2) 1
    have h_sqrt1 : HasDerivAt (fun h : ℝ => Real.sqrt (1 + h ^ 2 / 16)) 0 0 := by
      have h1 : HasDerivAt (fun h : ℝ => 1 + h ^ 2 / 16) 0 0 := by
        have hd := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 16).const_add (1 : ℝ)
        convert hd using 1; norm_num
      have h2 := h1.sqrt (by norm_num)
      convert h2 using 1; norm_num
    -- Vector 1: `fD` along `h ↦ h • e₁` gives `v₁ = (-1/4, 0, 0, 0)`.
    let v₁ : Euc4 := WithLp.toLp 2 ![-(1 / 4 : ℝ), 0, 0, 0]
    have hv1_mem : v₁ ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap := by
      refine hvec_of_curve (dir := e₁) hfD0 hfD_diff le_sup_left v₁ fun i => ?_
      have hEq_ev : (fun h : ℝ => ψ_loc (fD (0 + h • e₁))) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ =>
          let n := Real.sqrt (1 + h ^ 2 / 16)
          let t := 2 * (n - 1)
          let rad := 1 - (1 / 4 : ℝ) * (1 - t ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)
          let r' := (1 - ε) + 2 * ε * rad
          WithLp.toLp 2 ![-(h / 4) / n, -Real.sin ((1 / 8 : ℝ) * t * (Real.sin α + ρ * s)),
            r' * Real.cos (Real.pi * (1 - t)), r' * Real.sin (Real.pi * (1 - t))] := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        let u : Euc2 := torusAntiE0 + (1 / 4 : ℝ) • flipV2 (0 + h • e₁)
        have hu0 : u 0 = -1 := by simp [u, torusAntiE0, flipV2, e₁]
        have hu1 : u 1 = -(h / 4) := by simp [u, torusAntiE0, flipV2, e₁]; ring
        have hnu : ‖u‖ = Real.sqrt (1 + h ^ 2 / 16) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu0, hu1]; simp only [Real.norm_eq_abs, sq_abs]
          congr 1; ring
        have hn_lo : 1 / 2 ≤ ‖u‖ := by
          rw [hnu]; exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg h]))
        have hn_hi : ‖u‖ ≤ 3 / 2 := by
          rw [hnu]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2]⟩
        have hw_norm : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
          have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
          nlinarith only [hsq, (abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]
        let zA := extAffMerid (euc2ProdToEuc4 (0 + h • e₁, WithLp.toLp 2 ![0, s]))
        have hzA1 : (euc4ToEuc2Prod zA).1 = u := by simp [zA, extAffMerid, u]
        have hzA2 : (euc4ToEuc2Prod zA).2 = WithLp.toLp 2 ![0, s] := by simp [zA, extAffMerid]
        have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 (hzA1 ▸ hn_lo) (hzA1 ▸ hn_hi) (hzA2 ▸ hw_norm)
        have hinvA := extRadShift4D_torusInv hε0 hε8 hm.1
        let t := 2 * (‖u‖ - 1)
        let rad := 1 - (1 / 4 : ℝ) * (1 - t ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)
        have hrad_pos : 0 < rad := by
          dsimp [rad, t]; have h1 : 1 - (2 * (‖u‖ - 1)) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (2 * (‖u‖ - 1))]
          have h2 : 0 ≤ 1 - (2 * (‖u‖ - 1)) ^ 2 := by nlinarith only [hn_lo, hn_hi]
          nlinarith only [h1, h2, (abs_le.mp hρs).2]
        have hrad_le1 : rad ≤ 1 := by
          dsimp [rad, t]; have h2 : 0 ≤ 1 - (2 * (‖u‖ - 1)) ^ 2 := by nlinarith only [hn_lo, hn_hi]
          nlinarith only [h2, (abs_le.mp hρs).1]
        have hM_eq : modelLinkingAnnulus4D α ρ zA =
            torusThickMap (‖u‖⁻¹ • u) (rotAngle2D ((1 / 8 : ℝ) * t * (Real.sin α + ρ * s)) torusAntiE0)
              (rad • rotAngle2D (Real.pi * (1 - t)) torusBaseE0) := by
          dsimp only [modelLinkingAnnulus4D, t, rad]; rw [hzA1, hzA2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
        have hinvM := torusThickMap_wide_inv_ext
          (θ := ‖u‖⁻¹ • u)
          (φ := rotAngle2D ((1 / 8 : ℝ) * t * (Real.sin α + ρ * s)) torusAntiE0)
          (v := rad • rotAngle2D (Real.pi * (1 - t)) torusBaseE0)
          (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])
          (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith)
        dsimp only [ψ_loc, fD]; change WithLp.toLp 2 _ = _
        rw [show extLinkingAnnulus4D ε α ρ zA = extRadShift4D ε (modelLinkingAnnulus4D α ρ zA) from rfl,
          hinvA.2.1, hinvA.2.2.1, hinvA.2.2.2.1, hM_eq, hinvM.2.1, hinvM.2.2.1, hinvM.2.2.2,
          norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          smul_smul, smul_smul,
          show ((1 - ε + 2 * ε * rad) * rad⁻¹ * rad) = 1 - ε + 2 * ε * rad by field_simp [hrad_pos.ne']]
        ext k; fin_cases k
        · simp [hu1, hnu, div_eq_inv_mul]
        · simp [rotAngle2D_torusAntiE0, t, hnu]
        · simp [rotAngle2D_torusBaseE0, rad, t, hnu]
        · simp [rotAngle2D_torusBaseE0, rad, t, hnu]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hEq_ev.mono fun h hh => congrArg (fun z : Euc4 => z i) hh)
      have ht : HasDerivAt (fun h : ℝ => 2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)) 0 0 := by
        have h1 := (h_sqrt1.sub_const 1).const_mul 2
        convert h1 using 1; norm_num
      have hr' : HasDerivAt (fun h : ℝ => (1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)) ^ 2) *
          (1 + 1 / 2 * ρ * s))) 0 0 := by
        have h1 := (((ht.pow 2).const_sub (1 : ℝ)).const_mul (1 / 4 : ℝ)).mul_const (1 + 1 / 2 * ρ * s)
        have h2 := ((h1.const_sub (1 : ℝ)).const_mul (2 * ε)).const_add (1 - ε)
        convert h2 using 1; ring
      fin_cases i
      · change HasDerivAt (fun h : ℝ => -(h / 4) / Real.sqrt (1 + h ^ 2 / 16)) (-(1 / 4 : ℝ)) 0
        have hnum : HasDerivAt (fun h : ℝ => -(h / 4)) (-(1 / 4 : ℝ)) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 4 : ℝ))).congr_of_eventuallyEq
            (Eventually.of_forall fun h => by simp only [id_eq]; ring)).congr_deriv (by ring)
        have hdiv := hnum.div h_sqrt1 (by norm_num)
        exact (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by norm_num)
      · change HasDerivAt (fun h : ℝ => -Real.sin ((1 / 8 : ℝ) * (2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)) * (Real.sin α + ρ * s))) 0 0
        have hd := (((ht.const_mul (1 / 8 : ℝ)).mul_const (Real.sin α + ρ * s)).sin).neg
        convert hd using 1; simp
      · change HasDerivAt (fun h : ℝ => ((1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)) ^ 2) *
          (1 + 1 / 2 * ρ * s))) * Real.cos (Real.pi * (1 - 2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)))) 0 0
        have hcos : HasDerivAt (fun h : ℝ => Real.cos (Real.pi * (1 - 2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)))) 0 0 := by
          have h1 := ((ht.const_sub (1 : ℝ)).const_mul Real.pi).cos
          convert h1 using 1; ring
        have hm := hr'.mul hcos
        convert hm using 1; simp
      · change HasDerivAt (fun h : ℝ => ((1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)) ^ 2) *
          (1 + 1 / 2 * ρ * s))) * Real.sin (Real.pi * (1 - 2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)))) 0 0
        have hsin : HasDerivAt (fun h : ℝ => Real.sin (Real.pi * (1 - 2 * (Real.sqrt (1 + h ^ 2 / 16) - 1)))) 0 0 := by
          have h1 := ((ht.const_sub (1 : ℝ)).const_mul Real.pi).sin
          convert h1 using 1; ring
        have hm := hr'.mul hsin
        convert hm using 1; simp
    -- Vector 4: `fD` along `h ↦ h • e₀` gives `v₄ = (0, c_φ, 0, -r_D0 * π / 2)`.
    let c_φ : ℝ := (1 / 16 : ℝ) * (Real.sin α + ρ * s)
    let v₄ : Euc4 := WithLp.toLp 2 ![0, c_φ, 0, -(r_D0 * (Real.pi / 2))]
    have hv4_mem : v₄ ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap := by
      refine hvec_of_curve (dir := e₀) hfD0 hfD_diff le_sup_left v₄ fun i => ?_
      have hEq_ev : (fun h : ℝ => ψ_loc (fD (0 + h • e₀))) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ =>
          let rad := 1 - (1 / 4 : ℝ) * (1 - (-(h / 2)) ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)
          let r' := (1 - ε) + 2 * ε * rad
          WithLp.toLp 2 ![0, -Real.sin ((1 / 8 : ℝ) * (-(h / 2)) * (Real.sin α + ρ * s)),
            r' * Real.cos (Real.pi * (1 + h / 2)), r' * Real.sin (Real.pi * (1 + h / 2))] := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        let u : Euc2 := torusAntiE0 + (1 / 4 : ℝ) • flipV2 (0 + h • e₀)
        have hu0 : u 0 = -1 + h / 4 := by simp [u, torusAntiE0, flipV2, e₀]; ring
        have hu1 : u 1 = 0 := by simp [u, torusAntiE0, flipV2, e₀]
        have hnu : ‖u‖ = 1 - h / 4 := by
          have hsq : ‖u‖ ^ 2 = (1 - h / 4) ^ 2 := by rw [euc2_norm_sq_expand, hu0, hu1]; ring
          nlinarith [norm_nonneg u, (abs_lt.mp hh).2]
        have hn_lo : 1 / 2 ≤ ‖u‖ := by rw [hnu]; linarith [(abs_lt.mp hh).2]
        have hn_hi : ‖u‖ ≤ 3 / 2 := by rw [hnu]; linarith [(abs_lt.mp hh).1]
        have hw_norm : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
          have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
          nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]
        let zA := extAffMerid (euc2ProdToEuc4 (0 + h • e₀, WithLp.toLp 2 ![0, s]))
        have hzA1 : (euc4ToEuc2Prod zA).1 = u := by simp [zA, extAffMerid, u]
        have hzA2 : (euc4ToEuc2Prod zA).2 = WithLp.toLp 2 ![0, s] := by simp [zA, extAffMerid]
        have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ32 (hzA1 ▸ hn_lo) (hzA1 ▸ hn_hi) (hzA2 ▸ hw_norm)
        have hinvA := extRadShift4D_torusInv hε0 hε8 hm.1
        have ht_val : 2 * (‖u‖ - 1) = -(h / 2) := by rw [hnu]; ring
        let rad := 1 - (1 / 4 : ℝ) * (1 - (-(h / 2)) ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)
        have hrad_pos : 0 < rad := by
          dsimp [rad]; have h1 : 1 - (-(h / 2)) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (-(h / 2))]
          have h2 : 0 ≤ 1 - (-(h / 2)) ^ 2 := by nlinarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
          nlinarith only [h1, h2, (abs_le.mp hρs).2]
        have hrad_le1 : rad ≤ 1 := by
          dsimp [rad]; have h2 : 0 ≤ 1 - (-(h / 2)) ^ 2 := by nlinarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
          nlinarith only [h2, (abs_le.mp hρs).1]
        have hM_eq : modelLinkingAnnulus4D α ρ zA =
            torusThickMap (‖u‖⁻¹ • u) (rotAngle2D ((1 / 8 : ℝ) * (-(h / 2)) * (Real.sin α + ρ * s)) torusAntiE0)
              (rad • rotAngle2D (Real.pi * (1 + h / 2)) torusBaseE0) := by
          dsimp only [modelLinkingAnnulus4D, rad]; rw [hzA1, hzA2, ht_val]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, sub_neg_eq_add]
        have hinvM := torusThickMap_wide_inv_ext
          (θ := ‖u‖⁻¹ • u)
          (φ := rotAngle2D ((1 / 8 : ℝ) * (-(h / 2)) * (Real.sin α + ρ * s)) torusAntiE0)
          (v := rad • rotAngle2D (Real.pi * (1 + h / 2)) torusBaseE0)
          (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])
          (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith)
        dsimp only [ψ_loc, fD]; change WithLp.toLp 2 _ = _
        rw [show extLinkingAnnulus4D ε α ρ zA = extRadShift4D ε (modelLinkingAnnulus4D α ρ zA) from rfl,
          hinvA.2.1, hinvA.2.2.1, hinvA.2.2.2.1, hM_eq, hinvM.2.1, hinvM.2.2.1, hinvM.2.2.2,
          norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          smul_smul, smul_smul,
          show ((1 - ε + 2 * ε * rad) * rad⁻¹ * rad) = 1 - ε + 2 * ε * rad by field_simp [hrad_pos.ne']]
        ext k; fin_cases k
        · simp [hu1]
        · simp [rotAngle2D_torusAntiE0]
        · simp [rotAngle2D_torusBaseE0, rad]
        · simp [rotAngle2D_torusBaseE0, rad]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hEq_ev.mono fun h hh => congrArg (fun z : Euc4 => z i) hh)
      have hr'_d : HasDerivAt (fun h : ℝ => (1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (-(h / 2)) ^ 2) * (1 + 1 / 2 * ρ * s))) 0 0 := by
        have h1 : HasDerivAt (fun h : ℝ => (-(h / 2)) ^ 2) 0 0 :=
          (((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).congr_of_eventuallyEq
            (Eventually.of_forall fun h : ℝ => by ring)).congr_deriv (by norm_num)
        have h2 := (((h1.const_sub (1 : ℝ)).const_mul (1 / 4 : ℝ)).mul_const (1 + 1 / 2 * ρ * s))
        have h3 := ((h2.const_sub (1 : ℝ)).const_mul (2 * ε)).const_add (1 - ε)
        exact h3.congr_deriv (by ring)
      have hr'_val : (1 - ε) + 2 * ε * (1 - (1 / 4 : ℝ) * (1 - (-((0 : ℝ) / 2)) ^ 2) * (1 + (1 / 2 : ℝ) * ρ * s)) = r_D0 := by
        dsimp [r_D0]; ring
      fin_cases i
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · change HasDerivAt (fun h : ℝ => -Real.sin ((1 / 8 : ℝ) * (-(h / 2)) * (Real.sin α + ρ * s))) c_φ 0
        have harg : HasDerivAt (fun h : ℝ => (1 / 8 : ℝ) * (-(h / 2)) * (Real.sin α + ρ * s)) (-c_φ) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_mul (-c_φ)).congr_of_eventuallyEq
            (Eventually.of_forall fun h => by dsimp [c_φ]; ring)).congr_deriv (by ring)
        exact (harg.sin.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
      · change HasDerivAt (fun h : ℝ => ((1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (-(h / 2)) ^ 2) * (1 + 1 / 2 * ρ * s))) *
          Real.cos (Real.pi * (1 + h / 2))) 0 0
        have harg : HasDerivAt (fun h : ℝ => Real.pi * (1 + h / 2)) (Real.pi / 2) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)).const_add Real.pi).congr_of_eventuallyEq
            (Eventually.of_forall fun h => by simp only [id_eq]; ring)).congr_deriv (by ring)
        have hcos : HasDerivAt (fun h : ℝ => Real.cos (Real.pi * (1 + h / 2))) 0 0 :=
          harg.cos.congr_deriv (by simp [Real.sin_pi])
        exact (hr'_d.mul hcos).congr_deriv (by simp)
      · change HasDerivAt (fun h : ℝ => ((1 - ε) + 2 * ε * (1 - 1 / 4 * (1 - (-(h / 2)) ^ 2) * (1 + 1 / 2 * ρ * s))) *
          Real.sin (Real.pi * (1 + h / 2))) (-(r_D0 * (Real.pi / 2))) 0
        have harg : HasDerivAt (fun h : ℝ => Real.pi * (1 + h / 2)) (Real.pi / 2) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)).const_add Real.pi).congr_of_eventuallyEq
            (Eventually.of_forall fun h => by simp only [id_eq]; ring)).congr_deriv (by ring)
        have hsin : HasDerivAt (fun h : ℝ => Real.sin (Real.pi * (1 + h / 2))) (-(Real.pi / 2)) 0 :=
          harg.sin.congr_deriv (by simp [Real.cos_pi])
        have hmul := hr'_d.mul hsin
        rw [hr'_val] at hmul
        exact hmul.congr_deriv (by ring)
    -- Vector 3: `fB` along `h ↦ u_hit + h • e₀` gives `v₃ = (0, 0, -Λ_B, 0)`.
    let v₃ : Euc4 := WithLp.toLp 2 ![0, 0, -Λ_B, 0]
    have hv3_mem : v₃ ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap := by
      refine hvec_of_curve (dir := e₀) hfB0 hfB_diff le_sup_right v₃ fun i => ?_
      have hEq_ev : (fun h : ℝ => ψ_loc (fB (u_hit + h • e₀))) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ =>
          WithLp.toLp 2 ![0, 0, -(1 + Λ_B * (1 - (r_u - h))), 0] := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        let u : Euc2 := u_hit + h • e₀
        have hu0 : u 0 = -r_u + h := by simp [u, u_hit, extMeridHitPt, torusAntiE0, e₀, r_u]
        have hu1 : u 1 = 0 := by simp [u, u_hit, extMeridHitPt, torusAntiE0, e₀]
        have hnu : ‖u‖ = r_u - h := by
          have hsq : ‖u‖ ^ 2 = (r_u - h) ^ 2 := by rw [euc2_norm_sq_expand, hu0, hu1]; ring
          nlinarith [norm_nonneg u, (abs_lt.mp hh).2]
        have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_B * (1 - (r_u - h)) := by
          rw [collarLinMap_norm_fst (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu]; linarith only [hru_gt, (abs_lt.mp hh).2])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2, (abs_lt.mp hh).1, (abs_lt.mp hh).2]),
            euc4ToEuc2Prod_euc2ProdToEuc4, hnu]
        have hz_dom : collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)) ∈ extBasisDom := by
          refine extBasisDom_of_band ?_ ?_ (by rw [collarLinMap_snd]; simp)
          · rw [hnu_cl]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2, (abs_lt.mp hh).1, (abs_lt.mp hh).2]
          · rw [hnu_cl]; nlinarith only [hru_gt, hru_bd.2, hΛB0, hΛB2, (abs_lt.mp hh).1, (abs_lt.mp hh).2]
        have hinvB := extBasisModel4D_torusInv true hz_dom
        dsimp only [ψ_loc, fB]; change WithLp.toLp 2 _ = _
        rw [hinvB.2.1, hinvB.2.2.1, hinvB.2.2.2.1]
        simp only [↓reduceIte, collarLinMap_snd, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div,
          rotAngle2D_zero, hnu_cl]
        ext k; fin_cases k
        · simp [torusAntiE0]
        · simp [collarLinMap, hu1]
        · simp [torusAntiE0]; ring
        · simp [torusAntiE0]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hEq_ev.mono fun h hh => congrArg (fun z : Euc4 => z i) hh)
      fin_cases i
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · change HasDerivAt (fun h : ℝ => -(1 + Λ_B * (1 - (r_u - h)))) (-Λ_B) 0
        exact ((((hasDerivAt_id (0 : ℝ)).const_mul (-Λ_B)).const_add (-(1 + Λ_B * (1 - r_u)))).congr_of_eventuallyEq
          (Eventually.of_forall fun h => by simp only [id_eq]; ring)).congr_deriv (by ring)
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    -- Vector 2: `fB` along `h ↦ u_hit + h • e₁` gives `v₂ = (0, 1 / r_u, 0, 0)`.
    let v₂ : Euc4 := WithLp.toLp 2 ![0, 1 / r_u, 0, 0]
    have hv2_mem : v₂ ∈ S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap := by
      refine hvec_of_curve (dir := e₁) hfB0 hfB_diff le_sup_right v₂ fun i => ?_
      have hEq_ev : (fun h : ℝ => ψ_loc (fB (u_hit + h • e₁))) =ᶠ[𝓝 (0 : ℝ)] fun h : ℝ =>
          let n := Real.sqrt (r_u ^ 2 + h ^ 2)
          WithLp.toLp 2 ![0, h / n, -(1 + Λ_B * (1 - n)), 0] := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        let u : Euc2 := u_hit + h • e₁
        have hu0 : u 0 = -r_u := by simp [u, u_hit, extMeridHitPt, torusAntiE0, e₁, r_u]
        have hu1 : u 1 = h := by simp [u, u_hit, extMeridHitPt, torusAntiE0, e₁]
        have hnu : ‖u‖ = Real.sqrt (r_u ^ 2 + h ^ 2) := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu0, hu1]; simp [Real.norm_eq_abs, sq_abs]
        have hnu_lo : 1 / 2 ≤ ‖u‖ := by
          rw [hnu]; exact Real.le_sqrt_of_sq_le (by nlinarith only [hru_gt, sq_nonneg h])
        have hnu_hi : ‖u‖ ≤ 5 / 4 := by
          rw [hnu]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hru_gt, hru_bd.2, (abs_lt.mp hh).1, (abs_lt.mp hh).2]⟩
        have h1m_pos : 0 < 1 - Λ_B * (1 - ‖u‖) := by nlinarith only [hnu_lo, hnu_hi, hΛB0, hΛB2]
        have hnu_cl : ‖(euc4ToEuc2Prod (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_B * (1 - ‖u‖) := by
          rw [collarLinMap_norm_fst (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hnu_lo])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact h1m_pos), euc4ToEuc2Prod_euc2ProdToEuc4]
        have hz_dom : collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)) ∈ extBasisDom := by
          refine extBasisDom_of_band ?_ ?_ (by rw [collarLinMap_snd]; simp)
          · rw [hnu_cl]; nlinarith only [hnu_lo, hnu_hi, hΛB0, hΛB2]
          · rw [hnu_cl]; nlinarith only [hnu_lo, hnu_hi, hΛB0, hΛB2]
        have hinvB := extBasisModel4D_torusInv true hz_dom
        dsimp only [ψ_loc, fB]; change WithLp.toLp 2 _ = _
        rw [hinvB.2.1, hinvB.2.2.1, hinvB.2.2.2.1]
        simp only [↓reduceIte, collarLinMap_snd, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div,
          rotAngle2D_zero, hnu_cl]
        ext k; fin_cases k
        · simp [torusAntiE0]
        · have h1m_ne : 1 - Λ_B * (1 - Real.sqrt (r_u ^ 2 + h ^ 2)) ≠ 0 := by rw [← hnu]; exact h1m_pos.ne'
          simp [collarLinMap, hu1, hnu]
          field_simp [h1m_ne]
        · simp [torusAntiE0, hnu]; ring
        · simp [torusAntiE0]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hEq_ev.mono fun h hh => congrArg (fun z : Euc4 => z i) hh)
      have h_sqrtr : HasDerivAt (fun h : ℝ => Real.sqrt (r_u ^ 2 + h ^ 2)) 0 0 := by
        have h1 : HasDerivAt (fun h : ℝ => r_u ^ 2 + h ^ 2) 0 0 := by
          have hd := (hasDerivAt_pow 2 (0 : ℝ)).const_add (r_u ^ 2)
          convert hd using 1; norm_num
        have h2 := h1.sqrt (by positivity)
        convert h2 using 1; norm_num
      fin_cases i
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · change HasDerivAt (fun h : ℝ => h / Real.sqrt (r_u ^ 2 + h ^ 2)) (1 / r_u) 0
        have hd := (hasDerivAt_id (0 : ℝ)).div h_sqrtr (by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hru_pos.le]; exact hru_pos.ne')
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
          (by simp only [id_eq]; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hru_pos.le]; field_simp [hru_pos.ne']; ring)
      · change HasDerivAt (fun h : ℝ => -(1 + Λ_B * (1 - Real.sqrt (r_u ^ 2 + h ^ 2)))) 0 0
        have hd := (((h_sqrtr.const_sub (1 : ℝ)).const_mul Λ_B).const_add (1 : ℝ)).neg
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    -- `v₁, v₂, v₃, v₄` span `Euc4`, so `S_sub.map (fderiv ψ_loc w₀) = ⊤`, hence `finrank S_sub = 4`, hence `S_sub = ⊤`!
    have hmap_top : S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro y _
      let c₁ : ℝ := -(4 : ℝ) * y 0
      let c₄ : ℝ := -(2 / (r_D0 * Real.pi)) * y 3
      let c₂ : ℝ := r_u * (y 1 - c₄ * c_φ)
      let c₃ : ℝ := -Λ_B⁻¹ * y 2
      have hlin : c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ = y := by
        ext k; fin_cases k
        · dsimp [c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄]; simp; ring
        · dsimp [c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄]; simp; field_simp [hru_pos.ne']; ring
        · dsimp [c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄]; simp; field_simp [hΛB0.ne']
        · dsimp [c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄]; simp; field_simp [hrD0_pos.ne', Real.pi_ne_zero]
      rw [← hlin]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hv1_mem) (Submodule.smul_mem _ _ hv2_mem))
        (Submodule.smul_mem _ _ hv3_mem)) (Submodule.smul_mem _ _ hv4_mem)
    have hfin : Module.finrank ℝ S_sub = Module.finrank ℝ Euc4 := by
      have h1 : Module.finrank ℝ Euc4 ≤ Module.finrank ℝ S_sub := by
        calc Module.finrank ℝ Euc4 = Module.finrank ℝ (⊤ : Submodule ℝ Euc4) := (finrank_top ℝ Euc4).symm
          _ = Module.finrank ℝ (S_sub.map (fderiv ℝ ψ_loc w₀).toLinearMap) := by rw [hmap_top]
          _ ≤ Module.finrank ℝ S_sub := Submodule.finrank_map_le _ _
      exact le_antisymm (Submodule.finrank_le S_sub) h1
    exact Submodule.eq_top_of_finrank_eq hfin
  -- Push `S_sub = ⊤` through the bijective differential `L := fderiv ℝ (e ∘ S.torusMap j) w₀`!
  let e := chartAt Euc4 (S.torusMap j (fD 0))
  have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ S.torusMap j) w₀ :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (fD 0))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (by rw [hfD0]; exact mem_chart_source Euc4 _))).comp w₀
      ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hdom))
  have hT_diff : DifferentiableAt ℝ (e ∘ S.torusMap j) w₀ :=
    (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
  let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (e ∘ S.torusMap j) w₀
  have hL_bij : Function.Bijective L := by
    have he_eq : e = chartAt Euc4 (S.torusMap j w₀) := by dsimp [e]; rw [hfD0]
    rw [show L = fderiv ℝ (chartAt Euc4 (S.torusMap j w₀) ∘ S.torusMap j) w₀ by dsimp [L]; rw [he_eq]]
    exact S.bij_fderiv_torusMap j w₀ hdom
  have hfd1 : fderiv ℝ (e ∘ fun x => S.torusMap j (fD x)) 0 = L.comp (fderiv ℝ fD 0) := by
    change fderiv ℝ ((e ∘ S.torusMap j) ∘ fD) 0 = _
    rw [fderiv_comp (0 : Euc2) (hfD0.symm ▸ hT_diff) hfD_diff, hfD0]
  have hfd2 : fderiv ℝ (e ∘ fun u => S.torusMap j (fB u)) u_hit = L.comp (fderiv ℝ fB u_hit) := by
    change fderiv ℝ ((e ∘ S.torusMap j) ∘ fB) u_hit = _
    rw [fderiv_comp u_hit (hfB0.symm ▸ hT_diff) hfB_diff, hfB0]
  change LinearMap.range (fderiv ℝ (e ∘ fun x => S.torusMap j (fD x)) 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ fun u => S.torusMap j (fB u)) u_hit).toLinearMap = ⊤
  rw [hfd1, hfd2]
  have hmap_eq : LinearMap.range (L.comp (fderiv ℝ fD 0)).toLinearMap ⊔
      LinearMap.range (L.comp (fderiv ℝ fB u_hit)).toLinearMap = S_sub.map L.toLinearMap := by
    change LinearMap.range (L.toLinearMap.comp (fderiv ℝ fD 0).toLinearMap) ⊔
        LinearMap.range (L.toLinearMap.comp (fderiv ℝ fB u_hit).toLinearMap) = _
    rw [Submodule.map_sup, LinearMap.range_comp, LinearMap.range_comp]
  rw [hmap_eq, hS_top, Submodule.map_top, LinearMap.range_eq_top]
  exact hL_bij.2

end ExtMeridTransverseB

end Poincare4DModern.Core
