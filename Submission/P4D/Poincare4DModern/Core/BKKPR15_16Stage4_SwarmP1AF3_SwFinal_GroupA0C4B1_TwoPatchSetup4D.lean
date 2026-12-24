/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C_BPartnerRealWallFiberAlign4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C4A3_RuDerivAndNhd4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0C4B1: Concrete 2-Patch Setup, Geometry, Smoothness & Box Bounds -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerPatchSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

lemma swFinalA0C4_exists_unit_rotAngle (u : Euc 2) (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, rotAngle2D θ torusBaseE0 = u := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (u 1)])
  let a : ℝ := Real.arccos (u 0)
  have hcos : Real.cos a = u 0 := Real.cos_arccos hu0.1 hu0.2
  have hsin_sq : Real.sin a ^ 2 = (u 1) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq a]
  have hsin_nn : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases le_or_gt 0 (u 1) with h1 | h1
  · refine ⟨a, ?_⟩
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i
    · simpa using hcos
    · change Real.sin a = u 1; nlinarith
  · refine ⟨-a, ?_⟩
    rw [rotAngle2D_torusBaseE0, Real.cos_neg, Real.sin_neg]; ext i; fin_cases i
    · simpa using hcos
    · change -Real.sin a = u 1; nlinarith

lemma swFinalA0C4_scaledEmbed_parTorus_hit_imp_s_and_stripG
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hmem : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈
      v6StepDKbB Qv) :
    ∃ s : ℝ, |s| ≤ 1 / 8 ∧
      swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s torusAntiE0 ∧
      v 0 = s31cParTorusStripG (v 1) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  rcases Set.mem_iUnion.mp hmem with ⟨m, p, hp⟩
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
      (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hp2 : swarmModelMeridianB.framing p.1 ∈ Metric.ball (0 : Euc4) 2 :=
    swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hp2)
  have hml : m = l := by
    by_contra hne
    have h1 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈
        (Qv.Q.cornerChart l).chart.imgBall :=
      (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hz4, rfl⟩
    have h2 : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) ∈
        (Qv.Q.cornerChart m).chart.imgBall :=
      (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩
    rw [hp_eq] at hp; exact Set.disjoint_left.mp (hCorner_pw hne) h2 (hp.symm ▸ h1)
  subst hml
  rw [hp_eq] at hp
  have hmodel_eq := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hz4 hp4 hp.symm
  obtain ⟨s, hsb, hθs, hv0_eq⟩ :=
    (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα hρ0 hρ θ φ hv0 hv1).mp ⟨p, hmodel_eq⟩
  have hs_le : |s| ≤ 1 / 8 := by
    have : s ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
    exact abs_le_of_sq_le_sq this (by norm_num)
  exact ⟨s, hs_le, hθs, hv0_eq⟩

lemma swFinalA0C4_triang2D_bijective {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Bijective (fun h : Euc 2 => (WithLp.toLp 2 ![a * h 1, b * h 0 + c * h 1] : Euc 2)) := by
  let L : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun h => WithLp.toLp 2 ![a * h 1, b * h 0 + c * h 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
  have hinj : Function.Injective L := fun x y hxy => by
    have h0 := congrArg (fun v : Euc 2 => v 0) hxy
    have h1 := congrArg (fun v : Euc 2 => v 1) hxy
    change a * x 1 = a * y 1 at h0
    change b * x 0 + c * x 1 = b * y 0 + c * y 1 at h1
    have hx1 : x 1 = y 1 := mul_left_cancel₀ ha h0
    rw [hx1] at h1
    have hx0 : x 0 = y 0 := mul_left_cancel₀ hb (by linarith)
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma swFinalA0C4_V_box {c_tot y : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hz : swFinalA0C4Z2 y ∈ Ioo (147 / 128 : ℝ) (148 / 128))
    (hw0 : 1 / 2 < swFinalA0C4W3 y) (hw1 : swFinalA0C4W3 y ≤ swFinalA0C4Z2 y) :
    (swFinalA0C4V c_tot y) 0 ≤ -(1 / 2 : ℝ) ∧ |(swFinalA0C4V c_tot y) 0| < 5 / 4 ∧ |(swFinalA0C4V c_tot y) 1| < 5 / 4 := by
  set z₂ := swFinalA0C4Z2 y; set w₃ := swFinalA0C4W3 y
  set rv := Real.sqrt (z₂ ^ 2 + w₃ ^ 2); set fac := 1 + c_tot * (rv - 1)
  have hrv_sq : rv ^ 2 = z₂ ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hrv_gt1 : 1 < rv := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.1, sq_nonneg w₃]
  have hrv_lt2 : rv < 2 := by nlinarith [Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2), hz.2, hw0, hw1]
  have hfac_gt1 : 1 < fac := by nlinarith
  have hfac_le : fac ≤ 17 / 16 := by nlinarith
  have hz_le_rv : z₂ / rv ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith [hrv_sq, sq_nonneg w₃, Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2)])
  have hw_le_rv : w₃ / rv ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith [hrv_sq, sq_nonneg z₂, Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2)])
  have hrv_lt_2z : rv < 2 * z₂ := by nlinarith [hrv_sq, hz.1, hw0, hw1, Real.sqrt_nonneg (z₂ ^ 2 + w₃ ^ 2)]
  have hz_gt_half : (1 / 2 : ℝ) < z₂ / rv := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hv0_pos : 1 / 2 < fac * (z₂ / rv) := by nlinarith
  have hv1_pos : 0 < fac * (w₃ / rv) := mul_pos (by linarith) (div_pos (by linarith) (by linarith))
  refine ⟨by change -(fac * (z₂ / rv)) ≤ -(1 / 2 : ℝ); linarith, ?_, ?_⟩
  · change |-(fac * (z₂ / rv))| < 5 / 4; rw [abs_neg, abs_of_pos (by linarith)]; nlinarith
  · change |fac * (w₃ / rv)| < 5 / 4; rw [abs_of_pos hv1_pos]; nlinarith

/-- Bundled concrete 2-patch parameters and verified local calculus/geometry context. -/
structure SwFinalA0C4PatchCtx (κ : Type) (l : κ) (sgn : Bool) (α ρ c_tot t_p : ℝ) (q_p : Euc 2) (k_exp : ℝ) where
  s_mid : ℝ
  Δ_hit : ℝ
  Δ_ok : ℝ
  u_star : ℝ
  δ_p : ℝ
  δ_n : ℝ
  ε_y : ℝ
  θ₀ : ℝ
  hΔh0 : 0 < Δ_hit
  hΔho : Δ_hit < Δ_ok
  hlo_38 : -(3 / 8 : ℝ) < s_mid - Δ_ok
  hhi_38 : s_mid + Δ_ok < 3 / 8
  hOk_bd : ∀ w₁ ∈ Icc (s_mid - Δ_ok) (s_mid + Δ_ok),
    |swFinalA0C3ThetaLift w₁| < 1 / 2 ∧ |swFinalA0C3SWall ρ w₁| < 3 / 16
  hOut_bd : ∀ w₁ ∈ Icc (-(3 / 8 : ℝ)) (3 / 8), Δ_hit < |w₁ - s_mid| →
    (⟨rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl ∨
    ∀ s : ℝ, swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D (swV3BGlue06ThetaAng w₁) torusAntiE0)) =
      rotAngle2D s torusAntiE0 → 1 / 8 < |s|
  hus_band : u_star ∈ Ioo (1 / 256 : ℝ) (3 / 256)
  hus_z : swFinalA0C4Z2 u_star ∈ Ioo (147 / 128 : ℝ) (148 / 128)
  hus_root : (swFinalA0C4V c_tot u_star) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u_star) 1)
  hus_uniq : ∀ u₁, (u₁ ∈ Ioo (1 / 256 : ℝ) (3 / 256) ∧ swFinalA0C4Z2 u₁ ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
    (swFinalA0C4V c_tot u₁) 0 = s31cParTorusStripG ((swFinalA0C4V c_tot u₁) 1)) → u₁ = u_star
  hδp0 : 0 < δ_p
  hδn0 : 0 < δ_n
  hδp_sub : Icc (u_star - δ_p) (u_star + δ_p) ⊆ Ioo (1 / 256 : ℝ) (3 / 256)
  hδn_sub : Icc (u_star - δ_n) (u_star + δ_n) ⊆ Ioo (1 / 256 : ℝ) (3 / 256)
  hru_cd_p : ContDiffOn ℝ ∞ (fun u => swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot u)) (Ioo (u_star - δ_p) (u_star + δ_p))
  hru_cd_n : ContDiffOn ℝ ∞ (fun u => swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot u)) (Ioo (u_star - δ_n) (u_star + δ_n))
  hg1_cd_p : ContDiffOn ℝ ∞ (fun u => swFinalA0C3ParWallG1 α ρ sgn (swFinalA0C4V c_tot u)) (Ioo (u_star - δ_p) (u_star + δ_p))
  hg1_cd_n : ContDiffOn ℝ ∞ (fun u => swFinalA0C3ParWallG1 α ρ (!sgn) (swFinalA0C4V c_tot u)) (Ioo (u_star - δ_n) (u_star + δ_n))
  hru_anti_p : StrictAntiOn (fun u => swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot u)) (Icc (u_star - δ_p) (u_star + δ_p))
  hru_anti_n : StrictAntiOn (fun u => swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot u)) (Icc (u_star - δ_n) (u_star + δ_n))
  hδp_prop : ∀ u ∈ Icc (u_star - δ_p) (u_star + δ_p),
    swFinalA0C4Z2 u ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
    u ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 u) ∧
    1 / 2 < swFinalA0C4W3 u ∧ swFinalA0C4W3 u < swFinalA0C4Z2 u ∧
    -(normalStripMap α ρ (swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 0 +
      normalStripMap α ρ (swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧
    |-(normalStripMap α ρ (swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 0 +
      normalStripMap α ρ (swarmParFlipV1 sgn (swFinalA0C4V c_tot u)) 1) - (Real.cos α - Real.sin α)| ≤ 1 / 128 ∧
    deriv (fun t => swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot t)) u < 0
  hδn_prop : ∀ u ∈ Icc (u_star - δ_n) (u_star + δ_n),
    swFinalA0C4Z2 u ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
    u ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 u) ∧
    1 / 2 < swFinalA0C4W3 u ∧ swFinalA0C4W3 u < swFinalA0C4Z2 u ∧
    -(normalStripMap α ρ (swarmParFlipV1 (!sgn) (swFinalA0C4V c_tot u)) 0 +
      normalStripMap α ρ (swarmParFlipV1 (!sgn) (swFinalA0C4V c_tot u)) 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧
    |-(normalStripMap α ρ (swarmParFlipV1 (!sgn) (swFinalA0C4V c_tot u)) 0 +
      normalStripMap α ρ (swarmParFlipV1 (!sgn) (swFinalA0C4V c_tot u)) 1) - (Real.cos α - Real.sin α)| ≤ 1 / 128 ∧
    deriv (fun t => swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot t)) u < 0
  hεy0 : 0 < ε_y
  hεy_le : ε_y ≤ 1 / 2
  hεy_δ : ε_y * (9 * swFinalA0C4RhoS * Δ_ok) < min δ_p δ_n
  hεy_band : ε_y * (9 * swFinalA0C4RhoS * Δ_ok) < min (u_star - 1 / 256) (3 / 256 - u_star) / 2
  hθ₀ : rotAngle2D θ₀ torusBaseE0 = swarmNarrowPinchMap 1 (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t_p torusBaseE0))

namespace SwFinalA0C4PatchCtx

variable {κ : Type} {l : κ} {sgn : Bool} {α ρ c_tot t_p : ℝ} {q_p : Euc 2} {k_exp : ℝ}

def δ_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : ℝ := min C.δ_p C.δ_n
def r_bad_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : ℝ := 9 * swFinalA0C4RhoS * ((3 * C.Δ_hit + C.Δ_ok) / 4)
def R_mid_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : ℝ := 9 * swFinalA0C4RhoS * ((C.Δ_hit + C.Δ_ok) / 2)
def R_out_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : ℝ := 9 * swFinalA0C4RhoS * ((C.Δ_hit + 3 * C.Δ_ok) / 4)
def R_bad_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : ℝ := 9 * swFinalA0C4RhoS * C.Δ_ok
def φ₀_vec (_C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Euc 2 := rotAngle2D t_p torusBaseE0
def w_u (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Fin 2 → Euc 2 :=
  ![WithLp.toLp 2 ![9 * swFinalA0C4RhoS * C.s_mid, 1 / 128],
    WithLp.toLp 2 ![9 * swFinalA0C4RhoS * C.s_mid, -(1 / 128)]]
def w_pt (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Fin 2 → Euc 2 := fun i => q_p + k_exp • C.w_u i
def sgn_i (_C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Fin 2 → Bool := fun i => if i = 0 then sgn else !sgn
def y_lin (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Fin 2 → Euc 2 → ℝ := fun i u' =>
  if i = 0 then C.u_star + C.ε_y * (k_exp⁻¹ * (u' 1 - q_p 1) - 1 / 128)
  else C.u_star + C.ε_y * (-(k_exp⁻¹ * (u' 1 - q_p 1)) - 1 / 128)
def w1_lin (_C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : Euc 2 → ℝ :=
  fun u' => k_exp⁻¹ * (u' 0 - q_p 0) / (9 * swFinalA0C4RhoS)

def D_two (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : SwFinalA0CWallPatchData κ :=
  { m := 2
    w := C.w_pt
    r_bad := fun _ => k_exp * C.r_bad_u
    R_mid := fun _ => k_exp * C.R_mid_u
    R_out := fun _ => k_exp * C.R_out_u
    R_bad := fun _ => k_exp * C.R_bad_u
    l_of := fun _ => l
    θ_of := fun _ => Real.arcsin (-(8 * α))
    θ₀_of := fun _ => C.θ₀
    e_of := fun _ => 1 / 4
    ε_n := fun _ => 1 / 4
    r_n := fun _ => 1
    ru_of := fun i u' => swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))
    ww_of := fun i u' => swFinalA0C3ParWallWw α ρ (C.sgn_i i) (swFinalA0C3SWall ρ (C.w1_lin u')) (swFinalA0C4V c_tot (C.y_lin i u'))
    g₀_of := fun _ _ => 0
    g₁_of := fun i u' => swFinalA0C3ParWallG1 α ρ (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u')) }

lemma hρs0 (_C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) : (0 : ℝ) < 9 * swFinalA0C4RhoS := by
  unfold swFinalA0C4RhoS; norm_num

variable (C : SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp)
lemma hδu0 : 0 < C.δ_u := lt_min C.hδp0 C.hδn0
lemma hφ0_norm : ‖C.φ₀_vec‖ = 1 := by unfold φ₀_vec; rw [norm_rotAngle2D, norm_torusBaseE0]

lemma hRbad_lt : C.R_bad_u < 1 / 1024 := by
  have hΔ_lt : C.Δ_ok < 3 / 8 := by linarith [C.hlo_38, C.hhi_38]
  unfold R_bad_u swFinalA0C4RhoS; nlinarith

lemma hR_ord : 0 < C.r_bad_u ∧ C.r_bad_u < C.R_mid_u ∧ C.R_mid_u < C.R_out_u ∧ C.R_out_u < C.R_bad_u := by
  have hρ := C.hρs0
  unfold r_bad_u R_mid_u R_out_u R_bad_u
  exact ⟨by nlinarith [C.hΔh0, C.hΔho], by nlinarith [C.hΔho], by nlinarith [C.hΔho], by nlinarith [C.hΔho]⟩

lemma hBall_coords (hk0 : 0 < k_exp) (i : Fin 2) (u' : Euc 2) (hu' : ‖u' - C.w_pt i‖ ≤ k_exp * C.R_out_u) :
    |C.w1_lin u' - C.s_mid| ≤ (C.Δ_hit + 3 * C.Δ_ok) / 4 ∧
    C.w1_lin u' ∈ Icc (C.s_mid - C.Δ_ok) (C.s_mid + C.Δ_ok) ∧
    |C.y_lin i u' - C.u_star| ≤ C.ε_y * C.R_out_u ∧
    C.y_lin i u' ∈ Ioo (C.u_star - C.δ_u) (C.u_star + C.δ_u) := by
  have hρ := C.hρs0
  have h0 : |u' 0 - C.w_pt i 0| ≤ k_exp * C.R_out_u := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - C.w_pt i) 0).trans hu'
  have h1 : |u' 1 - C.w_pt i 1| ≤ k_exp * C.R_out_u := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - C.w_pt i) 1).trans hu'
  have hw0_eq : C.w_pt i 0 = q_p 0 + k_exp * (9 * swFinalA0C4RhoS * C.s_mid) := by fin_cases i <;> simp [w_pt, w_u]
  have hdw1 : C.w1_lin u' - C.s_mid = (u' 0 - C.w_pt i 0) / (k_exp * (9 * swFinalA0C4RhoS)) := by
    unfold w1_lin; rw [hw0_eq]; unfold swFinalA0C4RhoS; field_simp [hk0.ne']; ring
  have hw1_le : |C.w1_lin u' - C.s_mid| ≤ (C.Δ_hit + 3 * C.Δ_ok) / 4 := by
    rw [hdw1, abs_div, abs_of_pos (mul_pos hk0 hρ), div_le_iff₀ (mul_pos hk0 hρ)]
    unfold R_out_u at h0; linarith
  have hdy : |C.y_lin i u' - C.u_star| ≤ C.ε_y * C.R_out_u := by
    fin_cases i
    · dsimp only
      have hw1_0 : C.w_pt 0 1 = q_p 1 + k_exp * (1 / 128 : ℝ) := by simp [w_pt, w_u]
      have h10 : |u' 1 - C.w_pt 0 1| ≤ k_exp * C.R_out_u := h1
      have hEq : C.y_lin 0 u' - C.u_star = C.ε_y * ((u' 1 - C.w_pt 0 1) / k_exp) := by
        unfold y_lin; rw [hw1_0]; simp only [↓reduceIte]; field_simp [hk0.ne']; ring
      change |C.y_lin 0 u' - C.u_star| ≤ C.ε_y * C.R_out_u
      rw [hEq, abs_mul, abs_of_pos C.hεy0, abs_div, abs_of_pos hk0]
      have hdiv : |u' 1 - C.w_pt 0 1| / k_exp ≤ C.R_out_u := (div_le_iff₀ hk0).mpr (by linarith)
      nlinarith [C.hεy0]
    · dsimp only
      have hw1_1 : C.w_pt 1 1 = q_p 1 + k_exp * (-(1 / 128 : ℝ)) := by simp [w_pt, w_u]
      have h11 : |u' 1 - C.w_pt 1 1| ≤ k_exp * C.R_out_u := h1
      have hEq : C.y_lin 1 u' - C.u_star = -(C.ε_y * ((u' 1 - C.w_pt 1 1) / k_exp)) := by
        unfold y_lin; rw [hw1_1]; simp only [one_ne_zero, ↓reduceIte]; field_simp [hk0.ne']; ring
      change |C.y_lin 1 u' - C.u_star| ≤ C.ε_y * C.R_out_u
      rw [hEq, abs_neg, abs_mul, abs_of_pos C.hεy0, abs_div, abs_of_pos hk0]
      have hdiv : |u' 1 - C.w_pt 1 1| / k_exp ≤ C.R_out_u := (div_le_iff₀ hk0).mpr (by linarith)
      nlinarith [C.hεy0]
  have hR_lt : C.R_out_u < 9 * swFinalA0C4RhoS * C.Δ_ok := C.hR_ord.2.2.2
  have hdy_lt : |C.y_lin i u' - C.u_star| < C.δ_u :=
    lt_of_le_of_lt hdy (lt_of_lt_of_le (by nlinarith [C.hεy0, hR_lt]) C.hεy_δ.le)
  exact ⟨hw1_le, ⟨by linarith [(abs_le.mp hw1_le).1, C.hΔho], by linarith [(abs_le.mp hw1_le).2, C.hΔho]⟩, hdy,
    ⟨by linarith [(abs_lt.mp hdy_lt).1], by linarith [(abs_lt.mp hdy_lt).2]⟩⟩

lemma hProp_i (i : Fin 2) (y : ℝ) (hy : y ∈ Icc (C.u_star - C.δ_u) (C.u_star + C.δ_u)) :
    swFinalA0C4Z2 y ∈ Ioo (147 / 128 : ℝ) (148 / 128) ∧
    y ≤ (5 / 4) * swFinalA0C4DFade (swFinalA0C4Z2 y) ∧
    1 / 2 < swFinalA0C4W3 y ∧ swFinalA0C4W3 y < swFinalA0C4Z2 y ∧
    -(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot y)) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot y)) 1) ∈ Ioo (63 / 64 : ℝ) (65 / 64) ∧
    |-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot y)) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot y)) 1) - (Real.cos α - Real.sin α)| ≤ 1 / 128 ∧
    deriv (fun u => swFinalA0C3ParWallRu α ρ (C.sgn_i i) (swFinalA0C4V c_tot u)) y < 0 := by
  have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
  have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
  fin_cases i
  · exact C.hδp_prop y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · exact C.hδn_prop y ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma hInv_pt (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (hk0 : 0 < k_exp)
    (i : Fin 2) (u' : Euc 2) (hu' : ‖u' - C.w_pt i‖ ≤ k_exp * C.R_out_u) :
    let y := C.y_lin i u'
    let θ_v : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (C.w1_lin u')) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ_v : BoundaryS1 := ⟨C.φ₀_vec, mem_sphere_zero_iff_norm.mpr C.hφ0_norm⟩
    |C.D_two.θ_of i| ≤ 3 / 4 ∧ 0 < C.D_two.ru_of i u' ∧ C.D_two.ru_of i u' < 3 / 2 ∧
    |C.D_two.ww_of i u'| < 2 ∧ |C.D_two.g₁_of i u'| < 1 / 2 ∧
    (C.D_two.ru_of i u' = 1 ↔ (swFinalA0C4V c_tot y) 0 = -(stripDeriv ((swFinalA0C4V c_tot y) 1))⁻¹) ∧
    swarmParTorusMap (C.sgn_i i) α ρ (torusThickMap θ_v.1 φ_v.1 (swFinalA0C4V c_tot y)) =
      swCaseAAltRealWallModel (C.D_two.θ_of i) (C.D_two.θ₀_of i) (C.D_two.e_of i)
        (WithLp.toLp 2 ![C.D_two.ru_of i u', C.D_two.ww_of i u', 0, C.D_two.g₁_of i u']) := by
  obtain ⟨_, hw1_ok, _, hy_Ioo⟩ := C.hBall_coords hk0 i u' hu'
  obtain ⟨hz, _, hw0, hw1, hy_Ioo64, hy_close, _⟩ := C.hProp_i i (C.y_lin i u') ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  obtain ⟨hv0_neg, hv0_abs, hv1_abs⟩ := swFinalA0C4_V_box hc0 hc16 hz hw0 hw1.le
  have hw1_38 : C.w1_lin u' ∈ Icc (-(3 / 8 : ℝ)) (3 / 8) := ⟨by linarith [hw1_ok.1, C.hlo_38], by linarith [hw1_ok.2, C.hhi_38]⟩
  have hθ_sw := swFinalA0C3_sWall_eq_narrowPinch (ρ := ρ) hw1_38 (C.hOk_bd _ hw1_ok).1
  have hres := swFinalA0C3_parTorus_eq_realWallModel (C.sgn_i i) hα0 hα hρ0 hρ
    ⟨rotAngle2D (swV3BGlue06ThetaAng (C.w1_lin u')) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    ⟨C.φ₀_vec, mem_sphere_zero_iff_norm.mpr C.hφ0_norm⟩
    C.hθ₀ (by simpa using hθ_sw) (C.hOk_bd _ hw1_ok).2
    hv0_abs hv1_abs hv0_neg hy_Ioo64
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2.1 hy_close, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

lemma hylin_cd (i : Fin 2) : ContDiff ℝ ∞ (C.y_lin i) := by
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)).sub contDiff_const))
  · exact contDiff_const.add (contDiff_const.mul (((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)).neg).sub contDiff_const))

lemma hw1lin_cd : ContDiff ℝ ∞ C.w1_lin :=
  (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const)).div_const _

lemma hru_cd_i (hk0 : 0 < k_exp) (i : Fin 2) :
    ContDiffOn ℝ ∞ (C.D_two.ru_of i) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) := by
  have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
  have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
  have hsub : MapsTo (C.y_lin i) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) (Ioo (C.u_star - C.δ_u) (C.u_star + C.δ_u)) := fun u' hu' =>
    (C.hBall_coords hk0 i u' (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
  fin_cases i
  · change ContDiffOn ℝ ∞ ((fun y => swFinalA0C3ParWallRu α ρ sgn (swFinalA0C4V c_tot y)) ∘ C.y_lin 0) _
    exact (C.hru_cd_p.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp (C.hylin_cd 0).contDiffOn hsub
  · change ContDiffOn ℝ ∞ ((fun y => swFinalA0C3ParWallRu α ρ (!sgn) (swFinalA0C4V c_tot y)) ∘ C.y_lin 1) _
    exact (C.hru_cd_n.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp (C.hylin_cd 1).contDiffOn hsub

lemma hg1_cd_i (hk0 : 0 < k_exp) (i : Fin 2) :
    ContDiffOn ℝ ∞ (C.D_two.g₁_of i) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) := by
  have h1 : C.δ_u ≤ C.δ_p := min_le_left _ _
  have h2 : C.δ_u ≤ C.δ_n := min_le_right _ _
  have hsub : MapsTo (C.y_lin i) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) (Ioo (C.u_star - C.δ_u) (C.u_star + C.δ_u)) := fun u' hu' =>
    (C.hBall_coords hk0 i u' (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
  fin_cases i
  · change ContDiffOn ℝ ∞ ((fun y => swFinalA0C3ParWallG1 α ρ sgn (swFinalA0C4V c_tot y)) ∘ C.y_lin 0) _
    exact (C.hg1_cd_p.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp (C.hylin_cd 0).contDiffOn hsub
  · change ContDiffOn ℝ ∞ ((fun y => swFinalA0C3ParWallG1 α ρ (!sgn) (swFinalA0C4V c_tot y)) ∘ C.y_lin 1) _
    exact (C.hg1_cd_n.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp (C.hylin_cd 1).contDiffOn hsub

lemma hcos_tw8_cd (hk0 : 0 < k_exp) (i : Fin 2) : ContDiffOn ℝ ∞ (fun u' =>
    Real.cos (Real.arcsin (8 * swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 0 +
      normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 1)))))
    (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) := by
  have hEq : ∀ u' ∈ Metric.ball (C.D_two.w i) (C.D_two.R_out i),
      Real.cos (Real.arcsin (8 * swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 0 +
        normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 1)))) =
      Real.cos (Real.arcsin (-(8 * α)) + (1 / 4) * C.D_two.g₁_of i u') := fun u' _ => by
    dsimp [D_two, swFinalA0C3ParWallG1]; congr 1; ring
  exact (Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.add (contDiffOn_const.mul (C.hg1_cd_i hk0 i)))).congr hEq

lemma hww_cd_i (hk0 : 0 < k_exp) (i : Fin 2) :
    ContDiffOn ℝ ∞ (C.D_two.ww_of i) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) := by
  have hsw_cd : ContDiffOn ℝ ∞ (fun u' => swFinalA0C3SWall ρ (C.w1_lin u')) (Metric.ball (C.D_two.w i) (C.D_two.R_out i)) :=
    ((swFinalA0C3SWall_contDiff ρ).comp C.hw1lin_cd).contDiffOn
  change ContDiffOn ℝ ∞ (fun u' =>
    8 * swFinalA0C3SWall ρ (C.w1_lin u') *
      (Real.cos (Real.arcsin (-(8 * α))) /
        Real.cos (Real.arcsin (8 * swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 0 +
          normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 1)))))) _
  refine (contDiffOn_const.mul hsw_cd).mul (contDiffOn_const.div (C.hcos_tw8_cd hk0 i) fun u' hu' => ?_)
  have hy := (C.hBall_coords hk0 i u' (by simpa [D_two, Metric.mem_ball, dist_eq_norm] using hu' : ‖u' - C.w_pt i‖ < k_exp * C.R_out_u).le).2.2.2
  set tw := swFinalA0C3CosAddSinInv (-(normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 0 +
    normalStripMap α ρ (swarmParFlipV1 (C.sgn_i i) (swFinalA0C4V c_tot (C.y_lin i u'))) 1))
  have htw : |tw| < 1 / 48 := swFinalA0C3_cos_add_sin_inv_abs_lt_of_Ioo (C.hProp_i i _ ⟨hy.1.le, hy.2.le⟩).2.2.2.2.1
  rw [Real.cos_arcsin]
  have h8 : (8 * tw) ^ 2 < 1 := by
    have : |8 * tw| < 1 / 6 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    rw [← sq_abs]; nlinarith [abs_nonneg (8 * tw)]
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

end SwFinalA0C4PatchCtx

lemma swFinalA0C4B1_exists_ctx {κ : Type} (l : κ) (sgn : Bool) {α ρ c_tot t_p : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16) (q_p : Euc 2) (k_exp : ℝ) :
    Nonempty (SwFinalA0C4PatchCtx κ l sgn α ρ c_tot t_p q_p k_exp) := by
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  obtain ⟨s_mid, Δ_hit, Δ_ok, hΔh0, hΔho, hlo_38, hhi_38, hOk_bd, hOut_bd⟩ :=
    swFinalA0C3_theta_sWall_interval hρ0 hρ32
  obtain ⟨u_star, ⟨hus_band, hus_z, hus_root⟩, hus_uniq⟩ := swFinalA0C4_unique_wallRoot hc0 hc16
  obtain ⟨_, δ_p, hδp0, hδp_sub, hru_cd_p, hg1_cd_p, hru_anti_p, hδp_prop⟩ :=
    swFinalA0C4_ru_deriv_neg_and_nhd hc0 hc16 hα0 hα hρ0 hρ hus_band hus_z hus_root sgn
  obtain ⟨_, δ_n, hδn0, hδn_sub, hru_cd_n, hg1_cd_n, hru_anti_n, hδn_prop⟩ :=
    swFinalA0C4_ru_deriv_neg_and_nhd hc0 hc16 hα0 hα hρ0 hρ hus_band hus_z hus_root (!sgn)
  have hρs0 : (0 : ℝ) < 9 * swFinalA0C4RhoS := by unfold swFinalA0C4RhoS; norm_num
  have hRb0 : 0 < 9 * swFinalA0C4RhoS * Δ_ok := mul_pos hρs0 (by linarith)
  have hδu0 : 0 < min δ_p δ_n := lt_min hδp0 hδn0
  have hbg0 : 0 < min (u_star - 1 / 256) (3 / 256 - u_star) := lt_min (by linarith [hus_band.1]) (by linarith [hus_band.2])
  let ε_y : ℝ := min (1 / 2) (min (min δ_p δ_n / 2) (min (u_star - 1 / 256) (3 / 256 - u_star) / 4) / (9 * swFinalA0C4RhoS * Δ_ok))
  have hεy0 : 0 < ε_y := lt_min (by norm_num) (div_pos (lt_min (half_pos hδu0) (by linarith)) hRb0)
  have hεy_mul : ε_y * (9 * swFinalA0C4RhoS * Δ_ok) ≤ min (min δ_p δ_n / 2) (min (u_star - 1 / 256) (3 / 256 - u_star) / 4) :=
    (le_div_iff₀ hRb0).mp (min_le_right _ _)
  have hpunc_n : ‖swarmNarrowPinchMap 1 (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t_p torusBaseE0))‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, norm_rotAngle2D, norm_torusBaseE0]
  obtain ⟨θ₀, hθ₀⟩ := swFinalA0C4_exists_unit_rotAngle _ hpunc_n
  exact ⟨{
    s_mid := s_mid, Δ_hit := Δ_hit, Δ_ok := Δ_ok, u_star := u_star, δ_p := δ_p, δ_n := δ_n, ε_y := ε_y, θ₀ := θ₀
    hΔh0 := hΔh0, hΔho := hΔho, hlo_38 := hlo_38, hhi_38 := hhi_38, hOk_bd := hOk_bd, hOut_bd := hOut_bd
    hus_band := hus_band, hus_z := hus_z, hus_root := hus_root, hus_uniq := hus_uniq
    hδp0 := hδp0, hδn0 := hδn0, hδp_sub := hδp_sub, hδn_sub := hδn_sub
    hru_cd_p := hru_cd_p, hru_cd_n := hru_cd_n, hg1_cd_p := hg1_cd_p, hg1_cd_n := hg1_cd_n
    hru_anti_p := hru_anti_p, hru_anti_n := hru_anti_n, hδp_prop := hδp_prop, hδn_prop := hδn_prop
    hεy0 := hεy0, hεy_le := min_le_left _ _
    hεy_δ := lt_of_le_of_lt (hεy_mul.trans (min_le_left _ _)) (half_lt_self hδu0)
    hεy_band := lt_of_le_of_lt (hεy_mul.trans (min_le_right _ _)) (by linarith)
    hθ₀ := hθ₀ }⟩

end BPartnerPatchSetup

#print axioms Poincare4DModern.Core.swFinalA0C4B1_exists_ctx

end Poincare4DModern.Core
