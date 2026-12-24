import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00B1_LocalPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00B2: Neck Geometry & Constant-Inner Thinning
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00B2_ConstInnerThin4D`)
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Contraction-Neck Strict Second-Factor Bound & Injectivity -/

section S31SNeckGeometry

/-- Strict `‖euc4SndCLM‖ > 63/64` on the open contraction neck `{|q 2| < 1/2}`. -/
theorem s31s_modelExactNeck_open_snd_gt {q : SphereS2} (hq : |q.1 2| < 1 / 2) :
    63 / 64 < ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (q.1, 0))‖ := by
  have hfs := v0ModelExactNeck_fst_snd (show q ∈ swarmContractionNeck from hq.le)
  rw [hfs.2.2.1]
  set s := q.1 2
  have hsq : s ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  by_cases h0 : s ^ 2 ≤ 235 / 1000
  · rw [swarmBeta_eq_zero h0, zero_mul, sub_zero]; norm_num
  · have h34 : 3 / 4 < 1 - s ^ 2 := by linarith
    have hsqrt_gt : Real.sqrt 3 / 2 < Real.sqrt (1 - s ^ 2) := by
      have h1 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2 : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg (1 - s ^ 2)]
    have hG_gt : 63 / 64 < swarmG s := by
      unfold swarmG
      have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hmul : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [h3p.ne']
      have hlt := mul_lt_mul_of_pos_left hsqrt_gt (by positivity : (0 : ℝ) < (63 / 64 : ℝ) * (2 / Real.sqrt 3))
      have hrhs : (63 / 64 : ℝ) * (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 63 / 64 := by
        rw [mul_assoc, hmul, mul_one]
      linarith
    obtain ⟨_, hb1⟩ := swarmBeta_bounds s
    have hG_lt : swarmG s < 1 := swarmG_lt_one_of_sq_gt (not_le.mp h0) (by linarith)
    nlinarith

private lemma s31s_neck_snd_formula {q : SphereS2} (hq : q ∈ swarmContractionNeck) :
    ‖swarmXY q.1‖ ^ 2 = 1 - (q.1 2) ^ 2 ∧ (3 / 4 : ℝ) ≤ ‖swarmXY q.1‖ ∧
    euc4SndCLM (swarmBlendNeckShifted (1 / 16) (q.1, 0)) =
      ((1 - swarmBeta (q.1 2) * (1 - swarmG (q.1 2))) / ‖swarmXY q.1‖) • swarmAngleShift2D (swarmXY q.1) := by
  have hq_abs : |q.1 2| ≤ 1 / 2 := hq
  have hsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
    have hn : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_sq : ‖swarmXY q.1‖ ^ 2 = 1 - q.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
  have hs_sq : q.1 2 ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 2)]
  have hxy_ge : (3 / 4 : ℝ) ≤ ‖swarmXY q.1‖ := by nlinarith [norm_nonneg (swarmXY q.1)]
  have hxy_pos : 0 < ‖swarmXY q.1‖ := by linarith
  have hg_eq : (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q.1‖ = swarmG (q.1 2) := by
    unfold swarmG; rw [← Real.sqrt_sq (norm_nonneg _), hxy_sq]
  have hr2_ge := (v0ModelExactNeck_fst_snd hq).2.2.2.1
  have hR1p : 0 < swarmR1 (q.1 2) +
      (1 - Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
        Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64 := by
    rw [swarmClamp2D_eq_self (by simp)]; simp; linarith [(swarmR1_bounds (q.1 2)).1]
  have hR2p : 0 < (1 - swarmBeta (q.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q.1‖)) *
      ((1 - (Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
        Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64) / (63 / 64)) -
      (1 / 16 : ℝ) / 8 * swarmMu (q.1 2) * (swarmClamp2D 0) 0 := by
    rw [swarmClamp2D_eq_self (by simp), hg_eq]
    simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
      show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num, mul_one]; linarith
  have hpsi := swarmBlendNeckShifted_eq_psi_raw (1 / 16) (q.1, 0) hxy_ge hR1p hR2p
  refine ⟨hxy_sq, hxy_ge, ?_⟩
  rw [hpsi]; dsimp only [swarmPsiShift, swarmBlendNeckRaw, euc4SndCLM]
  rw [swarmChiXY_eq_one hxy_ge, swarmClamp2D_eq_self (by simp), hg_eq]
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero,
    Real.sin_zero, sub_zero, show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num,
    one_mul, mul_one, add_sub_cancel]
  exact swarmAngleShift2D_smul_pos (div_pos (by linarith) hxy_pos) _

set_option maxHeartbeats 600000 in
/-- Global injectivity of `swarmBlendNeckShifted (1 / 16) (·.1, 0)` on `swarmContractionNeck`. -/
theorem s31s_swarmBlendNeckShifted_injOn_neck :
    Set.InjOn (fun q : SphereS2 => swarmBlendNeckShifted (1 / 16) (q.1, 0)) swarmContractionNeck := by
  intro q₁ hq₁ q₂ hq₂ hEq
  obtain ⟨hf1, hfn1, hsn1, _, _, _⟩ := v0ModelExactNeck_fst_snd hq₁
  obtain ⟨hf2, hfn2, hsn2, hr22, _, _⟩ := v0ModelExactNeck_fst_snd hq₂
  set s₁ := q₁.1 2; set s₂ := q₂.1 2
  have hs1_abs : |s₁| ≤ 1 / 2 := hq₁
  have hs2_abs : |s₂| ≤ 1 / 2 := hq₂
  have hfst_eq : euc4FstCLM (swarmBlendNeckShifted (1 / 16) (q₁.1, 0)) =
      euc4FstCLM (swarmBlendNeckShifted (1 / 16) (q₂.1, 0)) := congrArg euc4FstCLM hEq
  have hr1_eq : swarmR1 s₁ = swarmR1 s₂ := by
    have := congrArg norm hfst_eq; rwa [hfn1, hfn2] at this
  have hrot_eq : rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₁)) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₂)) torusBaseE0 := by
    rw [hf1, hf2, hr1_eq] at hfst_eq
    have hr1p : 0 < swarmR1 s₂ := by linarith [(swarmR1_bounds s₂).1]
    exact smul_right_injective (Euc 2) hr1p.ne' hfst_eq
  obtain ⟨k, hk⟩ := (rotAngle2D_baseE0_eq_iff _ _).mp hrot_eq
  have hdiff_lt : |swarmShiftAngle (swarmThetaPreLong s₁) - swarmShiftAngle (swarmThetaPreLong s₂)| <
      2 * Real.pi := by
    have hlo1 := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₁).1
    have hhi1 := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₁).2
    have hlo2 := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₂).1
    have hhi2 := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₂).2
    have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
      have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
    have hlt := strictMono_swarmShiftAngle (show -(1 / 16 : ℝ) < 1 / 16 by norm_num)
    rw [abs_lt]; constructor <;> linarith
  have hk0 : k = 0 := by
    have hsub : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      have : swarmShiftAngle (swarmThetaPreLong s₁) - swarmShiftAngle (swarmThetaPreLong s₂) =
          (k : ℝ) * (2 * Real.pi) := by linarith
      rwa [← this]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hsub
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h1 : (-1 : ℤ) < k ∧ k < 1 := by
      constructor <;> by_contra hle <;> push Not at hle
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast hle
        linarith [(abs_lt.mp hlt1).1]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        linarith [(abs_lt.mp hlt1).2]
    omega
  have hpre_eq : swarmThetaPreLong s₁ = swarmThetaPreLong s₂ := by
    apply strictMono_swarmShiftAngle.injective; rw [hk, hk0]; simp
  have hr2_eq : 1 - swarmBeta s₁ * (1 - swarmG s₁) = 1 - swarmBeta s₂ * (1 - swarmG s₂) := by
    have := congrArg (fun v => ‖euc4SndCLM v‖) hEq; rwa [hsn1, hsn2] at this
  have hanti : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_swarmThetaPreLong.continuous.continuousOn
      fun t ht => by
        rw [interior_Icc] at ht
        exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
  have hr2_strict : ∀ a b : ℝ, 495 / 1000 ≤ a → a < b → b ≤ 1 / 2 →
      1 - swarmBeta b * (1 - swarmG b) < 1 - swarmBeta a * (1 - swarmG a) := fun a b ha hab hb => by
    have hsq_a : 235 / 1000 < a ^ 2 := by nlinarith
    have hsq_ab : a ^ 2 < b ^ 2 := by nlinarith
    have hb_pos : 0 < swarmBeta a := by
      unfold swarmBeta; exact Real.smoothTransition.pos_of_pos (by linarith)
    have hb_le : swarmBeta a ≤ swarmBeta b := by
      unfold swarmBeta; exact Real.smoothTransition.monotone (by linarith)
    have hG_lt1 : swarmG a < 1 := swarmG_lt_one_of_sq_gt hsq_a (by nlinarith)
    have hG_strict : swarmG b < swarmG a := by
      unfold swarmG
      have hsqrt : Real.sqrt (1 - b ^ 2) < Real.sqrt (1 - a ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
      exact mul_lt_mul_of_pos_left hsqrt (by positivity)
    nlinarith
  have hs_eq : s₁ = s₂ := by
    by_cases h1 : 495 / 1000 ≤ |s₁|
    · by_cases h2 : 495 / 1000 ≤ |s₂|
      · have hsign : (495 / 1000 ≤ s₁ ∧ 495 / 1000 ≤ s₂) ∨ (s₁ ≤ -(495 / 1000) ∧ s₂ ≤ -(495 / 1000)) := by
          rcases le_abs.mp h1 with hp1 | hn1 <;> rcases le_abs.mp h2 with hp2 | hn2
          · exact Or.inl ⟨hp1, hp2⟩
          · rw [swarmThetaPreLong_eq_pos hp1, swarmThetaPreLong_eq_neg (by linarith)] at hpre_eq
            linarith [Real.two_le_pi]
          · rw [swarmThetaPreLong_eq_neg (by linarith), swarmThetaPreLong_eq_pos hp2] at hpre_eq
            linarith [Real.two_le_pi]
          · exact Or.inr ⟨by linarith, by linarith⟩
        rcases hsign with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (hr2_strict s₁ s₂ ha1 hlt (abs_le.mp hs2_abs).2).ne hr2_eq.symm
          · exact (hr2_strict s₂ s₁ ha2 hgt (abs_le.mp hs1_abs).2).ne hr2_eq
        · have hev (s : ℝ) : swarmBeta (-s) = swarmBeta s ∧ swarmG (-s) = swarmG s := by
            simp [swarmBeta, swarmG]
          have hs1_lo : -(1 / 2 : ℝ) ≤ s₁ := (abs_le.mp hs1_abs).1
          have hs2_lo : -(1 / 2 : ℝ) ≤ s₂ := (abs_le.mp hs2_abs).1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hst := hr2_strict (-s₂) (-s₁) (by linarith) (by linarith) (by linarith)
            rw [(hev s₁).1, (hev s₁).2, (hev s₂).1, (hev s₂).2] at hst; exact hst.ne hr2_eq
          · have hst := hr2_strict (-s₁) (-s₂) (by linarith) (by linarith) (by linarith)
            rw [(hev s₁).1, (hev s₁).2, (hev s₂).1, (hev s₂).2] at hst; exact hst.ne hr2_eq.symm
      · push Not at h2
        rcases le_abs.mp h1 with hp1 | hn1
        · rw [swarmThetaPreLong_eq_pos hp1] at hpre_eq
          have hlt := hanti ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ ⟨by norm_num, by norm_num⟩ (abs_lt.mp h2).2
          rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
        · rw [swarmThetaPreLong_eq_neg (by linarith)] at hpre_eq
          have hlt := hanti ⟨by norm_num, by norm_num⟩ ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ (abs_lt.mp h2).1
          rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
    · push Not at h1
      by_cases h2 : 495 / 1000 ≤ |s₂|
      · rcases le_abs.mp h2 with hp2 | hn2
        · rw [swarmThetaPreLong_eq_pos (s := s₂) hp2] at hpre_eq
          have hlt := hanti ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩ ⟨by norm_num, by norm_num⟩ (abs_lt.mp h1).2
          rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
        · rw [swarmThetaPreLong_eq_neg (s := s₂) (by linarith)] at hpre_eq
          have hlt := hanti ⟨by norm_num, by norm_num⟩ ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩ (abs_lt.mp h1).1
          rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
      · push Not at h2
        exact hanti.injOn ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
          ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ hpre_eq
  have hs_eq' : q₁.1 2 = q₂.1 2 := hs_eq
  obtain ⟨hx1_sq, hx1_ge, hsnd1⟩ := s31s_neck_snd_formula hq₁
  obtain ⟨hx2_sq, hx2_ge, hsnd2⟩ := s31s_neck_snd_formula hq₂
  have hxy_norm_eq : ‖swarmXY q₁.1‖ = ‖swarmXY q₂.1‖ := by
    have : ‖swarmXY q₁.1‖ ^ 2 = ‖swarmXY q₂.1‖ ^ 2 := by rw [hx1_sq, hx2_sq, hs_eq']
    nlinarith [norm_nonneg (swarmXY q₁.1), norm_nonneg (swarmXY q₂.1)]
  have hsnd_eq := congrArg euc4SndCLM hEq
  rw [hsnd1, hsnd2, hs_eq', hxy_norm_eq] at hsnd_eq
  have hsc_pos : 0 < (1 - swarmBeta s₂ * (1 - swarmG s₂)) / ‖swarmXY q₂.1‖ :=
    div_pos (by linarith) (by linarith)
  have hang_eq := smul_right_injective (Euc 2) hsc_pos.ne' hsnd_eq
  have hxy_eq : swarmXY q₁.1 = swarmXY q₂.1 := swarmAngleShift2D_injOn
    (by intro h0; rw [h0, norm_zero] at hx1_ge; linarith)
    (by intro h0; rw [h0, norm_zero] at hx2_ge; linarith) hang_eq
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg (fun v : Euc 2 => v 0) hxy_eq
  · exact congrArg (fun v : Euc 2 => v 1) hxy_eq
  · exact hs_eq

end S31SNeckGeometry

/-! ## Section 2: Constant-Inner Thinning (`s31s_exists_capB_constInner_thin`) -/

section S31SConstInnerThin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Exact constant normal offset `(±ρ/2, 0) : ClosedD2` for `s : Bool` and `0 < ρ ≤ 1`. -/
def s31sConstOffset (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (s : Bool) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![if s then ρ / 2 else -(ρ / 2), 0], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![if s then ρ / 2 else -(ρ / 2), 0] : Euc 2)‖ ^ 2 = (ρ / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases s <;> simp [Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![if s then ρ / 2 else -(ρ / 2), 0] : Euc 2)]⟩

lemma s31sConstOffset_norm (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (s : Bool) :
    ‖(s31sConstOffset ρ hρ0 hρ1 s : Euc 2)‖ = ρ / 2 := by
  have hsq : ‖(s31sConstOffset ρ hρ0 hρ1 s : Euc 2)‖ ^ 2 = (ρ / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    cases s <;> simp [s31sConstOffset, Real.norm_eq_abs, abs_of_pos hρ0]
  nlinarith [norm_nonneg (s31sConstOffset ρ hρ0 hρ1 s : Euc 2)]

lemma s31sConstOffset_eq_smul (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (s : Bool) :
    (s31sConstOffset ρ hρ0 hρ1 s : Euc 2) = ρ • (swarmContractionOffset s : Euc 2) := by
  ext i; fin_cases i <;> cases s <;> simp [s31sConstOffset, swarmContractionOffset, PiLp.smul_apply] <;> ring

/-- Local-to-collar injectivity on `{1/2 - r_inj ≤ ‖p.1‖}` for some `r_inj ∈ (0, 1/8]`. -/
lemma s31s_exists_capB_collar_inj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) :
    ∃ r_inj : ℝ, 0 < r_inj ∧ r_inj ≤ 1 / 8 ∧
      Set.InjOn M_B.disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖} := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  choose U hU_nhds hU_inj using M_B.disc.locally_injective
  let Δ_open : Set (StandardHandle × StandardHandle) :=
    ⋃ p : StandardHandle, interior (U p) ×ˢ interior (U p)
  have hΔ_open : IsOpen Δ_open := isOpen_iUnion fun _ => isOpen_interior.prod isOpen_interior
  have hΔ_inj : ∀ pq ∈ Δ_open, M_B.disc.framing pq.1 = M_B.disc.framing pq.2 → pq.1 = pq.2 := by
    rintro ⟨p, q⟩ hmem hEq
    rcases Set.mem_iUnion.mp hmem with ⟨x, hpx, hqx⟩
    exact hU_inj x (interior_subset hpx) (interior_subset hqx) hEq
  let S_dup : Set (StandardHandle × StandardHandle) :=
    {pq | pq ∉ Δ_open ∧ M_B.disc.framing pq.1 = M_B.disc.framing pq.2}
  have hSdup_cpt : IsCompact S_dup :=
    (hΔ_open.isClosed_compl.inter (isClosed_eq (M_B.disc.framing.continuous.comp continuous_fst)
      (M_B.disc.framing.continuous.comp continuous_snd))).isCompact
  have hInj_half : Set.InjOn M_B.disc.framing {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
    intro p hp q hq hEq
    rw [hCollar p hp, hCollar q hq] at hEq
    have h4 (x : StandardHandle) : swarmModelMeridianB.framing x ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨x, rfl⟩))
    exact swarmMeridianB_handle_injective (C.scaledEmbed_injOn hR.le (h4 p) (h4 q) hEq)
  by_cases hne : S_dup.Nonempty
  · let f : StandardHandle × StandardHandle → ℝ := fun pq => max (1 / 2 - ‖(pq.1.1 : Euc 2)‖) (1 / 2 - ‖(pq.2.1 : Euc 2)‖)
    have hf_cont : Continuous f :=
      (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).norm).max
        (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm)
    obtain ⟨pqm, hpqm, hmin⟩ := hSdup_cpt.exists_isMinOn hne hf_cont.continuousOn
    have hfm_pos : 0 < f pqm := by
      by_contra hle; push Not at hle
      have h1 : (1 / 2 : ℝ) ≤ ‖(pqm.1.1 : Euc 2)‖ := by linarith [(max_le_iff.mp hle).1]
      have h2 : (1 / 2 : ℝ) ≤ ‖(pqm.2.1 : Euc 2)‖ := by linarith [(max_le_iff.mp hle).2]
      have heq : pqm.1 = pqm.2 := hInj_half h1 h2 hpqm.2
      exact hpqm.1 (Set.mem_iUnion.mpr ⟨pqm.1, mem_interior_iff_mem_nhds.mpr (hU_nhds pqm.1),
        heq ▸ mem_interior_iff_mem_nhds.mpr (hU_nhds pqm.1)⟩)
    refine ⟨min (f pqm / 2) (1 / 8), lt_min (half_pos hfm_pos) (by norm_num), min_le_right _ _,
      fun p hp q hq hEq => ?_⟩
    by_cases hmem : (p, q) ∈ Δ_open
    · exact hΔ_inj (p, q) hmem hEq
    · exfalso
      have hge := hmin (show (p, q) ∈ S_dup from ⟨hmem, hEq⟩)
      have hlt : f (p, q) < f pqm := by
        have hr : min (f pqm / 2) (1 / 8) ≤ f pqm / 2 := min_le_left _ _
        have hp_le : 1 / 2 - min (f pqm / 2) (1 / 8) ≤ ‖(p.1 : Euc 2)‖ := hp
        have hq_le : 1 / 2 - min (f pqm / 2) (1 / 8) ≤ ‖(q.1 : Euc 2)‖ := hq
        have hp' : 1 / 2 - ‖(p.1 : Euc 2)‖ ≤ min (f pqm / 2) (1 / 8) := by linarith
        have hq' : 1 / 2 - ‖(q.1 : Euc 2)‖ ≤ min (f pqm / 2) (1 / 8) := by linarith
        exact (max_le hp' hq').trans_lt (by linarith)
      exact not_lt_of_ge hge hlt
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 8, by norm_num, le_rfl, fun p _ q _ hEq => ?_⟩
    by_cases hmem : (p, q) ∈ Δ_open
    · exact hΔ_inj (p, q) hmem hEq
    · exfalso; have hm : (p, q) ∈ S_dup := ⟨hmem, hEq⟩; rw [hne] at hm; exact hm

private lemma s31s_exists_slab_outer_width_clear
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (M_B : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    (hOuter : Disjoint (M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z) :
    ∃ r_w : ℝ, 0 < r_w ∧ r_w ≤ 1 / 8 ∧
      Disjoint (M_B.disc.framing ''
        {p : StandardHandle | 1 / 2 - r_w ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set StandardHandle := {p | (p.2 : Euc 2) 1 = 0 ∧ M_B.disc.framing p ∈ Z}
  have hS_cpt : IsCompact S :=
    ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
      (hZ_cl.preimage M_B.disc.framing.continuous)).isCompact
  by_cases hne : S.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hS_cpt.exists_isMinOn hne
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm).continuousOn
    have hpos : 0 < 1 / 2 - ‖(pmin.1 : Euc 2)‖ := by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hOuter ⟨pmin, ⟨by linarith, hpmin.1⟩, rfl⟩ hpmin.2
    refine ⟨min ((1 / 2 - ‖(pmin.1 : Euc 2)‖) / 2) (1 / 8), lt_min (half_pos hpos) (by norm_num),
      min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hpZ
    have hge : 1 / 2 - ‖(pmin.1 : Euc 2)‖ ≤ 1 / 2 - ‖(p.1 : Euc 2)‖ := hmin (show p ∈ S from ⟨hp2, hpZ⟩)
    have hr : min ((1 / 2 - ‖(pmin.1 : Euc 2)‖) / 2) (1 / 8) ≤ (1 / 2 - ‖(pmin.1 : Euc 2)‖) / 2 := min_le_left _ _
    exact not_lt_of_ge hge (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 8, by norm_num, le_rfl, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨_, hp2⟩, rfl⟩ hpZ
    have hm : p ∈ S := ⟨hp2, hpZ⟩; rw [hne] at hm; exact hm

private lemma s31s_exists_inner_normal_radius_clear
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (M_B : SmoothCap4D b) {r_rad : ℝ} {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}) Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ r_rad → ‖(p.2 : Euc 2)‖ ≤ ρ → M_B.disc.framing p ∉ Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set StandardHandle := {p | ‖(p.1 : Euc 2)‖ ≤ r_rad ∧ M_B.disc.framing p ∈ Z}
  have hS_cpt : IsCompact S :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (hZ_cl.preimage M_B.disc.framing.continuous)).isCompact
  by_cases hne : S.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hS_cpt.exists_isMinOn hne
      ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
    have hv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
      have hv0 : pmin.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (norm_eq_zero.mp h0.symm)
      have hcore_eq : M_B.disc.core pmin.1 = M_B.disc.framing pmin := by
        change M_B.disc.framing (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [← hv0]
      exact Set.disjoint_left.mp hCore ⟨pmin.1, hpmin.1, hcore_eq⟩ hpmin.2
    refine ⟨min 1 (‖(pmin.2 : Euc 2)‖ / 2), lt_min zero_lt_one (half_pos hv_pos), min_le_left _ _,
      fun p hp1 hp2 hpZ => ?_⟩
    have hge : ‖(pmin.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin (show p ∈ S from ⟨hp1, hpZ⟩)
    exact not_lt_of_ge hge (lt_of_le_of_lt (hp2.trans (min_le_right _ _)) (by linarith))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, le_rfl, fun p hp1 _ hpZ => by
      have hm : p ∈ S := ⟨hp1, hpZ⟩; rw [hne] at hm; exact hm⟩

set_option maxHeartbeats 800000 in
/-- **Single-Step Constant-Inner Thinning (`s31s_exists_capB_constInner_thin`)**. -/
theorem s31s_exists_capB_constInner_thin
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {r_cap ε_cap : ℝ} (hrcap : 0 < r_cap) (hεcap : 0 < ε_cap)
    {Z_ext Z_ns Z_MB_out_extra : Set M}
    (hZext_cl : IsClosed Z_ext) (hZns_cl : IsClosed Z_ns) (hZmb_cl : IsClosed Z_MB_out_extra)
    (hOuterSlab_sub_ns : C.scaledEmbed '' v0ModelOuterSlab ⊆ Z_ns)
    (hOuter_ext : Disjoint (M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext)
    (hOuter_mb : Disjoint (M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_MB_out_extra)
    (hCore_ext : Disjoint (Set.range M_B.disc.core) Z_ext)
    (hInner_ns : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns) :
    ∃ (M_B' : SmoothCap4D b) (r_inj r₀ ρ_th : ℝ)
      (hρ0 : 0 < ρ_th) (hρ1 : ρ_th ≤ 1),
      0 < r₀ ∧ r₀ ≤ min r_cap (1 / 8) ∧ r₀ ≤ r_inj ∧ r_inj ≤ 1 / 8 ∧
      ρ_th / 2 < ε_cap ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        M_B'.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      Set.range M_B'.disc.framing ⊆ Set.range M_B.disc.framing ∧
      Set.InjOn M_B.disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖} ∧
      (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
        M_B'.disc.framing (u, swarmContractionOffset s) =
          M_B.disc.framing (u, s31sConstOffset ρ_th hρ0 hρ1 s)) ∧
      (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        M_B'.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
        ‖euc4SndCLM (v0ChartUnscale C (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128) ∧
      (∀ s : Bool, Disjoint (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) Z_ext) ∧
      (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
        M_B'.disc.framing (u, swarmContractionOffset s) ∉ Z_ns) ∧
      Disjoint (M_B'.disc.framing ''
        ({u : ClosedD2 | 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ 1 / 2} ×ˢ
          {swarmContractionOffset true, swarmContractionOffset false}))
        (Z_MB_out_extra ∪ Set.range M_B.disc.core) ∧
      (∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ < 1 / 2 - r₀ →
        1 / 2 - r₀ ≤ ‖(u₂ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ ≤ 1 / 2 →
        M_B'.disc.framing (u₁, swarmContractionOffset s₁) ≠
          M_B'.disc.framing (u₂, swarmContractionOffset s₂)) ∧
      (∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2),
        1 / 2 - r₀ ≤ ‖(u₁ : Euc 2)‖ → ‖(u₁ : Euc 2)‖ ≤ 1 / 2 →
        1 / 2 - r₀ ≤ ‖(u₂ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ ≤ 1 / 2 →
        M_B'.disc.framing (u₁, swarmContractionOffset s₁) =
          M_B'.disc.framing (u₂, swarmContractionOffset s₂) → u₁ = u₂ ∧ s₁ = s₂) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨r_snd, hrsnd0, _, hInner_snd⟩ := exists_capB_innerCollar_sndNorm_lt C hR M_B hCollar
  obtain ⟨r_inj, hrinj0, hrinj_le, hCol_inj⟩ := s31s_exists_capB_collar_inj C hR M_B hCollar
  let K_core_in : Set M := M_B.disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 1 / 2 - r_inj}
  have hKcore_cl : IsClosed K_core_in :=
    ((isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact.image M_B.disc.core.continuous).isClosed
  have hOuter_eq_mod : M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩, (hCollar p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, hCollar p hp.1⟩
  have hOuter_core : Disjoint (M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) K_core_in := by
    rw [hOuter_eq_mod, Set.disjoint_left]
    rintro x hx ⟨v, hv, rfl⟩
    have hv' : ‖(v : Euc 2)‖ ≤ 1 / 2 - r_inj := hv
    exact Set.disjoint_left.mp hInner_ns ⟨v, show ‖(v : Euc 2)‖ < 1 / 2 by linarith only [hv', hrinj0], rfl⟩
      (hOuterSlab_sub_ns hx)
  let Z_out_comb : Set M := Z_ext ∪ Z_MB_out_extra ∪ K_core_in
  obtain ⟨r_ext, hrext0, _, hOuter_comb⟩ := s31s_exists_slab_outer_width_clear M_B
    ((hZext_cl.union hZmb_cl).union hKcore_cl) ((hOuter_ext.union_right hOuter_mb).union_right hOuter_core)
  let r₀ : ℝ := min r_snd (min r_inj (min r_ext (min r_cap (1 / 8))))
  have hr₀0 : 0 < r₀ := lt_min hrsnd0 (lt_min hrinj0 (lt_min hrext0 (lt_min hrcap (by norm_num))))
  have hr₀_snd : r₀ ≤ r_snd := min_le_left _ _
  have hr₀_inj : r₀ ≤ r_inj := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_ext : r₀ ≤ r_ext := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_cap8 : r₀ ≤ min r_cap (1 / 8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀_8 : r₀ ≤ 1 / 8 := hr₀_cap8.trans (min_le_right _ _)
  let K_col_all : Set M := M_B.disc.framing ''
    {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}
  have hKcol_cl : IsClosed K_col_all :=
    (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
      M_B.disc.framing.continuous).isClosed
  have hKcol_disj_comb : Disjoint K_col_all Z_out_comb :=
    hOuter_comb.mono_left (Set.image_mono fun p (hp : 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0) =>
      show 1 / 2 - r_ext ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0 from ⟨by linarith only [hp.1, hr₀_ext], hp.2⟩)
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁_clear⟩ := s31s_exists_inner_normal_radius_clear M_B (r_rad := 1 / 2 - r₀)
    (hZext_cl.union hZns_cl)
    ((hCore_ext.mono_left (Set.image_subset_range _ _)).union_right
      (hInner_ns.mono_left (Set.image_mono fun u (hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀) =>
        show ‖(u : Euc 2)‖ < 1 / 2 by linarith only [hu, hr₀0])))
  obtain ⟨ρ₂, hρ₂0, hρ₂1, hρ₂_clear⟩ := s31s_exists_inner_normal_radius_clear M_B (r_rad := 1 / 2 - r_inj)
    hKcol_cl (hKcol_disj_comb.symm.mono_left (Set.subset_union_right))
  let ρ_th : ℝ := min (min ρ₁ ρ₂) (min 1 ε_cap)
  have hρ0 : 0 < ρ_th := lt_min (lt_min hρ₁0 hρ₂0) (lt_min zero_lt_one hεcap)
  have hρ1 : ρ_th ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_half_lt : ρ_th / 2 < ε_cap := by
    have hle : ρ_th ≤ ε_cap := (min_le_right _ _).trans (min_le_right _ _); linarith only [hρ0, hle]
  have hρ_le1 : ρ_th ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le2 : ρ_th ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  let a : ℝ := 1 / 2 - r₀ / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith only [hr₀_8]
  have ha1 : a < 1 / 2 := by dsimp only [a]; linarith only [hr₀0]
  obtain ⟨M_B', hMB'_eq⟩ : ∃ x : SmoothCap4D b, x = M_B.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1 := ⟨_, rfl⟩
  have hMB'_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B'.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) := by
    rw [hMB'_eq]; exact fun p hp => (M_B.thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1 p hp).trans (hCollar p hp)
  have hMB'_rng : Set.range M_B'.disc.framing ⊆ Set.range M_B.disc.framing := by
    rw [hMB'_eq]; exact M_B.thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1
  have hPt_formula (s : Bool) (u : ClosedD2) :
      ∃ (w : ClosedD2) (sc : ℝ),
        M_B'.disc.framing (u, swarmContractionOffset s) = M_B.disc.framing (u, w) ∧
        w.1 = sc • (swarmContractionOffset s).1 ∧ (w : Euc 2) 1 = 0 ∧
        (w : Euc 2) 0 = sc * (if s then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∧
        ρ_th ≤ sc ∧ sc ≤ 1 ∧
        (‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ → sc = ρ_th) := by
    rw [hMB'_eq]
    let sc := thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc_bd := thinNormalScale_bounds hρ1 (r₀ := 2 * a) (r := 2 * ‖(u : Euc 2)‖)
    have hwn : ‖sc • (swarmContractionOffset s).1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hsc_bd.1)]
      have h1 : ‖(swarmContractionOffset s).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (swarmContractionOffset s).2
      have h2 : 0 ≤ ‖(swarmContractionOffset s).1‖ := norm_nonneg _
      nlinarith only [h1, h2, hρ0, hsc_bd.1, hsc_bd.2]
    let w : ClosedD2 := ⟨sc • (swarmContractionOffset s).1, mem_closedBall_zero_iff.mpr hwn⟩
    refine ⟨w, sc, rfl, rfl, ?_, ?_, hsc_bd.1, hsc_bd.2, fun hu =>
      thinNormalScale_eq_rho (by dsimp only [a]; linarith only [hr₀0])
        (by dsimp only [a]; linarith only [hu, hr₀0])⟩
    · change (sc • (swarmContractionOffset s : Euc 2)) 1 = 0
      cases s <;> simp [swarmContractionOffset, PiLp.smul_apply]
    · change (sc • (swarmContractionOffset s : Euc 2)) 0 = _
      cases s <;> simp [swarmContractionOffset, PiLp.smul_apply, sc]
  clear hMB'_eq
  have hConst_in (s : Bool) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀) :
      M_B'.disc.framing (u, swarmContractionOffset s) = M_B.disc.framing (u, s31sConstOffset ρ_th hρ0 hρ1 s) := by
    obtain ⟨w, sc, hfw, hw_eq, _, _, _, _, hsc_eq⟩ := hPt_formula s u
    rw [hfw]; congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    rw [hw_eq, hsc_eq hu, s31sConstOffset_eq_smul]
  refine ⟨M_B', r_inj, r₀, ρ_th, hρ0, hρ1, hr₀0, hr₀_cap8, hr₀_inj, hrinj_le, hρ_half_lt,
    hMB'_col, hMB'_rng, hCol_inj, hConst_in, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s u hu_ge hu_lt
    obtain ⟨w, sc, hfw, _, hw1, hw0, hsc_ge, hsc_le, _⟩ := hPt_formula s u
    let t : ℝ := sc * (if s then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    have ht : |t| ≤ 1 := by
      dsimp only [t]; rw [abs_mul, abs_of_nonneg (hρ0.le.trans hsc_ge)]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> norm_num <;> linarith only [hsc_le, hsc_ge, hρ0]
    have hw_t : w = ⟨WithLp.toLp 2 ![t, 0], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hab : t ^ 2 ≤ 1 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
        nlinarith only [hsq, hab, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩ := by
      apply Subtype.ext; ext i; fin_cases i; exact hw0; exact hw1
    rw [hfw, hw_t]
    exact hInner_snd u t ht (by linarith only [hu_ge, hr₀_snd]) hu_lt
  · intro s; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hZ
    dsimp only at hZ
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀
    · rw [hConst_in s u hu] at hZ
      exact hρ₁_clear (u, s31sConstOffset ρ_th hρ0 hρ1 s) hu
        (by rw [s31sConstOffset_norm]; linarith only [hρ0, hρ_le1]) (Or.inl hZ)
    · obtain ⟨w, _, hfw, _, hw1, _, _, _, _⟩ := hPt_formula s u
      rw [hfw] at hZ
      exact Set.disjoint_left.mp hKcol_disj_comb ⟨(u, w), ⟨(not_le.mp hu).le, hw1⟩, rfl⟩ (Or.inl (Or.inl hZ))
  · intro s u hu hZ
    rw [hConst_in s u hu] at hZ
    exact hρ₁_clear (u, s31sConstOffset ρ_th hρ0 hρ1 s) hu
      (by rw [s31sConstOffset_norm]; linarith only [hρ0, hρ_le1]) (Or.inr hZ)
  · rw [Set.disjoint_left]; rintro _ ⟨⟨u, w_s⟩, ⟨⟨hu_ge, _⟩, hws⟩, rfl⟩ hRhs
    have hws_ex : ∃ s : Bool, w_s = swarmContractionOffset s := by
      rcases hws with rfl | rfl; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩
    rcases hws_ex with ⟨s, rfl⟩
    obtain ⟨w, sc, hfw, _, hw1, hw0, hsc_ge, _, _⟩ := hPt_formula s u
    have hmem_col : M_B'.disc.framing (u, swarmContractionOffset s) ∈ K_col_all := by
      rw [hfw]; exact ⟨(u, w), ⟨hu_ge, hw1⟩, rfl⟩
    rcases hRhs with hmb | ⟨v, hvEq⟩
    · exact Set.disjoint_left.mp hKcol_disj_comb hmem_col (Or.inl (Or.inr hmb))
    · by_cases hv : ‖(v : Euc 2)‖ ≤ 1 / 2 - r_inj
      · exact Set.disjoint_left.mp hKcol_disj_comb hmem_col (Or.inr ⟨v, hv, hvEq⟩)
      · push Not at hv
        have hcore_eq : M_B.disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) = M_B.disc.core v := rfl
        have hpair : (u, w) = (v, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          apply hCol_inj
          · change 1 / 2 - r_inj ≤ ‖(u : Euc 2)‖; linarith only [hu_ge, hr₀_inj]
          · exact hv.le
          · exact hfw.symm.trans (hvEq.symm.trans hcore_eq.symm)
        have hw0_eq : (w : Euc 2) 0 = 0 := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 0) hpair
        rw [hw0] at hw0_eq
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hw0_eq <;> linarith only [hw0_eq, hρ0, hsc_ge]
  · intro s₁ s₂ u₁ u₂ hu₁ hu₂ _ hEq
    obtain ⟨w₂, _, hfw₂, _, hw₂1, _, _, _, _⟩ := hPt_formula s₂ u₂
    have hmem_col : M_B'.disc.framing (u₂, swarmContractionOffset s₂) ∈ K_col_all := by
      rw [hfw₂]; exact ⟨(u₂, w₂), ⟨hu₂, hw₂1⟩, rfl⟩
    rw [hConst_in s₁ u₁ hu₁.le] at hEq
    by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 1 / 2 - r_inj
    · exact hρ₂_clear (u₁, s31sConstOffset ρ_th hρ0 hρ1 s₁) h1
        (by rw [s31sConstOffset_norm]; linarith only [hρ0, hρ_le2]) (hEq ▸ hmem_col)
    · push Not at h1
      have hpair : (u₁, s31sConstOffset ρ_th hρ0 hρ1 s₁) = (u₂, w₂) := by
        apply hCol_inj
        · exact h1.le
        · change 1 / 2 - r_inj ≤ ‖(u₂ : Euc 2)‖; linarith only [hu₂, hr₀_inj]
        · exact hEq.trans hfw₂
      have hu_eq : u₁ = u₂ := congrArg Prod.fst hpair
      rw [hu_eq] at hu₁; linarith only [hu₁, hu₂]
  · intro s₁ s₂ u₁ u₂ hu₁ _ hu₂ _ hEq
    obtain ⟨w₁, sc₁, hfw₁, _, _, hw₁0, hsc₁, _, _⟩ := hPt_formula s₁ u₁
    obtain ⟨w₂, sc₂, hfw₂, _, _, hw₂0, hsc₂, _, _⟩ := hPt_formula s₂ u₂
    have hpair : (u₁, w₁) = (u₂, w₂) := by
      apply hCol_inj
      · change 1 / 2 - r_inj ≤ ‖(u₁ : Euc 2)‖; linarith only [hu₁, hr₀_inj]
      · change 1 / 2 - r_inj ≤ ‖(u₂ : Euc 2)‖; linarith only [hu₂, hr₀_inj]
      · exact hfw₁.symm.trans (hEq.trans hfw₂)
    refine ⟨congrArg Prod.fst hpair, ?_⟩
    have hw_eq : (w₁ : Euc 2) 0 = (w₂ : Euc 2) 0 := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 0) hpair
    rw [hw₁0, hw₂0] at hw_eq
    cases s₁ <;> cases s₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hw_eq <;>
      first | rfl | linarith only [hw_eq, hρ0, hsc₁, hsc₂]

end S31SConstInnerThin

#print axioms s31s_modelExactNeck_open_snd_gt
#print axioms s31s_swarmBlendNeckShifted_injOn_neck
#print axioms s31s_exists_capB_collar_inj
#print axioms s31s_exists_capB_constInner_thin

end Poincare4DModern.Core
