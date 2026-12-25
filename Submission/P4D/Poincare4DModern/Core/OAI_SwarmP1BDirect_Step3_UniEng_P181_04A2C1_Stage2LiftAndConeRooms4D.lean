import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1A_RoomStep5_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B1_BodyAvoidStage2Lift4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2C1:
# Stage-2 Handle Lift (`S₂', S_B, G_A`), Torus-Core Projection & Pairwise-Disjoint `r₃⁻`-Outlet Cone Rooms
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D`)

Provides:
1. **`p1bStep3_uniEng_extProj_sub_Ktori`**: proves that the exterior linking-annulus projection
   `S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' {1/2 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1})`
   lies strictly inside `K_tori := T6.Φ '' (r₂.chart '' ((torusInclusion p '' (diskInTorus '' ball 0 (4/3))ᶜ) ×ˢ {0}))`,
   hence is automatically 100% disjoint from every thinned Stage-2 dual sphere `S_raw'`!
2. **`UniEngStage2BaseLiftPkg`** & **`p1bStep3_uniEng_build_stage2_baseLift`**:
   lifts `(S₂', S_B, G_A)` on one Stage-2 handle `(i₁, i₂)` (dual `i₂d`) using compiled
   `04A2B1.p1bStep3_uniEng_lift_stage2_child_extCollar_bodyAvoidFull` + `RouteB_03A`, AND builds
   pairwise-disjoint open `r₃⁻`-outlet rooms `V_room x ⊆ U_minus` (satisfying the exact attaching
   cone condition `hVroom_cone` required by `04A2B2.p1bStep3_uniEng_resolve_single_r3_outlet`)!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private room_exists_pos_lt_list room_swapAB_for_factor room_stage2_r3_far_sep room_stage2_build_b2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1A_RoomStep5_4D

section Stage2LiftAndConeRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Exterior Linking Projection Lands Inside `K_tori` -/

omit [SecondCountableTopology M] in
/-- Every point of `S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' {1/2 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1})`
has `φ`-coordinate antipodal to `torusBaseE0`, so its pinched torus image lies outside `diskInTorus '' ball 0 (4/3)`! -/
lemma p1bStep3_uniEng_extProj_sub_Ktori
    {obs : Set M} {b₂ b₂' : FramedDiskBoundary M obs}
    (r₂ : FramedSurface) {Φ : complexTwoSpace → M}
    (p_j : r₂.sites.sites) (f_tgt : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D b₂) (S₂' : SmoothModelSurfaceStage4D b₂')
    (j : Fin S₂.toThickened.genus) (j' : Fin S₂'.toThickened.genus)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z = Φ (r₂.chart (Prod.map (r₂.sites.torusInclusion p_j.1) id
      (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hS2'_tor_eq : ∀ z : Euc4, S₂'.torusMap j' z =
      match f_tgt with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z)
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
      Φ '' (r₂.chart '' ((r₂.sites.torusInclusion p_j.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ closedBall (0 : ℂ) ρ_tor)) := by
  let lam : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  rintro _ ⟨_, ⟨z, ⟨hu_lo, hu_hi, hv_le⟩, rfl⟩, rfl⟩
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  set θ : Euc2 := ‖u‖⁻¹ • u
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  set φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α + ρ * v 1)
  set φ : Euc2 := rotAngle2D φ_a torusAntiE0
  have hφ1 : ‖φ‖ = 1 := by dsimp only [φ]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
  set wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ * v 0) torusBaseE0
  have hwv1 : ‖wv‖ = 1 := by dsimp only [wv]; rw [norm_rotAngle2D, p1bStep3_norm_torusBaseE0]
  have hφ_bd : |φ_a| ≤ 1 / 8 := by
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le
    have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hα0]; exact hα16)
    have hρ32 : ρ ≤ 1 / 32 := by linarith [Real.sin_le hα0.le]
    have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : |Real.sin α + ρ * v 1| ≤ 1 := by
      calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
        _ ≤ 1 / 16 + (1 / 32) * 1 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg (v 1)]
        _ ≤ 1 := by norm_num
    dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith [abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α + ρ * v 1)]
  have hproj_eq : (extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) z = torusThickMap θ φ wv := by
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hu_lo hu_hi hv_le]
  have hpinch_φ_far : (2 : ℝ) ≤ ‖(unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩)))).1 - torusBaseE0‖ ^ 2 := by
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    change (2 : ℝ) ≤ ‖circlePinchMap lam φ - torusBaseE0‖ ^ 2
    rw [show φ = rotAngle2D φ_a torusAntiE0 from rfl, circlePinchMap_rotAntiE0 lam (by linarith [hφ_bd])]
    have hlamφ : |lam * φ_a| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hlam0]; nlinarith [hlam1, hφ_bd, abs_nonneg φ_a]
    have hcos_ge : 0 ≤ Real.cos (lam * φ_a) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := lam * φ_a)
      have h2 : (lam * φ_a) ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (lam * φ_a)]
      nlinarith
    have hsq : ‖rotAngle2D (lam * φ_a) torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos (lam * φ_a) := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.sin_sq_add_cos_sq (lam * φ_a); nlinarith
    linarith
  have hnot_disk : ∀ (t : twoTorus),
      (t.1 = p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∨
       t.2 = p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩)) →
      t ∉ diskInTorus '' ball (0 : ℂ) (4 / 3) := by
    rintro t ht ⟨w, hw, rfl⟩
    have hw_lt : ‖w‖ < 4 / 3 := mem_ball_zero_iff.mp hw
    have hw2 : ‖w‖ ≤ 2 := by linarith
    have hbr := oaiTorusBridge_A9_diskInTorus hw2
    set q : Euc2 := (1 / 4 : ℝ) • euc2ToComplex_A9.symm w
    have hq_norm : ‖q‖ < 1 / 3 := by
      dsimp only [q]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), LinearIsometryEquiv.norm_map]
      linarith
    have hq1 : ‖q‖ < 1 := by linarith
    have hdist : ‖(oaiTorusBridge_A9 (diskInTorus w)).1.1 - torusBaseE0‖ ^ 2 +
        ‖(oaiTorusBridge_A9 (diskInTorus w)).2.1 - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [hbr]
      have h (i : Fin 2) : |q i| ≤ 2 := by
        have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hq1; linarith
      change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = _
      rw [norm_sq_chordS1_sub_e0 (h 0), norm_sq_chordS1_sub_e0 (h 1), euc2_norm_sq_expand]
    have hq_sq : ‖q‖ ^ 2 < 1 / 9 := by nlinarith [norm_nonneg q]
    rcases ht with h1 | h2
    · have hge : (2 : ℝ) ≤ ‖(oaiTorusBridge_A9 (diskInTorus w)).1.1 - torusBaseE0‖ ^ 2 := by
        change (2 : ℝ) ≤ ‖(unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (diskInTorus w).1)).1 - torusBaseE0‖ ^ 2
        rw [h1]; exact hpinch_φ_far
      nlinarith [sq_nonneg ‖(oaiTorusBridge_A9 (diskInTorus w)).2.1 - torusBaseE0‖]
    · have hge : (2 : ℝ) ≤ ‖(oaiTorusBridge_A9 (diskInTorus w)).2.1 - torusBaseE0‖ ^ 2 := by
        change (2 : ℝ) ≤ ‖(unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (diskInTorus w).2)).1 - torusBaseE0‖ ^ 2
        rw [h2]; exact hpinch_φ_far
      nlinarith [sq_nonneg ‖(oaiTorusBridge_A9 (diskInTorus w)).1.1 - torusBaseE0‖]
  rw [hproj_eq, hS2'_tor_eq]
  cases f_tgt
  · dsimp only
    rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith), hS2_tor]
    have hnwv : ‖-wv‖ ≤ 1 := by rw [norm_neg]; exact hwv1.le
    let t1 : twoTorus :=
      (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩),
       p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩))
    have hpm : p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor 1 (torusThickMap φ θ (-wv)) =
        (t1, ρ_tor • euc2ToComplex_A9 (-wv)) := by
      unfold p1bStep3_oaiTorusPinchedMapSigned
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hnwv]
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [p1bStep3_normalSign, euc2ToComplex_A9]
    have hwc_le : ‖ρ_tor • euc2ToComplex_A9 (-wv)‖ ≤ ρ_tor := by
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, LinearIsometryEquiv.norm_map, norm_neg, hwv1, mul_one]
    refine ⟨_, ⟨(r₂.sites.torusInclusion p_j.1 t1, ρ_tor • euc2ToComplex_A9 (-wv)),
      ⟨⟨t1, hnot_disk t1 (Or.inl rfl), rfl⟩, mem_closedBall_zero_iff.mpr hwc_le⟩, ?_⟩, rfl⟩
    rw [hpm]; rfl
  · dsimp only
    rw [hS2_tor]
    let t2 : twoTorus :=
      (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩),
       p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩))
    have hpm : p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor 1 (torusThickMap θ φ wv) =
        (t2, ρ_tor • euc2ToComplex_A9 wv) := by
      unfold p1bStep3_oaiTorusPinchedMapSigned
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
      refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [p1bStep3_normalSign, euc2ToComplex_A9]
    have hwc_le : ‖ρ_tor • euc2ToComplex_A9 wv‖ ≤ ρ_tor := by
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
    refine ⟨_, ⟨(r₂.sites.torusInclusion p_j.1 t2, ρ_tor • euc2ToComplex_A9 wv),
      ⟨⟨t2, hnot_disk t2 (Or.inr rfl), rfl⟩, mem_closedBall_zero_iff.mpr hwc_le⟩, ?_⟩, rfl⟩
    rw [hpm]; rfl

private lemma u04A2C_circleParam_ne_diskCoord {s : ℝ} (hs : |s| < 1 / 4) {t : ℝ} (ht : |t| ≤ 4 / 3) :
    circleParam s ≠ circleParam (1 / 2 + t / 64) := by
  intro hEq
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s - (1 / 2 + t / 64))) = 1 := by
    have hce : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * s) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2 + t / 64)) := by
      have hc := congrArg (fun u : unitCircle => (u : ℂ)) hEq
      simpa [circleParam, Real.fourierChar_apply, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using hc
    rw [mul_sub, Complex.exp_sub, hce, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hk' : s - (1 / 2 + t / 64) = (k : ℝ) := by
    have : ((s - (1 / 2 + t / 64) : ℝ) : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by push_cast; linear_combination hk)
    exact_mod_cast this
  rcases abs_le.mp ht with ⟨ht1, ht2⟩
  rcases abs_lt.mp hs with ⟨hs1, hs2⟩
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
  have hhi : (k : ℝ) < 0 := by linarith
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hk_lt : k < 0 := by exact_mod_cast hhi
  omega

lemma p1bStep3_uniEng_outletCoord_mem_Tcore (f : TorusFactor) (θ : unitCircle) {s : ℝ} (hs : |s| < 1 / 4) :
    (f.outletCoordinates (θ.val, (s : ℂ))).1 ∈ (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ := by
  rintro ⟨z, hz, hEq⟩
  have hzn : ‖z‖ ≤ 4 / 3 := (mem_ball_zero_iff.mp hz).le
  have hre : |z.re| ≤ 4 / 3 := (Complex.abs_re_le_norm z).trans hzn
  have him : |z.im| ≤ 4 / 3 := (Complex.abs_im_le_norm z).trans hzn
  have hd1 : (diskInTorus z).1 = circleParam (1 / 2 + z.re / 64) := by
    simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
  have hd2 : (diskInTorus z).2 = circleParam (1 / 2 + z.im / 64) := by
    simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
  cases f
  · have h2 := congrArg Prod.snd hEq
    rw [hd2] at h2
    simp only [TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at, Complex.ofReal_re] at h2
    exact u04A2C_circleParam_ne_diskCoord hs him h2.symm
  · have h1 := congrArg Prod.fst hEq
    rw [hd1] at h1
    simp only [TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at, Complex.ofReal_re] at h1
    exact u04A2C_circleParam_ne_diskCoord hs hre h1.symm

/-! ## Section 2 — Attaching-Cone Outlet Properties on `r₃⁻` -/

private lemma u04A2C_cone_outlet_props
    {δ_pt : ℝ} (hδpt : ∀ (f : TorusFactor) (θ : unitCircle) (s : ℝ), |s| < δ_pt →
      f.permute (θ, circleParam s) ∈ puncturedTorus)
    (f : TorusFactor) {q : complexTwoSpace}
    (hq1_lt : ‖q.1‖ < 1) (_hq1_pos : 0 < ‖q.1‖)
    (hq2_cone : ‖q.2‖ ≤ 4 * (1 - ‖q.1‖))
    (h1m_lt : 4 * (1 - ‖q.1‖) < δ_pt) :
    (f.outletCoordinates q).1 ∈ puncturedTorus ∧
    ‖(f.outletCoordinates q).2‖ ≤ 5 * (1 - ‖q.1‖) ∧
    (f = .first → 0 < (f.outletCoordinates q).2.re) ∧
    (f = .second → (f.outletCoordinates q).2.re < 0) := by
  have h1m_pos : 0 < 1 - ‖q.1‖ := by linarith
  have hre_le : |q.2.re| ≤ 4 * (1 - ‖q.1‖) := (Complex.abs_re_le_norm q.2).trans hq2_cone
  have him_le : |q.2.im| ≤ 4 * (1 - ‖q.1‖) := (Complex.abs_im_le_norm q.2).trans hq2_cone
  have hpt : (f.outletCoordinates q).1 ∈ puncturedTorus := by
    simpa [TorusFactor.outletCoordinates] using hδpt f (radialDirection q.1) q.2.re (lt_of_le_of_lt hre_le h1m_lt)
  have hnorm : ‖(f.outletCoordinates q).2‖ ≤ 5 * (1 - ‖q.1‖) := by
    have hsq : ‖(f.outletCoordinates q).2‖ ^ 2 ≤ (5 * (1 - ‖q.1‖)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him2 : q.2.im ^ 2 ≤ (4 * (1 - ‖q.1‖)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q.2.im]
      cases f <;> simp only [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex_re, toComplex_im,
        id_eq, neg_mul, mul_neg, neg_neg] <;> nlinarith
    nlinarith [norm_nonneg (f.outletCoordinates q).2]
  refine ⟨hpt, hnorm, fun hf => ?_, fun hf => ?_⟩
  · subst hf; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, h1m_pos]
  · subst hf; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance]; linarith

/-! ## Section 3 — Stage-2 Base Lift Package & Pairwise-Disjoint `r₃⁻`-Outlet Cone Rooms -/

/-- Bundled Stage-2 base lift `(S₂', S_B, G_A)` and pairwise-disjoint `r₃⁻`-outlet cone rooms
`V_room x ⊆ U_minus` for Prop. 18.1 Step 1 handle resolution (`04A2C2`). -/
structure UniEngStage2BaseLiftPkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room U_minus K_avoid_tor Z_Sraw_core : Set M)
    (K_priv : Set complexTwoSpace) where
  b₂ : FramedDiskBoundary M OG.obstacleWExt
  S₂ : SmoothModelSurfaceStage4D b₂
  j : Fin S₂.toThickened.genus
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  G_A : SmoothModelGrope4D (S₂'.toThickened.basisA j') 3
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  e_out : (Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus) ≃
    (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet
  e_r2 : OpenPartialHomeomorph ((dec.r₂ i₁).surface.sites.ambientSurface × ℂ) complexTwoSpace
  U_surf2 : Set (dec.r₂ i₁).surface.sites.ambientSurface
  O_band_far : Set (dec.r₃ i₁ i₂).surface.sites.ambientSurface
  V_gd : Set complexTwoSpace
  K_hd_in : Set complexTwoSpace
  ρ_tube0 : ℝ
  ρ_base : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  Λ_c : ℝ
  δ_A : ℝ
  δ_B : ℝ
  ρ_tube2 : ℝ
  ρ_nK : ℝ
  ρ_r3far : ℝ
  ρ_hdin : ℝ
  ε_far : ℝ
  ε_gd : ℝ
  η₃ : ℝ
  η₃d : ℝ
  he_eq2 : (e_r2 : (dec.r₂ i₁).surface.sites.ambientSurface × ℂ → complexTwoSpace) = (dec.r₂ i₁).surface.chart
  hsurf2_sub : (dec.r₂ i₁).surface.sites.surface ⊆ U_surf2
  hρt0_pos : 0 < ρ_tube0
  htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube0 ⊆ e_r2.source ∩ (dec.r₂ i₁).surface.chart ⁻¹' T6.W
  hρ0 : 0 < ρ_base
  hρ_tube2 : ρ_base < ρ_tube2 / 2
  hρ_tube0 : ρ_base < ρ_tube0 / 2
  hρ_nK : ρ_base < ρ_nK / 2
  hρ_r3far_lt : ρ_base < ρ_r3far
  hρ_hdin_lt : ρ_base < ρ_hdin
  hρ_far_lt : ρ_base < 2 * ε_far
  hρtor_pos : 0 < ρ_tor
  hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi)
  hρtor_eq : ρ_tor = ρ_base / 8
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hlam_eq : lam_tor = 2 * Real.pi * ρ_tor
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hδA0 : 0 < δ_A
  hδA8 : δ_A ≤ 1 / 8
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hεfar_pos : 0 < ε_far
  hεfar_η3 : ε_far ≤ η₃ / 2
  hεfar_t2 : ε_far ≤ ρ_tube2 / 2
  hεfar_t0 : ε_far ≤ ρ_tube0 / 2
  hεgd_pos : 0 < ε_gd
  hη₃_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₃
  hη₃d_sites : ∀ p ∈ (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₃d
  hS2_W : S₂.toThickened.thickening ⊆ T6.Φ '' T6.W
  hS2_tube : S₂.toThickened.thickening ⊆ T6.Φ '' ((dec.r₂ i₁).surface.chart ''
    ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)))
  hS2_torNorm : ∀ (t : twoTorus) (w : ℂ), t ∈ puncturedTorus →
    T6.Φ ((dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 t, w)) ∈ S₂.toThickened.thickening →
    ‖w‖ < ρ_tube2 → ‖w‖ ≤ ρ_tor
  hS2_torEq : ∀ z : Euc4, S₂.torusMap j z = T6.Φ ((dec.r₂ i₁).surface.chart
    (Prod.map ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1) id
      (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 z)))
  hS2'_thick : S₂'.toThickened.thickening = S₂.toThickened.thickening
  hS2'_tor_ext : ∀ (side : Bool) (z : Euc4), 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
    S₂'.torusMap j' (extBasisModel4D side z) =
      S₂.torusMap j (extBasisModel4D (match i₂.1.2 with | .first => !side | .second => side) z)
  hS2'_tor_eq : ∀ z : Euc4, S₂'.torusMap j' z =
    match i₂.1.2 with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z
  hS2'_tor_room : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ (T6.Φ '' T6.W ∩ U_room) \ K_avoid_tor
  hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
    G_A.stage.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p)))
  hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    S_B.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p)))
  hGA_room : G_A.carrier ⊆ U_room
  hGA_car_nK : Disjoint G_A.carrier K_avoid_tor
  hGA_car_disj_ZSraw : Disjoint G_A.carrier Z_Sraw_core
  hGA_body_sub_W : G_A.bodyCarrier ⊆ T6.Φ '' T6.W
  hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map
  hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map
  hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening
  hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' (dec.r₂ i₁).surface.image)
  hGA_child_disj_r3d : ∀ x, Disjoint (uniEngStageChild G_A x).carrier
    (T6.Φ '' (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support)
  hGA_child_disj_h3d : ∀ x (o' : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet),
    e_out x ≠ o' → Disjoint (uniEngStageChild G_A x).carrier
      (T6.Φ '' (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) o').support)
  hGA_child_subGrope_avoid : ∀ (x : Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus)
    {α' ρ_s : ℝ} (_hα'0 : 0 < |α'|) (hα' : |α'| ≤ gropeShiftBound 2)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α'| / 4),
    have hρ32 : ρ_s ≤ 1 / 32 :=
      fplus_rho_le_32 ((hα'.trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρs
    Disjoint ((uniEngStageChild G_A x).subGrope hα' hρs0 hρ32).1.carrier
      (T6.Φ '' ((dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        fplusTowerBody (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) (e_out x)))) ∧
    Disjoint ((uniEngStageChild G_A x).subGrope hα' hρs0 hρ32).1.bodyCarrier
      (T6.Φ '' ((dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) (e_out x)).support))
  hGA_shiftedCover_avoid : ∀ {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
    have hρ32 : ρ_s ≤ 1 / 32 := by
      have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
      linarith
    Disjoint (uniEngShiftedStageCover G_A hβ hρs0 hρ32)
      (⋃ o : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet,
        T6.Φ '' (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) o).support) ∧
    ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.rotNegPiDivTwo.stage.subStage
        (hβ.trans (gropeShiftBound_le_200 3)) hρs0 hρ32).toThickened.thickening
        (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support)
  hS2_disj_h3all : ∀ o : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet,
    Disjoint S₂'.toThickened.thickening (T6.Φ '' (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) o).support)
  hS2_disj_Kpriv : Disjoint S₂'.toThickened.thickening (T6.Φ '' K_priv)
  hSB_disj_h3all : ∀ o : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet,
    Disjoint S_B.toThickened.thickening (T6.Φ '' (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) o).support)
  hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
    z ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    (dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z) =
      (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0))
  hObf_eq : O_band_far = (dec.r₃ i₁ i₂).surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  hSep_r3far : Disjoint ((dec.r₃ i₁ i₂).surface.parametrization '' ((dec.r₃ i₁ i₂).surface.sites.surface \ O_band_far))
    ((dec.r₂ i₁).surface.chart '' ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far)))
  hVgd_eq : ∀ w ∈ V_gd,
    (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart w =
      ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart w
  hVgd_thick : Metric.thickening ε_gd attachingCircle ⊆ V_gd
  hOut2d_eq : ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart =
    (dec.r₂ i₁).surface.chart ∘ (dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1
  hKhdin_split : ∀ x ∈ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support,
    x ∈ K_hd_in ∨
    ∃ z : ℂ, 1 - min (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2) < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
      x = (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart (z, 0)
  hSep_hdin : Disjoint K_hd_in
    ((dec.r₂ i₁).surface.chart '' ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)))
  hρnK_sub : (dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_tor)) ⊆
      T6.W ∩ T6.Φ ⁻¹' (U_room \ K_avoid_tor)
  hρsraw_sub : (dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ closedBall (0 : ℂ) (2 * ρ_tor)) ⊆
      T6.W ∩ T6.Φ ⁻¹' Z_Sraw_coreᶜ
  hZ_Sraw_disj_proj : ∀ {α ρ : ℝ}, 0 < α → α ≤ 1 / 16 → 0 < ρ → ρ ≤ Real.sin α / 8 →
    Disjoint Z_Sraw_core
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  -- Pairwise-disjoint private `r₃⁻`-outlet rooms with attaching cones inside `U_minus`:
  V_room : (Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus) → Set M
  hVroom_o : ∀ x, IsOpen (V_room x)
  hVroom_sub : ∀ x, V_room x ⊆
    U_minus \ (T6.Φ '' (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      S₂'.toThickened.thickening ∪ S_B.toThickened.thickening ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hVroom_pw : Pairwise fun x₁ x₂ => Disjoint (V_room x₁) (V_room x₂)
  hVroom_child : ∀ x, (uniEngStageChild G_A x).carrier ⊆ V_room x
  hVroom_h3 : ∀ x, T6.Φ '' (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) (e_out x)).interiorSupport ⊆ V_room x
  hVroom_cone : ∀ x, ∃ ε_c : ℝ, 0 < ε_c ∧ ∀ q : complexTwoSpace,
    1 - ε_c ≤ ‖q.1‖ → ‖q.1‖ < 1 → ‖q.2‖ ≤ 4 * (1 - ‖q.1‖) →
    T6.Φ ((dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) (e_out x)).surface.attachingBoundary.chart q) ∈ V_room x

set_option maxHeartbeats 3600000 in
/-- **Stage-2 Base Lift & `r₃⁻`-Outlet Cone-Room Constructor (`p1bStep3_uniEng_build_stage2_baseLift`)**:
Lifts `(S₂', S_B, G_A)` on one Stage-2 handle `(i₁, i₂)` using compiled `04A2B1` and builds
pairwise-disjoint open `r₃⁻`-outlet rooms `V_room x ⊆ U_minus` with attaching cones for `04A2B2`! -/
theorem p1bStep3_uniEng_build_stage2_baseLift
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    (hUroom_o : IsOpen U_room)
    (hUminus_o : IsOpen U_minus)
    (hUminus_sub : U_minus ⊆ U_room)
    (hUminus_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ U_minus)
    (hUroom_tor : T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ U_room)
    (hKtor_cl : IsClosed K_avoid_tor)
    (hKtor_disj_tor : Disjoint K_avoid_tor
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hKtor_disj_Uminus : Disjoint K_avoid_tor U_minus)
    (hZSraw_cl : IsClosed Z_Sraw_core)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    (hZSraw_disj_Ktori : Disjoint Z_Sraw_core
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    {K_priv : Set complexTwoSpace}
    (hKpriv_cpt : IsCompact K_priv)
    (hKpriv_sub_W : K_priv ⊆ T6.W)
    (hKpriv_disj_r2 : Disjoint K_priv (dec.r₂ i₁).surface.image) :
    Nonempty (UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃d : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- Step 1: Side-separated child boxes on `r₂` and `W_clean` around `K_tor`.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  let U_box_d : Set complexTwoSpace := U_c0 i₂d ∩ T6.Φ ⁻¹' U_minus
  have hUboxd_o : IsOpen U_box_d :=
    (T6.smooth.continuousOn.mono (hUc0_W i₂d)).isOpen_inter_preimage (hUc0_o i₂d) hUminus_o
  have hUboxd_sub : U_box_d ⊆ U_c0 i₂d := inter_subset_left
  have hUboxd_W : U_box_d ⊆ T6.W := hUboxd_sub.trans (hUc0_W i₂d)
  have hUboxd_int : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_box_d := fun x hx =>
    ⟨hUc0_int i₂d hx, hUminus_h2d ⟨x, hx.1, rfl⟩⟩
  let W_clean : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' (U_room \ K_avoid_tor)
  have hWclean_o : IsOpen W_clean :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW (hUroom_o.sdiff hKtor_cl)
  have hgerm_d : SameBoundaryGerm (dec.h₂ i₁ i₂d).attachingBoundary.chart (r₂.outletCircle i₂d).chart := ha₂.entry i₂d
  have hgerm_s : SameBoundaryGerm r₃.surface.attachingBoundary.chart (r₂.outletCircle i₂).chart := by
    have h := ha₂.entry i₂; rwa [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h
  obtain ⟨V_gd, hVgd_nhds, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_d
  obtain ⟨V_gd', hVgd'_o, hVgd'_sub, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhds
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_sub
  obtain ⟨V_gs, hVgs_nhds, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_s
  obtain ⟨V_gs', hVgs'_o, hVgs'_sub, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhds
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_sub
  obtain ⟨η₂0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  let η₂ : ℝ := η₂0 / 2
  have hη₂_pos : 0 < η₂ := half_pos hη₂0_pos
  have hη₂_half : η₂ < 1 / 2 := by dsimp [η₂]; linarith
  have hη₂_sites : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₂ :=
    fun p hp => by dsimp [η₂]; linarith [hη₂0_sites p hp]
  obtain ⟨η₃, hη₃_pos, hη₃_half, hη₃_sites⟩ := p1bStep3_sites_exists_eta r₃.surface.sites
  obtain ⟨η₃d, hη₃d_pos, hη₃d_half, hη₃d_sites⟩ := p1bStep3_sites_exists_eta r₃d.surface.sites
  obtain ⟨ρ_surf2, ρ_tube2, hρsurf2_pos, hρtube2_pos, hSurf2⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hη₂_pos hη₂_half hη₂_sites
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube0, _, _, he_eq2, _, hsurf2_sub, hρt0_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface T6.openW hr₂_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- `U_room \ K_avoid_tor`-clean tube around handle torus `K_tor` of `r₂`:
  let K_tor : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht
  have hKtor_Wclean : r₂.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_clean := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₂_W ⟨s, hKtor_sub hs, rfl⟩,
      hUroom_tor ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩,
      fun hK => Set.disjoint_left.mp hKtor_disj_tor hK ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtor_cpt hKtor_sub hWclean_o hKtor_Wclean
  -- `Z_Sraw_coreᶜ`-clean tube around `K_tori_s := torusInclusion i₂.1.1.1 '' (diskInTorus '' ball 0 (4/3))ᶜ`:
  let T_core : Set twoTorus := (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ
  have hTcore_sub_pt : T_core ⊆ puncturedTorus :=
    compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))
  have hTcore_cpt : IsCompact T_core :=
    ((diffeoOn_diskInTorus.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).image
      isOpen_ball).isClosed_compl.isCompact
  let K_tori_s : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' T_core
  have hKtoris_cpt : IsCompact K_tori_s :=
    hTcore_cpt.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono (hTcore_sub_pt.trans puncturedTorus_subset_chart))
  have hKtoris_sub : K_tori_s ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t (hTcore_sub_pt ht)
  have hW_noSraw_o : IsOpen (T6.W ∩ T6.Φ ⁻¹' Z_Sraw_coreᶜ) :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hZSraw_cl.isOpen_compl
  have hKtoris_noSraw : r₂.surface.chart '' (K_tori_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ T6.W ∩ T6.Φ ⁻¹' Z_Sraw_coreᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₂_W ⟨s, hKtoris_sub hs, rfl⟩,
      fun hZ => Set.disjoint_left.mp hZSraw_disj_Ktori hZ ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_sraw, hρsraw_pos, hρsraw_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtoris_cpt hKtoris_sub hW_noSraw_o hKtoris_noSraw
  -- Boundary tube of `r₂` inside `T6.W`:
  obtain ⟨e_b2, hb2_src, _, hb2_eq⟩ :=
    r₂.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOb2_o : IsOpen (e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W) :=
    (hb2_eq ▸ e_b2.continuousOn).isOpen_inter_preimage e_b2.open_source T6.openW
  have hOb2_sub : attachingCircle ⊆ e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W :=
    fun w hw => ⟨hb2_src hw, hr₂_W (r₂.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩
  obtain ⟨ε_b2, hεb2_pos, hεb2_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOb2_o hOb2_sub
  let ρ_b2w : ℝ := min (ε_b2 / 4) (1 / 4)
  have hρb2w_pos : 0 < ρ_b2w := lt_min (by positivity) (by norm_num)
  have hρb2w_mem : ∀ {ρ : ℝ}, 0 < ρ → ρ < ρ_b2w → ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ 1 (handleToEuc4 p.1) ∈
        e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W := by
    intro ρ hρ0' hρ_lt p
    have hρ_ε : ρ < ε_b2 / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_4 : ρ < 1 / 4 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hρ_rad : ρ < (1 - η₂ / 2) / 2 := by linarith
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hv_le : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη₂_pos (by linarith) hρ0' (by norm_num : |(1 : ℝ)| = 1) hρ_rad hu1.le hv_le
    set w := p1bStep3_polarCollarMap η₂ ρ 1 (handleToEuc4 p.1)
    have h1 : |‖w.1‖ - 1| ≤ ρ := hbd.2.2 hu1
    have h2 : ‖w.2‖ ≤ 2 * ρ := hbd.2.1
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hεb2_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C_η2, hCη2_pos, hCη2_bd⟩ := p1bStep3_collarChi_deriv_bound hη₂_pos
  -- Uniform `η_c, δ_c, Λ_c`:
  obtain ⟨η_c, hηc0, hηc_4, hηc_η3, hηc_η3d, hηc_tube2, hηc_tube0, hηc_side, hηc_nK, hηc_sraw, hηc_egd, hηc_egs⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ 1 / 4 ∧ η_c ≤ η₃ / 2 ∧ η_c ≤ η₃d / 2 ∧
        η_c ≤ ρ_tube2 / 2 ∧ η_c ≤ ρ_tube0 / 2 ∧ η_c ≤ 4 * ρ_side ∧ η_c ≤ 4 * ρ_nK ∧ η_c ≤ 4 * ρ_sraw ∧
        η_c ≤ 2 * ε_gd ∧ η_c ≤ 2 * ε_gs := by
    let L : List ℝ := [1 / 4, η₃ / 2, η₃d / 2, ρ_tube2 / 2, ρ_tube0 / 2, 4 * ρ_side, 4 * ρ_nK, 4 * ρ_sraw, 2 * ε_gd, 2 * ε_gs]
    obtain ⟨r, hr0, hlt⟩ := room_exists_pos_lt_list L fun x hx => by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
    exact ⟨r, hr0, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le,
      (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le,
      (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le⟩
  have hηc_sites3 : ∀ p ∈ r₃.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃_sites p hp]
  have hηc_sites3d : ∀ p ∈ r₃d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃d_sites p hp]
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := by positivity
  have hδc_η : δ_c ≤ η_c / 8 := le_rfl
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith
  let Λ_c : ℝ := 1 / 4
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Step 2: Obtain `04A2B1` `G_A` builder and `RouteB_03A` `S_B` builder!
  obtain ⟨ρ_d_max, K_bd, hρd_pos, hKbd_cpt, hKbd_sub, hGA_build⟩ :=
    p1bStep3_uniEng_lift_stage2_child_extCollar_bodyAvoidFull T6 dec i₁ i₂d
      hUboxd_o hUboxd_W hUboxd_int hηc0 (by linarith) hηc_sites3d hδc0 hδc_η hΛc0 hΛc2
  obtain ⟨e_r3, U_surf3, ρ_s_max, ρ_tube3, he_eq3, hsurf3_sub, htube3_sub, hρs_pos, hρt3_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₃.surface
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₃_W hW_obs hηc0 (by linarith) hηc_sites3 hδc0 hδc_η hΛc0 hΛc2
  -- Compact inner cores and `K_h3all := ⋃ o, (dec.h₃ i₁ i₂d o).support` separated from `r₂.surface`:
  obtain ⟨hKs3_cpt, hKs3_sub, hKs3_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₃.surface hηc0 (by linarith) hηc_sites3
  let K_bs0 : Set complexTwoSpace := r₃.surface.chart ''
    ((r₃.surface.sites.planeInclusion '' (r₃.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₃.surface.sites.sites, r₃.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKbs0_cpt : IsCompact K_bs0 :=
    (hKs3_cpt.prod isCompact_singleton).image_of_continuousOn (r₃.surface.diffeoOn.cont.mono fun _ h => ⟨hKs3_sub h.1, h.2⟩)
  have hKbs0_Uc : K_bs0 ⊆ U_c0 i₂ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨s, hKs3_sub hs, rfl⟩), fun hb =>
      Set.disjoint_left.mp hKs3_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ (by simpa [dec.eq₃ i₁ i₂] using hb)⟩
  obtain ⟨O_bs, hObs_o, hKbs0_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKbs0_cpt (hUc0_o i₂) hKbs0_Uc
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₃.surface T6.openW hr₃_W hKs3_cpt hKs3_sub hObs_o hKbs0_Obs
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbd_cpt
      ((hUc0_disj i₂d).mono (hKbd_sub.trans hUboxd_sub) r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hObs_cl_cpt
      ((hUc0_disj i₂).mono hObs_cl_sub r₂.body)
  -- `K_h3all := ⋃ o, (dec.h₃ i₁ i₂d o).support ⊆ U_c0 i₂d`: compact and disjoint from `r₂.surface.image`!
  let K_h3all : Set complexTwoSpace := ⋃ o : r₃d.Outlet, (dec.h₃ i₁ i₂d o).support
  have hKh3all_cpt : IsCompact K_h3all := by
    have : Finite r₃d.Outlet := inferInstance
    exact isCompact_iUnion fun o => (dec.h₃ i₁ i₂d o).compact_support
  have hKh3all_Uc : K_h3all ⊆ U_c0 i₂d := by
    rintro x hx; rcases mem_iUnion.mp hx with ⟨o, ho⟩
    refine hUc0_int i₂d ⟨congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o ho, ?_⟩
    intro hbd
    rw [dec.eq₃ i₁ i₂d] at hbd
    by_cases hct : x ∈ (dec.h₃ i₁ i₂d o).attachingBoundary.support
    · rw [(ha₃d.entry o).framedCircle_image_eq] at hct
      exact (r₃d.surface.outgoingBoundary_subset_interior o.1 hct).2 hbd
    · exact (ha₃d.interior_disjoint o).le_bot ⟨⟨ho, hct⟩, r₃d.body (r₃d.surface.attachingBoundary_subset_image hbd)⟩
  obtain ⟨ρ_h3all, hρh3all_pos, hSep_h3all⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKh3all_cpt
      ((hUc0_disj i₂d).mono hKh3all_Uc r₂.body)
  obtain ⟨ε_far, ρ_r3far, O_band_far, hεfar_pos, hεfar_gs, hεfar_η3, hεfar_tm, hεfar_4,
      hρr3far_pos, hObf_eq, hr3_band_sub_chart, hSep_r3far⟩ :=
    room_stage2_r3_far_sep T6 dec i₁ i₂ ha₂ hr₂_W hεgs_pos hη₃_pos (lt_min hρtube2_pos hρt0_pos) hη₃_sites
      hVgs_eq (hεgs_thick.trans hVgs'_mem)
  have hεfar_t2 : ε_far ≤ ρ_tube2 / 2 := hεfar_tm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεfar_t0 : ε_far ≤ ρ_tube0 / 2 := hεfar_tm.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    uniDual_fullSupport_split (ha₂.sub i₂d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₃d / 2))
        (by positivity : 0 < ρ_tube0 / 2))
  have hKhdin_disj_r2 : Disjoint K_hd_in r₂.surface.image :=
    (ha₂.interior_disjoint i₂d).mono hKhdin_int r₂.body
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKhdin_cpt hKhdin_disj_r2
  obtain ⟨ρ_priv, hρpriv_pos, hSep_priv⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKpriv_cpt hKpriv_disj_r2
  -- Step 3: Choose `ρ_base > 0` below all thresholds!
  obtain ⟨ρ_base, hρ0, hρ_surf2, hρ_pi, hρ_pt, hρ_tube2, hρ_tube0, hρ_tube3, hρ_side, hρ_nK, hρ_sraw, hρ_b2w,
      hρ_Cη2, hρ_rad2, hρ_d_lt, hρ_s_lt, hρ_Obs_lt, hρ_sbd_lt, hρ_sbs_lt, hρ_h3all_lt, hρ_r3far_lt,
      hρ_hdin_lt, hρ_priv_lt, hρ_far_lt, hρ_egd_lt, hρ_egs_lt⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_surf2 ∧ ρ_base < 1 / (2 * Real.pi) ∧ ρ_base < δ_pt ∧
        ρ_base < ρ_tube2 / 2 ∧ ρ_base < ρ_tube0 / 2 ∧ ρ_base < ρ_tube3 ∧ ρ_base < ρ_side ∧
        ρ_base < ρ_nK / 2 ∧ ρ_base < ρ_sraw ∧ ρ_base < ρ_b2w ∧ ρ_base * C_η2 ≤ 1 / 4 ∧ ρ_base < (1 - η₂ / 2) / 2 ∧
        ρ_base < 8 * ρ_d_max ∧ ρ_base < 8 * ρ_s_max ∧ ρ_base < 4 * ρ_Obs ∧ ρ_base < ρ_sbd ∧
        ρ_base < ρ_sbs ∧ ρ_base < ρ_h3all ∧ ρ_base < ρ_r3far ∧ ρ_base < ρ_hdin ∧ ρ_base < ρ_priv ∧ ρ_base < 2 * ε_far ∧
        ρ_base < ε_gd / 2 ∧ ρ_base < ε_gs / 2 := by
    let R_list : List ℝ :=
      [ρ_surf2, 1 / (2 * Real.pi), δ_pt, ρ_tube2 / 2, ρ_tube0 / 2, ρ_tube3, ρ_side, ρ_nK / 2, ρ_sraw, ρ_b2w,
       1 / (4 * C_η2), (1 - η₂ / 2) / 2, 8 * ρ_d_max, 8 * ρ_s_max, 4 * ρ_Obs,
       ρ_sbd, ρ_sbs, ρ_h3all, ρ_r3far, ρ_hdin, ρ_priv, 2 * ε_far, ε_gd / 2, ε_gs / 2]
    obtain ⟨r, hr0, hlt⟩ := room_exists_pos_lt_list R_list fun x hx => by
      simp only [R_list, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | positivity | linarith
    refine ⟨r, hr0, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), ?_, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list])⟩
    have h1 : r < 1 / (4 * C_η2) := hlt (1 / (4 * C_η2)) (by simp [R_list])
    have h2 : r * C_η2 < (1 / (4 * C_η2)) * C_η2 := mul_lt_mul_of_pos_right h1 hCη2_pos
    have h3 : (1 / (4 * C_η2)) * C_η2 = 1 / 4 := by field_simp [hCη2_pos.ne']
    linarith
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor < 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨b₂, hb2_eq_map⟩ :=
    room_stage2_build_b2 T6 r₂.surface hr₂_W hW_obs hη₂_pos hη₂_half hρ0 hCη2_pos hCη2_bd
      hρ_Cη2 hρ_rad2 hb2_eq fun p => hρb2w_mem hρ0 hρ_b2w p
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf2 (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb2_eq_map
  let _instS2 : Fintype r₂.surface.sites.sites := r₂.surface.sites.finite.fintype
  let j₀ : Fin (Fintype.card r₂.surface.sites.sites) := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  obtain ⟨b₂', S₂', j', hS2'_thick, hS2'_tor_img, hS2'_bA_map, hS2'_bB_map, hS2'_tor_ext, hS2'_tor_eq⟩ :=
    room_swapAB_for_factor S₂ j i₂.1.2
  have hS2'_tor_room : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ (T6.Φ '' T6.W ∩ U_room) \ K_avoid_tor := by
    rw [hS2'_tor_img]
    rintro _ ⟨z, hz, rfl⟩
    rw [hS2_torEq j₀, hej]
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1.le hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hρtor_pos]
    have hm := hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩
    exact ⟨⟨⟨_, hm.1, rfl⟩, hm.2.1⟩, hm.2.2⟩
  -- Step 4: Build `G_A` (`04A2B1`) and `S_B` (`RouteB_03A`)!
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1.le
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut2_eq (o : r₂.Outlet) :
      (r₂.outletCircle o).chart = r₂.surface.chart ∘ r₂.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
  let sgn_d : ℝ := match i₂.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₂.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by cases hf : i₂.1.2 <;> simp [sgn_d, hf]
  have hsgn_s : |sgn_s| = 1 := by cases hf : i₂.1.2 <;> simp [sgn_s, hf]
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₂.Outlet := match isSelf with | true => i₂ | false => i₂d
      let sg : ℝ := match isSelf with | true => sgn_s | false => sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((match isSelf with | true => r₃.surface.attachingBoundary.chart w_pol | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧ out.1 ∈ T_core ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ ≤ ρ_nK ∧ ‖out.2‖ ≤ ρ_sraw ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hp := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hdist_ac : ∀ (ε_g : ℝ), η_c / 8 + 4 * ρ_tor < ε_g → w_pol ∈ Metric.thickening ε_g attachingCircle := by
      intro ε_g hlt
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hgerm_eq : (match isSelf with | true => r₃.surface.attachingBoundary.chart w_pol | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgd_eq w_pol (hVgd'_mem (hεgd_thick (hdist_ac ε_gd (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, i₂d, p1bStep3_dualStage2Outlet]; rfl
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgs_eq w_pol (hVgs'_mem (hεgs_thick (hdist_ac ε_gs (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    have hout_tcore : out.1 ∈ T_core := by
      have hre_lt : |w_pol.2.re| < 1 / 4 := by
        have hρ4 : ρ_tor < 1 / 16 := lt_of_le_of_lt hρtor_le (by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi])
        linarith [hp.2.2.2.1]
      have h1 := p1bStep3_uniEng_outletCoord_mem_Tcore o.1.2 (radialDirection w_pol.1) hre_lt
      have hEq1 : out.1 = (o.1.2.outletCoordinates ((radialDirection w_pol.1).val, (w_pol.2.re : ℂ))).1 := by
        simp [out, TorusFactor.outletCoordinates, radialDirection_at]
      rwa [hEq1]
    refine ⟨hgerm_eq, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by dsimp [ρ_tor]; linarith)), hout_tcore,
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt)⟩
  have hExtCol_d : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))
      let out := i₂d.1.2.outletCoordinates w_pol
      (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol = r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) ∧
      out.1 ∈ puncturedTorus ∧ out.1 ∈ T_core ∧ ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      ‖out.2‖ ≤ ρ_nK ∧ ‖out.2‖ ≤ ρ_sraw ∧
      (i₂d.1.2 = .first → 0 < out.2.re) ∧ (i₂d.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props false p hge
  have hExtCol_s : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p))
      let out := i₂.1.2.outletCoordinates w_pol
      r₃.surface.attachingBoundary.chart w_pol = r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) ∧
      out.1 ∈ puncturedTorus ∧ out.1 ∈ T_core ∧ ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      ‖out.2‖ ≤ ρ_nK ∧ ‖out.2‖ ≤ ρ_sraw ∧
      (i₂.1.2 = .first → 0 < out.2.re) ∧ (i₂.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props true p hge
  have hch_d_eq : r₃d.surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
    rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary]
  have hbA_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        T6.Φ (r₃d.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    rw [hch_d_eq]
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_d p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]; rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_bA_map p]
    cases hf : i₂.1.2
    · rw [(hS2_basis j₀ η_c hηc0 p).2, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
    · rw [(hS2_basis j₀ η_c hηc0 p).1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
  have hbB_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisB j').map p =
        T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_s p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]; rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_bB_map p]
    cases hf : i₂.1.2
    · rw [(hS2_basis j₀ η_c hηc0 p).1, hej]; simp [hf, sgn_s, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
    · rw [(hS2_basis j₀ η_c hηc0 p).2, hej]; simp [hf, sgn_s, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
  obtain ⟨G_A, η_colA, e_out, hηcolA0, hηcolA_le, hGA_col_raw, hGA_body_sub_W, hGA_body, hGA_caps, _,
      hGA_child_Kbd, hGA_child_pw, hGA_child_disj, hGA_child_subGrope, hGA_shiftedCover⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  let δ_A : ℝ := 4 * η_colA
  let δ_B : ℝ := 4 * η_colB
  have hδA0 : 0 < δ_A := by dsimp [δ_A]; positivity
  have hδA8 : δ_A ≤ 1 / 8 := by dsimp [δ_A]; linarith
  have hδB0 : 0 < δ_B := by dsimp [δ_B]; positivity
  have hδB8 : δ_B ≤ 1 / 8 := by dsimp [δ_B]; linarith
  have hS2'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₂'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((match side with | true => r₃.surface.attachingBoundary.chart | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart)
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hp_le1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have h1m_le : 1 - ‖(p.1 : Euc2)‖ ≤ 1 / 32 := by linarith only [hge, hδc8]
    have h1m_nn : 0 ≤ 1 - ‖(p.1 : Euc2)‖ := by linarith only [hp_le1]
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      have hp1_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hge, hδc8]
      have h1mL_pos : 0 < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using hp1_pos)
        (by simpa [handleToEuc4] using h1mL_pos), handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
    cases side
    · dsimp only
      rw [(hExtCol_d p (by dsimp [δ_c] at hge; linarith)).1, hS2'_tor_ext false _ hcl_lo hcl_hi]
      cases hf : i₂.1.2 <;>
        (rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
         simp [sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor, Prod.map])
    · dsimp only
      rw [(hExtCol_s p (by dsimp [δ_c] at hge; linarith)).1, hS2'_tor_ext true _ hcl_lo hcl_hi]
      cases hf : i₂.1.2 <;>
        (rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
         simp [sgn_s, hf, TW_n, lam_tor, Prod.map])
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hch_d_eq,
      hS2'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith),
      hS2'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
  -- Step 5: Verify `G_A`, `S₂'`, `S_B` inclusions & disjointness!
  have hGA_room_and_nK : G_A.carrier ⊆ U_room \ K_avoid_tor := by
    rintro y (hb | hc)
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact ⟨hUminus_sub (hKbd_sub hz).2, fun hK => Set.disjoint_left.mp hKtor_disj_Uminus hK (hKbd_sub hz).2⟩
      · rw [hch_d_eq]
        obtain ⟨heq, ht, _, _, _, _, hnK, _, _, _, _⟩ := hExtCol_d p hge
        rw [heq]
        exact (hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
          ⟨⟨_, ht, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith [hnK, hρnK_pos])⟩, rfl⟩).2
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩
      exact ⟨hUminus_sub (hKbd_sub hz).2, fun hK => Set.disjoint_left.mp hKtor_disj_Uminus hK (hKbd_sub hz).2⟩
  have hGA_car_disj_ZSraw : Disjoint G_A.carrier Z_Sraw_core := by
    rw [Set.disjoint_left]; rintro y (hb | hc) hZ
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (hKbd_sub hz).2
      · rw [hch_d_eq] at hZ
        obtain ⟨heq, _, htc, _, _, _, _, hnsr, _, _, _⟩ := hExtCol_d p hge
        rw [heq] at hZ
        exact (hρsraw_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
          ⟨⟨_, htc, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith [hnsr, hρsraw_pos])⟩, rfl⟩).2 hZ
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩
      exact Set.disjoint_left.mp hZSraw_disj_Uminus hZ (hKbd_sub hz).2
  have hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₂'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGA_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        rw [hch_d_eq] at hy_S
        obtain ⟨heq, ht, _, _, ht2, _, _, _, _, _, hexit⟩ := hExtCol_d p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := fun y hy => by
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter S_B.toThickened.bdry_subset (S₂'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hSB_twoZone_clean y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂ (hObs_cl_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, ht2, _, _, _, _, _, hexit⟩ := hExtCol_s p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hUcd_disj_SB : Disjoint (T6.Φ '' U_c0 i₂d) S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hyB
    rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
    · have hzx := T6.injective (hUc0_W i₂d hz₁) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
      exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) hz₁ (hzx ▸ hObs_cl_sub hz₂)
    · obtain ⟨heq, ht, _, hside, _, ht0, _, _, hpos, hneg, _⟩ := hExtCol_s p₂ hge₂
      have hz2W : r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ T6.W := by
        rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
      have hzx := T6.injective (hUc0_W i₂d hz₁) hz2W hEq
      rw [heq] at hzx
      exact hUc0_side i₂d i₂ hi₂_ne _ _ ht hside.le hpos hneg (hzx ▸ hz₁)
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · exact Set.disjoint_left.mp hUcd_disj_SB ⟨z₁, hUboxd_sub (hKbd_sub hz₁), rfl⟩ hyB
    · rw [hch_d_eq] at hyB
      rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, _, hside, _, ht0, _, _, hpos, hneg, _⟩ := hExtCol_d p₁ hge₁
        have hz1W : (dec.h₂ i₁ i₂d).attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ T6.W := by
          rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective hz1W (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, _, ht0₁, _, _, hpos₁, hneg₁, _⟩ := hExtCol_d p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, _, ht0₂, _, _, hpos₂, hneg₂, _⟩ := hExtCol_s p₂ hge₂
        have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩
        have hs2 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩
        have hzx := T6.injective (heq₁.symm ▸ hs1.2) (heq₂.symm ▸ hs2.2) hEq
        rw [heq₁, heq₂] at hzx
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hzx)
        have hre := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₂.1.2
        · have h1 := hneg₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hpos₂ hf; linarith
        · have h1 := hpos₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hneg₂ hf; linarith
  have hS2_disj_h3all : ∀ o : r₃d.Outlet, Disjoint S₂'.toThickened.thickening (T6.Φ '' (dec.h₃ i₁ i₂d o).support) := by
    intro o; rw [hS2'_thick, Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_h3all)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hzx := T6.injective (hUc0_W i₂d (hKh3all_Uc (mem_iUnion.mpr ⟨o, hz⟩))) hz'W hEq.symm
    exact Set.disjoint_left.mp hSep_h3all (mem_iUnion.mpr ⟨o, hz⟩) (hzx ▸ hsub hz')
  have hS2_disj_Kpriv : Disjoint S₂'.toThickened.thickening (T6.Φ '' K_priv) := by
    rw [hS2'_thick, Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_priv)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hzx := T6.injective (hKpriv_sub_W hz) hz'W hEq.symm
    exact Set.disjoint_left.mp hSep_priv hz (hzx ▸ hsub hz')
  have hSB_disj_h3all : ∀ o : r₃d.Outlet, Disjoint S_B.toThickened.thickening (T6.Φ '' (dec.h₃ i₁ i₂d o).support) :=
    fun o => hUcd_disj_SB.symm.mono_right (image_mono ((subset_iUnion (fun o' => (dec.h₃ i₁ i₂d o').support) o).trans hKh3all_Uc))
  have hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · rw [(ha₂.entry i₂).framedCircle_image_eq] at hA
        exact Or.inr (r₂.surface.outgoingBoundary_subset_interior i₂.1 hA).1
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc
      · rcases hGA_body y hb with h1 | ⟨p, hge, hpEq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, by rwa [← hch_d_eq]⟩
      · exact Or.inl (hGA_caps hc)
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) (hr₃_W hx) hEqx.symm
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hUboxd_sub (hKbd_sub hz)) hU2
      · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hUboxd_sub (hKbd_sub hz)) (r₂.body hR2)
    · obtain ⟨heq, ht, _, hside, _, ht0, _, _, hpos, hneg, _⟩ := hExtCol_d p hge
      have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
        ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₃_W hx) hEqx.symm
      rw [heq] at hzx
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | ⟨s, hs, hEqs⟩
      · exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg hU2
      · have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hEqs.symm)
        have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
        cases hf : i₂d.1.2
        · have := hpos hf; rw [hw0] at this; simp at this
        · have := hneg hf; rw [hw0] at this; simp at this
  have hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' r₂.surface.image) := by
    rw [Set.disjoint_left]; intro y hy ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc'
      · rcases hGA_body y hb with h1 | ⟨p, hge, hpEq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, hge, by rwa [← hch_d_eq]⟩
      · exact Or.inl (hGA_caps hc')
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm
      exact Set.disjoint_left.mp (hUc0_disj i₂d) (hUboxd_sub (hKbd_sub hz)) (r₂.body (hzx ▸ ⟨s, hs, rfl⟩))
    · obtain ⟨heq, ht, _, _, _, ht0, _, _, hpos, hneg, _⟩ := hExtCol_d p hge
      have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
        ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
      have h1 := T6.injective (heq.symm ▸ hs1.2) hs2.2 hEq_s.symm
      rw [heq] at h1
      have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
      have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd h2
      cases hf : i₂d.1.2
      · have := hpos hf; rw [hw0] at this; simp at this
      · have := hneg hf; rw [hw0] at this; simp at this
  -- Step 6: Build pairwise-disjoint private `r₃⁻`-outlet rooms `V_room x ⊆ U_minus` with attaching cones!
  let Idx3 := Fin G_A.stage.toThickened.genus ⊕ Fin G_A.stage.toThickened.genus
  have hr₃d_W : r₃d.surface.image ⊆ T6.W :=
    (r₃d.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _)).trans hh2d_W
  have hh3d_W : (Tower.attach r₃d (dec.h₃ i₁ i₂d)).support ⊆ T6.W := dec.eq₃ i₁ i₂d ▸ hh2d_W
  obtain ⟨U_c3, ρ_side3, hρside3_pos, hUc3_o, hUc3_sub, hUc3_int, hUc3_disj, hUc3_pw, hUc3_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₃d T6.openW hh3d_W T6.openW (Tower.nostrict _ |>.trans hh3d_W)
  obtain ⟨e_r3d, U_surf3d, _, _, ρ_tube3d, _, _, he_eq3d, _, hsurf3d_sub, hρt3d_pos, htube3d_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₃d.surface T6.openW hr₃d_W
  have hOut3d_eq (o : r₃d.Outlet) :
      (r₃d.outletCircle o).chart = r₃d.surface.chart ∘ r₃d.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₃d.surface.outgoingBoundary_eq, r₃d.freeFactorUntwisted o.1 o.2]
  have hS2_cpt : IsCompact S₂'.toThickened.thickening := S₂'.toThickened.isCompact_thickening
  have hSB_cpt : IsCompact S_B.toThickened.thickening := S_B.toThickened.isCompact_thickening
  have hChild_cpt : ∀ x : Idx3, IsCompact (uniEngStageChild G_A x).carrier := fun x =>
    (SmoothModelGrope4D.isCompact_bodyCarrier (uniEngStageChild G_A x)).union
      (SmoothModelGrope4D.isCompact_capsCarrier (uniEngStageChild G_A x))
  have hr₃d_supp : r₃d.support = r₃d.surface.image := by
    ext z; constructor; · rintro (h | ⟨he, _⟩); exact h; cases he
    · exact Or.inl
  -- For each `x`, choose uniform `ε_c x > 0` so the attaching cone of `r₄(e_out x)` satisfies all separation bounds!
  have hεc_ex : ∀ x : Idx3, ∃ (ε_c : ℝ) (e_b4 : OpenPartialHomeomorph complexTwoSpace complexTwoSpace),
      0 < ε_c ∧ ε_c < 1 / 4 ∧ 5 * ε_c < min (min ρ_side3 ρ_tube3d) δ_pt ∧
      (e_b4 : complexTwoSpace → complexTwoSpace) = (dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart ∧
      ∀ q : complexTwoSpace, 1 - ε_c ≤ ‖q.1‖ → ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 4 * (1 - ‖q.1‖) →
        q ∈ e_b4.source ∧
        (dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart q =
          (r₃d.outletCircle (e_out x)).chart q ∧
        (dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart q ∈ T6.W ∧
        T6.Φ ((dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart q) ∈
          U_minus \ (S₂'.toThickened.thickening ∪ S_B.toThickened.thickening ∪
            T6.Φ '' r₂.surface.image ∪ T6.Φ '' r₃.surface.image ∪
            ⋃ (x' : Idx3) (_ : x' ≠ x), (uniEngStageChild G_A x').carrier) := fun x => by
    let o := e_out x
    let r₄ := dec.r₄ i₁ i₂d o
    have hgerm4 : SameBoundaryGerm r₄.surface.attachingBoundary.chart (r₃d.outletCircle o).chart := by
      have h := ha₃d.entry o; rwa [dec.eq₄ i₁ i₂d o, Tower.attachingBoundary] at h
    obtain ⟨V_g4, hVg4_n, hVg4_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm4
    obtain ⟨V_g4', hVg4'_o, hVg4'_sub, hVg4'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg4_n
    let K_bad_x : Set M := S₂'.toThickened.thickening ∪ S_B.toThickened.thickening ∪
      T6.Φ '' r₂.surface.image ∪ T6.Φ '' r₃.surface.image ∪
      ⋃ (x' : Idx3) (_ : x' ≠ x), (uniEngStageChild G_A x').carrier
    have hKbad_cl : IsClosed K_bad_x :=
      (((hS2_cpt.union hSB_cpt).isClosed.union
        (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed).union
        (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed).union
        (isClosed_iUnion_of_finite fun x' => isClosed_iUnion_of_finite fun _ => (hChild_cpt x').isClosed)
    have hO_tgt : IsOpen (T6.W ∩ T6.Φ ⁻¹' (U_minus \ K_bad_x)) :=
      T6.smooth.continuousOn.isOpen_inter_preimage T6.openW (hUminus_o.sdiff hKbad_cl)
    obtain ⟨e_b4, hb4_src, _, hb4_eq⟩ :=
      r₄.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
    have hO_b4 : IsOpen (e_b4.source ∩ V_g4' ∩ r₄.surface.attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' (U_minus \ K_bad_x))) := by
      have h1 : IsOpen (e_b4.source ∩ r₄.surface.attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' (U_minus \ K_bad_x))) :=
        (hb4_eq ▸ e_b4.continuousOn).isOpen_inter_preimage e_b4.open_source hO_tgt
      rw [Set.inter_right_comm]
      exact h1.inter hVg4'_o
    have hAC_sub : attachingCircle ⊆
        e_b4.source ∩ V_g4' ∩ r₄.surface.attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' (U_minus \ K_bad_x)) := by
      intro w hw
      have hmem_h3 : r₄.surface.attachingBoundary.chart w ∈ (dec.h₃ i₁ i₂d o).support := by
        rw [dec.eq₄ i₁ i₂d o]; exact Tower.stage _ (r₄.body (r₄.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩))
      have hmem_h2 : r₄.surface.attachingBoundary.chart w ∈ (dec.h₂ i₁ i₂d).support :=
        congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset (dec.h₃ i₁ i₂d) o hmem_h3
      have hz_h2int : r₄.surface.attachingBoundary.chart w ∈ (dec.h₂ i₁ i₂d).interiorSupport := by
        have hz_out : r₄.surface.attachingBoundary.chart w ∈ (r₃d.outletCircle o).support :=
          ⟨w, hw, (hVg4_eq w (hVg4'_mem (hVg4'_sub hw))).symm⟩
        have hz_int := r₃d.surface.outgoingBoundary_subset_interior o.1 hz_out
        refine ⟨(dec.eq₃ i₁ i₂d ▸ Tower.stage _) (r₃d.body hz_int.1), fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary] at hb; exact hz_int.2 hb
      refine ⟨⟨hb4_src hw, hVg4'_sub hw⟩, hh2d_W hmem_h2, hUminus_h2d ⟨_, hmem_h2, rfl⟩, ?_⟩
      rintro ((((hS2 | hSB) | hr2m) | hr3m) | hCh)
      · exact Set.disjoint_left.mp (hS2_disj_h3all o) hS2 ⟨_, hmem_h3, rfl⟩
      · exact Set.disjoint_left.mp (hSB_disj_h3all o) hSB ⟨_, hmem_h3, rfl⟩
      · rcases hr2m with ⟨z', hz', hEq'⟩
        have hzx := T6.injective (hr₂_W hz') (hh2d_W hmem_h2) hEq'
        exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂d) hz_h2int (r₂.body (hzx ▸ hz'))
      · rcases hr3m with ⟨z', hz', hEq'⟩
        have hzx := T6.injective (hr₃_W hz') (hh2d_W hmem_h2) hEq'
        exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne) hz_h2int
          ((dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body (hzx ▸ hz')))
      · rcases mem_iUnion₂.mp hCh with ⟨x', hne', hx'⟩
        exact Set.disjoint_left.mp ((hGA_child_disj x').2 o (fun h => hne' (e_out.injective h))) hx' ⟨_, hmem_h3, rfl⟩
    obtain ⟨δ_4, hδ4_pos, hδ4_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO_b4 hAC_sub
    let ε_c : ℝ := min (min (min (δ_4 / 8) (1 / 8)) (min ρ_side3 ρ_tube3d / 10)) (δ_pt / 10)
    have hεc_pos : 0 < ε_c := lt_min (lt_min (lt_min (by positivity) (by norm_num))
      (div_pos (lt_min hρside3_pos hρt3d_pos) (by norm_num))) (by positivity)
    have hεc_d4 : ε_c ≤ δ_4 / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεc_8 : ε_c ≤ 1 / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hεc_st : ε_c ≤ min ρ_side3 ρ_tube3d / 10 := (min_le_left _ _).trans (min_le_right _ _)
    have hεc_pt : ε_c ≤ δ_pt / 10 := min_le_right _ _
    refine ⟨ε_c, e_b4, hεc_pos, by linarith,
      lt_min (by linarith [lt_min hρside3_pos hρt3d_pos]) (by linarith), hb4_eq, fun q hq1_lo hq1_hi hq2_le => ?_⟩
    have hrad1 : ‖(radialDirection q.1).val‖ = 1 := unitSphere.unit _
    have hq_thick : q ∈ Metric.thickening δ_4 attachingCircle := by
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection q.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : q.1 - (radialDirection q.1).val = (‖q.1‖ - 1) • (radialDirection q.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection q.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    have hm := hδ4_thick hq_thick
    exact ⟨hm.1.1, hVg4_eq q (hVg4'_mem hm.1.2), hm.2.1, hm.2.2⟩
  choose ε_c e_b4 hεc_pos hεc_4 hεc_bd heb4_eq hεc_props using hεc_ex
  let ConeCl (x : Idx3) : Set M :=
    T6.Φ '' ((dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart ''
      {q : complexTwoSpace | 1 - ε_c x ≤ ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ ‖q.2‖ ≤ 4 * (1 - ‖q.1‖)})
  let ConeCpt (x : Idx3) : Set M :=
    T6.Φ '' ((dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart ''
      {q : complexTwoSpace | 1 - ε_c x ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 4 * (1 - ‖q.1‖)})
  have hConeCpt_cpt : ∀ x : Idx3, IsCompact (ConeCpt x) := fun x => by
    let Q_x : Set complexTwoSpace := {q : complexTwoSpace | 1 - ε_c x ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 4 * (1 - ‖q.1‖)}
    have hQx_cpt : IsCompact Q_x := by
      refine (isCompact_closedBall (0 : complexTwoSpace) 2).of_isClosed_subset
        ((isClosed_le continuous_const continuous_fst.norm).inter
          ((isClosed_le continuous_fst.norm continuous_const).inter
            (isClosed_le continuous_snd.norm (continuous_const.mul (continuous_const.sub continuous_fst.norm))))) ?_
      rintro q ⟨hlo, hhi, h2⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨by linarith, by linarith [hεc_4 x]⟩
    have hcont : ContinuousOn (dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart Q_x :=
      (heb4_eq x ▸ (e_b4 x).continuousOn).mono fun q hq => (hεc_props x q hq.1 hq.2.1 hq.2.2).1
    exact (hQx_cpt.image_of_continuousOn hcont).image_of_continuousOn
      (T6.smooth.continuousOn.mono (by rintro _ ⟨q, hq, rfl⟩; exact (hεc_props x q hq.1 hq.2.1 hq.2.2).2.2.1))
  have hConeCpt_split : ∀ x : Idx3, ConeCpt x ⊆ ConeCl x ∪ T6.Φ '' (r₃d.outletCircle (e_out x)).support := by
    rintro x _ ⟨_, ⟨q, ⟨hlo, hhi, h2⟩, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le hhi with hlt | heq
    · exact Or.inl ⟨_, ⟨q, ⟨hlo, hlt, h2⟩, rfl⟩, rfl⟩
    · have hq20 : q.2 = 0 := norm_le_zero_iff.mp (by linarith)
      have hEq := (hεc_props x q hlo hhi h2).2.1
      exact Or.inr ⟨_, ⟨q, attachingCircle_iff.mpr ⟨heq, hq20⟩, hEq.symm⟩, rfl⟩
  have hConeCl_props : ∀ (x : Idx3) {y : M}, y ∈ ConeCl x →
      y ∈ U_minus \ (T6.Φ '' r₃d.support ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.thickening ∪
        T6.Φ '' r₂.surface.image ∪ T6.Φ '' r₃.surface.image) ∧
      (∀ x' : Idx3, x' ≠ x → y ∉ (uniEngStageChild G_A x').carrier) ∧
      (∀ x' : Idx3, x' ≠ x → y ∉ T6.Φ '' (dec.h₃ i₁ i₂d (e_out x')).interiorSupport) ∧
      (∀ x' : Idx3, x' ≠ x → y ∉ ConeCl x') := by
    rintro x _ ⟨_, ⟨q, ⟨hlo, hlt, h2⟩, rfl⟩, rfl⟩
    obtain ⟨_, hEq, hW, hU, hnotBad⟩ := hεc_props x q hlo hlt.le h2
    have hq1_pos : 0 < ‖q.1‖ := by linarith [hεc_4 x]
    have h1m_lt : 4 * (1 - ‖q.1‖) < δ_pt := by
      have := lt_of_lt_of_le (hεc_bd x) (min_le_right _ _); linarith
    obtain ⟨hpt, hnorm, hpos, hneg⟩ := u04A2C_cone_outlet_props hδpt (e_out x).1.2 hlt hq1_pos h2 h1m_lt
    have hnorm_side : ‖((e_out x).1.2.outletCoordinates q).2‖ ≤ ρ_side3 := by
      have := lt_of_lt_of_le (hεc_bd x) ((min_le_left _ _).trans (min_le_left _ _)); linarith
    have hnorm_tube : ‖((e_out x).1.2.outletCoordinates q).2‖ < ρ_tube3d := by
      have := lt_of_lt_of_le (hεc_bd x) ((min_le_left _ _).trans (min_le_right _ _)); linarith
    have hchart : (dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart q =
        r₃d.surface.chart (r₃d.surface.sites.torusInclusion (e_out x).1.1.1 ((e_out x).1.2.outletCoordinates q).1,
          ((e_out x).1.2.outletCoordinates q).2) := by
      rw [hEq, hOut3d_eq (e_out x)]; simp [HandleSites.outletChart, rotateNormal_one]; rfl
    have hs1 := htube3d_sub (a := (r₃d.surface.sites.torusInclusion (e_out x).1.1.1 _, _))
      ⟨hsurf3d_sub (r₃d.surface.sites.torus_mem_surface (e_out x).1.1.2 _ hpt), mem_ball_zero_iff.mpr hnorm_tube⟩
    have hnot_r3 : T6.Φ ((dec.r₄ i₁ i₂d (e_out x)).surface.attachingBoundary.chart q) ∉ T6.Φ '' r₃d.support := by
      rintro ⟨_, hzr, hEqr⟩
      rw [hr₃d_supp] at hzr
      rcases hzr with ⟨s, hs, rfl⟩
      have hzx := T6.injective hW (hr₃d_W ⟨s, hs, rfl⟩) hEqr.symm
      rw [hchart] at hzx
      have hs2 := htube3d_sub (a := (s, 0)) ⟨hsurf3d_sub hs, mem_ball_self hρt3d_pos⟩
      have hpair := e_r3d.injOn hs1.1 hs2.1 (by rw [congrFun he_eq3d, congrFun he_eq3d]; exact hzx)
      have hw0 : ((e_out x).1.2.outletCoordinates q).2 = 0 := congrArg Prod.snd hpair
      cases hf : (e_out x).1.2
      · have := hpos hf; rw [hw0] at this; simp at this
      · have := hneg hf; rw [hw0] at this; simp at this
    refine ⟨⟨hU, fun h => by
        rcases h with ((((h1 | h2) | h3) | h4) | h5)
        · exact hnot_r3 h1
        · exact hnotBad (Or.inl (Or.inl (Or.inl (Or.inl h2))))
        · exact hnotBad (Or.inl (Or.inl (Or.inl (Or.inr h3))))
        · exact hnotBad (Or.inl (Or.inl (Or.inr h4)))
        · exact hnotBad (Or.inl (Or.inr h5))⟩,
      fun x' hne hx' => hnotBad (Or.inr (mem_iUnion₂.mpr ⟨x', hne, hx'⟩)),
      fun x' hne ⟨z', hz', hEq'⟩ => ?_,
      fun x' hne ⟨_, ⟨q', ⟨hlo', hlt', h2'⟩, rfl⟩, hEq'⟩ => ?_⟩
    · have hzx := T6.injective hW (hh3d_W (Tower.child_subset _ (e_out x') hz'.1)) hEq'.symm
      rw [hchart] at hzx
      exact hUc3_side (e_out x') (e_out x) (fun h => hne (e_out.injective h)) _ _ hpt hnorm_side hpos hneg
        (hzx ▸ hUc3_int (e_out x') hz')
    · obtain ⟨_, hEq2, hW2, _, _⟩ := hεc_props x' q' hlo' hlt'.le h2'
      have hq1'_pos : 0 < ‖q'.1‖ := by linarith [hεc_4 x']
      have h1m'_lt : 4 * (1 - ‖q'.1‖) < δ_pt := by
        have := lt_of_lt_of_le (hεc_bd x') (min_le_right _ _); linarith
      obtain ⟨hpt', hnorm', hpos', hneg'⟩ := u04A2C_cone_outlet_props hδpt (e_out x').1.2 hlt' hq1'_pos h2' h1m'_lt
      have hnorm'_tube : ‖((e_out x').1.2.outletCoordinates q').2‖ < ρ_tube3d := by
        have := lt_of_lt_of_le (hεc_bd x') ((min_le_left _ _).trans (min_le_right _ _)); linarith
      have hchart' : (dec.r₄ i₁ i₂d (e_out x')).surface.attachingBoundary.chart q' =
          r₃d.surface.chart (r₃d.surface.sites.torusInclusion (e_out x').1.1.1 ((e_out x').1.2.outletCoordinates q').1,
            ((e_out x').1.2.outletCoordinates q').2) := by
        rw [hEq2, hOut3d_eq (e_out x')]; simp [HandleSites.outletChart, rotateNormal_one]; rfl
      have hs2 := htube3d_sub (a := (r₃d.surface.sites.torusInclusion (e_out x').1.1.1 _, _))
        ⟨hsurf3d_sub (r₃d.surface.sites.torus_mem_surface (e_out x').1.1.2 _ hpt'), mem_ball_zero_iff.mpr hnorm'_tube⟩
      have hzx := T6.injective hW hW2 hEq'.symm
      rw [hchart, hchart'] at hzx
      have hpair := e_r3d.injOn hs1.1 hs2.1 (by rw [congrFun he_eq3d, congrFun he_eq3d]; exact hzx)
      have hsite := r₃d.surface.sites.torusInclusion_eq (e_out x).1.1.2 (e_out x').1.1.2
        (puncturedTorus_subset_chart hpt) (puncturedTorus_subset_chart hpt') (congrArg Prod.fst hpair)
      have hre := congrArg (fun p : r₃d.surface.sites.ambientSurface × ℂ => p.2.re) hpair
      dsimp only at hre
      have hfac_ne : (e_out x).1.2 ≠ (e_out x').1.2 := fun hf =>
        hne (e_out.injective (Subtype.ext (Prod.ext (Subtype.ext hsite.1.symm) hf.symm)))
      cases hf1 : (e_out x).1.2 <;> cases hf2 : (e_out x').1.2
      · exact hfac_ne (hf1.trans hf2.symm)
      · have h1 := hpos hf1; have h2 := hneg' hf2; linarith
      · have h1 := hneg hf1; have h2 := hpos' hf2; linarith
      · exact hfac_ne (hf1.trans hf2.symm)
  -- Assemble `A_cone x := child x ∪ h₃(e_out x).interiorSupport ∪ ConeCl x` and separate with `exists_separated_open_nbhds_of_closure_disjoint_A8`!
  let A_cone (x : Idx3) : Set M :=
    (uniEngStageChild G_A x).carrier ∪ T6.Φ '' (dec.h₃ i₁ i₂d (e_out x)).interiorSupport ∪ ConeCl x
  let B_avoid : Set M :=
    U_minusᶜ ∪ T6.Φ '' r₃d.support ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.thickening ∪
      T6.Φ '' r₂.surface.image ∪ T6.Φ '' r₃.surface.image
  have hBavoid_cl : IsClosed B_avoid :=
    ((((hUminus_o.isClosed_compl.union
      ((r₃d.compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono (hr₃d_supp ▸ hr₃d_W))).isClosed)).union
        hS2_cpt.isClosed).union hSB_cpt.isClosed).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed).union
      (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed
  have hChild_sub_GA : ∀ x : Idx3, (uniEngStageChild G_A x).carrier ⊆ G_A.carrier := fun x y hy => by
    cases x with
    | inl j =>
      rcases hy with hb | hc
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hc⟩))
    | inr j =>
      rcases hy with hb | hc
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hc⟩))
  have hAcone_disj_B : ∀ x : Idx3, Disjoint (A_cone x) B_avoid := by
    intro x; rw [Set.disjoint_left]; rintro y ((hyC | hy3) | hyCo) (((((hU | hR3) | hS2) | hSB) | hR2) | hR3p)
    · rcases hGA_child_Kbd x hyC with ⟨z, hz, rfl⟩; exact hU (hKbd_sub hz).2
    · exact Set.disjoint_left.mp (hGA_child_disj x).1 hyC hR3
    · rcases hGA_child_Kbd x hyC with ⟨z, hz, rfl⟩
      rw [hS2'_thick] at hS2
      rcases hS2_tube hS2 with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz
        (hzx ▸ (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))) hz')
    · rcases hGA_child_Kbd x hyC with ⟨z, hz, rfl⟩
      exact Set.disjoint_left.mp hUcd_disj_SB ⟨z, hUboxd_sub (hKbd_sub hz), rfl⟩ hSB
    · exact Set.disjoint_left.mp hGA_car_disj_r2 (hChild_sub_GA x hyC) hR2
    · exact Set.disjoint_left.mp hGA_car_disj_r3 (hChild_sub_GA x hyC) hR3p
    · rcases hy3 with ⟨z, hz, rfl⟩
      exact hU (hUminus_h2d ⟨z, congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ (e_out x) hz.1, rfl⟩)
    · rcases hy3 with ⟨z₁, hz₁, rfl⟩; rcases hR3 with ⟨z₂, hz₂, hEq⟩
      have hzx := T6.injective (hh3d_W (Tower.child_subset _ (e_out x) hz₁.1)) (hr₃d_W (hr₃d_supp ▸ hz₂)) hEq.symm
      exact Set.disjoint_left.mp (ha₃d.interior_disjoint (e_out x)) hz₁ (hzx ▸ hz₂)
    · rcases hy3 with ⟨z, hz, rfl⟩
      exact Set.disjoint_left.mp (hS2_disj_h3all (e_out x)) hS2 ⟨z, hz.1, rfl⟩
    · rcases hy3 with ⟨z, hz, rfl⟩
      exact Set.disjoint_left.mp (hSB_disj_h3all (e_out x)) hSB ⟨z, hz.1, rfl⟩
    · rcases hy3 with ⟨z₁, hz₁, rfl⟩; rcases hR2 with ⟨z₂, hz₂, hEq⟩
      have hz1_h2int : z₁ ∈ (dec.h₂ i₁ i₂d).interiorSupport := by
        refine ⟨congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ (e_out x) hz₁.1, fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary] at hb
        exact Set.disjoint_left.mp (ha₃d.interior_disjoint (e_out x)) hz₁ (r₃d.body (r₃d.surface.attachingBoundary_subset_image hb))
      have hzx := T6.injective (hh3d_W (Tower.child_subset _ (e_out x) hz₁.1)) (hr₂_W hz₂) hEq.symm
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂d) hz1_h2int (r₂.body (hzx ▸ hz₂))
    · rcases hy3 with ⟨z₁, hz₁, rfl⟩; rcases hR3p with ⟨z₂, hz₂, hEq⟩
      have hz1_h2int : z₁ ∈ (dec.h₂ i₁ i₂d).interiorSupport := by
        refine ⟨congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ (e_out x) hz₁.1, fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary] at hb
        exact Set.disjoint_left.mp (ha₃d.interior_disjoint (e_out x)) hz₁ (r₃d.body (r₃d.surface.attachingBoundary_subset_image hb))
      have hzx := T6.injective (hh3d_W (Tower.child_subset _ (e_out x) hz₁.1)) (hr₃_W hz₂) hEq.symm
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne) hz1_h2int
        ((dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body (hzx ▸ hz₂)))
    · exact hU (hConeCl_props x hyCo).1.1
    · exact (hConeCl_props x hyCo).1.2 (Or.inl (Or.inl (Or.inl (Or.inl hR3))))
    · exact (hConeCl_props x hyCo).1.2 (Or.inl (Or.inl (Or.inl (Or.inr hS2))))
    · exact (hConeCl_props x hyCo).1.2 (Or.inl (Or.inl (Or.inr hSB)))
    · exact (hConeCl_props x hyCo).1.2 (Or.inl (Or.inr hR2))
    · exact (hConeCl_props x hyCo).1.2 (Or.inr hR3p)
  have hAcone_cl_sub : ∀ x : Idx3, closure (A_cone x) ⊆
      (uniEngStageChild G_A x).carrier ∪ T6.Φ '' (dec.h₃ i₁ i₂d (e_out x)).support ∪ ConeCpt x := fun x => by
    refine closure_minimal (union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((image_mono (by exact fun _ h => h.1)).trans (subset_union_right.trans subset_union_left)))
      (by rintro _ ⟨_, ⟨q, ⟨hlo, hlt, h2⟩, rfl⟩, rfl⟩; exact Or.inr ⟨_, ⟨q, ⟨hlo, hlt.le, h2⟩, rfl⟩, rfl⟩)) ?_
    exact ((hChild_cpt x).isClosed.union
      (((dec.h₃ i₁ i₂d (e_out x)).compact_support.image_of_continuousOn
        (T6.smooth.continuousOn.mono ((Tower.child_subset _ (e_out x)).trans hh3d_W))).isClosed)).union
      (hConeCpt_cpt x).isClosed
  have hAcone_cl_pw : ∀ x₁ x₂ : Idx3, x₁ ≠ x₂ → Disjoint (closure (A_cone x₁)) (A_cone x₂) := by
    intro x₁ x₂ hne
    refine Disjoint.mono_left (hAcone_cl_sub x₁) ?_
    rw [Set.disjoint_left]; rintro y ((hyC1 | hy31) | hyCo1) ((hyC2 | hy32) | hyCo2)
    · exact Set.disjoint_left.mp (hGA_child_pw hne) (Or.inl hyC1) (Or.inl hyC2)
    · exact Set.disjoint_left.mp (hGA_child_pw hne) (Or.inl hyC1) (Or.inr hy32)
    · exact (hConeCl_props x₂ hyCo2).2.1 x₁ hne hyC1
    · exact Set.disjoint_left.mp ((hGA_child_disj x₂).2 (e_out x₁) (fun h => hne (e_out.injective h).symm)) hyC2 hy31
    · rcases hy31 with ⟨z₁, hz₁, rfl⟩; rcases hy32 with ⟨z₂, hz₂, hEq⟩
      have hzx := T6.injective (hh3d_W (Tower.child_subset _ (e_out x₁) hz₁))
        (hh3d_W (Tower.child_subset _ (e_out x₂) hz₂.1)) hEq.symm
      exact Set.disjoint_left.mp (ha₃d.sibling_interior_disjoint (fun h => hne (e_out.injective h).symm)) hz₂ (hzx ▸ hz₁)
    · rcases hy31 with ⟨z₁, hz₁, hEq1⟩
      -- `ConeCl x₂` avoids `h₃(e_out x₁).support`: if `z₁ ∈ interiorSupport`, done; if `z₁ ∈ attachingBoundary ⊆ r₃d.support`, `ConeCl x₂` avoids `r₃d.support`!
      by_cases hb : z₁ ∈ (dec.h₃ i₁ i₂d (e_out x₁)).attachingBoundary.support
      · rw [(ha₃d.entry (e_out x₁)).framedCircle_image_eq] at hb
        exact (hConeCl_props x₂ hyCo2).1.2 (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨z₁, hr₃d_supp ▸ (r₃d.surface.outgoingBoundary_subset_interior (e_out x₁).1 hb).1, hEq1⟩))))
      · exact (hConeCl_props x₂ hyCo2).2.2.1 x₁ hne ⟨z₁, ⟨hz₁, hb⟩, hEq1⟩
    · rcases hConeCpt_split x₁ hyCo1 with hCo | hOut
      · exact (hConeCl_props x₁ hCo).2.1 x₂ hne.symm hyC2
      · exact Set.disjoint_left.mp (hGA_child_disj x₂).1 hyC2
          (by rcases hOut with ⟨z, hz, rfl⟩; exact ⟨z, hr₃d_supp ▸ (r₃d.surface.outgoingBoundary_subset_interior (e_out x₁).1 hz).1, rfl⟩)
    · rcases hConeCpt_split x₁ hyCo1 with hCo | hOut
      · exact (hConeCl_props x₁ hCo).2.2.1 x₂ hne.symm hy32
      · rcases hOut with ⟨z₁, hz₁, hEq1⟩; rcases hy32 with ⟨z₂, hz₂, hEq2⟩
        have hzx := T6.injective (hr₃d_W (r₃d.surface.outgoingBoundary_subset_interior (e_out x₁).1 hz₁).1)
          (hh3d_W (Tower.child_subset _ (e_out x₂) hz₂.1)) (hEq1.trans hEq2.symm)
        exact Set.disjoint_left.mp (ha₃d.interior_disjoint (e_out x₂)) hz₂
          (hzx ▸ hr₃d_supp ▸ (r₃d.surface.outgoingBoundary_subset_interior (e_out x₁).1 hz₁).1)
    · rcases hConeCpt_split x₁ hyCo1 with hCo | hOut
      · exact (hConeCl_props x₁ hCo).2.2.2 x₂ hne.symm hyCo2
      · exact (hConeCl_props x₂ hyCo2).1.2 (Or.inl (Or.inl (Or.inl (Or.inl
          (by rcases hOut with ⟨z, hz, rfl⟩; exact ⟨z, hr₃d_supp ▸ (r₃d.surface.outgoingBoundary_subset_interior (e_out x₁).1 hz).1, rfl⟩)))))
  obtain ⟨V_room, hVroom_o, hAcone_Vroom, hVroom_B, hVroom_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hBavoid_cl A_cone hAcone_disj_B hAcone_cl_pw
  refine Nonempty.intro {
    b₂ := b₂, S₂ := S₂, j := j
    b₂' := b₂', S₂' := S₂', j' := j'
    G_A := G_A, S_B := S_B, e_out := e_out
    e_r2 := e_r2, U_surf2 := U_surf2, O_band_far := O_band_far
    V_gd := V_gd, K_hd_in := K_hd_in
    ρ_tube0 := ρ_tube0, ρ_base := ρ_base, ρ_tor := ρ_tor, lam_tor := lam_tor
    Λ_c := Λ_c, δ_A := δ_A, δ_B := δ_B
    ρ_tube2 := ρ_tube2, ρ_nK := ρ_nK, ρ_r3far := ρ_r3far, ρ_hdin := ρ_hdin
    ε_far := ε_far, ε_gd := ε_gd, η₃ := η₃, η₃d := η₃d
    he_eq2 := he_eq2, hsurf2_sub := hsurf2_sub, hρt0_pos := hρt0_pos, htube2_sub := htube2_sub
    hρ0 := hρ0, hρ_tube2 := hρ_tube2, hρ_tube0 := hρ_tube0, hρ_nK := hρ_nK
    hρ_r3far_lt := hρ_r3far_lt, hρ_hdin_lt := hρ_hdin_lt, hρ_far_lt := hρ_far_lt
    hρtor_pos := hρtor_pos, hρtor_le := hρtor_le, hρtor_eq := rfl
    hlam0 := hlam0, hlam1 := hlam1, hlam_eq := rfl
    hΛc0 := hΛc0, hΛc2 := hΛc2, hδA0 := hδA0, hδA8 := hδA8, hδB0 := hδB0, hδB8 := hδB8
    hεfar_pos := hεfar_pos, hεfar_η3 := hεfar_η3, hεfar_t2 := hεfar_t2, hεfar_t0 := hεfar_t0, hεgd_pos := hεgd_pos
    hη₃_sites := hη₃_sites, hη₃d_sites := hη₃d_sites
    hS2_W := hS2_W, hS2_tube := hS2_tube
    hS2_torNorm := fun t w ht hy hw => by simpa [ρ_tor] using hS2_torNorm j₀ t w ht (by rw [hej]; exact hy) hw
    hS2_torEq := fun z => by dsimp only [j]; rw [hS2_torEq j₀, hej]
    hS2'_thick := hS2'_thick, hS2'_tor_ext := hS2'_tor_ext, hS2'_tor_eq := hS2'_tor_eq
    hS2'_tor_room := hS2'_tor_room
    hGA_col := hGA_col, hSB_col := hSB_col
    hGA_room := hGA_room_and_nK.trans sdiff_subset
    hGA_car_nK := Set.disjoint_left.mpr fun _ hy hK => (hGA_room_and_nK hy).2 hK
    hGA_car_disj_ZSraw := hGA_car_disj_ZSraw
    hGA_body_sub_W := hGA_body_sub_W
    hGA_inter_S2 := hGA_inter_S2, hSB_inter_S2 := hSB_inter_S2, hGA_disj_SB := hGA_disj_SB
    hGA_car_disj_r3 := hGA_car_disj_r3, hGA_car_disj_r2 := hGA_car_disj_r2
    hGA_child_disj_r3d := fun x => (hGA_child_disj x).1
    hGA_child_disj_h3d := fun x o' hne => (hGA_child_disj x).2 o' hne
    hGA_child_subGrope_avoid := hGA_child_subGrope
    hGA_shiftedCover_avoid := hGA_shiftedCover
    hS2_disj_h3all := hS2_disj_h3all, hS2_disj_Kpriv := hS2_disj_Kpriv, hSB_disj_h3all := hSB_disj_h3all
    hr3_band_sub_chart := hr3_band_sub_chart, hObf_eq := hObf_eq, hSep_r3far := hSep_r3far
    hVgd_eq := hVgd_eq, hVgd_thick := hεgd_thick.trans hVgd'_mem
    hOut2d_eq := by simpa [i₂d, p1bStep3_dualStage2Outlet] using hOut2_eq i₂d
    hKhdin_split := hKhdin_split, hSep_hdin := hSep_hdin
    hρnK_sub := fun x hx => hρnK_sub ((image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hx)
    hρsraw_sub := fun x hx => hρsraw_sub ((image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hx)
    hZ_Sraw_disj_proj := fun hα0 hα16 hρ0' hρ' => by
      have hsub := p1bStep3_uniEng_extProj_sub_Ktori r₂.surface i₂.1.1 i₂.1.2 S₂ S₂' j j' hρtor_pos hρtor_le
        (fun z => by dsimp only [j]; rw [hS2_torEq j₀, hej]) hS2'_tor_eq hα0 hα16 hρ0' hρ'
      refine Set.disjoint_right.mpr fun y hy hZ => ?_
      rcases hsub hy with ⟨z, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      exact (hρsraw_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
        have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor] at hwn; linarith)⟩, rfl⟩).2 hZ
    V_room := V_room, hVroom_o := hVroom_o
    hVroom_sub := fun x y hy => by
      have hnb := Set.disjoint_left.mp (hVroom_B x) hy
      refine ⟨by by_contra hnu; exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnu))))), ?_⟩
      rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1)))))
      · exact hnb (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact hnb (Or.inl (Or.inl (Or.inr h3)))
      · exact hnb (Or.inl (Or.inr h4))
      · exact hnb (Or.inr h5)
    hVroom_pw := hVroom_pw
    hVroom_child := fun x => (subset_union_left.trans subset_union_left).trans (hAcone_Vroom x)
    hVroom_h3 := fun x => (subset_union_right.trans subset_union_left).trans (hAcone_Vroom x)
    hVroom_cone := fun x => ⟨ε_c x, hεc_pos x, fun q hlo hlt h2 =>
      hAcone_Vroom x (Or.inr ⟨_, ⟨q, ⟨hlo, hlt, h2⟩, rfl⟩, rfl⟩)⟩
  }

end Stage2LiftAndConeRooms

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_extProj_sub_Ktori
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_build_stage2_baseLift
