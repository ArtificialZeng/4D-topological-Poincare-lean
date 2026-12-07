import Poincare4DModern.Core.BKKPR15_16_Close2_02_SmoothCollarAndCorner4D
import Poincare4DModern.Core.BKKPR15_16_Close2_03A_PolarSheetFrames4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04B_CleanArcCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney02_Stage3CleanDual4D

/-!
# Swarm Whitney 04H1: Polar Sheet Reframing, Radial Thinning, Pushout Tubes & Twisted Model Match

Given any smooth collar/corner family `fam : Close2CollarCornerFamily A`, unconditionally builds:
1. Per-strip polar normal patches (`SwarmW04H1StripPatch`) matching `(fam.item k).collarExt ∘
   close2PolarFrame (!side)` on a compact convex rectangle `C_disc` strictly containing the
   collar core preimage `K_disc` in its interior, with support inside pairwise-disjoint strip boxes.
2. Two-step reframing of `A`:
   - Step 1 (`A_polar`): patches the finitely many disjoint strip reframings on each disc `i`
     into `A.reframeFramings`, preserving every disc core `(A.F i).core` and dual sphere `A.G`.
   - Step 2 (`A'`): applies pure radial normal thinning `boostRadialThinProfile (c i) (δ_bdy i)`
     to `A_polar` using Voronoi open neighborhoods and `exists_boundary_collar_tube_params_Boost`,
     shrinking `δ_bdy i` and `c i` below all collar/twisted/inner-half/separation margins.
3. Exact discharge of BOTH `S.Stage3FramingPushoutTubes` AND `S.OuterCollarMatchesTwistedModel`
   for any `Stage3CleanDualOutput` assembled from `A'`, `fam`, and any matched Whitney disc family.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Euclidean Sheet Box Lifts, Monotonicity & Differential Helpers -/

section EuclideanPrelims

private lemma swarmW04H1_surjective_close2RadU : Function.Surjective close2RadU := by
  intro w
  by_cases hw : w = 0
  · subst hw; exact ⟨0, by simp [close2RadU]⟩
  · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let g : ℝ → ℝ := fun r => close2RadUFactor (r ^ 2) * r
    have hg_cont : Continuous g :=
      (contDiff_close2RadUFactor.continuous.comp (continuous_pow 2)).mul continuous_id
    have hg0 : g 0 = 0 := by simp [g]
    have hg_hi : ‖w‖ ≤ g (8 * ‖w‖) := by
      have hf := (close2RadUFactor_pos_le ((8 * ‖w‖) ^ 2)).1
      dsimp only [g]
      nlinarith only [hf, hnw_pos]
    have hmem : ‖w‖ ∈ Set.Icc (g 0) (g (8 * ‖w‖)) := ⟨by linarith only [hg0, hnw_pos], hg_hi⟩
    obtain ⟨r, hr_Icc, hgr⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 8 * ‖w‖)
      hg_cont.continuousOn hmem
    let u : Euc 2 := (r / ‖w‖) • w
    have hnu : ‖u‖ = r := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_Icc.1 hnw_pos.le),
        div_mul_cancel₀ _ hnw_pos.ne']
    refine ⟨u, ?_⟩
    unfold close2RadU
    rw [hnu]
    dsimp only [u]
    rw [smul_smul, ← mul_div_assoc, show close2RadUFactor (r ^ 2) * r = ‖w‖ from hgr,
      div_self hnw_pos.ne', one_smul]

private lemma swarmW04H1_surjective_close2StraightenW2_Icc {x₀ y₁ w₂ : ℝ}
    (hlo : close2FenceL y₁ ≤ w₂) (hhi : w₂ ≤ 4) :
    ∃ y₂ ∈ Set.Icc (close2FenceL y₁) 4, close2StraightenW2 close2EtaH x₀ y₁ y₂ = w₂ := by
  have hden_pos : 0 < 4 - close2FenceL y₁ := by linarith [(close2FenceL_bounds y₁).2]
  let h : ℝ → ℝ := fun y₂ => close2StraightenW2 close2EtaH x₀ y₁ y₂
  have hh_cont : Continuous h :=
    (contDiff_close2StraightenW2Gen_prod close2ShiftN close2EtaH_pos).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hh_lo : h (close2FenceL y₁) = close2FenceL y₁ := by
    unfold h close2StraightenW2 close2StraightenW2Gen
    rw [sub_self, zero_div, close2ShiftIter_eq_self_of_nonpos _ _ le_rfl, mul_zero, add_zero]
  have hh_hi : h 4 = 4 := by
    unfold h close2StraightenW2 close2StraightenW2Gen
    rw [div_self hden_pos.ne', close2ShiftIter_eq_self_of_one_le _ _ le_rfl, mul_one]; ring
  have hmem : w₂ ∈ Set.Icc (h (close2FenceL y₁)) (h 4) := by
    rw [hh_lo, hh_hi]; exact ⟨hlo, hhi⟩
  exact intermediate_value_Icc (by linarith only [hden_pos]) hh_cont.continuousOn hmem

private lemma swarmW04H1_close2FenceL_le_close2G0 (w₁ : ℝ) :
    close2FenceL w₁ ≤ close2G0 w₁ := by
  by_cases h : 1 / 20 ≤ w₁ ^ 2
  · rw [close2FenceL_eq_neg_four h]
    linarith [(close2G0_bounds w₁).1]
  · push Not at h
    have hst : (9 / 10 : ℝ) ≤ Real.smoothTransition (1 - w₁ ^ 2) :=
      smoothTransition_ge_nine_tenths (by linarith)
    have hG0 : (3 / 10 : ℝ) ≤ close2G0 w₁ := by unfold close2G0; linarith
    linarith [(close2FenceL_bounds w₁).2, hG0]

private def swarmW04H1RadVCoord (t : ℝ) : ℝ :=
  close2RadVFactor close2EtaH (t ^ 2) * t

private lemma swarmW04H1_radVCoord_neg (t : ℝ) :
    swarmW04H1RadVCoord (-t) = -swarmW04H1RadVCoord t := by
  unfold swarmW04H1RadVCoord; rw [neg_sq]; ring

private lemma swarmW04H1_radVCoord_zero : swarmW04H1RadVCoord 0 = 0 := by
  simp [swarmW04H1RadVCoord]

private lemma swarmW04H1_radVCoord_continuous : Continuous swarmW04H1RadVCoord :=
  ((contDiff_close2RadVFactor close2EtaH_pos
    (by linarith [close2EtaH_le_const])).continuous.comp (continuous_pow 2)).mul continuous_id

private lemma swarmW04H1_radVCoord_strictMono : StrictMono swarmW04H1RadVCoord := by
  have hpos : ∀ s : ℝ, 1 ≤ close2RadVFactor close2EtaH s := fun s =>
    (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])).1
  have hmono : Monotone (close2RadVFactor close2EtaH) :=
    monotone_close2RadVFactor close2EtaH_pos (by linarith [close2EtaH_le_const])
  intro a b hab
  unfold swarmW04H1RadVCoord
  rcases le_or_gt 0 a with ha | ha
  · have hb : 0 < b := lt_of_le_of_lt ha hab
    have hf : close2RadVFactor close2EtaH (a ^ 2) ≤ close2RadVFactor close2EtaH (b ^ 2) :=
      hmono (by nlinarith)
    nlinarith [hpos (a ^ 2), hpos (b ^ 2)]
  · rcases le_or_gt 0 b with hb | hb
    · have h1 : close2RadVFactor close2EtaH (a ^ 2) * a < 0 := by nlinarith [hpos (a ^ 2)]
      have h2 : 0 ≤ close2RadVFactor close2EtaH (b ^ 2) * b := by nlinarith [hpos (b ^ 2)]
      linarith
    · have hf : close2RadVFactor close2EtaH (b ^ 2) ≤ close2RadVFactor close2EtaH (a ^ 2) :=
        hmono (by nlinarith)
      nlinarith [hpos (a ^ 2), hpos (b ^ 2)]

private lemma swarmW04H1_radVCoord_le (t : ℝ) : |swarmW04H1RadVCoord t| ≤ 10 * |t| := by
  unfold swarmW04H1RadVCoord
  have hbd := close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const]) (s := t ^ 2)
  rw [abs_mul, abs_of_pos (by linarith [hbd.1])]
  nlinarith [abs_nonneg t]

private lemma swarmW04H1_close2Psi2_zero_of_sheetF {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (w₁ : ℝ) :
    close2Psi2 r_e (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) =
      WithLp.toLp 2 ![close2Phi1 (close2Alpha r_e) w₁, close2Phi1 (close2Alpha r_e) w₁ ^ 2 - 1] := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hpre : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) 1 =
      close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) 0 ^ 2 - 1 :=
    (close2Psi2Pre_mem_sheetF_iff hα (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)])).mpr (by simp; norm_num)
  have hpre0 : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) 0 =
      close2Phi1 (close2Alpha r_e) w₁ := by simp [close2Psi2Pre]
  have hfix : close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e)
      (close2OuterCompress (close2Alpha2 r_e)
        (close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]))) =
      close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) := by
    set z := close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)])
    have h1 : close2OuterCompress (close2Alpha2 r_e) z = z :=
      close2OuterCompress_eq_self_of_le (by
        rw [hpre]; linarith [show (z 0 ^ 2 - 1) ^ 2 = (1 - z 0 ^ 2) ^ 2 by ring])
    rw [h1]
    refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
    exact (close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 (by
      rw [hpre]
      rcases le_or_gt 0 (z 0 ^ 2 - 1) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith)).le
  unfold close2Psi2
  rw [hfix]
  ext i; fin_cases i
  · simpa using hpre0
  · change close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)]) 1 = _
    rw [hpre, hpre0]; rfl

private lemma swarmW04H1_close2Psi2_zero_of_sheetG {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (w₁ : ℝ) :
    close2Psi2 r_e (WithLp.toLp 2 ![w₁, close2G0 w₁]) =
      WithLp.toLp 2 ![close2Phi1 (close2Alpha r_e) w₁, 1 - close2Phi1 (close2Alpha r_e) w₁ ^ 2] := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  have hpre : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁]) 1 =
      1 - close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁]) 0 ^ 2 :=
    (close2Psi2Pre_mem_sheetG_iff hα (WithLp.toLp 2 ![w₁, close2G0 w₁])).mpr (by simp)
  have hpre0 : close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁]) 0 =
      close2Phi1 (close2Alpha r_e) w₁ := by simp [close2Psi2Pre]
  have hfix : close2InnerPush (close2Delta0 r_e) close2T1 close2T2 (close2EpsIn r_e)
      (close2OuterCompress (close2Alpha2 r_e)
        (close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁]))) =
      close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁]) := by
    set z := close2Psi2Pre (close2Alpha r_e) (WithLp.toLp 2 ![w₁, close2G0 w₁])
    have h1 : close2OuterCompress (close2Alpha2 r_e) z = z :=
      close2OuterCompress_eq_self_of_le (by rw [hpre]; linarith)
    rw [h1]
    refine close2InnerPush_eq_self_of_ge_one hδ0 hδ1 (by unfold close2T1; norm_num)
      (by unfold close2T1 close2T2; norm_num) (by unfold close2T2; norm_num) hε0 hε1 ?_
    exact (close2TStar_gt_one_of_parabRadius_ge_one hδ0 hδ1 (by
      rw [hpre]
      rcases le_or_gt 0 (1 - z 0 ^ 2) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith)).le
  unfold close2Psi2
  rw [hfix]
  ext i; fin_cases i
  · simpa using hpre0
  · simpa [hpre0] using hpre

private lemma swarmW04H1_close2CollarEmbed_eq_parabSheetF {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ close2SheetF) :
    close2CollarEmbed r_e x =
      parabSheetF (WithLp.toLp 2 ![close2Phi1 (close2Alpha r_e) (close2ToStraightW x 1),
        close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 1)]) := by
  have hv0 : (euc4ToEuc2Prod x).2 0 = 0 := hx.1
  have hw2 : close2ToStraightW x 2 = -1 / 2 := hx.2
  have hnorm_v : ‖(euc4ToEuc2Prod x).2‖ ^ 2 = ((euc4ToEuc2Prod x).2 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0]
    simp [Real.norm_eq_abs]
  have hx0 : close2ToStraightW x 0 = 0 := by
    change close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0
    exact (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mpr hv0
  have hx3 : close2ToStraightW x 3 = swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 1) := by
    change close2RadVFactor close2EtaH (‖(euc4ToEuc2Prod x).2‖ ^ 2) * (euc4ToEuc2Prod x).2 1 = _
    rw [hnorm_v]; rfl
  have hpsi := swarmW04H1_close2Psi2_zero_of_sheetF hr hr4 (close2ToStraightW x 1)
  have harg : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      WithLp.toLp 2 ![close2ToStraightW x 1, -(1 / 2 : ℝ)] := by
    ext i; fin_cases i
    · rfl
    · simpa [neg_div] using hw2
  apply euc4_ext
  · change close2SigmaV r_e * close2ToStraightW x 0 = 0; rw [hx0, mul_zero]
  · change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 = _
    rw [harg, hpsi]; rfl
  · change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 = _
    rw [harg, hpsi]; rfl
  · change close2SigmaV r_e * close2ToStraightW x 3 = _
    rw [hx3]; rfl

private lemma swarmW04H1_close2CollarEmbed_eq_parabSheetG {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} (hx : x ∈ close2SheetG) :
    close2CollarEmbed r_e x =
      parabSheetG (WithLp.toLp 2 ![close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 0),
        close2Phi1 (close2Alpha r_e) (close2ToStraightW x 1)]) := by
  have hv1 : (euc4ToEuc2Prod x).2 1 = 0 := hx.1
  have hw2 : close2ToStraightW x 2 = close2G0 (close2ToStraightW x 1) := hx.2
  have hnorm_v : ‖(euc4ToEuc2Prod x).2‖ ^ 2 = ((euc4ToEuc2Prod x).2 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv1]
    simp [Real.norm_eq_abs]
  have hx3 : close2ToStraightW x 3 = 0 := by
    change close2RadV close2EtaH (euc4ToEuc2Prod x).2 1 = 0
    exact (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 1).mpr hv1
  have hx0 : close2ToStraightW x 0 = swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 0) := by
    change close2RadVFactor close2EtaH (‖(euc4ToEuc2Prod x).2‖ ^ 2) * (euc4ToEuc2Prod x).2 0 = _
    rw [hnorm_v]; rfl
  have hpsi := swarmW04H1_close2Psi2_zero_of_sheetG hr hr4 (close2ToStraightW x 1)
  have harg : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      WithLp.toLp 2 ![close2ToStraightW x 1, close2G0 (close2ToStraightW x 1)] := by
    ext i; fin_cases i
    · rfl
    · simpa using hw2
  apply euc4_ext
  · change close2SigmaV r_e * close2ToStraightW x 0 = _
    rw [hx0]; rfl
  · change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 = _
    rw [harg, hpsi]; rfl
  · change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 = _
    rw [harg, hpsi]; rfl
  · change close2SigmaV r_e * close2ToStraightW x 3 = 0; rw [hx3, mul_zero]

private lemma swarmW04H1_outerBox_w1_le_ten {x : Euc4} (hx : x ∈ close2OuterCollarBox) :
    |close2ToStraightW x 1| ≤ 10 := by
  have hu1 : ‖(euc4ToEuc2Prod x).1‖ ≤ 1 := hx.2.1
  have hrad : ‖close2RadU (euc4ToEuc2Prod x).1‖ ≤ 10 := by
    rw [norm_close2RadU_eq]
    have hfac := (close2RadUFactor_pos_le (‖(euc4ToEuc2Prod x).1‖ ^ 2)).2
    nlinarith [norm_nonneg (euc4ToEuc2Prod x).1]
  have hcoord : |(close2RadU (euc4ToEuc2Prod x).1) 0| ≤ ‖close2RadU (euc4ToEuc2Prod x).1‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (close2RadU (euc4ToEuc2Prod x).1) (0 : Fin 2)
  change |(close2RadU (euc4ToEuc2Prod x).1) 0| ≤ 10
  exact hcoord.trans hrad

private lemma swarmW04H1_sheet_lift_box {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (isG : Bool) {s t : ℝ}
    (hs : s ∈ Set.Ioo (close2Phi1 (close2Alpha r_e) (-(21 / 2 : ℝ)))
      (close2Phi1 (close2Alpha r_e) (21 / 2 : ℝ)))
    (ht : |t| < close2SigmaV r_e * swarmW04H1RadVCoord (9 / 8 : ℝ)) :
    ∃ x : Euc4, x ∈ (if isG then close2SheetG else close2SheetF) ∧
      x ∈ close2CollarDomain ∧
      1 / 2 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 9 / 8 ∧
      ‖(euc4ToEuc2Prod x).2‖ < 9 / 8 ∧
      close2CollarEmbed r_e x =
        if isG then parabSheetG (WithLp.toLp 2 ![t, s]) else parabSheetF (WithLp.toLp 2 ![s, t]) := by
  obtain ⟨hα, _, _, _, _, _, _, _, hσ⟩ := close2Params_pos hr hr4
  have hphi_cont : Continuous (close2Phi1 (close2Alpha r_e)) := (contDiff_close2Phi1 hα).continuous
  obtain ⟨w₁, _, hw₁_eq⟩ := intermediate_value_Icc (by norm_num : -(21 / 2 : ℝ) ≤ 21 / 2)
    hphi_cont.continuousOn ⟨hs.1.le, hs.2.le⟩
  have hw₁_lt : |w₁| < 21 / 2 := by
    have hsm := strictMono_close2Phi1 hα
    rw [abs_lt]; constructor
    · by_contra hle; push Not at hle
      exact (hsm.monotone hle).not_gt (hw₁_eq.symm ▸ hs.1)
    · by_contra hle; push Not at hle
      exact (hsm.monotone hle).not_gt (hw₁_eq.symm ▸ hs.2)
  have ht_Icc : t / close2SigmaV r_e ∈
      Set.Icc (swarmW04H1RadVCoord (-(9 / 8 : ℝ))) (swarmW04H1RadVCoord (9 / 8 : ℝ)) := by
    rw [swarmW04H1_radVCoord_neg]
    have hlt := abs_lt.mp ht
    exact ⟨(le_div_iff₀ hσ).mpr (by linarith), (div_le_iff₀ hσ).mpr (by linarith)⟩
  obtain ⟨tv, _, htv_eq⟩ := intermediate_value_Icc (by norm_num : -(9 / 8 : ℝ) ≤ 9 / 8)
    swarmW04H1_radVCoord_continuous.continuousOn ht_Icc
  have htv_mul : close2SigmaV r_e * swarmW04H1RadVCoord tv = t := by
    rw [htv_eq, mul_div_cancel₀ _ hσ.ne']
  have htv_lt : |tv| < 9 / 8 := by
    rw [abs_lt]; constructor
    · by_contra hle; push Not at hle
      have h1 := swarmW04H1_radVCoord_strictMono.monotone hle
      rw [swarmW04H1_radVCoord_neg] at h1
      have := (abs_lt.mp ht).1
      nlinarith [htv_mul]
    · by_contra hle; push Not at hle
      have h1 := swarmW04H1_radVCoord_strictMono.monotone hle
      have := (abs_lt.mp ht).2
      nlinarith [htv_mul]
  cases isG
  · obtain ⟨u, hu⟩ := swarmW04H1_surjective_close2RadU (WithLp.toLp 2 ![w₁, -(1 / 2 : ℝ)])
    let v : Euc 2 := WithLp.toLp 2 ![0, tv]
    let x : Euc4 := euc2ProdToEuc4 (u, v)
    have hnv : ‖v‖ < 9 / 8 := by
      have hsq : ‖v‖ ^ 2 = tv ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, Real.norm_eq_abs]
      have habs := abs_lt.mp htv_lt
      nlinarith [norm_nonneg v]
    have hnu_lt : ‖u‖ < 9 / 8 := by
      by_contra hge; push Not at hge
      have hten : close2RadU u = (10 : ℝ) • u := close2RadU_eq_ten (by linarith)
      have hnorm : ‖close2RadU u‖ = 10 * ‖u‖ := by
        rw [hten, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hsq : ‖close2RadU u‖ ^ 2 = w₁ ^ 2 + (1 / 2 : ℝ) ^ 2 := by
        rw [hu, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      have habs := abs_lt.mp hw₁_lt
      nlinarith
    have hx_F : x ∈ close2SheetF := by
      have hv0 : (euc4ToEuc2Prod x).2 0 = 0 := by simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, v]
      have hx0 : close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 :=
        (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mpr hv0
      refine ⟨hv0, ?_⟩
      unfold close2ToStraightW
      rw [close2Straighten_eq_self_of_x0_zero close2EtaH_pos
        (by linarith [close2EtaH_le_const]) (by simpa using hx0)]
      simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, hu]; norm_num
    have hnu_gt : 1 / 2 < ‖u‖ := by
      have h := close2Sheets_norm_u_gt_half (Or.inl hx_F) (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hx_dom : x ∈ close2CollarDomain := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4] <;> linarith
    refine ⟨x, hx_F, hx_dom, ?_, ?_, ?_, ?_⟩
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnu_gt
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnu_lt
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [swarmW04H1_close2CollarEmbed_eq_parabSheetF hr hr4 hx_F]
      have hw1_x : close2ToStraightW x 1 = w₁ := by
        change (close2RadU (euc4ToEuc2Prod x).1) 0 = w₁
        simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, hu]
      have hv1_x : (euc4ToEuc2Prod x).2 1 = tv := by simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, v]
      rw [hw1_x, hv1_x, hw₁_eq, htv_mul]
  · let v : Euc 2 := WithLp.toLp 2 ![tv, 0]
    have hnv : ‖v‖ < 9 / 8 := by
      have hsq : ‖v‖ ^ 2 = tv ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, Real.norm_eq_abs]
      have habs := abs_lt.mp htv_lt
      nlinarith [norm_nonneg v]
    have hG0_le4 : close2G0 w₁ ≤ 4 := by linarith [(close2G0_bounds w₁).2]
    obtain ⟨y₂, hy₂_Icc, hy₂_eq⟩ := swarmW04H1_surjective_close2StraightenW2_Icc
      (x₀ := close2RadV close2EtaH v 0) (swarmW04H1_close2FenceL_le_close2G0 w₁) hG0_le4
    obtain ⟨u, hu⟩ := swarmW04H1_surjective_close2RadU (WithLp.toLp 2 ![w₁, y₂])
    let x : Euc4 := euc2ProdToEuc4 (u, v)
    have hy₂_abs : |y₂| ≤ 4 := abs_le.mpr ⟨by linarith [(close2FenceL_bounds w₁).1, hy₂_Icc.1], hy₂_Icc.2⟩
    have hnu_lt : ‖u‖ < 9 / 8 := by
      by_contra hge; push Not at hge
      have hten : close2RadU u = (10 : ℝ) • u := close2RadU_eq_ten (by linarith)
      have hnorm : ‖close2RadU u‖ = 10 * ‖u‖ := by
        rw [hten, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hsq : ‖close2RadU u‖ ^ 2 = w₁ ^ 2 + y₂ ^ 2 := by
        rw [hu, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      have habs := abs_lt.mp hw₁_lt
      have hy2 := abs_le.mp hy₂_abs
      nlinarith
    have hx_G : x ∈ close2SheetG := by
      have hv1 : (euc4ToEuc2Prod x).2 1 = 0 := by simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, v]
      refine ⟨hv1, ?_⟩
      change close2StraightenW2 close2EtaH (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
        (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) =
        close2G0 (close2RadU (euc4ToEuc2Prod x).1 0)
      simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4, hu] using hy₂_eq
    have hnu_gt : 1 / 2 < ‖u‖ := by
      have h := close2Sheets_norm_u_gt_half (Or.inr hx_G) (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hx_dom : x ∈ close2CollarDomain := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4] <;> linarith
    refine ⟨x, hx_G, hx_dom, ?_, ?_, ?_, ?_⟩
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnu_gt
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnu_lt
    · simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using hnv
    · simp only [↓reduceIte]
      rw [swarmW04H1_close2CollarEmbed_eq_parabSheetG hr hr4 hx_G]
      have hw1_x : close2ToStraightW x 1 = w₁ := by
        change (close2RadU (euc4ToEuc2Prod x).1) 0 = w₁
        simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, hu]
      have hv0_x : (euc4ToEuc2Prod x).2 0 = tv := by simp [x, euc4ToEuc2Prod_euc2ProdToEuc4, v]
      rw [hw1_x, hv0_x, hw₁_eq, htv_mul]

private lemma swarmW04H1_boostRadialThinProfile_mono_delta {c δ₁ δ₂ : ℝ}
    (hc_le1 : c ≤ 1) (hδ₁ : 0 < δ₁) (hδ12 : δ₁ ≤ δ₂) {u : Euc 2} (hu : ‖u‖ < 1) :
    boostRadialThinProfile c δ₁ u ≤ boostRadialThinProfile c δ₂ u := by
  unfold boostRadialThinProfile
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ12
  have harg : (‖u‖ - (1 - δ₁)) / δ₁ ≤ (‖u‖ - (1 - δ₂)) / δ₂ := by
    have h1 : (‖u‖ - (1 - δ₁)) / δ₁ = 1 - (1 - ‖u‖) / δ₁ := by field_simp [hδ₁.ne']; ring
    have h2 : (‖u‖ - (1 - δ₂)) / δ₂ = 1 - (1 - ‖u‖) / δ₂ := by field_simp [hδ₂.ne']; ring
    rw [h1, h2]
    have hdiv : (1 - ‖u‖) / δ₂ ≤ (1 - ‖u‖) / δ₁ :=
      div_le_div_of_nonneg_left (by linarith) hδ₁ hδ12
    linarith
  have hst := Real.smoothTransition.monotone harg
  nlinarith

private lemma swarmW04H1_boostTubeRadius_mono_delta {c δ₁ δ₂ : ℝ}
    (hc_le1 : c ≤ 1) (hδ₁ : 0 < δ₁) (hδ12 : δ₁ ≤ δ₂) {u : Euc 2} (hu : ‖u‖ < 1) :
    boostTubeRadius c δ₁ u ≤ boostTubeRadius c δ₂ u := by
  have h := swarmW04H1_boostRadialThinProfile_mono_delta hc_le1 hδ₁ hδ12 hu
  unfold boostTubeRadius
  exact min_le_min (by linarith) (by linarith)

private lemma swarmW04H1_twisted_outer_of_one_lt (x : Euc 4)
    (hx : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) :
    1 / 2 < ‖(Outer.euc4ToHandleInterior x).1.1‖ := by
  change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖)⁻¹ •
    (Outer.euc4HomeoEuc2ProdEuc2 x).1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

private lemma swarmW04H1_norm_mkEuc2_scaled {a σ : ℝ} (ha : 0 < a) (hσ : σ = 1 ∨ σ = -1) (v : Euc 2) :
    ‖mkEuc2 (a * v 0) (σ * (a * v 1))‖ = a * ‖v‖ := by
  have hsq : ‖mkEuc2 (a * v 0) (σ * (a * v 1))‖ ^ 2 = (a * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rcases hσ with rfl | rfl <;> ring
  have hnn : 0 ≤ a * ‖v‖ := mul_nonneg ha.le (norm_nonneg v)
  nlinarith [norm_nonneg (mkEuc2 (a * v 0) (σ * (a * v 1)))]

private lemma swarmW04H1_norm_mkEuc2_scaled2 {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : σ = 1 ∨ σ = -1) (v : Euc 2) :
    ‖mkEuc2 (a * (b * v 0)) (σ * (a * (b * v 1)))‖ = a * b * ‖v‖ := by
  have h1 : mkEuc2 (a * (b * v 0)) (σ * (a * (b * v 1))) =
      mkEuc2 ((a * b) * v 0) (σ * ((a * b) * v 1)) := by
    ext j; fin_cases j <;> simp [mkEuc2, mul_assoc]
  rw [h1]
  exact swarmW04H1_norm_mkEuc2_scaled (mul_pos ha hb) hσ v

private lemma swarmW04H1_norm_fst_sub_le (x y : Euc4) :
    ‖(euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod y).1‖ ≤ ‖x - y‖ := by
  have hsq : ‖(euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod y).1‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  nlinarith [norm_nonneg ((euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod y).1), norm_nonneg (x - y)]

private lemma swarmW04H1_norm_snd_sub_le (x y : Euc4) :
    ‖(euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2‖ ≤ ‖x - y‖ := by
  have hsq : ‖(euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg ((euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2), norm_nonneg (x - y)]

private lemma swarmW04H1_isOpen_twHandle_image :
    IsOpen ((fun w : Euc4 => handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))) ''
      twistedWhitneyCollarDomain) := by
  let twH : Euc4 → Euc4 := fun w =>
    handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))
  have hdom_open : IsOpen twistedWhitneyCollarDomain :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp
        twistedWhitneyModel.symm.continuous)).norm)
  let hhomeo : Euc4 ≃ₜ (Euc 2 × Euc 2) :=
    { toFun := euc4ToEuc2Prod
      invFun := euc2ProdToEuc4
      left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
      right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
      continuous_toFun := continuous_euc4ToEuc2Prod
      continuous_invFun := continuous_euc2ProdToEuc4 }
  have hopen_int : IsOpenEmbedding (fun p : handleInterior => handleToEuc4 p.1) := by
    let incl : handleInterior → Euc 2 × Euc 2 := fun p => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
    have hrange : Set.range incl = Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1 := by
      ext ⟨u, v⟩; constructor
      · rintro ⟨p, hp⟩
        have hp1 : (p.1.1 : Euc 2) = u := congrArg Prod.fst hp
        have hp2 : (p.1.2 : Euc 2) = v := congrArg Prod.snd hp
        rw [← hp1, ← hp2]; exact p.2
      · rintro ⟨hu, hv⟩
        exact ⟨⟨(⟨u, Metric.ball_subset_closedBall hu⟩, ⟨v, Metric.ball_subset_closedBall hv⟩),
          ⟨hu, hv⟩⟩, rfl⟩
    have hemb : IsEmbedding incl :=
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
    have hopen_incl : IsOpenEmbedding incl :=
      ⟨hemb, hrange.symm ▸ (Metric.isOpen_ball.prod Metric.isOpen_ball)⟩
    have hcomp : (fun p : handleInterior => handleToEuc4 p.1) = hhomeo.symm ∘ incl := by
      funext p
      change handleToEuc4 p.1 = euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (handleToEuc4 p.1), euc4ToEuc2Prod_handleToEuc4]
    rw [hcomp]
    exact hhomeo.symm.isOpenEmbedding.comp hopen_incl
  let f : Euc4 → handleInterior := fun z => ⟨Outer.euc4ToHandleInterior z, by
    have h1 : ‖(Outer.euc4ToHandleInterior z).1.1‖ < 1 := by
      change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).1‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).1‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul,
        div_lt_one (by positivity)]; linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).1]
    have h2 : ‖(Outer.euc4ToHandleInterior z).2.1‖ < 1 := by
      change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).2‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).2‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul,
        div_lt_one (by positivity)]; linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).2]
    exact ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩⟩
  have hf_open : IsOpenEmbedding f := by
    have hsurj : Function.Surjective f := fun ⟨⟨⟨u, hu_cb⟩, ⟨v, hv_cb⟩⟩, ⟨hu, hv⟩⟩ => by
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
      let z := Outer.euc4HomeoEuc2ProdEuc2.symm ((1 - ‖u‖)⁻¹ • u, (1 - ‖v‖)⁻¹ • v)
      refine ⟨z, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).1‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).1 = u
        have hz1 : (Outer.euc4HomeoEuc2ProdEuc2 z).1 = (1 - ‖u‖)⁻¹ • u := by simp [z]
        rw [hz1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), smul_smul]
        have hfac : (1 + (1 - ‖u‖)⁻¹ * ‖u‖)⁻¹ * (1 - ‖u‖)⁻¹ = 1 := by
          have hne : 1 - ‖u‖ ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hfac, one_smul]
      · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).2‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).2 = v
        have hz2 : (Outer.euc4HomeoEuc2ProdEuc2 z).2 = (1 - ‖v‖)⁻¹ • v := by simp [z]
        rw [hz2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), smul_smul]
        have hfac : (1 + (1 - ‖v‖)⁻¹ * ‖v‖)⁻¹ * (1 - ‖v‖)⁻¹ = 1 := by
          have hne : 1 - ‖v‖ ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hfac, one_smul]
    have hf_emb : IsEmbedding f :=
      IsEmbedding.subtypeVal.of_comp_iff.mp Outer.isEmbedding_euc4ToHandleInterior
    exact (hf_emb.toHomeomorphOfSurjective hsurj).isOpenEmbedding
  have htw_openEmb : IsOpenEmbedding twH :=
    (hopen_int.comp hf_open).comp twistedWhitneyModel.symm.isOpenEmbedding
  exact htw_openEmb.isOpenMap _ hdom_open

private lemma swarmW04H1_bijective_fderiv_comp_euc4 {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    {z : Euc4} (hz : z ∈ U)
    (hΦ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z)))
    (hg_bij : Function.Bijective (fderiv ℝ g z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ (Φ ∘ g)) z) := by
  have hgz : g z ∈ V := hmap hz
  have hdiff_g : DifferentiableAt ℝ g z := (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdiff_cΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z) := by
    have hsrc : Φ (g z) ∈ (chartAt Euc4 (Φ (g z))).source := mem_chart_source Euc4 _
    have hΩ_open : IsOpen (V ∩ Φ ⁻¹' (chartAt Euc4 (Φ (g z))).source) :=
      hΦ.continuousOn.isOpen_inter_preimage hV (chartAt Euc4 (Φ (g z))).open_source
    have hcd : ContDiffOn ℝ ∞ (chartAt Euc4 (Φ (g z)) ∘ Φ)
        (V ∩ Φ ⁻¹' (chartAt Euc4 (Φ (g z))).source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (x := Φ (g z))).comp (hΦ.mono Set.inter_subset_left) (fun _ hy => hy.2))
    exact (hcd.contDiffAt (hΩ_open.mem_nhds ⟨hgz, hsrc⟩)).differentiableAt (by simp)
  have hcomp := hdiff_cΦ.hasFDerivAt.comp z hdiff_g.hasFDerivAt
  have hEq : fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ (Φ ∘ g)) z =
      (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z)).comp (fderiv ℝ g z) := hcomp.fderiv
  rw [hEq]
  exact hΦ_bij.comp hg_bij

private lemma swarmW04H1_bijective_fderiv_maxAtlas_comp {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e : OpenPartialHomeomorph M Euc4} (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {Φ : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    {z : Euc4} (hz : z ∈ U) (hsrc : Φ z ∈ e.source)
    (hΦ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) :
    Function.Bijective (fderiv ℝ (e ∘ Φ) z) := by
  let c := chartAt Euc4 (Φ z)
  have hc_src : Φ z ∈ c.source := mem_chart_source Euc4 (Φ z)
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (Φ z)
  have htrans_cd : ContDiffOn ℝ ∞ (e ∘ c.symm) (c.target ∩ c.symm ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he_max).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono Set.inter_subset_left)
        (fun _ hx => hx.2))
  have htrans_inv_cd : ContDiffOn ℝ ∞ (c ∘ e.symm) (e.target ∩ e.symm ⁻¹' c.source) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas hc_max).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he_max).mono Set.inter_subset_left)
        (fun _ hx => hx.2))
  have hopen1' : IsOpen (c.target ∩ c.symm ⁻¹' e.source) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target e.open_source
  have hmem1 : c (Φ z) ∈ c.target ∩ c.symm ⁻¹' e.source :=
    ⟨c.map_source hc_src, by change c.symm (c (Φ z)) ∈ e.source; rw [c.left_inv hc_src]; exact hsrc⟩
  have hopen2' : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source
  have hmem2 : e (Φ z) ∈ e.target ∩ e.symm ⁻¹' c.source :=
    ⟨e.map_source hsrc, by change e.symm (e (Φ z)) ∈ c.source; rw [e.left_inv hsrc]; exact hc_src⟩
  have hdiff1 : DifferentiableAt ℝ (e ∘ c.symm) (c (Φ z)) :=
    (htrans_cd.contDiffAt (hopen1'.mem_nhds hmem1)).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (c ∘ e.symm) (e (Φ z)) :=
    (htrans_inv_cd.contDiffAt (hopen2'.mem_nhds hmem2)).differentiableAt (by simp)
  have hev_id1 : ((c ∘ e.symm) ∘ (e ∘ c.symm)) =ᶠ[𝓝 (c (Φ z))] id := by
    filter_upwards [hopen1'.mem_nhds hmem1] with x hx
    change c (e.symm (e (c.symm x))) = x
    rw [e.left_inv hx.2, c.right_inv hx.1]
  have hev_id2 : ((e ∘ c.symm) ∘ (c ∘ e.symm)) =ᶠ[𝓝 (e (Φ z))] id := by
    filter_upwards [hopen2'.mem_nhds hmem2] with y hy
    change e (c.symm (c (e.symm y))) = y
    rw [c.left_inv hy.2, e.right_inv hy.1]
  have h1at : (e ∘ c.symm) (c (Φ z)) = e (Φ z) := by
    change e (c.symm (c (Φ z))) = e (Φ z); rw [c.left_inv hc_src]
  have h2at : (c ∘ e.symm) (e (Φ z)) = c (Φ z) := by
    change c (e.symm (e (Φ z))) = c (Φ z); rw [e.left_inv hsrc]
  have hL : (fderiv ℝ (c ∘ e.symm) (e (Φ z))).comp (fderiv ℝ (e ∘ c.symm) (c (Φ z))) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hcomp := ((h1at ▸ hdiff2).hasFDerivAt.comp (c (Φ z)) hdiff1.hasFDerivAt).fderiv
    rw [hev_id1.fderiv_eq, (hasFDerivAt_id _).fderiv, h1at] at hcomp
    exact hcomp.symm
  have hR : (fderiv ℝ (e ∘ c.symm) (c (Φ z))).comp (fderiv ℝ (c ∘ e.symm) (e (Φ z))) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hcomp := ((h2at ▸ hdiff1).hasFDerivAt.comp (e (Φ z)) hdiff2.hasFDerivAt).fderiv
    rw [hev_id2.fderiv_eq, (hasFDerivAt_id _).fderiv, h2at] at hcomp
    exact hcomp.symm
  have htrans_bij : Function.Bijective (fderiv ℝ (e ∘ c.symm) (c (Φ z))) :=
    ⟨Function.LeftInverse.injective (fun v => by
        change ((fderiv ℝ (c ∘ e.symm) (e (Φ z))).comp (fderiv ℝ (e ∘ c.symm) (c (Φ z)))) v = v
        rw [hL]; rfl),
      Function.RightInverse.surjective (fun v => by
        change ((fderiv ℝ (e ∘ c.symm) (c (Φ z))).comp (fderiv ℝ (c ∘ e.symm) (e (Φ z)))) v = v
        rw [hR]; rfl)⟩
  have hΩ_open : IsOpen (U ∩ Φ ⁻¹' c.source) := hΦ.continuousOn.isOpen_inter_preimage hU c.open_source
  have hcΦ_diff : DifferentiableAt ℝ (c ∘ Φ) z :=
    ((contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (x := Φ z)).comp (hΦ.mono Set.inter_subset_left) (fun _ hy => hy.2))).contDiffAt
        (hΩ_open.mem_nhds ⟨hz, hc_src⟩)).differentiableAt (by simp)
  have hev_eq : (e ∘ Φ) =ᶠ[𝓝 z] ((e ∘ c.symm) ∘ (c ∘ Φ)) := by
    filter_upwards [hΩ_open.mem_nhds ⟨hz, hc_src⟩] with w hw
    change e (Φ w) = e (c.symm (c (Φ w)))
    rw [c.left_inv hw.2]
  rw [hev_eq.fderiv_eq, (hdiff1.hasFDerivAt.comp z hcΦ_diff.hasFDerivAt).fderiv]
  exact htrans_bij.comp hΦ_bij

end EuclideanPrelims

/-! ## Section 2: Per-Strip Polar Patches & Exact Core Collar Characterization -/

section StripPatches

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private def swarmW04H1StripDiffeo (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    Euc 2 ≃ₜ Euc 2 :=
  let shift : Euc 2 ≃ₜ Euc 2 := Homeomorph.addRight (WithLp.toLp 2 ![(0 : ℝ), fam.D.stripY k side])
  shift.trans (fam.D.stripMap k side)

private lemma swarmW04H1StripDiffeo_apply (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) (w : Euc 2) :
    swarmW04H1StripDiffeo fam k side w =
      fam.D.stripMap k side (WithLp.toLp 2 ![w 0, fam.D.stripY k side + w 1]) := by
  simp only [swarmW04H1StripDiffeo, Homeomorph.trans_apply, Homeomorph.coe_addRight]
  congr 1; ext i; fin_cases i <;> simp [add_comm]

private lemma swarmW04H1_contDiff_stripDiffeo (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) : ContDiff ℝ ∞ (swarmW04H1StripDiffeo fam k side) :=
  (fam.D.stripSmooth k side).comp (contDiff_id.add contDiff_const)

private lemma swarmW04H1_contDiff_stripDiffeo_symm (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) : ContDiff ℝ ∞ (swarmW04H1StripDiffeo fam k side).symm :=
  (contDiff_id.sub contDiff_const).comp (fam.D.stripInverseSmooth k side)

private def swarmW04H1StripBox (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    Set (Euc 2) :=
  swarmW04H1StripDiffeo fam k side ''
    {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧
      |w 1| < fam.D.stripMargin k side / 2}

private lemma swarmW04H1_isOpen_stripBox (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) : IsOpen (swarmW04H1StripBox fam k side) := by
  have h1 : IsOpen {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧
      |w 1| < fam.D.stripMargin k side / 2} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  exact (swarmW04H1StripDiffeo fam k side).isOpenMap _ h1

private lemma swarmW04H1_stripBox_sub_openD2 (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) : swarmW04H1StripBox fam k side ⊆ OpenD2 := by
  rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
  rw [swarmW04H1StripDiffeo_apply]
  have hm := fam.D.stripMargin_pos k side
  exact (fam.D.stripRect k side _
    (by simpa using (by linarith : |w 0| ≤ 1 / 4 + fam.D.stripMargin k side))
    (by simp; linarith)).1

private lemma swarmW04H1_stripBox_disjoint (fam : Close2CollarCornerFamily A)
    {a b : fam.D.κ × Bool} (hne : a ≠ b)
    (hidx : pairArcIndex A fam.D.pair a = pairArcIndex A fam.D.pair b) :
    Disjoint (swarmW04H1StripBox fam a.1 a.2) (swarmW04H1StripBox fam b.1 b.2) := by
  rw [Set.disjoint_left]
  rintro u ⟨wa, ⟨_, hwa1⟩, rfl⟩ ⟨wb, ⟨_, hwb1⟩, hEq⟩
  rw [swarmW04H1StripDiffeo_apply, swarmW04H1StripDiffeo_apply] at hEq
  have hsame := fam.D.stripMap_same a.1 b.1 a.2 b.2 hidx
  have hveq : (WithLp.toLp 2 ![wa 0, fam.D.stripY a.1 a.2 + wa 1] : Euc 2) =
      WithLp.toLp 2 ![wb 0, fam.D.stripY b.1 b.2 + wb 1] :=
    (fam.D.stripMap a.1 a.2).injective (by rw [← hsame] at hEq; exact hEq.symm)
  have hy : fam.D.stripY a.1 a.2 + wa 1 = fam.D.stripY b.1 b.2 + wb 1 := by
    simpa using congrArg (fun z : Euc 2 => z 1) hveq
  have hsep1 := fam.D.stripSep a.1 b.1 a.2 b.2 hne hidx
  have hsep2 := fam.D.stripSep b.1 a.1 b.2 a.2 hne.symm hidx.symm
  have hdiff : |fam.D.stripY a.1 a.2 - fam.D.stripY b.1 b.2| ≤ |wa 1| + |wb 1| := by
    have : fam.D.stripY a.1 a.2 - fam.D.stripY b.1 b.2 = wb 1 - wa 1 := by linarith
    rw [this, add_comm]; exact abs_sub _ _
  rw [abs_sub_comm] at hsep2
  linarith [fam.D.stripMargin_pos a.1 a.2, fam.D.stripMargin_pos b.1 b.2]

private lemma swarmW04H1_finite_arcs_on_disc (fam : Close2CollarCornerFamily A) (i : ι) :
    {a : fam.D.κ × Bool | pairArcIndex A fam.D.pair a = i}.Finite := by
  classical
  have hJ_fin : {j : ι | ((Set.range (A.F j).framing ∪ Set.range (A.G j).framing) ∩
      Set.range (A.F i).framing).Nonempty}.Finite := by
    have : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      infer_instance
    exact A.FG_lf.finite_nonempty_inter_compact (isCompact_range (A.F i).framing.continuous)
  have hDP_fin : {x : ClosedD2 | ∃ j : ι, ∃ y : ClosedD2, (i, x) ≠ (j, y) ∧
      (A.F i).core x = (A.F j).core y}.Finite := by
    let S (j : ι) : Set ClosedD2 :=
      if h : j = i then
        Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2}
      else
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (A.F i).core p.1 = (A.F j).core p.2}
    have hS_fin : ∀ j, (S j).Finite := fun j => by
      dsimp only [S]; split_ifs with h
      · exact (A.FF_self_balanced i).1.image Prod.fst
      · exact (A.FF_ne_balanced i j (Ne.symm h)).1.image Prod.fst
    refine (hJ_fin.biUnion fun j _ => hS_fin j).subset ?_
    rintro x ⟨j, y, hne, hEq⟩
    have hj_in : j ∈ {j : ι | ((Set.range (A.F j).framing ∪ Set.range (A.G j).framing) ∩
        Set.range (A.F i).framing).Nonempty} :=
      ⟨(A.F i).core x, Or.inl ((A.F j).range_core_subset ⟨y, hEq.symm⟩),
        (A.F i).range_core_subset ⟨x, rfl⟩⟩
    refine mem_iUnion₂.mpr ⟨j, hj_in, ?_⟩
    dsimp only [S]; split_ifs with hji
    · subst hji
      exact ⟨(x, y), ⟨fun hxy => hne (Prod.ext rfl hxy), hEq⟩, rfl⟩
    · exact ⟨(x, y), hEq, rfl⟩
  let f : {a : fam.D.κ × Bool // pairArcIndex A fam.D.pair a = i} → ClosedD2 :=
    fun a => ((fam.D.pair a.1.1).endpoint a.1.2 true).2
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨k₁, b₁⟩, h₁⟩ ⟨⟨k₂, b₂⟩, h₂⟩ hEq
    have hfst : ((fam.D.pair k₁).endpoint b₁ true).1 = ((fam.D.pair k₂).endpoint b₂ true).1 := by
      have hp1 := pairArcIndex_sign_independent A fam.D.pair (k₁, b₁) true
      have hp2 := pairArcIndex_sign_independent A fam.D.pair (k₂, b₂) true
      exact hp1.trans (h₁.trans (h₂.symm.trans hp2.symm))
    have hend : (fam.D.pair k₁).endpoint b₁ true = (fam.D.pair k₂).endpoint b₂ true :=
      Prod.ext hfst hEq
    have hpair : (k₁, b₁, true) = (k₂, b₂, true) := fam.D.endpoint_inj hend
    have hk : k₁ = k₂ := congrArg Prod.fst hpair
    have hb : b₁ = b₂ := congrArg (fun z : fam.D.κ × Bool × Bool => z.2.1) hpair
    exact Subtype.ext (Prod.ext hk hb)
  have hf_mem : ∀ a, f a ∈ {x : ClosedD2 | ∃ j : ι, ∃ y : ClosedD2, (i, x) ≠ (j, y) ∧
      (A.F i).core x = (A.F j).core y} := by
    rintro ⟨⟨k, b⟩, hidx⟩
    have hfst : ((fam.D.pair k).endpoint b true).1 = i :=
      (pairArcIndex_sign_independent A fam.D.pair (k, b) true).trans hidx
    refine ⟨((fam.D.pair k).endpoint (!b) true).1, ((fam.D.pair k).endpoint (!b) true).2, ?_, ?_⟩
    · intro hEq
      have h1 : (fam.D.pair k).endpoint b true = (fam.D.pair k).endpoint (!b) true :=
        Prod.ext (hfst.trans (Prod.mk.inj hEq).1) (Prod.mk.inj hEq).2
      cases b
      · exact (fam.D.pair k).distinct true h1.symm
      · exact (fam.D.pair k).distinct true h1
    · cases b
      · change (A.F i).core ((fam.D.pair k).secondPoint true) =
          (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint true)
        have : (fam.D.pair k).secondDisc = i := hfst
        rw [← this]; exact ((fam.D.pair k).same_image true).symm
      · change (A.F i).core ((fam.D.pair k).firstPoint true) =
          (A.F (fam.D.pair k).secondDisc).core ((fam.D.pair k).secondPoint true)
        have : (fam.D.pair k).firstDisc = i := hfst
        rw [← this]; exact (fam.D.pair k).same_image true
  have hfin_sub : Finite {a : fam.D.κ × Bool // a ∈ {a | pairArcIndex A fam.D.pair a = i}} :=
    @Finite.of_injective _ _ hDP_fin.to_subtype
      (fun a => (⟨f a, hf_mem a⟩ : {x // x ∈ _}))
      (fun a b h => hf_inj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp hfin_sub

private lemma swarmW04H1_core_injOn_stripClosedBox (fam : Close2CollarCornerFamily A)
    (k : fam.D.κ) (side : Bool) :
    Set.InjOn (discCoreMap4D (A.F (pairArcIndex A fam.D.pair (k, side))))
      (swarmW04H1StripDiffeo fam k side ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + fam.D.stripMargin k side / 2 ∧
          |w 1| ≤ fam.D.stripMargin k side / 2}) := by
  set i := pairArcIndex A fam.D.pair (k, side)
  have hm := fam.D.stripMargin_pos k side
  rintro _ ⟨w₁, ⟨hw₁0, hw₁1⟩, rfl⟩ _ ⟨w₂, ⟨hw₂0, hw₂1⟩, rfl⟩ hEq
  by_contra hne
  have hmem : ∀ w : Euc 2, |w 0| ≤ 1 / 4 + fam.D.stripMargin k side / 2 →
      |w 1| ≤ fam.D.stripMargin k side / 2 →
      swarmW04H1StripDiffeo fam k side w ∈ OpenD2 := fun w h0 h1 => by
    rw [swarmW04H1StripDiffeo_apply]
    exact (fam.D.stripRect k side _
      (by simpa using (by linarith : |w 0| ≤ 1 / 4 + fam.D.stripMargin k side))
      (by simp; linarith)).1
  let x₁ : ClosedD2 := ⟨swarmW04H1StripDiffeo fam k side w₁, Metric.ball_subset_closedBall (hmem w₁ hw₁0 hw₁1)⟩
  let x₂ : ClosedD2 := ⟨swarmW04H1StripDiffeo fam k side w₂, Metric.ball_subset_closedBall (hmem w₂ hw₂0 hw₂1)⟩
  have hx_core : (A.F i).core x₁ = (A.F i).core x₂ := by
    have h1 := (A.F i).extMap_eq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 := (A.F i).extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact h1.symm.trans (hEq.trans h2)
  have hx_ne : (i, x₁) ≠ (i, x₂) := fun h => hne (congrArg Subtype.val (Prod.mk.inj h).2)
  have hwin : (x₁ : Euc 2) ∈ swarmW04BWindow fam.D k side (fam.D.stripMargin k side) := by
    refine (swarmW04B_mem_window_iff fam.D).mpr
      ⟨WithLp.toLp 2 ![w₁ 0, fam.D.stripY k side + w₁ 1], ⟨?_, ?_⟩,
        (swarmW04H1StripDiffeo_apply fam k side w₁).symm⟩
    · simp; linarith
    · simp; linarith
  obtain ⟨s, -, h2⟩ := swarmW04B_window_partner fam.D le_rfl hwin hx_ne hx_core
  have hidx_eq : pairArcIndex A fam.D.pair (k, side) = pairArcIndex A fam.D.pair (k, !side) :=
    (congrArg Prod.fst h2).trans (pairArcIndex_sign_independent A fam.D.pair (k, !side) s)
  have hsep := fam.D.stripSep k k side (!side) (by cases side <;> simp) hidx_eq
  have hsame := fam.D.stripMap_same k k side (!side) hidx_eq
  have hx₂_eq : (x₂ : Euc 2) = (((fam.D.pair k).endpoint (!side) s).2 : Euc 2) := by
    have h := congrArg Prod.snd h2; rw [← h]
  have hv : ∃ v : Euc 2, v 1 = fam.D.stripY k (!side) ∧
      fam.D.stripMap k (!side) v = (((fam.D.pair k).endpoint (!side) s).2 : Euc 2) := by
    cases s
    · exact ⟨_, by simp, fam.D.stripLo k (!side)⟩
    · exact ⟨_, by simp, fam.D.stripHi k (!side)⟩
  obtain ⟨v, hv1, hvx⟩ := hv
  have huv : WithLp.toLp 2 ![w₂ 0, fam.D.stripY k side + w₂ 1] = v :=
    (fam.D.stripMap k side).injective (by
      rw [← swarmW04H1StripDiffeo_apply fam k side w₂,
        show swarmW04H1StripDiffeo fam k side w₂ = (x₂ : Euc 2) from rfl,
        hx₂_eq, ← hvx, hsame])
  have hy : fam.D.stripY k side + w₂ 1 = fam.D.stripY k (!side) := by
    simpa [hv1] using congrArg (fun z : Euc 2 => z 1) huv
  have hdiff : |fam.D.stripY k side - fam.D.stripY k (!side)| = |w₂ 1| := by
    rw [show fam.D.stripY k side - fam.D.stripY k (!side) = -(w₂ 1) by linarith, abs_neg]
  linarith

private lemma swarmW04H1_stripRadius_le_margin (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) : fam.D.stripRadius k ≤ fam.D.stripMargin k side := by
  cases side
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)

private lemma swarmW04H1_r_e_lt_bounds (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (side : Bool) :
    (fam.item k).r_e < fam.ρ_c k / 1024 ∧
    (fam.item k).r_e < fam.D.stripMargin k side / 1024 := by
  have h1 := (fam.item k).hr_e_lt_corner
  have h2 := (fam.item k).hε_c_ρ
  have h3 := (fam.item k).hε_c_strip
  have h4 := swarmW04H1_stripRadius_le_margin fam k side
  constructor <;> linarith [(fam.hρ k).1, fam.D.stripRadius_pos k]

/-- Per-strip polar reframing patch on disc `pairArcIndex A fam.D.pair (k, side)`. -/
private structure SwarmW04H1StripPatch (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) where
  C_disc : Set (Euc 2)
  K_disc : Set (Euc 2)
  K_supp : Set (Euc 2)
  γ_disc : Euc 2 → Euc4
  σ : ℝ
  G_arc : Euc4 → Euc4
  c₀ : ℝ
  K_lip : ℝ
  hσ : σ = 1 ∨ σ = -1
  hC_cpt : IsCompact C_disc
  hK_cpt : IsCompact K_disc
  hK_sub_intC : K_disc ⊆ interior C_disc
  hC_sub_box : C_disc ⊆ swarmW04H1StripBox fam k side
  hK_supp_cpt : IsCompact K_supp
  hK_supp_sub_box : K_supp ⊆ swarmW04H1StripBox fam k side
  hc₀_pos : 0 < c₀
  hK_lip_pos : 0 < K_lip
  hγ_cont : ContinuousOn γ_disc C_disc
  hγ_sheet : ∀ u ∈ C_disc, γ_disc u ∈ if !side then close2SheetG else close2SheetF
  hγ_dom : ∀ u ∈ C_disc, γ_disc u ∈ close2CollarDomain ∧
    1 / 2 < ‖(euc4ToEuc2Prod (γ_disc u)).1‖ ∧
    ‖(euc4ToEuc2Prod (γ_disc u)).1‖ < 9 / 8 ∧
    ‖(euc4ToEuc2Prod (γ_disc u)).2‖ < 9 / 8
  hγ_core : ∀ u ∈ C_disc, (fam.item k).collarExt (γ_disc u) =
    discCoreMap4D (A.F (pairArcIndex A fam.D.pair (k, side))) u
  hK_eq : K_disc = {u ∈ C_disc | γ_disc u ∈ close2OuterCollarBox}
  hK_covers : ∀ x ∈ close2OuterCollarBox, x ∈ (if !side then close2SheetG else close2SheetF) →
    ∃ u ∈ K_disc, γ_disc u = x
  hK_endpoints : ∀ s : Bool, (((fam.D.pair k).endpoint side s).2 : Euc 2) ∈ interior K_disc
  hG_cd : ContDiff ℝ ∞ G_arc
  hG_core : ∀ u : Euc 2, G_arc (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)
  hG_off : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ K_supp → G_arc z = z
  hG_match : ∀ u ∈ C_disc, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ →
    (A.F (pairArcIndex A fam.D.pair (k, side))).extMap (G_arc (euc2ProdToEuc4 (u, v))) =
      (fam.item k).collarExt (close2PolarFrame (!side) (γ_disc u) (mkEuc2 (v 0) (σ * v 1)))
  hG_inj : Set.InjOn G_arc {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀}
  hG_bij : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀ → Function.Bijective (fderiv ℝ G_arc z)
  hG_lip : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
    ‖G_arc z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖

set_option maxHeartbeats 2400000 in
private theorem exists_swarmW04H1StripPatch (fam : Close2CollarCornerFamily A)
    (k : fam.D.κ) (side : Bool) : Nonempty (SwarmW04H1StripPatch fam k side) := by
  classical
  set i := pairArcIndex A fam.D.pair (k, side)
  set r_e := (fam.item k).r_e
  have hr : 0 < r_e := (fam.item k).hr_e_pos
  have hr4 : r_e ≤ 1 / 4 := (fam.item k).hr_e_le
  obtain ⟨hα, _, _, _, _, _, _, _, hσ⟩ := close2Params_pos hr hr4
  obtain ⟨hr_ρ, hr_m⟩ := swarmW04H1_r_e_lt_bounds fam k side
  let φ := swarmW04H1StripDiffeo fam k side
  -- Nested centered rectangles `C_w ⊂ V_w ⊂ U'_w ⊂ clU'_w ⊂ U_w` in `w`-coordinates
  let s_lo_C : ℝ := close2Phi1 (close2Alpha r_e) (-(41 / 4 : ℝ)) / 4
  let s_hi_C : ℝ := close2Phi1 (close2Alpha r_e) (41 / 4 : ℝ) / 4
  let s_lo_U : ℝ := close2Phi1 (close2Alpha r_e) (-(21 / 2 : ℝ)) / 4
  let s_hi_U : ℝ := close2Phi1 (close2Alpha r_e) (21 / 2 : ℝ) / 4
  let s_lo_V : ℝ := (s_lo_C + s_lo_U) / 2
  let s_hi_V : ℝ := (s_hi_C + s_hi_U) / 2
  let s_lo_U' : ℝ := (s_lo_V + s_lo_U) / 2
  let s_hi_U' : ℝ := (s_hi_V + s_hi_U) / 2
  let t_hi_C : ℝ := close2SigmaV r_e * swarmW04H1RadVCoord (17 / 16 : ℝ)
  let t_hi_U : ℝ := close2SigmaV r_e * swarmW04H1RadVCoord (9 / 8 : ℝ)
  let t_hi_V : ℝ := (t_hi_C + t_hi_U) / 2
  let t_hi_U' : ℝ := (t_hi_V + t_hi_U) / 2
  have hphi_sm := strictMono_close2Phi1 hα
  have hphi_0 : close2Phi1 (close2Alpha r_e) 0 = 0 := close2Phi1_zero hα
  have hs_ord1 : s_lo_U < s_lo_C := by
    dsimp only [s_lo_U, s_lo_C]; linarith [hphi_sm (by norm_num : -(21 / 2 : ℝ) < -(41 / 4))]
  have hs_ord2 : s_lo_C < 0 := by
    dsimp only [s_lo_C]; linarith [hphi_0 ▸ hphi_sm (by norm_num : -(41 / 4 : ℝ) < 0)]
  have hs_ord3 : 0 < s_hi_C := by
    dsimp only [s_hi_C]; linarith [hphi_0 ▸ hphi_sm (by norm_num : (0 : ℝ) < 41 / 4)]
  have hs_ord4 : s_hi_C < s_hi_U := by
    dsimp only [s_hi_C, s_hi_U]; linarith [hphi_sm (by norm_num : (41 / 4 : ℝ) < 21 / 2)]
  have ht_pos_C : 0 < t_hi_C :=
    mul_pos hσ (swarmW04H1_radVCoord_zero ▸ swarmW04H1_radVCoord_strictMono (by norm_num : (0 : ℝ) < 17 / 16))
  have ht_ord : t_hi_C < t_hi_U :=
    mul_lt_mul_of_pos_left (swarmW04H1_radVCoord_strictMono (by norm_num : (17 / 16 : ℝ) < 9 / 8)) hσ
  -- Bounds placing `U_w` strictly inside the strip box and `ρ_c / 4`
  have hsU_abs : ∀ s : ℝ, s ∈ Set.Ioo (4 * s_lo_U) (4 * s_hi_U) →
      |s| < 1 + r_e / 20 ∧ |s / 4| < 1 / 4 + fam.D.stripMargin k side / 2 ∧ |s| ≤ 1 + fam.ρ_c k / 4 := by
    intro s hs
    have hsq1 : close2Phi1 (close2Alpha r_e) (21 / 2 : ℝ) ^ 2 < 1 + 3 * close2Alpha r_e :=
      close2Phi1_sq_lt hα (21 / 2 : ℝ)
    have hsq2 : close2Phi1 (close2Alpha r_e) (-(21 / 2 : ℝ)) ^ 2 < 1 + 3 * close2Alpha r_e :=
      close2Phi1_sq_lt hα (-(21 / 2 : ℝ))
    have hα_def : close2Alpha r_e = r_e / 100 := rfl
    have hpos1 : 0 < 1 + r_e / 20 := by linarith
    have hb_hi : close2Phi1 (close2Alpha r_e) (21 / 2 : ℝ) < 1 + r_e / 20 := by
      nlinarith [sq_nonneg r_e, hα_def]
    have hb_lo : -(1 + r_e / 20) < close2Phi1 (close2Alpha r_e) (-(21 / 2 : ℝ)) := by
      nlinarith [sq_nonneg r_e, hα_def]
    have hs1 : -(1 + r_e / 20) < s ∧ s < 1 + r_e / 20 := by
      dsimp only [s_lo_U, s_hi_U] at hs
      exact ⟨by linarith [hs.1, hb_lo], by linarith [hs.2, hb_hi]⟩
    have habs : |s| < 1 + r_e / 20 := abs_lt.mpr hs1
    refine ⟨habs, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    · linarith
  have htU_bound : t_hi_U < fam.D.stripMargin k side / 2 ∧ t_hi_U < fam.ρ_c k / 4 := by
    have h1 : |swarmW04H1RadVCoord (9 / 8 : ℝ)| ≤ 10 * |(9 / 8 : ℝ)| := swarmW04H1_radVCoord_le (9 / 8 : ℝ)
    have h2 : swarmW04H1RadVCoord (9 / 8 : ℝ) ≤ 45 / 4 := by
      have := (abs_le.mp h1).2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)] at this; linarith
    have h3 : t_hi_U ≤ r_e / 100 * (45 / 4) := by
      dsimp only [t_hi_U, close2SigmaV]; nlinarith
    constructor <;> linarith
  let C_w : Set (Euc 2) := {w | w 0 ∈ Set.Icc s_lo_C s_hi_C ∧ w 1 ∈ Set.Icc (-t_hi_C) t_hi_C}
  let V_w : Set (Euc 2) := {w | w 0 ∈ Set.Ioo s_lo_V s_hi_V ∧ w 1 ∈ Set.Ioo (-t_hi_V) t_hi_V}
  let U'_w : Set (Euc 2) := {w | w 0 ∈ Set.Ioo s_lo_U' s_hi_U' ∧ w 1 ∈ Set.Ioo (-t_hi_U') t_hi_U'}
  let clU'_w : Set (Euc 2) := {w | w 0 ∈ Set.Icc s_lo_U' s_hi_U' ∧ w 1 ∈ Set.Icc (-t_hi_U') t_hi_U'}
  let U_w : Set (Euc 2) := {w | w 0 ∈ Set.Ioo s_lo_U s_hi_U ∧ w 1 ∈ Set.Ioo (-t_hi_U) t_hi_U}
  have hC_w_cpt : IsCompact C_w := by
    have hEq : C_w = (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc s_lo_C s_hi_C ×ˢ Set.Icc (-t_hi_C) t_hi_C) := by
      ext w; constructor
      · intro hw; exact ⟨(w 0, w 1), hw, by ext j; fin_cases j <;> rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by
      apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      exact continuous_pi fun j => by fin_cases j <;> [exact continuous_fst; exact continuous_snd])
  have hclU'_cpt : IsCompact clU'_w := by
    have hEq : clU'_w = (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) ''
        (Set.Icc s_lo_U' s_hi_U' ×ˢ Set.Icc (-t_hi_U') t_hi_U') := by
      ext w; constructor
      · intro hw; exact ⟨(w 0, w 1), hw, by ext j; fin_cases j <;> rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by
      apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      exact continuous_pi fun j => by fin_cases j <;> [exact continuous_fst; exact continuous_snd])
  have hC_w_conv : Convex ℝ C_w := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change s_lo_C ≤ a * x 0 + b * y 0; nlinarith [hx.1.1, hy.1.1]
    · change a * x 0 + b * y 0 ≤ s_hi_C; nlinarith [hx.1.2, hy.1.2]
    · change -t_hi_C ≤ a * x 1 + b * y 1; nlinarith [hx.2.1, hy.2.1]
    · change a * x 1 + b * y 1 ≤ t_hi_C; nlinarith [hx.2.2, hy.2.2]
  have h0_C_w : (0 : Euc 2) ∈ C_w := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change s_lo_C ≤ (0 : ℝ); exact hs_ord2.le
    · change (0 : ℝ) ≤ s_hi_C; exact hs_ord3.le
    · change -t_hi_C ≤ (0 : ℝ); linarith
    · change (0 : ℝ) ≤ t_hi_C; exact ht_pos_C.le
  have hV_w_open : IsOpen V_w :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hU'_w_open : IsOpen U'_w :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hU_w_open : IsOpen U_w :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hs_lo_chain : s_lo_U < s_lo_U' ∧ s_lo_U' < s_lo_V ∧ s_lo_V < s_lo_C := by
    dsimp only [s_lo_U', s_lo_V]; exact ⟨by linarith [hs_ord1], by linarith [hs_ord1], by linarith [hs_ord1]⟩
  have hs_hi_chain : s_hi_C < s_hi_V ∧ s_hi_V < s_hi_U' ∧ s_hi_U' < s_hi_U := by
    dsimp only [s_hi_U', s_hi_V]; exact ⟨by linarith [hs_ord4], by linarith [hs_ord4], by linarith [hs_ord4]⟩
  have ht_hi_chain : t_hi_C < t_hi_V ∧ t_hi_V < t_hi_U' ∧ t_hi_U' < t_hi_U := by
    dsimp only [t_hi_U', t_hi_V]; exact ⟨by linarith [ht_ord], by linarith [ht_ord], by linarith [ht_ord]⟩
  have hCV : C_w ⊆ V_w := fun w hw =>
    ⟨⟨by linarith [hw.1.1, hs_lo_chain.2.2], by linarith [hw.1.2, hs_hi_chain.1]⟩,
     ⟨by linarith [hw.2.1, ht_hi_chain.1], by linarith [hw.2.2, ht_hi_chain.1]⟩⟩
  have hVU' : V_w ⊆ U'_w := fun w hw =>
    ⟨⟨by linarith [hw.1.1, hs_lo_chain.2.1], by linarith [hw.1.2, hs_hi_chain.2.1]⟩,
     ⟨by linarith [hw.2.1, ht_hi_chain.2.1], by linarith [hw.2.2, ht_hi_chain.2.1]⟩⟩
  have hU'_cl : U'_w ⊆ clU'_w := fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
  have hclU'_U : clU'_w ⊆ U_w := fun w hw =>
    ⟨⟨by linarith [hw.1.1, hs_lo_chain.1], by linarith [hw.1.2, hs_hi_chain.2.2]⟩,
     ⟨by linarith [hw.2.1, ht_hi_chain.2.2], by linarith [hw.2.2, ht_hi_chain.2.2]⟩⟩
  have hU_w_sub_strip : ∀ w ∈ U_w,
      |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧ |w 1| < fam.D.stripMargin k side / 2 ∧
      |4 * w 0| ≤ 1 + fam.ρ_c k / 4 ∧ |w 1| < fam.ρ_c k / 4 := by
    intro w hw
    have h4 : 4 * w 0 ∈ Set.Ioo (4 * s_lo_U) (4 * s_hi_U) := ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hs := hsU_abs (4 * w 0) h4
    have hw1_abs : |w 1| < t_hi_U := abs_lt.mpr hw.2
    refine ⟨by simpa using hs.2.1, hw1_abs.trans htU_bound.1, hs.2.2, hw1_abs.trans htU_bound.2⟩
  -- Global smooth inverse chart `e_ce` for `close2CollarEmbed r_e : Euc4 → Euc4`
  obtain ⟨e_ce, he_ce_max, he_ce_src, he_ce_tgt, he_ce_symm, he_ce_app⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ
      (contDiff_close2CollarEmbed hr hr4).contMDiff.contMDiffOn
      (injective_close2CollarEmbed hr hr4).injOn
      (fun z _ => by simpa [chartAt_self_eq] using bijective_fderiv_close2CollarEmbed hr hr4 z)
  have he_ce_cd : ContDiffOn ℝ ∞ e_ce e_ce.source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he_ce_max)
  -- Sheet parametrization `sheetOfW : Euc 2 → Euc4` matching `Φ_col` on `U_w`
  let sheetOfW : Euc 2 → Euc4 := fun w =>
    if side then
      parabSheetF (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1])
    else
      parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])
  have hsheet_cd : ContDiff ℝ ∞ sheetOfW := by
    have hp0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    cases side
    · dsimp only [sheetOfW, Bool.false_eq_true, ↓reduceIte, parabSheetG]
      exact contDiff_mkEuc4 hp1 (contDiff_const.mul hp0)
        (contDiff_const.sub ((contDiff_const.mul hp0).pow 2)) contDiff_const
    · dsimp only [sheetOfW, ↓reduceIte, parabSheetF]
      have ht_cd : ContDiff ℝ ∞ (fun w : Euc 2 => if fam.b k then -w 1 else w 1) := by
        cases fam.b k
        · simpa using hp1
        · simpa using hp1.neg
      exact contDiff_mkEuc4 contDiff_const (contDiff_const.mul hp0)
        (((contDiff_const.mul hp0).pow 2).sub contDiff_const) ht_cd
  have hsheet_inj_fd : ∀ w : Euc 2, Function.Injective (fderiv ℝ sheetOfW w) := by
    intro w dw₁ dw₂ hEq
    have hdiff := hsheet_cd.differentiable (by simp) w
    have hcoord : ∀ j : Fin 4, fderiv ℝ (fun u => sheetOfW u j) w dw₁ =
        fderiv ℝ (fun u => sheetOfW u j) w dw₂ := fun j => by
      have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp w hdiff.hasFDerivAt
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ sheetOfW) w dw₁ =
        fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ sheetOfW) w dw₂
      rw [hj.fderiv]
      simpa using congrArg (fun z : Euc4 => z j) hEq
    have hd0 : dw₁ 0 = dw₂ 0 := by
      let L1 : Euc 2 →L[ℝ] ℝ := (4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      have hf1 : (fun u : Euc 2 => sheetOfW u 1) = L1 := by
        funext u; cases side <;> simp [sheetOfW, parabSheetF, parabSheetG, L1]
      have h1 := hcoord 1; rw [hf1, L1.fderiv] at h1
      simpa [L1] using h1
    have hd1 : dw₁ 1 = dw₂ 1 := by
      cases side
      · have hf0 : (fun u : Euc 2 => sheetOfW u 0) = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
          funext u; simp [sheetOfW, parabSheetG]
        have h0 := hcoord 0; rw [hf0, ContinuousLinearMap.fderiv] at h0; simpa using h0
      · cases hb : fam.b k
        · have hf3 : (fun u : Euc 2 => sheetOfW u 3) = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
            funext u; simp [sheetOfW, parabSheetF, hb]
          have h3 := hcoord 3; rw [hf3, ContinuousLinearMap.fderiv] at h3; simpa using h3
        · let L3 : Euc 2 →L[ℝ] ℝ := (-1 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          have hf3 : (fun u : Euc 2 => sheetOfW u 3) = L3 := by
            funext u; simp [sheetOfW, parabSheetF, hb, L3]
          have h3 := hcoord 3; rw [hf3, L3.fderiv] at h3
          simpa [L3] using h3
    ext j; fin_cases j <;> [exact hd0; exact hd1]
  -- Lift `sheetOfW` to `γ_w := e_ce ∘ sheetOfW` on `U_w`
  let γ_w : Euc 2 → Euc4 := fun w => e_ce (sheetOfW w)
  have hγ_w_lift : ∀ w ∈ U_w,
      γ_w w ∈ (if !side then close2SheetG else close2SheetF) ∧
      γ_w w ∈ close2CollarDomain ∧
      1 / 2 < ‖(euc4ToEuc2Prod (γ_w w)).1‖ ∧
      ‖(euc4ToEuc2Prod (γ_w w)).1‖ < 9 / 8 ∧
      ‖(euc4ToEuc2Prod (γ_w w)).2‖ < 9 / 8 ∧
      close2CollarEmbed r_e (γ_w w) = sheetOfW w ∧
      sheetOfW w ∈ e_ce.source := by
    intro w hw
    have hs_in : 4 * w 0 ∈ Set.Ioo (close2Phi1 (close2Alpha r_e) (-(21 / 2 : ℝ)))
        (close2Phi1 (close2Alpha r_e) (21 / 2 : ℝ)) := by
      dsimp only [U_w, s_lo_U, s_hi_U] at hw; constructor <;> linarith [hw.1.1, hw.1.2]
    have ht_in : |(if side then (if fam.b k then -w 1 else w 1) else w 1)| <
        close2SigmaV r_e * swarmW04H1RadVCoord (9 / 8 : ℝ) := by
      have h1 : |w 1| < t_hi_U := abs_lt.mpr hw.2
      cases side
      · simpa [t_hi_U] using h1
      · cases fam.b k <;> simpa [t_hi_U] using h1
    obtain ⟨x, hx_sh, hx_dom, hlo, hhi1, hhi2, hce⟩ :=
      swarmW04H1_sheet_lift_box hr hr4 (!side) hs_in ht_in
    have hce_eq : close2CollarEmbed r_e x = sheetOfW w := by
      cases side <;> simpa [sheetOfW] using hce
    have hmem_src : sheetOfW w ∈ e_ce.source := by
      rw [he_ce_src]; exact ⟨x, mem_univ x, hce_eq⟩
    have hγ_eq : γ_w w = x := by
      dsimp only [γ_w]; rw [← hce_eq]; exact he_ce_app x (mem_univ x)
    rw [hγ_eq]
    exact ⟨hx_sh, hx_dom, hlo, hhi1, hhi2, hce_eq, hmem_src⟩
  have hγ_w_cd : ContDiffOn ℝ ∞ γ_w U_w :=
    he_ce_cd.comp hsheet_cd.contDiffOn (fun w hw => (hγ_w_lift w hw).2.2.2.2.2.2)
  have hγ_w_inj_fd : ∀ w ∈ U_w, Function.Injective (fderiv ℝ γ_w w) := by
    intro w hw
    have hev : (close2CollarEmbed r_e ∘ γ_w) =ᶠ[𝓝 w] sheetOfW := by
      filter_upwards [hU_w_open.mem_nhds hw] with u hu
      exact (hγ_w_lift u hu).2.2.2.2.2.1
    have hd_ce := (contDiff_close2CollarEmbed hr hr4).differentiable (by simp) (γ_w w)
    have hd_γ := (hγ_w_cd.contDiffAt (hU_w_open.mem_nhds hw)).differentiableAt (by simp)
    have hcomp := (hd_ce.hasFDerivAt.comp w hd_γ.hasFDerivAt).fderiv
    rw [hev.fderiv_eq] at hcomp
    intro v₁ v₂ hEq
    exact hsheet_inj_fd w (by rw [hcomp]; simp [hEq])
  have hγ_w_core : ∀ w ∈ U_w,
      (fam.item k).collarExt (γ_w w) = discCoreMap4D (A.F i) (φ w) := by
    intro w hw
    obtain ⟨_, _, _, _, _, hce_eq, _⟩ := hγ_w_lift w hw
    obtain ⟨_, _, h4s, ht1⟩ := hU_w_sub_strip w hw
    rw [(fam.item k).collarExt_def (γ_w w), hce_eq]
    cases side
    · simp only [sheetOfW, Bool.false_eq_true, ↓reduceIte]
      rw [topTwistDiffeo_fixes_parabSheetG, fam.hΦ_G k (w 1) (4 * w 0) h4s ht1,
        swarmW04B_secondStrip_eq]
      have harg : WithLp.toLp 2 ![4 * w 0 / 4, fam.D.stripY k false + w 1] =
          WithLp.toLp 2 ![w 0, fam.D.stripY k false + w 1] := by
        ext j; fin_cases j <;> simp
      rw [harg, ← swarmW04H1StripDiffeo_apply fam k false w]; rfl
    · simp only [sheetOfW, ↓reduceIte]
      have ht_abs : |if fam.b k then -w 1 else w 1| < fam.ρ_c k / 4 := by
        cases fam.b k <;> simpa using ht1
      rw [topTwistDiffeo_fixes_parabSheetF, fam.hΦ_F k (4 * w 0) _ h4s ht_abs,
        swarmW04B_orientedFirstStrip_eq]
      have harg : WithLp.toLp 2 ![4 * w 0 / 4,
          fam.D.stripY k true + (if fam.b k then -(if fam.b k then -w 1 else w 1)
            else if fam.b k then -w 1 else w 1)] =
          WithLp.toLp 2 ![w 0, fam.D.stripY k true + w 1] := by
        cases fam.b k <;> (ext j; fin_cases j <;> simp)
      rw [harg, ← swarmW04H1StripDiffeo_apply fam k true w]; rfl
  -- Lift `φ` to 4D diffeomorphism `L_φ : Euc4 → Euc4` and build inverse chart `e_base` for `(A.F i).extMap ∘ L_φ`
  let L_φ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let L_φ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hL_φ_cd : ContDiff ℝ ∞ L_φ :=
    contDiff_euc2ProdToEuc4_Boost.comp
      (((swarmW04H1_contDiff_stripDiffeo fam k side).comp contDiff_euc4ToEuc2Prod_fst_Boost).prodMk
        contDiff_euc4ToEuc2Prod_snd_Boost)
  have hL_φ_inv_cd : ContDiff ℝ ∞ L_φ_inv :=
    contDiff_euc2ProdToEuc4_Boost.comp
      (((swarmW04H1_contDiff_stripDiffeo_symm fam k side).comp contDiff_euc4ToEuc2Prod_fst_Boost).prodMk
        contDiff_euc4ToEuc2Prod_snd_Boost)
  have hL_left : ∀ z, L_φ_inv (L_φ z) = z := fun z => by
    simp [L_φ, L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hL_right : ∀ z, L_φ (L_φ_inv z) = z := fun z => by
    simp [L_φ, L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hL_bij : ∀ z, Function.Bijective (fderiv ℝ L_φ z) := fun z => by
    have h1 := hL_φ_cd.differentiable (by simp) z
    have h2 := hL_φ_inv_cd.differentiable (by simp) (L_φ z)
    have hL : (fderiv ℝ L_φ_inv (L_φ z)).comp (fderiv ℝ L_φ z) = ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (h2.hasFDerivAt.comp z h1.hasFDerivAt).fderiv
      have hid : L_φ_inv ∘ L_φ = id := funext hL_left
      rw [hid] at hc; exact hc.symm.trans (hasFDerivAt_id z).fderiv
    have h1' : HasFDerivAt L_φ (fderiv ℝ L_φ z) (L_φ_inv (L_φ z)) := by rw [hL_left]; exact h1.hasFDerivAt
    have hR : (fderiv ℝ L_φ z).comp (fderiv ℝ L_φ_inv (L_φ z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (h1'.comp (L_φ z) h2.hasFDerivAt).fderiv
      have hid : L_φ ∘ L_φ_inv = id := funext hL_right
      rw [hid] at hc; exact hc.symm.trans (hasFDerivAt_id (L_φ z)).fderiv
    exact ⟨Function.LeftInverse.injective (fun v => by
        change ((fderiv ℝ L_φ_inv (L_φ z)).comp (fderiv ℝ L_φ z)) v = v; rw [hL]; rfl),
      Function.RightInverse.surjective (fun v => by
        change ((fderiv ℝ L_φ z).comp (fderiv ℝ L_φ_inv (L_φ z))) v = v; rw [hR]; rfl)⟩
  have hL_inv_bij : ∀ z, Function.Bijective (fderiv ℝ L_φ_inv z) := fun z => by
    have h1 := hL_φ_inv_cd.differentiable (by simp) z
    have h2 := hL_φ_cd.differentiable (by simp) (L_φ_inv z)
    have hL : (fderiv ℝ L_φ (L_φ_inv z)).comp (fderiv ℝ L_φ_inv z) = ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (h2.hasFDerivAt.comp z h1.hasFDerivAt).fderiv
      have hid : L_φ ∘ L_φ_inv = id := funext hL_right
      rw [hid] at hc; exact hc.symm.trans (hasFDerivAt_id z).fderiv
    have h1' : HasFDerivAt L_φ_inv (fderiv ℝ L_φ_inv z) (L_φ (L_φ_inv z)) := by
      rw [hL_right]; exact h1.hasFDerivAt
    have hR : (fderiv ℝ L_φ_inv z).comp (fderiv ℝ L_φ (L_φ_inv z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (h1'.comp (L_φ_inv z) h2.hasFDerivAt).fderiv
      have hid : L_φ_inv ∘ L_φ = id := funext hL_left
      rw [hid] at hc; exact hc.symm.trans (hasFDerivAt_id (L_φ_inv z)).fderiv
    exact ⟨Function.LeftInverse.injective (fun v => by
        change ((fderiv ℝ L_φ (L_φ_inv z)).comp (fderiv ℝ L_φ_inv z)) v = v; rw [hL]; rfl),
      Function.RightInverse.surjective (fun v => by
        change ((fderiv ℝ L_φ_inv z).comp (fderiv ℝ L_φ (L_φ_inv z))) v = v; rw [hR]; rfl)⟩
  let Ψ_base : Euc4 → M := fun z => (A.F i).extMap (L_φ z)
  have hΨ_base_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_base :=
    (A.F i).contMDiff_extMap.comp hL_φ_cd.contMDiff
  let K_core_w : Set Euc4 := (fun w : Euc 2 => euc2ProdToEuc4 (w, (0 : Euc 2))) '' clU'_w
  have hK_core_cpt : IsCompact K_core_w :=
    hclU'_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hK_core_inj : Set.InjOn Ψ_base K_core_w := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hEq
    have h1 := hU_w_sub_strip w₁ (hclU'_U hw₁)
    have h2 := hU_w_sub_strip w₂ (hclU'_U hw₂)
    have hφ_eq : φ w₁ = φ w₂ :=
      swarmW04H1_core_injOn_stripClosedBox fam k side
        ⟨w₁, ⟨h1.1.le, h1.2.1.le⟩, rfl⟩ ⟨w₂, ⟨h2.1.le, h2.2.1.le⟩, rfl⟩
        (by simpa [Ψ_base, L_φ, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq)
    rw [φ.injective hφ_eq]
  have hΨ_base_bij_on_cl : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_w → ‖(euc4ToEuc2Prod z).2‖ < 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_base z) ∘ Ψ_base) z) := by
    intro z hz1 hz2
    have hmem_box : φ (euc4ToEuc2Prod z).1 ∈ swarmW04H1StripBox fam k side :=
      ⟨(euc4ToEuc2Prod z).1, ⟨(hU_w_sub_strip _ hz1).1, (hU_w_sub_strip _ hz1).2.1⟩, rfl⟩
    have hopen : φ (euc4ToEuc2Prod z).1 ∈ OpenD2 := swarmW04H1_stripBox_sub_openD2 fam k side hmem_box
    let p : StandardHandle :=
      (⟨φ (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall hopen⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩)
    have hp_eq : L_φ z = handleToEuc4 p := rfl
    exact swarmW04H1_bijective_fderiv_comp_euc4 isOpen_univ isOpen_univ
      (A.F i).contMDiff_extMap.contMDiffOn hL_φ_cd.contDiffOn (fun _ _ => mem_univ _) (mem_univ z)
      (hp_eq ▸ A.F_bij i p) (hL_bij z)
  obtain ⟨ε_inj, hε_inj_pos, hε_inj⟩ :=
    exists_injOn_thickening_of_bijective_fderiv_Boost hΨ_base_sm hK_core_cpt hK_core_inj
      (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hz
        exact hΨ_base_bij_on_cl _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hclU'_U hw)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; norm_num))
  obtain ⟨ε_u, hε_u_pos, hε_u_sub⟩ := hclU'_cpt.exists_thickening_subset_open hU_w_open hclU'_U
  let δ_base : ℝ := min (1 / 2) (min (ε_inj / 2) (ε_u / 2))
  have hδ_base_pos : 0 < δ_base := lt_min (by norm_num) (lt_min (half_pos hε_inj_pos) (half_pos hε_u_pos))
  let Ω_base : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_w ∧ ‖(euc4ToEuc2Prod z).2‖ < δ_base ∧
    z ∈ Metric.thickening ε_inj K_core_w}
  have hΩ_base_open : IsOpen Ω_base := by
    have hEq : Ω_base = ((fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' U_w) ∩
        ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < δ_base} ∩ Metric.thickening ε_inj K_core_w) := by
      ext z; rfl
    rw [hEq]
    exact (hU_w_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
      ((isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        Metric.isOpen_thickening)
  have hΩ_base_inj : Set.InjOn Ψ_base Ω_base := hε_inj.mono (fun _ hz => hz.2.2)
  have hΩ_base_bij : ∀ z ∈ Ω_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_base z) ∘ Ψ_base) z) :=
    fun z hz => hΨ_base_bij_on_cl z hz.1 (hz.2.1.trans_le ((min_le_left _ _).trans (by norm_num)))
  obtain ⟨e_base, he_base_max, he_base_src, he_base_tgt, he_base_symm, he_base_app⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hΩ_base_open hΨ_base_sm.contMDiffOn
      hΩ_base_inj hΩ_base_bij
  have hclU'_in_Ω : ∀ w ∈ clU'_w, euc2ProdToEuc4 (w, (0 : Euc 2)) ∈ Ω_base := fun w hw =>
    ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hclU'_U hw,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simpa using hδ_base_pos,
      Metric.self_subset_thickening hε_inj_pos K_core_w ⟨w, hw, rfl⟩⟩
  -- Pull back `(fam.item k).collarExt ∘ close2PolarFrame (!side) (γ_w w) v` via `e_base`
  let polarM : Euc 2 × Euc 2 → M := fun p =>
    (fam.item k).collarExt (close2PolarFrame (!side) (γ_w p.1) p.2)
  have hr_loc_ex : ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc < 1 / 2000 ∧
      ∀ w ∈ clU'_w, ∀ v : Euc 2, ‖v‖ < r_loc →
        close2PolarFrame (!side) (γ_w w) v ∈ close2CollarDomain ∧
        polarM (w, v) ∈ e_base.source := by
    have hcont_P : ContinuousOn (fun p : Euc 2 × Euc 2 => close2PolarFrame (!side) (γ_w p.1) p.2)
        (U_w ×ˢ Set.univ) := by
      change ContinuousOn ((fun p : Euc4 × Euc 2 => close2PolarFrame (!side) p.1 p.2) ∘
        fun p : Euc 2 × Euc 2 => (γ_w p.1, p.2)) (U_w ×ˢ Set.univ)
      exact (contDiff_close2PolarFrame (!side)).continuous.comp_continuousOn
        ((hγ_w_cd.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd)
    have hopen_pre : IsOpen {p : Euc 2 × Euc 2 | p.1 ∈ U_w ∧ p.2 ∈ Metric.ball (0 : Euc 2) (1 / 2000) ∧
        close2PolarFrame (!side) (γ_w p.1) p.2 ∈ close2CollarDomain ∧ polarM p ∈ e_base.source} := by
      let W0 : Set (Euc 2 × Euc 2) := (U_w ×ˢ Metric.ball (0 : Euc 2) (1 / 2000)) ∩
        (fun p : Euc 2 × Euc 2 => close2PolarFrame (!side) (γ_w p.1) p.2) ⁻¹' close2CollarDomain
      have hW0_open : IsOpen W0 :=
        (hcont_P.mono (Set.prod_mono Subset.rfl (subset_univ _))).isOpen_inter_preimage
          (hU_w_open.prod Metric.isOpen_ball) isOpen_close2CollarDomain
      have hW0_cont : ContinuousOn polarM W0 :=
        (fam.item k).collarExt_smooth.continuousOn.comp
          (hcont_P.mono (fun p hp => ⟨hp.1.1, mem_univ _⟩)) (fun _ hp => hp.2)
      have hEq : {p : Euc 2 × Euc 2 | p.1 ∈ U_w ∧ p.2 ∈ Metric.ball (0 : Euc 2) (1 / 2000) ∧
          close2PolarFrame (!side) (γ_w p.1) p.2 ∈ close2CollarDomain ∧ polarM p ∈ e_base.source} =
          W0 ∩ polarM ⁻¹' e_base.source := by
        ext p; simp only [W0, mem_inter_iff, mem_prod, mem_preimage, mem_ofPred_eq]; tauto
      rw [hEq]
      exact hW0_cont.isOpen_inter_preimage hW0_open e_base.open_source
    have hK0_cpt : IsCompact (clU'_w ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) := hclU'_cpt.prod isCompact_singleton
    have hK0_sub : clU'_w ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆
        {p : Euc 2 × Euc 2 | p.1 ∈ U_w ∧ p.2 ∈ Metric.ball (0 : Euc 2) (1 / 2000) ∧
          close2PolarFrame (!side) (γ_w p.1) p.2 ∈ close2CollarDomain ∧ polarM p ∈ e_base.source} := by
      rintro ⟨w, v⟩ ⟨hw, hv⟩
      rw [mem_singleton_iff] at hv; subst hv
      refine ⟨hclU'_U hw, mem_ball_self (by norm_num), ?_, ?_⟩
      · rw [close2PolarFrame_zero]; exact (hγ_w_lift w (hclU'_U hw)).2.1
      · dsimp only [polarM]; rw [close2PolarFrame_zero, hγ_w_core w (hclU'_U hw), he_base_src]
        refine ⟨euc2ProdToEuc4 (w, (0 : Euc 2)), hclU'_in_Ω w hw, ?_⟩
        simp [Ψ_base, L_φ, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    obtain ⟨δ_loc, hδ_loc_pos, hδ_loc_sub⟩ := hK0_cpt.exists_thickening_subset_open hopen_pre hK0_sub
    refine ⟨min (1 / 2001) δ_loc, lt_min (by norm_num) hδ_loc_pos,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun w hw v hv => ?_⟩
    have hmem_th : (w, v) ∈ Metric.thickening δ_loc (clU'_w ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(w, 0), ⟨hw, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
      exact hv.trans_le (min_le_right _ _)
    have hres := hδ_loc_sub hmem_th
    exact ⟨hres.2.2.1, hres.2.2.2⟩
  obtain ⟨r_loc, hr_loc_pos, hr_loc_lt, hr_loc_prop⟩ := hr_loc_ex
  let F_loc : Euc 2 × Euc 2 → Euc4 := fun p => e_base (polarM p)
  have hF_loc_cd : ContDiffOn ℝ ∞ F_loc (U'_w ×ˢ Metric.ball (0 : Euc 2) r_loc) := by
    have hP_cd : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => close2PolarFrame (!side) (γ_w p.1) p.2)
        (U'_w ×ˢ Metric.ball (0 : Euc 2) r_loc) := by
      change ContDiffOn ℝ ∞ ((fun p : Euc4 × Euc 2 => close2PolarFrame (!side) p.1 p.2) ∘
        fun p : Euc 2 × Euc 2 => (γ_w p.1, p.2)) (U'_w ×ˢ Metric.ball (0 : Euc 2) r_loc)
      exact (contDiff_close2PolarFrame (!side)).comp_contDiffOn
        ((hγ_w_cd.comp contDiffOn_fst (fun _ hp => hclU'_U (hU'_cl hp.1))).prodMk contDiffOn_snd)
    have hM_cd : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ polarM
        (U'_w ×ˢ Metric.ball (0 : Euc 2) r_loc) :=
      (fam.item k).collarExt_smooth.comp hP_cd.contMDiffOn
        (fun p hp => (hr_loc_prop p.1 (hU'_cl hp.1) p.2 (mem_ball_zero_iff.mp hp.2)).1)
    exact contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he_base_max).comp hM_cd
        (fun p hp => (hr_loc_prop p.1 (hU'_cl hp.1) p.2 (mem_ball_zero_iff.mp hp.2)).2))
  have hF_loc_core : ∀ w ∈ U'_w, F_loc (w, 0) = euc2ProdToEuc4 (w, 0) := fun w hw => by
    dsimp only [F_loc, polarM]
    rw [close2PolarFrame_zero, hγ_w_core w (hclU'_U (hU'_cl hw))]
    have hEq : discCoreMap4D (A.F i) (φ w) = Ψ_base (euc2ProdToEuc4 (w, (0 : Euc 2))) := by
      simp [Ψ_base, L_φ, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]
    exact he_base_app _ (hclU'_in_Ω w (hU'_cl hw))
  have hF_loc_bij : ∀ w ∈ U'_w, Function.Bijective
      (fderiv ℝ (fun z : Euc4 => F_loc (euc4ToEuc2Prod z)) (euc2ProdToEuc4 (w, 0))) := by
    intro w hw
    let g4 : Euc4 → Euc4 := fun z => close2PolarFrame (!side) (γ_w (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2
    let W4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U'_w ∧ ‖(euc4ToEuc2Prod z).2‖ < r_loc}
    have hW4_open : IsOpen W4 :=
      (hU'_w_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    have hz0 : euc2ProdToEuc4 (w, (0 : Euc 2)) ∈ W4 := by
      simp [W4, euc4ToEuc2Prod_euc2ProdToEuc4, hw, hr_loc_pos]
    have hg4_cd : ContDiffOn ℝ ∞ g4 W4 := by
      change ContDiffOn ℝ ∞ ((fun p : Euc4 × Euc 2 => close2PolarFrame (!side) p.1 p.2) ∘
        fun z : Euc4 => (γ_w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) W4
      exact (contDiff_close2PolarFrame (!side)).comp_contDiffOn
        ((hγ_w_cd.comp contDiff_euc4ToEuc2Prod_fst_Boost.contDiffOn (fun _ hz => hclU'_U (hU'_cl hz.1))).prodMk
          contDiff_euc4ToEuc2Prod_snd_Boost.contDiffOn)
    have hg4_maps : Set.MapsTo g4 W4 close2CollarDomain := fun z hz =>
      (hr_loc_prop _ (hU'_cl hz.1) _ hz.2).1
    have hg4_bij : Function.Bijective (fderiv ℝ g4 (euc2ProdToEuc4 (w, 0))) :=
      bijective_fderiv_close2PolarFrame_of_sheet (!side) hU_w_open hγ_w_cd
        (fun u hu => (hγ_w_lift u hu).1) (hclU'_U (hU'_cl hw)) (hγ_w_inj_fd w (hclU'_U (hU'_cl hw)))
    have hcol_g4_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((fam.item k).collarExt ∘ g4) W4 :=
      (fam.item k).collarExt_smooth.comp hg4_cd.contMDiffOn hg4_maps
    have hcol_g4_bij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (((fam.item k).collarExt ∘ g4) (euc2ProdToEuc4 (w, 0))) ∘
          ((fam.item k).collarExt ∘ g4)) (euc2ProdToEuc4 (w, 0))) :=
      swarmW04H1_bijective_fderiv_comp_euc4 hW4_open isOpen_close2CollarDomain
        (fam.item k).collarExt_smooth hg4_cd hg4_maps hz0
        ((fam.item k).collarExt_regular _ (hg4_maps hz0)) hg4_bij
    have hsrc0 : ((fam.item k).collarExt ∘ g4) (euc2ProdToEuc4 (w, 0)) ∈ e_base.source := by
      have := (hr_loc_prop w (hU'_cl hw) 0 (by simpa using hr_loc_pos)).2
      simpa [polarM, g4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    exact swarmW04H1_bijective_fderiv_maxAtlas_comp he_base_max hW4_open hcol_g4_sm hz0 hsrc0 hcol_g4_bij
  -- Apply `close2_exists_local_normal_patch_reframe` in centered `w`-coordinates!
  obtain ⟨σ, G_w, K_supp_w, c₀, K_lip_w, hσ_val, hGw_cd, hKsw_cpt, hKsw_subV, hc₀_pos, hKlipw_pos,
      hGw_core, hGw_off, hGw_match, hGw_inj, hGw_bij, hGw_lip⟩ :=
    close2_exists_local_normal_patch_reframe hC_w_cpt hC_w_conv h0_C_w
      hV_w_open hCV hU'_w_open hVU' hr_loc_pos hF_loc_cd hF_loc_core hF_loc_bij
  -- Shrink `c₀` if needed so `2 * c₀ < r_loc` (ensuring `F_loc (w, (v₀, σ v₁))` stays in `e_base.target`)
  let c₀' : ℝ := min c₀ (r_loc / 4)
  have hc₀'_pos : 0 < c₀' := lt_min hc₀_pos (by positivity)
  have hc₀'_le : c₀' ≤ c₀ := min_le_left _ _
  have hc₀'_lt_r : 2 * c₀' < r_loc := by
    have : c₀' ≤ r_loc / 4 := min_le_right _ _; linarith
  -- Conjugate `G_w` back to disc `i`'s coordinates via `L_φ`
  let G_arc : Euc4 → Euc4 := fun z => L_φ (G_w (L_φ_inv z))
  let C_disc : Set (Euc 2) := φ '' C_w
  let K_supp : Set (Euc 2) := φ '' K_supp_w
  let γ_disc : Euc 2 → Euc4 := fun u => γ_w (φ.symm u)
  let K_disc : Set (Euc 2) := {u ∈ C_disc | γ_disc u ∈ close2OuterCollarBox}
  have hC_disc_cpt : IsCompact C_disc := hC_w_cpt.image φ.continuous
  have hK_supp_cpt : IsCompact K_supp := hKsw_cpt.image φ.continuous
  have hC_sub_box : C_disc ⊆ swarmW04H1StripBox fam k side := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hU_w_sub_strip w (hclU'_U (hU'_cl (hVU' (hCV hw))))
    exact ⟨w, ⟨h.1, h.2.1⟩, rfl⟩
  have hK_supp_sub_box : K_supp ⊆ swarmW04H1StripBox fam k side := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hU_w_sub_strip w (hclU'_U (hU'_cl (hVU' (hKsw_subV hw))))
    exact ⟨w, ⟨h.1, h.2.1⟩, rfl⟩
  have hγ_disc_cont : ContinuousOn γ_disc C_disc :=
    (hγ_w_cd.continuousOn.mono (fun w hw => hclU'_U (hU'_cl (hVU' (hCV hw))))).comp
      φ.symm.continuous.continuousOn (by rintro _ ⟨w, hw, rfl⟩; simpa using hw)
  have hK_cpt : IsCompact K_disc := by
    have hbox_cl : IsClosed close2OuterCollarBox := by
      unfold close2OuterCollarBox
      exact (isClosed_le continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        ((isClosed_le (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isClosed_le (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
    exact hC_disc_cpt.of_isClosed_subset
      (hγ_disc_cont.preimage_isClosed_of_isClosed hC_disc_cpt.isClosed hbox_cl)
      (fun _ hu => hu.1)
  -- `K_disc ⊆ interior C_disc` and `hK_covers`
  let intC_w : Set (Euc 2) := {w | w 0 ∈ Set.Ioo s_lo_C s_hi_C ∧ w 1 ∈ Set.Ioo (-t_hi_C) t_hi_C}
  have hintC_w_open : IsOpen intC_w :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hintC_sub : φ '' intC_w ⊆ interior C_disc :=
    interior_maximal (Set.image_mono fun _ hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩)
      (φ.isOpenMap _ hintC_w_open)
  have hbox_to_intC_w : ∀ x ∈ close2OuterCollarBox,
      x ∈ (if !side then close2SheetG else close2SheetF) →
      ∃ w ∈ intC_w, γ_w w = x := by
    intro x hx_box hx_sh
    have hw1 : |close2ToStraightW x 1| ≤ 10 := swarmW04H1_outerBox_w1_le_ten hx_box
    have hv_le1 : ‖(euc4ToEuc2Prod x).2‖ ≤ 1 := hx_box.2.2
    have hs_in : close2Phi1 (close2Alpha r_e) (close2ToStraightW x 1) / 4 ∈ Set.Ioo s_lo_C s_hi_C := by
      have habs := abs_le.mp hw1
      dsimp only [s_lo_C, s_hi_C]
      constructor
      · linarith [hphi_sm (by linarith : -(41 / 4 : ℝ) < close2ToStraightW x 1)]
      · linarith [hphi_sm (by linarith : close2ToStraightW x 1 < 41 / 4)]
    cases side
    · simp only [Bool.not_false, ↓reduceIte] at hx_sh
      have hv0_abs : |(euc4ToEuc2Prod x).2 0| ≤ 1 :=
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (euc4ToEuc2Prod x).2 (0 : Fin 2))).trans hv_le1
      have ht_in : close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 0) ∈ Set.Ioo (-t_hi_C) t_hi_C := by
        have habs := abs_le.mp hv0_abs
        have h1 := swarmW04H1_radVCoord_strictMono (by linarith : -(17 / 16 : ℝ) < (euc4ToEuc2Prod x).2 0)
        have h2 := swarmW04H1_radVCoord_strictMono (by linarith : (euc4ToEuc2Prod x).2 0 < 17 / 16)
        rw [swarmW04H1_radVCoord_neg] at h1
        dsimp only [t_hi_C]; constructor <;> nlinarith
      let w : Euc 2 := WithLp.toLp 2 ![close2Phi1 (close2Alpha r_e) (close2ToStraightW x 1) / 4,
        close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 0)]
      have hw_int : w ∈ intC_w := ⟨by simpa [w] using hs_in, by simpa [w] using ht_in⟩
      have hsh_eq : sheetOfW w = close2CollarEmbed r_e x := by
        rw [swarmW04H1_close2CollarEmbed_eq_parabSheetG hr hr4 hx_sh]
        dsimp only [sheetOfW, Bool.false_eq_true, ↓reduceIte, w]
        apply euc4_ext <;> (simp [parabSheetG]; try ring)
      refine ⟨w, hw_int, ?_⟩
      dsimp only [γ_w]; rw [hsh_eq]; exact he_ce_app x (mem_univ x)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx_sh
      have hv1_abs : |(euc4ToEuc2Prod x).2 1| ≤ 1 :=
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (euc4ToEuc2Prod x).2 (1 : Fin 2))).trans hv_le1
      have ht_in : close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 1) ∈ Set.Ioo (-t_hi_C) t_hi_C := by
        have habs := abs_le.mp hv1_abs
        have h1 := swarmW04H1_radVCoord_strictMono (by linarith : -(17 / 16 : ℝ) < (euc4ToEuc2Prod x).2 1)
        have h2 := swarmW04H1_radVCoord_strictMono (by linarith : (euc4ToEuc2Prod x).2 1 < 17 / 16)
        rw [swarmW04H1_radVCoord_neg] at h1
        dsimp only [t_hi_C]; constructor <;> nlinarith
      let t_val := close2SigmaV r_e * swarmW04H1RadVCoord ((euc4ToEuc2Prod x).2 1)
      let w : Euc 2 := WithLp.toLp 2 ![close2Phi1 (close2Alpha r_e) (close2ToStraightW x 1) / 4,
        if fam.b k then -t_val else t_val]
      have hw_int : w ∈ intC_w := by
        refine ⟨by simpa [w] using hs_in, ?_⟩
        cases hbk : fam.b k
        · simpa [w, hbk, t_val] using ht_in
        · simp only [w, hbk, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Ioo]
          exact ⟨by linarith [ht_in.2], by linarith [ht_in.1]⟩
      have hsh_eq : sheetOfW w = close2CollarEmbed r_e x := by
        rw [swarmW04H1_close2CollarEmbed_eq_parabSheetF hr hr4 hx_sh]
        dsimp only [sheetOfW, ↓reduceIte, w]
        cases hbk : fam.b k <;> (apply euc4_ext <;> (simp [parabSheetF, t_val]; try ring))
      refine ⟨w, hw_int, ?_⟩
      dsimp only [γ_w]; rw [hsh_eq]; exact he_ce_app x (mem_univ x)
  have hK_sub_intC : K_disc ⊆ interior C_disc := by
    rintro u ⟨⟨w, hwC, rfl⟩, hx_box⟩
    have hwU : w ∈ U_w := hclU'_U (hU'_cl (hVU' (hCV hwC)))
    have hx_sh : γ_w w ∈ (if !side then close2SheetG else close2SheetF) := (hγ_w_lift w hwU).1
    obtain ⟨w', hw'_int, hw'_eq⟩ := hbox_to_intC_w (γ_w w) (by simpa [γ_disc] using hx_box) hx_sh
    have hw_eq : w = w' := by
      have hsh_eq : sheetOfW w = sheetOfW w' := by
        have h1 := (hγ_w_lift w hwU).2.2.2.2.2.1
        have h2 := (hγ_w_lift w' (hclU'_U (hU'_cl (hVU' (hCV ⟨⟨hw'_int.1.1.le, hw'_int.1.2.le⟩,
          ⟨hw'_int.2.1.le, hw'_int.2.2.le⟩⟩))))).2.2.2.2.2.1
        rw [← h1, ← h2, hw'_eq]
      ext j; fin_cases j
      · change w 0 = w' 0
        have := congrArg (fun z : Euc4 => z 1) hsh_eq
        cases side <;> simp [sheetOfW, parabSheetF, parabSheetG] at this <;> linarith
      · change w 1 = w' 1
        cases side
        · have := congrArg (fun z : Euc4 => z 0) hsh_eq; simpa [sheetOfW, parabSheetG] using this
        · have := congrArg (fun z : Euc4 => z 3) hsh_eq
          cases hbk : fam.b k <;> simp [sheetOfW, parabSheetF, hbk] at this <;> linarith
    rw [hw_eq]
    exact hintC_sub ⟨w', hw'_int, rfl⟩
  have hK_covers : ∀ x ∈ close2OuterCollarBox, x ∈ (if !side then close2SheetG else close2SheetF) →
      ∃ u ∈ K_disc, γ_disc u = x := by
    intro x hx_box hx_sh
    obtain ⟨w, hw_int, hw_eq⟩ := hbox_to_intC_w x hx_box hx_sh
    have hwC : w ∈ C_w := ⟨⟨hw_int.1.1.le, hw_int.1.2.le⟩, ⟨hw_int.2.1.le, hw_int.2.2.le⟩⟩
    exact ⟨φ w, ⟨⟨w, hwC, rfl⟩, by simpa [γ_disc, hw_eq] using hx_box⟩, by simpa [γ_disc] using hw_eq⟩
  have hK_endpoints : ∀ s : Bool, (((fam.D.pair k).endpoint side s).2 : Euc 2) ∈ interior K_disc := by
    intro s
    let w_dp : Euc 2 := WithLp.toLp 2 ![if s then (1 / 4 : ℝ) else -(1 / 4 : ℝ), 0]
    have hw_dp_phi : φ w_dp = (((fam.D.pair k).endpoint side s).2 : Euc 2) := by
      rw [swarmW04H1StripDiffeo_apply]
      cases s
      · simpa [w_dp] using fam.D.stripLo k side
      · simpa [w_dp] using fam.D.stripHi k side
    have hw_dp_intC : w_dp ∈ intC_w := by
      have h1 : close2Phi1 (close2Alpha r_e) (Real.sqrt (1 / 2)) = 1 := close2Phi1_pos_dp hα
      have h2 : close2Phi1 (close2Alpha r_e) (-Real.sqrt (1 / 2)) = -1 := close2Phi1_neg_dp hα
      have hrt : Real.sqrt (1 / 2) < 41 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hlo : s_lo_C < -(1 / 4 : ℝ) := by
        dsimp only [s_lo_C]; linarith [h2 ▸ hphi_sm (by linarith : -(41 / 4 : ℝ) < -Real.sqrt (1 / 2))]
      have hhi : (1 / 4 : ℝ) < s_hi_C := by
        dsimp only [s_hi_C]; linarith [h1 ▸ hphi_sm (by linarith : Real.sqrt (1 / 2) < 41 / 4)]
      refine ⟨?_, by simp [w_dp, ht_pos_C]⟩
      cases s <;> simp [w_dp] <;> constructor <;> linarith
    have hw_dp_U : w_dp ∈ U_w :=
      hclU'_U (hU'_cl (hVU' (hCV ⟨⟨hw_dp_intC.1.1.le, hw_dp_intC.1.2.le⟩,
        ⟨hw_dp_intC.2.1.le, hw_dp_intC.2.2.le⟩⟩)))
    -- Check `γ_w w_dp ∈ interior close2OuterCollarBox`!
    let x_dp := γ_w w_dp
    have hx_dp_ce : close2CollarEmbed r_e x_dp = WithLp.toLp 2 ![(0 : ℝ), if s then 1 else -1, 0, 0] := by
      rw [(hγ_w_lift w_dp hw_dp_U).2.2.2.2.2.1]
      cases side <;> cases s <;> (ext j; fin_cases j <;> simp [sheetOfW, parabSheetF, parabSheetG, w_dp])
    have hx_dp_v : (euc4ToEuc2Prod x_dp).2 = 0 := by
      have h0 : close2CollarEmbed r_e x_dp 0 = 0 := by rw [hx_dp_ce]; rfl
      have h3 : close2CollarEmbed r_e x_dp 3 = 0 := by rw [hx_dp_ce]; rfl
      have hv0 : (euc4ToEuc2Prod x_dp).2 0 = 0 := by
        have : close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x_dp).2 0 = 0 := h0
        rw [mul_eq_zero, or_iff_right hσ.ne'] at this
        exact (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mp this
      have hv1 : (euc4ToEuc2Prod x_dp).2 1 = 0 := by
        have : close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x_dp).2 1 = 0 := h3
        rw [mul_eq_zero, or_iff_right hσ.ne'] at this
        exact (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 1).mp this
      ext j; fin_cases j <;> [exact hv0; exact hv1]
    have hx_dp_u_lt1 : ‖(euc4ToEuc2Prod x_dp).1‖ < 1 := by
      have hce_dp : close2CollarEmbed r_e (euc2ProdToEuc4 ((euc4ToEuc2Prod x_dp).1, 0)) =
          WithLp.toLp 2 ![(0 : ℝ), if s then 1 else -1, 0, 0] := by
        rw [← hx_dp_v, euc2ProdToEuc4_euc4ToEuc2Prod]; exact hx_dp_ce
      have hpsi_eq : close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x_dp).1) =
          WithLp.toLp 2 ![if s then (1 : ℝ) else -1, 0] := by
        have hst : close2ToStraightW x_dp = mkEuc4 0 (close2RadU (euc4ToEuc2Prod x_dp).1 0)
            (close2RadU (euc4ToEuc2Prod x_dp).1 1) 0 := by
          unfold close2ToStraightW
          rw [hx_dp_v, show close2RadV close2EtaH 0 = 0 by simp [close2RadV]]
          rw [close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) (by simp)]
          simp
        have h1 : close2CollarEmbed r_e x_dp 1 = if s then (1 : ℝ) else -1 := by rw [hx_dp_ce]; rfl
        have h2 : close2CollarEmbed r_e x_dp 2 = 0 := by rw [hx_dp_ce]; rfl
        have harg : (WithLp.toLp 2 ![close2ToStraightW x_dp 1, close2ToStraightW x_dp 2] : Euc 2) =
            close2RadU (euc4ToEuc2Prod x_dp).1 := by
          rw [hst]; ext j; fin_cases j <;> simp
        ext j; fin_cases j
        · simpa [close2CollarEmbed, harg] using h1
        · simpa [close2CollarEmbed, harg] using h2
      have hrad_eq : close2RadU (euc4ToEuc2Prod x_dp).1 =
          WithLp.toLp 2 ![if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2), -1 / 2] :=
        injective_close2Psi2 hr hr4 (hpsi_eq.trans (close2Psi2_dp hr hr4 s).symm)
      by_contra hge; push Not at hge
      have hten := close2RadU_eq_ten hge
      have hsq1 : ‖close2RadU (euc4ToEuc2Prod x_dp).1‖ ^ 2 = 100 * ‖(euc4ToEuc2Prod x_dp).1‖ ^ 2 := by
        rw [hten, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; ring
      have hsq2 : ‖close2RadU (euc4ToEuc2Prod x_dp).1‖ ^ 2 = 3 / 4 := by
        rw [hrad_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        cases s <;> simp [Real.norm_eq_abs] <;> norm_num
      nlinarith
    have hx_dp_u_gt : 1 / 4 < ‖(euc4ToEuc2Prod x_dp).1‖ := by
      linarith [(hγ_w_lift w_dp hw_dp_U).2.2.1]
    let openBox : Set Euc4 :=
      {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
    have hopenBox_open : IsOpen openBox :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
    have hW_open : IsOpen (intC_w ∩ γ_w ⁻¹' openBox) :=
      (hγ_w_cd.continuousOn.mono fun w hw =>
        hclU'_U (hU'_cl (hVU' (hCV ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩)))).isOpen_inter_preimage
          hintC_w_open hopenBox_open
    have hw_dp_mem : w_dp ∈ intC_w ∩ γ_w ⁻¹' openBox :=
      ⟨hw_dp_intC, hx_dp_u_gt, hx_dp_u_lt1, by rw [hx_dp_v, norm_zero]; norm_num⟩
    have hsub_K : φ '' (intC_w ∩ γ_w ⁻¹' openBox) ⊆ K_disc := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨⟨w, ⟨⟨hw1.1.1.le, hw1.1.2.le⟩, ⟨hw1.2.1.le, hw1.2.2.le⟩⟩, rfl⟩, ?_⟩
      simpa [γ_disc] using show γ_w w ∈ close2OuterCollarBox from ⟨hw2.1.le, hw2.2.1.le, hw2.2.2.le⟩
    rw [← hw_dp_phi]
    exact interior_maximal hsub_K (φ.isOpenMap _ hW_open) ⟨w_dp, hw_dp_mem, rfl⟩
  -- Lipschitz bound for `G_arc` on `{‖v‖ ≤ 2 * c₀'}`
  have hG_lip_ex : ∃ K_lip : ℝ, 0 < K_lip ∧
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀' →
        ‖G_arc z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖ := by
    let B_w : Set Euc4 := (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 p) ''
      (K_supp_w ×ˢ Metric.closedBall (0 : Euc 2) (2 * c₀'))
    have hBw_cpt : IsCompact B_w :=
      (hKsw_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4
    have hImg_cpt : IsCompact (G_w '' B_w ∪ B_w) := (hBw_cpt.image hGw_cd.continuous).union hBw_cpt
    obtain ⟨R, hR⟩ := hImg_cpt.isBounded.subset_closedBall (0 : Euc4)
    have hfd_cont : Continuous (fun z : Euc4 => ‖fderiv ℝ L_φ z‖) :=
      (hL_φ_cd.continuous_fderiv (by simp)).norm
    obtain ⟨C_lip, hC_lip⟩ := ((isCompact_closedBall (0 : Euc4) (max R 1)).image hfd_cont).bddAbove
    let K_lip : ℝ := max 1 (max C_lip 0 * K_lip_w)
    refine ⟨K_lip, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩
    by_cases hu : (euc4ToEuc2Prod z).1 ∈ K_supp
    · obtain ⟨w, hw, hu_eq⟩ := hu
      have hw_symm : φ.symm (euc4ToEuc2Prod z).1 = w := by rw [← hu_eq, φ.symm_apply_apply]
      have hz_inv_mem : L_φ_inv z ∈ B_w :=
        ⟨(w, (euc4ToEuc2Prod z).2), ⟨hw, mem_closedBall_zero_iff.mpr hz⟩, by
          simp [L_φ_inv, hw_symm]⟩
      have hz0_inv_mem : euc2ProdToEuc4 (w, (0 : Euc 2)) ∈ B_w :=
        ⟨(w, 0), ⟨hw, mem_closedBall_self (by positivity)⟩, rfl⟩
      have h1_ball : G_w (L_φ_inv z) ∈ Metric.closedBall (0 : Euc4) (max R 1) :=
        Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (Or.inl ⟨_, hz_inv_mem, rfl⟩))
      have h2_ball : euc2ProdToEuc4 (w, (0 : Euc 2)) ∈ Metric.closedBall (0 : Euc4) (max R 1) :=
        Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (Or.inr hz0_inv_mem))
      have hlip_L := (convex_closedBall (0 : Euc4) (max R 1)).norm_image_sub_le_of_norm_fderiv_le
        (f := L_φ) (C := max C_lip 0) (fun x _ => hL_φ_cd.differentiable (by simp) x)
        (fun x hx => (hC_lip ⟨x, hx, rfl⟩).trans (le_max_left _ _)) h2_ball h1_ball
      have hL0 : L_φ (euc2ProdToEuc4 (w, (0 : Euc 2))) = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
        simp [L_φ, euc4ToEuc2Prod_euc2ProdToEuc4, hu_eq]
      rw [hL0] at hlip_L
      have hGw_est := hGw_lip (L_φ_inv z) (by simpa [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.trans (by linarith [hc₀'_le]))
      have hGw_est' : ‖G_w (L_φ_inv z) - euc2ProdToEuc4 (w, (0 : Euc 2))‖ ≤
          K_lip_w * ‖(euc4ToEuc2Prod z).2‖ := by
        simpa [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4, hw_symm] using hGw_est
      have hstep : ‖G_arc z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤
          max C_lip 0 * (K_lip_w * ‖(euc4ToEuc2Prod z).2‖) :=
        hlip_L.trans (mul_le_mul_of_nonneg_left hGw_est' (le_max_right _ _))
      have hK_ge : max C_lip 0 * K_lip_w ≤ K_lip := le_max_right _ _
      nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
    · have hnot : (euc4ToEuc2Prod (L_φ_inv z)).1 ∉ K_supp_w := fun hm =>
        hu ⟨_, hm, by simp [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hGeq : G_arc z = z := by dsimp only [G_arc]; rw [hGw_off _ hnot, hL_right]
      rw [hGeq]
      have hnorm : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, Real.norm_eq_abs]
        nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
      rw [hnorm]
      have h1 : (1 : ℝ) ≤ K_lip := le_max_left _ _
      nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
  obtain ⟨K_lip, hK_lip_pos, hG_lip⟩ := hG_lip_ex
  refine ⟨{
    C_disc := C_disc
    K_disc := K_disc
    K_supp := K_supp
    γ_disc := γ_disc
    σ := σ
    G_arc := G_arc
    c₀ := c₀'
    K_lip := K_lip
    hσ := hσ_val
    hC_cpt := hC_disc_cpt
    hK_cpt := hK_cpt
    hK_sub_intC := hK_sub_intC
    hC_sub_box := hC_sub_box
    hK_supp_cpt := hK_supp_cpt
    hK_supp_sub_box := hK_supp_sub_box
    hc₀_pos := hc₀'_pos
    hK_lip_pos := hK_lip_pos
    hγ_cont := hγ_disc_cont
    hγ_sheet := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := hu
      simpa [γ_disc] using (hγ_w_lift w (hclU'_U (hU'_cl (hVU' (hCV hw))))).1
    hγ_dom := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨_, hdom, hlo, hhi1, hhi2, _, _⟩ := hγ_w_lift w (hclU'_U (hU'_cl (hVU' (hCV hw))))
      simpa [γ_disc] using (⟨hdom, hlo, hhi1, hhi2⟩ : _ ∧ _ ∧ _ ∧ _)
    hγ_core := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := hu
      simpa [γ_disc] using hγ_w_core w (hclU'_U (hU'_cl (hVU' (hCV hw))))
    hK_eq := rfl
    hK_covers := hK_covers
    hK_endpoints := hK_endpoints
    hG_cd := hL_φ_cd.comp (hGw_cd.comp hL_φ_inv_cd)
    hG_core := fun u => by
      dsimp only [G_arc, L_φ_inv]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hGw_core]
      simp [L_φ, euc4ToEuc2Prod_euc2ProdToEuc4]
    hG_off := fun z hz => by
      have hnot : (euc4ToEuc2Prod (L_φ_inv z)).1 ∉ K_supp_w := fun hm =>
        hz ⟨_, hm, by simp [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      dsimp only [G_arc]; rw [hGw_off _ hnot, hL_right]
    hG_match := fun u hu v hv => by
      obtain ⟨w, hw, rfl⟩ := hu
      have hv_le : ‖v‖ ≤ 2 * c₀ := hv.trans (by linarith [hc₀'_le])
      have hv'_lt : ‖mkEuc2 (v 0) (σ * v 1)‖ < r_loc := by
        have hsq : ‖mkEuc2 (v 0) (σ * v 1)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          rcases hσ_val with rfl | rfl <;> simp [mkEuc2, Real.norm_eq_abs]
        have hnorm_eq : ‖mkEuc2 (v 0) (σ * v 1)‖ = ‖v‖ := by
          nlinarith [norm_nonneg (mkEuc2 (v 0) (σ * v 1)), norm_nonneg v]
        rw [hnorm_eq]; linarith
      have hGeq : G_w (L_φ_inv (euc2ProdToEuc4 (φ w, v))) = F_loc (w, mkEuc2 (v 0) (σ * v 1)) := by
        have h1 : L_φ_inv (euc2ProdToEuc4 (φ w, v)) = euc2ProdToEuc4 (w, v) := by
          simp [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1]; exact hGw_match w hw v hv_le
      dsimp only [G_arc]
      rw [hGeq]
      change Ψ_base (e_base (polarM (w, mkEuc2 (v 0) (σ * v 1)))) = _
      have hsrc := (hr_loc_prop w (hU'_cl (hVU' (hCV hw))) _ hv'_lt).2
      have hmem_tgt : e_base (polarM (w, mkEuc2 (v 0) (σ * v 1))) ∈ Ω_base := by
        rw [← he_base_tgt]; exact e_base.map_source hsrc
      rw [← he_base_symm _ hmem_tgt, e_base.left_inv hsrc]
      simp [polarM, γ_disc]
    hG_inj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 : ‖(euc4ToEuc2Prod (L_φ_inv z₁)).2‖ < 3 * c₀ := by
        simpa [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz₁.trans_le (by linarith [hc₀'_le])
      have h2 : ‖(euc4ToEuc2Prod (L_φ_inv z₂)).2‖ < 3 * c₀ := by
        simpa [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz₂.trans_le (by linarith [hc₀'_le])
      have hGeq : G_w (L_φ_inv z₁) = G_w (L_φ_inv z₂) := by
        have := congrArg L_φ_inv hEq; simpa [G_arc, hL_left] using this
      have hinv := hGw_inj h1 h2 hGeq
      have := congrArg L_φ hinv; simpa [hL_right] using this
    hG_bij := fun z hz => by
      have h1 : ‖(euc4ToEuc2Prod (L_φ_inv z)).2‖ < 3 * c₀ := by
        simpa [L_φ_inv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.trans_le (by linarith [hc₀'_le])
      have hd1 := hL_φ_inv_cd.differentiable (by simp) z
      have hd2 := hGw_cd.differentiable (by simp) (L_φ_inv z)
      have hd3 := hL_φ_cd.differentiable (by simp) (G_w (L_φ_inv z))
      have hcomp := (hd3.hasFDerivAt.comp z (hd2.hasFDerivAt.comp z hd1.hasFDerivAt)).fderiv
      change Function.Bijective (fderiv ℝ (L_φ ∘ G_w ∘ L_φ_inv) z)
      rw [hcomp]
      exact (hL_bij _).comp ((hGw_bij _ h1).comp (hL_inv_bij z))
    hG_lip := hG_lip
  }⟩

/-- Exact characterization of which disc core points land in `(fam.item k).outerCollar`. -/
private lemma swarmW04H1_core_in_collar_iff (fam : Close2CollarCornerFamily A)
    (patch : ∀ k side, SwarmW04H1StripPatch fam k side)
    (i : ι) (u : ClosedD2) (k : fam.D.κ) :
    (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap ↔
      ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧ (u : Euc 2) ∈ (patch k side).K_disc := by
  constructor
  · rintro ⟨p, hp⟩
    set x : Euc4 := handleToEuc4 p.1
    have hx_box : x ∈ close2OuterCollarBox := handleToEuc4_mem_close2OuterCollarBox p
    have hx_dom : x ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
    have hcol_eq : (fam.item k).collarExt x = (A.F i).core u := ((fam.item k).collarExt_eq p).trans hp
    have hobs : (fam.item k).collarExt x ∈ stage3WhitneyObstacle P A.F := by
      rw [hcol_eq]; exact Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩)
    have hsheets := ((fam.item k).collarExt_obstacle_iff x hx_dom).mp hobs
    have hr := (fam.item k).hr_e_pos
    have hr4 := (fam.item k).hr_e_le
    have hside_ex : ∃ side : Bool, x ∈ (if !side then close2SheetG else close2SheetF) := by
      rcases hsheets with hF | hG
      · exact ⟨true, (close2CollarEmbed_mem_parabSheetF_iff_sheetF hr hr4 x).mp hF⟩
      · exact ⟨false, (close2CollarEmbed_mem_parabSheetG_iff_sheetG hr hr4 x).mp hG⟩
    obtain ⟨side, hx_sh⟩ := hside_ex
    obtain ⟨u', hu'K, hγ'⟩ := (patch k side).hK_covers x hx_box hx_sh
    have hu'_C : u' ∈ (patch k side).C_disc := ((patch k side).hK_eq ▸ hu'K).1
    have hu'_open : u' ∈ OpenD2 :=
      swarmW04H1_stripBox_sub_openD2 fam k side ((patch k side).hC_sub_box hu'_C)
    let u'D : ClosedD2 := ⟨u', Metric.ball_subset_closedBall hu'_open⟩
    have hcore_eq : (A.F (pairArcIndex A fam.D.pair (k, side))).core u'D = (A.F i).core u := by
      have h1 := (patch k side).hγ_core u' hu'_C
      rw [hγ', hcol_eq] at h1
      exact ((A.F _).extMap_eq (u'D, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans h1.symm
    by_cases hEq : (pairArcIndex A fam.D.pair (k, side), u'D) = (i, u)
    · have hi_eq : pairArcIndex A fam.D.pair (k, side) = i := congrArg Prod.fst hEq
      have hu_eq : u'D = u := congrArg Prod.snd hEq
      exact ⟨side, hi_eq, hu_eq ▸ hu'K⟩
    · have hwin : (u'D : Euc 2) ∈ swarmW04BWindow fam.D k side (fam.D.stripMargin k side) := by
        obtain ⟨w, ⟨hw0, hw1⟩, hφw⟩ := (patch k side).hC_sub_box hu'_C
        refine (swarmW04B_mem_window_iff fam.D).mpr
          ⟨WithLp.toLp 2 ![w 0, fam.D.stripY k side + w 1], ⟨?_, ?_⟩, ?_⟩
        · simp; linarith [fam.D.stripMargin_pos k side]
        · simp; linarith [fam.D.stripMargin_pos k side]
        · rw [← swarmW04H1StripDiffeo_apply fam k side w, hφw]
      obtain ⟨s, -, h2⟩ := swarmW04B_window_partner fam.D le_rfl hwin hEq hcore_eq
      refine ⟨!side, (pairArcIndex_sign_independent A fam.D.pair (k, !side) s).symm.trans
        (congrArg Prod.fst h2).symm, ?_⟩
      have hu_ep : (u : Euc 2) = (((fam.D.pair k).endpoint (!side) s).2 : Euc 2) := by
        have := congrArg Prod.snd h2; rw [← this]
      rw [hu_ep]
      exact interior_subset ((patch k (!side)).hK_endpoints s)
  · rintro ⟨side, rfl, huK⟩
    rw [(patch k side).hK_eq] at huK
    obtain ⟨p, hp⟩ := (mem_close2OuterCollarBox_iff _).mp huK.2
    refine ⟨p, ?_⟩
    rw [← (fam.item k).collarExt_eq p, hp, (patch k side).hγ_core _ huK.1]
    exact (A.F (pairArcIndex A fam.D.pair (k, side))).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)

end StripPatches

/-! ## Section 3: Two-Step Polar Reframing & Radial Thinning → Pushout Tubes & Twisted Model Match -/

section GlobalPolarThinning

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- The fixed twisted-model collar chart of pair `k` directly from `fam`. -/
def swarmW04H1TwistedChart (fam : Close2CollarCornerFamily A) (k : fam.D.κ)
    (x : twistedWhitneyCollarDomain) : M :=
  (fam.item k).outerCollar.collarMap ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1),
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ x.2.2).le⟩

private lemma swarmW04H1_isOpen_range_twistedChart (fam : Close2CollarCornerFamily A) (k : fam.D.κ) :
    IsOpen (Set.range (swarmW04H1TwistedChart fam k)) := by
  let twH : Euc4 → Euc4 := fun w =>
    handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))
  have htw_sub : twH '' twistedWhitneyCollarDomain ⊆ close2CollarDomain := by
    rintro _ ⟨x, hx, rfl⟩
    refine outerCollarAnnulus_mem_close2CollarDomain
      ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ hx.2).le⟩
  have hrange : Set.range (swarmW04H1TwistedChart fam k) =
      (fam.item k).collarExt '' (twH '' twistedWhitneyCollarDomain) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨twH x.1, ⟨x.1, x.2, rfl⟩, ?_⟩
      exact (fam.item k).collarExt_eq ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ x.2.2).le⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      exact ((fam.item k).collarExt_eq ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ hx.2).le⟩).symm
  rw [hrange]
  obtain ⟨ec, _, _, hec_tgt, hec_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
      (fam.item k).collarExt_smooth (fam.item k).collarExt_injOn (fam.item k).collarExt_regular
  have himg : (fam.item k).collarExt '' (twH '' twistedWhitneyCollarDomain) =
      ec.symm '' (twH '' twistedWhitneyCollarDomain) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hec_symm z (htw_sub hz)⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hec_symm z (htw_sub hz)).symm⟩
  rw [himg]
  exact ec.symm.isOpen_image_of_subset_source swarmW04H1_isOpen_twHandle_image
    (by change _ ⊆ ec.target; rw [hec_tgt]; exact htw_sub)

/-- Obstacle transport for `FramedDiskBoundary` preserving `map` definitionally. -/
def swarmW04H1CastBoundary {K₁ K₂ : Set M} (hK : K₁ = K₂) (b : FramedDiskBoundary M K₁) :
    FramedDiskBoundary M K₂ where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := hK ▸ b.disjoint_obstacle

/-- Obstacle transport for `OuterWhitneyCollar4D` preserving `collarMap` definitionally. -/
def swarmW04H1CastOuterCollar {K₁ K₂ : Set M} (hK : K₁ = K₂)
    {b_int : FramedDiskBoundary M K₁} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b_int b_full) :
    OuterWhitneyCollar4D (swarmW04H1CastBoundary hK b_int) b_full where
  hK_sub := hK ▸ C.hK_sub
  collarMap := C.collarMap
  isEmbedding := C.isEmbedding
  isOpen_collarInt := C.isOpen_collarInt
  seam_eq := C.seam_eq
  outer_eq := C.outer_eq
  disjoint_K := C.disjoint_K

/-- Obstacle transport for `CInfFramedDisc` preserving `framing`, `core`, and `extMap` definitionally. -/
def swarmW04H1CastDisc {K₁ K₂ : Set M} (hK : K₁ = K₂)
    {b : FramedDiskBoundary M K₁} (D : CInfFramedDisc b) :
    CInfFramedDisc (swarmW04H1CastBoundary hK b) where
  framing := D.framing
  locally_injective := D.locally_injective
  agrees_boundary := D.agrees_boundary
  disjoint_K := hK ▸ D.disjoint_K
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

-- Piecewise global combination of the finitely many disjoint strip patches on disc `i`.
open Classical in
private def swarmW04H1DiscPatchMap (fam : Close2CollarCornerFamily A)
    (patch : ∀ k side, SwarmW04H1StripPatch fam k side) (i : ι) (z : Euc4) : Euc4 :=
  if h : ∃ a : fam.D.κ × Bool, pairArcIndex A fam.D.pair a = i ∧
      (euc4ToEuc2Prod z).1 ∈ swarmW04H1StripBox fam a.1 a.2 then
    (patch (Classical.choose h).1 (Classical.choose h).2).G_arc z
  else z

/-- Step-1 polar-reframed Casson disc family `A_polar` built from `fam`. -/
private structure SwarmW04H1PolarData (fam : Close2CollarCornerFamily A) where
  patch : ∀ (k : fam.D.κ) (side : Bool), SwarmW04H1StripPatch fam k side
  c_0 : ι → ℝ
  δ_0 : ι → ℝ
  hc0_pos : ∀ i, 0 < c_0 i
  hc0_lt4 : ∀ i, c_0 i < 1 / 4
  hδ0_pos : ∀ i, 0 < δ_0 i
  hδ0_lt4 : ∀ i, δ_0 i < 1 / 4
  hC_inside : ∀ k side, (patch k side).C_disc ⊆
    Metric.closedBall (0 : Euc 2) (1 - 2 * δ_0 (pairArcIndex A fam.D.pair (k, side)))
  A_polar : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
  core_eq : ∀ i, (A_polar.F i).core = (A.F i).core
  discCoreMap_eq : ∀ i, discCoreMap4D (A_polar.F i) = discCoreMap4D (A.F i)
  G_eq : A_polar.G = A.G
  extMap_on_C : ∀ (k : fam.D.κ) (side : Bool) (u v : Euc 2),
    u ∈ (patch k side).C_disc → ‖v‖ ≤ 1 →
    (A_polar.F (pairArcIndex A fam.D.pair (k, side))).extMap (euc2ProdToEuc4 (u, v)) =
      (fam.item k).collarExt (close2PolarFrame (!side) ((patch k side).γ_disc u)
        (mkEuc2 (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 0)
          ((patch k side).σ * (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 1))))

set_option maxHeartbeats 1200000 in
private theorem exists_swarmW04H1PolarData (fam : Close2CollarCornerFamily A) :
    Nonempty (SwarmW04H1PolarData fam) := by
  classical
  let patch : ∀ k side, SwarmW04H1StripPatch fam k side := fun k side =>
    Classical.choice (exists_swarmW04H1StripPatch fam k side)
  let G_disc : ι → Euc4 → Euc4 := swarmW04H1DiscPatchMap fam patch
  have hG_on_box : ∀ (k : fam.D.κ) (side : Bool) (z : Euc4),
      (euc4ToEuc2Prod z).1 ∈ swarmW04H1StripBox fam k side →
      G_disc (pairArcIndex A fam.D.pair (k, side)) z = (patch k side).G_arc z := by
    intro k side z hz
    set i := pairArcIndex A fam.D.pair (k, side)
    have hex : ∃ a : fam.D.κ × Bool, pairArcIndex A fam.D.pair a = i ∧
        (euc4ToEuc2Prod z).1 ∈ swarmW04H1StripBox fam a.1 a.2 := ⟨(k, side), rfl, hz⟩
    dsimp only [G_disc, swarmW04H1DiscPatchMap]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have ha_eq : Classical.choose hex = (k, side) := by
      by_contra hne
      exact Set.disjoint_left.mp (swarmW04H1_stripBox_disjoint fam hne hch.1) hch.2 hz
    rw [ha_eq]
  let Arcs (i : ι) : Finset (fam.D.κ × Bool) := (swarmW04H1_finite_arcs_on_disc fam i).toFinset
  have hArcs_mem : ∀ i a, a ∈ Arcs i ↔ pairArcIndex A fam.D.pair a = i := fun i a =>
    (swarmW04H1_finite_arcs_on_disc fam i).mem_toFinset
  let K_all (i : ι) : Set (Euc 2) := ⋃ a ∈ Arcs i, (patch a.1 a.2).K_supp
  let CK_all (i : ι) : Set (Euc 2) := ⋃ a ∈ Arcs i, ((patch a.1 a.2).K_supp ∪ (patch a.1 a.2).C_disc)
  have hKall_cpt (i : ι) : IsCompact (K_all i) :=
    (Arcs i).finite_toSet.isCompact_biUnion fun a _ => (patch a.1 a.2).hK_supp_cpt
  have hCKall_cpt (i : ι) : IsCompact (CK_all i) :=
    (Arcs i).finite_toSet.isCompact_biUnion fun a _ =>
      (patch a.1 a.2).hK_supp_cpt.union (patch a.1 a.2).hC_cpt
  have hCKall_open (i : ι) : CK_all i ⊆ OpenD2 := by
    rintro u hu
    obtain ⟨a, _, ha⟩ := mem_iUnion₂.mp hu
    rcases ha with hK | hC
    · exact swarmW04H1_stripBox_sub_openD2 fam a.1 a.2 ((patch a.1 a.2).hK_supp_sub_box hK)
    · exact swarmW04H1_stripBox_sub_openD2 fam a.1 a.2 ((patch a.1 a.2).hC_sub_box hC)
  have hG_off_Kall : ∀ i (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_all i → G_disc i z = z := by
    intro i z hz
    dsimp only [G_disc, swarmW04H1DiscPatchMap]
    split_ifs with h
    · have hch := Classical.choose_spec h
      have hnot : (euc4ToEuc2Prod z).1 ∉ (patch (Classical.choose h).1 (Classical.choose h).2).K_supp :=
        fun hk => hz (mem_iUnion₂.mpr ⟨Classical.choose h, (hArcs_mem i _).mpr hch.1, hk⟩)
      exact (patch _ _).hG_off z hnot
    · rfl
  have hG_core : ∀ i (u : Euc 2), G_disc i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun i u => by
    dsimp only [G_disc, swarmW04H1DiscPatchMap]
    split_ifs with h
    · exact (patch _ _).hG_core u
    · rfl
  have hG_cd : ∀ i, ContDiff ℝ ∞ (G_disc i) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : (euc4ToEuc2Prod z).1 ∈ K_all i
    · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hz
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have hbox_mem : (euc4ToEuc2Prod z).1 ∈ swarmW04H1StripBox fam a.1 a.2 :=
        (patch a.1 a.2).hK_supp_sub_box ha_K
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ swarmW04H1StripBox fam a.1 a.2} :=
        (swarmW04H1_isOpen_stripBox fam a.1 a.2).preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G_disc i =ᶠ[𝓝 z] (patch a.1 a.2).G_arc := by
        filter_upwards [hopen.mem_nhds hbox_mem] with w hw
        rw [← hi_eq]; exact hG_on_box a.1 a.2 w hw
      exact (patch a.1 a.2).hG_cd.contDiffAt.congr_of_eventuallyEq hev
    · have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ K_all i} :=
        (hKall_cpt i).isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G_disc i =ᶠ[𝓝 z] id := by
        filter_upwards [hopen.mem_nhds hz] with w hw; exact hG_off_Kall i w hw
      exact contDiffAt_id.congr_of_eventuallyEq hev
  -- Choose `δ_0 i ∈ (0, 1/4)` and `c_0 i ∈ (0, 1/4)`
  have hδ0_ex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      CK_all i ⊆ Metric.closedBall (0 : Euc 2) (1 - 2 * δ) := fun i => by
    by_cases hne : (CK_all i).Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := (hCKall_cpt i).exists_isMaxOn hne continuous_norm.continuousOn
      have hlt1 : ‖u₀‖ < 1 := mem_ball_zero_iff.mp (hCKall_open i hu₀)
      refine ⟨min (1 / 8) ((1 - ‖u₀‖) / 4), lt_min (by norm_num) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun u hu => ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : ‖u‖ ≤ ‖u₀‖ := hmax hu
      have h2 : min (1 / 8) ((1 - ‖u₀‖) / 4) ≤ (1 - ‖u₀‖) / 4 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 8, by norm_num, by norm_num, by rw [hne]; exact empty_subset _⟩
  choose δ_0 hδ0_pos hδ0_lt4 hCK_cb using hδ0_ex
  have hc0_ex : ∀ i : ι, ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧
      ∀ a ∈ Arcs i, c ≤ (patch a.1 a.2).c₀ ∧
        (patch a.1 a.2).K_lip * c < δ_0 i ∧ (patch a.1 a.2).K_lip * c < 1 / 2 := fun i => by
    by_cases hne : (Arcs i).Nonempty
    · let val : fam.D.κ × Bool → ℝ := fun a =>
        min (patch a.1 a.2).c₀ (min (δ_0 i / (2 * (patch a.1 a.2).K_lip))
          (1 / (4 * (patch a.1 a.2).K_lip)))
      have hval_pos : ∀ a ∈ Arcs i, 0 < val a := fun a _ =>
        lt_min (patch a.1 a.2).hc₀_pos (lt_min
          (div_pos (hδ0_pos i) (mul_pos (by norm_num) (patch a.1 a.2).hK_lip_pos))
          (div_pos zero_lt_one (mul_pos (by norm_num) (patch a.1 a.2).hK_lip_pos)))
      let m := (Arcs i).inf' hne val
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr hval_pos
      refine ⟨min (1 / 8) m, lt_min (by norm_num) hm_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        fun a ha => ?_⟩
      have hle_val : min (1 / 8) m ≤ val a := (min_le_right _ _).trans (Finset.inf'_le val ha)
      have hKpos := (patch a.1 a.2).hK_lip_pos
      refine ⟨hle_val.trans (min_le_left _ _), ?_, ?_⟩
      · have h1 : min (1 / 8) m ≤ δ_0 i / (2 * (patch a.1 a.2).K_lip) :=
          hle_val.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : (patch a.1 a.2).K_lip * min (1 / 8) m ≤ δ_0 i / 2 := by
          have := (le_div_iff₀ (mul_pos (by norm_num) hKpos)).mp h1; linarith
        linarith [hδ0_pos i]
      · have h1 : min (1 / 8) m ≤ 1 / (4 * (patch a.1 a.2).K_lip) :=
          hle_val.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : (patch a.1 a.2).K_lip * min (1 / 8) m ≤ 1 / 4 := by
          have := (le_div_iff₀ (mul_pos (by norm_num) hKpos)).mp h1; linarith
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 8, by norm_num, by norm_num, fun a ha => by rw [hne] at ha; exact (Finset.notMem_empty a ha).elim⟩
  choose c_0 hc0_pos hc0_lt4 hc0_bound using hc0_ex
  -- Global polar reframing `Ψ_polar i z := G_disc i (normalThinMap4D (ρ₀ i) z)`
  let ρ₀ (i : ι) : Euc 2 → ℝ := boostRadialThinProfile (c_0 i) (δ_0 i)
  have hρ₀_cd (i : ι) : ContDiff ℝ ∞ (ρ₀ i) :=
    contDiff_boostRadialThinProfile (hδ0_pos i) ((hδ0_lt4 i).trans (by norm_num))
  have hρ₀_pos (i : ι) (u : Euc 2) : 0 < ρ₀ i u :=
    (hc0_pos i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_0 i) ((hc0_lt4 i).le.trans (by norm_num)) u).1
  have hρ₀_le1 (i : ι) (u : Euc 2) : ρ₀ i u ≤ 1 :=
    (boostRadialThinProfile_bounds (δ_bdy := δ_0 i) ((hc0_lt4 i).le.trans (by norm_num)) u).2
  let Ψ_polar (i : ι) (z : Euc4) : Euc4 := G_disc i (normalThinMap4D (ρ₀ i) z)
  have hΨ_cd (i : ι) : ContDiff ℝ ∞ (Ψ_polar i) := (hG_cd i).comp (contDiff_normalThinMap4D (hρ₀_cd i))
  have hΨ_core (i : ι) (u : Euc 2) : Ψ_polar i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    dsimp only [Ψ_polar, normalThinMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, hG_core]
  have hΨ_bdy (i : ι) (p : attachingRegion) : Ψ_polar i (handleToEuc4 p.1) = handleToEuc4 p.1 := by
    have hnorm1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hρ1 : ρ₀ i p.1.1 = 1 := boostRadialThinProfile_eq_one (hδ0_pos i) hnorm1.ge
    have hthin : normalThinMap4D (ρ₀ i) (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      unfold normalThinMap4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hρ1, one_smul]
    have hnot : (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∉ K_all i := fun hk => by
      rw [euc4ToEuc2Prod_handleToEuc4] at hk
      have hopen : (p.1.1 : Euc 2) ∈ OpenD2 := hCKall_open i (by
        obtain ⟨a, ha, hka⟩ := mem_iUnion₂.mp hk; exact mem_iUnion₂.mpr ⟨a, ha, Or.inl hka⟩)
      exact (mem_ball_zero_iff.mp hopen).ne hnorm1
    dsimp only [Ψ_polar]; rw [hthin, hG_off_Kall i _ hnot]
  have hΨ_handle (i : ι) (p : StandardHandle) :
      ∃ q : StandardHandle, Ψ_polar i (handleToEuc4 p) = handleToEuc4 q ∧
        (p ∈ handleInterior → q ∈ handleInterior) := by
    by_cases hu : (p.1 : Euc 2) ∈ K_all i
    · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hu
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have hu_cb : ‖(p.1 : Euc 2)‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
        (hCK_cb i (mem_iUnion₂.mpr ⟨a, ha_in, Or.inl ha_K⟩))
      have hρ_eq : ρ₀ i p.1.1 = c_0 i :=
        boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith [hδ0_pos i])
      set z_th := normalThinMap4D (ρ₀ i) (handleToEuc4 p)
      have hz_th_1 : (euc4ToEuc2Prod z_th).1 = p.1.1 := by
        simp [z_th, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hz_th_2 : (euc4ToEuc2Prod z_th).2 = c_0 i • p.2.1 := by
        simp [z_th, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hρ_eq]
      have hbox_mem : (euc4ToEuc2Prod z_th).1 ∈ swarmW04H1StripBox fam a.1 a.2 := by
        rw [hz_th_1]; exact (patch a.1 a.2).hK_supp_sub_box ha_K
      have hGeq : Ψ_polar i (handleToEuc4 p) = (patch a.1 a.2).G_arc z_th := by
        dsimp only [Ψ_polar]; change G_disc i z_th = _; rw [← hi_eq]; exact hG_on_box a.1 a.2 z_th hbox_mem
      have hnv : ‖(euc4ToEuc2Prod z_th).2‖ ≤ c_0 i := by
        rw [hz_th_2, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
        have hv1 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
        nlinarith [hc0_pos i]
      have hbd := hc0_bound i a ha_in
      have hlip := (patch a.1 a.2).hG_lip z_th (hnv.trans (by linarith [hbd.1, hc0_pos i]))
      set w := (patch a.1 a.2).G_arc z_th
      have hdiff_le : ‖w - euc2ProdToEuc4 (p.1.1, (0 : Euc 2))‖ ≤ (patch a.1 a.2).K_lip * c_0 i := by
        rw [hz_th_1] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hnv (patch a.1 a.2).hK_lip_pos.le)
      have hdu : ‖(euc4ToEuc2Prod w).1 - p.1.1‖ ≤ ‖w - euc2ProdToEuc4 (p.1.1, (0 : Euc 2))‖ := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
          swarmW04H1_norm_fst_sub_le w (euc2ProdToEuc4 (p.1.1, (0 : Euc 2)))
      have hdv : ‖(euc4ToEuc2Prod w).2‖ ≤ ‖w - euc2ProdToEuc4 (p.1.1, (0 : Euc 2))‖ := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
          swarmW04H1_norm_snd_sub_le w (euc2ProdToEuc4 (p.1.1, (0 : Euc 2)))
      have hwu_lt1 : ‖(euc4ToEuc2Prod w).1‖ < 1 := by
        have htri : ‖(euc4ToEuc2Prod w).1‖ ≤ ‖p.1.1‖ + ‖(euc4ToEuc2Prod w).1 - p.1.1‖ := by
          simpa using norm_add_le p.1.1 ((euc4ToEuc2Prod w).1 - p.1.1)
        linarith [hbd.2.1, hδ0_pos i]
      have hwv_lt1 : ‖(euc4ToEuc2Prod w).2‖ < 1 := by linarith [hbd.2.2]
      let q : StandardHandle :=
        (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hwu_lt1.le⟩,
         ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv_lt1.le⟩)
      exact ⟨q, hGeq.trans (euc2ProdToEuc4_euc4ToEuc2Prod w).symm,
        fun _ => ⟨mem_ball_zero_iff.mpr hwu_lt1, mem_ball_zero_iff.mpr hwv_lt1⟩⟩
    · obtain ⟨q, hq_eq, hq_int⟩ := normalThinMap4D_maps_handle (hρ₀_pos i) (hρ₀_le1 i) p
      have hnot : (euc4ToEuc2Prod (normalThinMap4D (ρ₀ i) (handleToEuc4 p))).1 ∉ K_all i := by
        simpa [normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu
      refine ⟨q, ?_, hq_int⟩
      dsimp only [Ψ_polar]; rw [hG_off_Kall i _ hnot, hq_eq]
  have hΨ_bij (i : ι) (p : StandardHandle) : Function.Bijective (fderiv ℝ (Ψ_polar i) (handleToEuc4 p)) := by
    have hd_th := (contDiff_normalThinMap4D (hρ₀_cd i)).differentiable (by simp) (handleToEuc4 p)
    have hth_bij := bijective_fderiv_normalThinMap4D (hρ₀_cd i) (hρ₀_pos i) (handleToEuc4 p)
    set z_th := normalThinMap4D (ρ₀ i) (handleToEuc4 p)
    have hG_bij_pt : Function.Bijective (fderiv ℝ (G_disc i) z_th) := by
      by_cases hu : (p.1 : Euc 2) ∈ K_all i
      · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hu
        have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
        have hz_th_1 : (euc4ToEuc2Prod z_th).1 = p.1.1 := by
          simp [z_th, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hbox_mem : (euc4ToEuc2Prod z_th).1 ∈ swarmW04H1StripBox fam a.1 a.2 := by
          rw [hz_th_1]; exact (patch a.1 a.2).hK_supp_sub_box ha_K
        have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ swarmW04H1StripBox fam a.1 a.2} :=
          (swarmW04H1_isOpen_stripBox fam a.1 a.2).preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
        have hev : G_disc i =ᶠ[𝓝 z_th] (patch a.1 a.2).G_arc := by
          filter_upwards [hopen.mem_nhds hbox_mem] with w hw
          rw [← hi_eq]; exact hG_on_box a.1 a.2 w hw
        rw [hev.fderiv_eq]
        have hu_cb : ‖(p.1 : Euc 2)‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
          (hCK_cb i (mem_iUnion₂.mpr ⟨a, ha_in, Or.inl ha_K⟩))
        have hρ_eq : ρ₀ i p.1.1 = c_0 i :=
          boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith [hδ0_pos i])
        have hnv : ‖(euc4ToEuc2Prod z_th).2‖ < 3 * (patch a.1 a.2).c₀ := by
          have hz_th_2 : (euc4ToEuc2Prod z_th).2 = c_0 i • p.2.1 := by
            simp [z_th, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hρ_eq]
          rw [hz_th_2, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
          have hv1 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
          have hc_le := (hc0_bound i a ha_in).1
          nlinarith [hc0_pos i]
        exact (patch a.1 a.2).hG_bij z_th hnv
      · have hnot : (euc4ToEuc2Prod z_th).1 ∉ K_all i := by
          simpa [z_th, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hu
        have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ K_all i} :=
          (hKall_cpt i).isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
        have hev : G_disc i =ᶠ[𝓝 z_th] id := by
          filter_upwards [hopen.mem_nhds hnot] with w hw; exact hG_off_Kall i w hw
        rw [hev.fderiv_eq, (hasFDerivAt_id z_th).fderiv]
        exact Function.bijective_id
    have hd_G := (hG_cd i).differentiable (by simp) z_th
    have hcomp := (hd_G.hasFDerivAt.comp (handleToEuc4 p) hd_th.hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ (G_disc i ∘ normalThinMap4D (ρ₀ i)) (handleToEuc4 p))
    rw [hcomp]
    exact hG_bij_pt.comp hth_bij
  let A_polar := A.reframeFramings Ψ_polar hΨ_cd hΨ_core hΨ_bdy hΨ_handle hΨ_bij
  have hcore_eq : ∀ i, (A_polar.F i).core = (A.F i).core := fun i => ContinuousMap.ext fun u =>
    reframeCInfFramedDisc_core (A.F i) (A.F_bij i) (Ψ_polar i) (hΨ_cd i) (hΨ_bdy i) (hΨ_handle i)
      (hΨ_bij i) (hΨ_core i) u
  have hext_C : ∀ (k : fam.D.κ) (side : Bool) (u v : Euc 2),
      u ∈ (patch k side).C_disc → ‖v‖ ≤ 1 →
      (A_polar.F (pairArcIndex A fam.D.pair (k, side))).extMap (euc2ProdToEuc4 (u, v)) =
        (fam.item k).collarExt (close2PolarFrame (!side) ((patch k side).γ_disc u)
          (mkEuc2 (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 0)
            ((patch k side).σ * (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 1)))) := by
    intro k side u v hu hv
    set i := pairArcIndex A fam.D.pair (k, side)
    have ha_in : (k, side) ∈ Arcs i := (hArcs_mem i (k, side)).mpr rfl
    have hu_cb : ‖u‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
      (hCK_cb i (mem_iUnion₂.mpr ⟨(k, side), ha_in, Or.inr hu⟩))
    have hρ_eq : ρ₀ i u = c_0 i := boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith [hδ0_pos i])
    have hthin : normalThinMap4D (ρ₀ i) (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, c_0 i • v) := by
      simp [normalThinMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, hρ_eq]
    have hbox : (euc4ToEuc2Prod (euc2ProdToEuc4 (u, c_0 i • v))).1 ∈ swarmW04H1StripBox fam k side := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (patch k side).hC_sub_box hu
    have hGeq : Ψ_polar i (euc2ProdToEuc4 (u, v)) = (patch k side).G_arc (euc2ProdToEuc4 (u, c_0 i • v)) := by
      dsimp only [Ψ_polar]; rw [hthin]; exact hG_on_box k side _ hbox
    have hnv : ‖c_0 i • v‖ ≤ 2 * (patch k side).c₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
      have hc_le := (hc0_bound i (k, side) ha_in).1
      nlinarith [hc0_pos i]
    have hext := reframeCInfFramedDisc_extMap (A.F i) (A.F_bij i) (Ψ_polar i) (hΨ_cd i) (hΨ_bdy i)
      (hΨ_handle i) (hΨ_bij i) (euc2ProdToEuc4 (u, v))
    change (A.F i).extMap (Ψ_polar i (euc2ProdToEuc4 (u, v))) = _
    rw [hGeq]
    exact (patch k side).hG_match u hu (c_0 i • v) hnv
  exact ⟨{
    patch := patch
    c_0 := c_0
    δ_0 := δ_0
    hc0_pos := hc0_pos
    hc0_lt4 := hc0_lt4
    hδ0_pos := hδ0_pos
    hδ0_lt4 := hδ0_lt4
    hC_inside := fun k side => fun u hu =>
      hCK_cb (pairArcIndex A fam.D.pair (k, side))
        (mem_iUnion₂.mpr ⟨(k, side), (hArcs_mem _ _).mpr rfl, Or.inr hu⟩)
    A_polar := A_polar
    core_eq := hcore_eq
    discCoreMap_eq := fun i =>
      reframeCInfFramedDisc_discCoreMap4D (A.F i) (A.F_bij i) (Ψ_polar i) (hΨ_cd i) (hΨ_bdy i)
        (hΨ_handle i) (hΨ_bij i) (hΨ_core i)
    G_eq := rfl
    extMap_on_C := hext_C
  }⟩

/-- Helper assembling a `Stage3CleanDualOutput` from reframed Casson data `A'` (preserving cores
and `discCoreMap4D` of `A`) and any matched Whitney disc family on `fam`. -/
def swarmW04H1BuildStage3 (fam : Close2CollarCornerFamily A)
    (A' : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (hcore_eq : ∀ i, (A'.F i).core = (A.F i).core)
    (hdisc_eq : ∀ i, discCoreMap4D (A'.F i) = discCoreMap4D (A.F i))
    (movingDisc : fam.D.κ → ι) (movingPatch : fam.D.κ → Set StandardHandle)
    (hmp_open : ∀ k, IsOpen (movingPatch k))
    (hmp_inj : ∀ k, Set.InjOn (A'.F (movingDisc k)).framing (movingPatch k))
    (Wd : ∀ k : fam.D.κ, CInfFramedDisc (fam.item k).b_W)
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
  let hobs : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P A'.F := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp [hcore_eq]
  { F' := A'.F
    G' := A'.G
    F'_bij := A'.F_bij
    F'_dp_open := fun i x y hne heq =>
      ⟨mem_ball_zero_iff.mpr (A'.F_dp_open i x y hne heq).1,
        mem_ball_zero_iff.mpr (A'.F_dp_open i x y hne heq).2⟩
    F'_small := fun i => hasControlDiameter_mono_radius (swarmW02_cassonRadius_le_piece η_fill) (A'.F_small i)
    G'_small := fun i => hasControlDiameter_mono_radius (swarmW02_cassonRadius_le_piece η_fill) (A'.G_small i)
    FG'_lf := A'.FG_lf
    F'_int_disj_bdy := A'.F_int_disj_bdy
    F'_disj_bdy_ne := A'.F_disj_bdy_ne
    G'_bij := A'.G_bij
    G'_disj_bdy := A'.G_disj_bdy
    geom_dual_diag := A'.diag
    geom_dual_diag_unique := A'.diag_unique
    geom_dual_off_diag := A'.off_diag
    geom_dual_transverse := fun i x u h => A'.geom_dual_transverse i x u h
    FF_ne_balanced := A'.FF_ne_balanced
    FF_self_balanced := A'.FF_self_balanced
    no_triple := A'.no_triple
    κ := fam.D.κ
    whitneyPair := fun k => {
      firstDisc := (fam.D.pair k).firstDisc
      secondDisc := (fam.D.pair k).secondDisc
      firstPoint := (fam.D.pair k).firstPoint
      secondPoint := (fam.D.pair k).secondPoint
      distinct := (fam.D.pair k).distinct
      same_image := fun s => by rw [hcore_eq, hcore_eq]; exact (fam.D.pair k).same_image s
      signed := fun s => by rw [hdisc_eq, hdisc_eq]; exact (fam.D.pair k).signed s
    }
    whitneyPair_covers := fun i j x y hne hEq => by
      have hpt : ∀ l u, (A'.F l).core u = (A.F l).core u := fun l u => congrArg (fun f => f u) (hcore_eq l)
      rw [hpt i x, hpt j y] at hEq
      obtain ⟨k, s, h | h⟩ := fam.D.covers i j x y hne hEq
      · refine ⟨k, s, ?_⟩
        change (A'.F i).core x = (A'.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint s)
        rw [hpt i x, hpt (fam.D.pair k).firstDisc ((fam.D.pair k).firstPoint s)]
        have h1 : (fam.D.pair k).firstDisc = i := (Prod.mk.inj h.1).1
        have h2 : (fam.D.pair k).firstPoint s = x := (Prod.mk.inj h.1).2
        subst h1; rw [h2]
      · refine ⟨k, s, ?_⟩
        change (A'.F i).core x = (A'.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint s)
        rw [hpt i x, hpt (fam.D.pair k).firstDisc ((fam.D.pair k).firstPoint s)]
        have h1 : (fam.D.pair k).secondDisc = i := (Prod.mk.inj h.2).1
        have h2 : (fam.D.pair k).secondPoint s = x := (Prod.mk.inj h.2).2
        subst h1; rw [← h2]; exact ((fam.D.pair k).same_image s).symm
    b_W := fun k => swarmW04H1CastBoundary hobs (fam.item k).b_W
    b_W_pw := fam.b_W_pw
    whitney := fun k => swarmW04H1CastDisc hobs (Wd k)
    whitney_small := hsmall
    whitney_lf := hlf
    whitney_bij_fderiv := hbij
    whitney_dp_open := hdo
    whitney_finite_dp := hdf
    b_W_K := fun k => (fam.item k).b_W_K
    outerCollar := fun k => swarmW04H1CastOuterCollar hobs (fam.item k).outerCollar
    whitneyPair_in_collar := fun k s => by
      change (A'.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint s) ∈ _
      rw [congrArg (fun f => f ((fam.D.pair k).firstPoint s)) (hcore_eq _)]
      exact (fam.item k).pair_in_collar s
    outerCollar_small := fam.outerCollar_small
    outerCollar_lf := fam.outerCollar_lf
    outerCollar_pw := fam.outerCollar_pw
    outerCollar_avoid_bdy := fam.outerCollar_avoid_bdy
    movingDisc := movingDisc
    movingPatch := movingPatch
    movingPatch_open := hmp_open
    moving_inj := hmp_inj }

/-- **Complete reframed Casson disc data for `fam`** ready to assemble `Stage3CleanDualOutput`
together with `Stage3FramingPushoutTubes` and `OuterCollarMatchesTwistedModel`. -/
structure SwarmW04H1ReframedData (fam : Close2CollarCornerFamily A) where
  A' : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
  core_eq : ∀ i, (A'.F i).core = (A.F i).core
  discCoreMap_eq : ∀ i, discCoreMap4D (A'.F i) = discCoreMap4D (A.F i)
  G_eq : A'.G = A.G
  movingDisc : fam.D.κ → ι
  movingDisc_eq : ∀ k, movingDisc k = (fam.D.pair k).secondDisc
  movingPatch : fam.D.κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  moving_inj : ∀ k, Set.InjOn (A'.F (movingDisc k)).framing (movingPatch k)
  pushout_and_charts :
    ∀ (Wd : ∀ k : fam.D.κ, CInfFramedDisc (fam.item k).b_W)
      (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
      (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
      (hbij : ∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
      (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
      (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite),
      let S := swarmW04H1BuildStage3 fam A' core_eq discCoreMap_eq movingDisc movingPatch
        movingPatch_open moving_inj Wd hsmall hlf hbij hdo hdf
      Nonempty S.Stage3FramingPushoutTubes ∧ S.OuterCollarMatchesTwistedModel

private def swarmW04H1MonoCasson {δ₁ δ₂ : ControlRadius} (hδ : ∀ t, δ₁ t ≤ δ₂ t)
    (B : Stage3CassonGeometricData P δ₁) : Stage3CassonGeometricData P δ₂ where
  F := B.F
  G := B.G
  F_small := fun i => hasControlDiameter_mono_radius hδ (B.F_small i)
  G_small := fun i => hasControlDiameter_mono_radius hδ (B.G_small i)
  FG_lf := B.FG_lf
  F_int_disj_bdy := B.F_int_disj_bdy
  F_disj_bdy_ne := B.F_disj_bdy_ne
  G_disj_bdy := B.G_disj_bdy
  F_bij := B.F_bij
  G_bij := B.G_bij
  F_dp_open := B.F_dp_open
  diag := B.diag
  diag_unique := B.diag_unique
  off_diag := B.off_diag
  FG_transv := B.FG_transv
  FF_ne_balanced := B.FF_ne_balanced
  FF_self_balanced := B.FF_self_balanced
  GG_ne_balanced := B.GG_ne_balanced
  GG_self_balanced := B.GG_self_balanced
  no_triple := B.no_triple

set_option maxHeartbeats 800000 in
private lemma swarmW04H1_verify_pushout_and_charts (fam : Close2CollarCornerFamily A)
    (pol : SwarmW04H1PolarData fam)
    (A' : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (hA'_core_eq : ∀ i, (A'.F i).core = (A.F i).core)
    (hA'_disc_eq : ∀ i, discCoreMap4D (A'.F i) = discCoreMap4D (A.F i))
    (K_base : ι → Set (Euc 2)) (hK_base_closed : ∀ i, IsClosed (K_base i))
    (U_vor : ι → Set M) (hU_vor_pw : Pairwise (Disjoint on U_vor))
    (c δ_bdy : ι → ℝ) (hc_pos : ∀ i, 0 < c i) (hc_lt1 : ∀ i, c i < 1)
    (hδ_pos : ∀ i, 0 < δ_bdy i) (hδ_lt4 : ∀ i, δ_bdy i < 1 / 4)
    {δ_tw δ_in δ_sep m_col : ℝ} {U_dp : Set Euc4}
    (htw_F : ∀ x ∈ twistedWhitneyCollarDomain,
      (∃ y ∈ close2SheetF, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw) →
      x ∈ thickModelSheetB)
    (htw_G : ∀ x ∈ twistedWhitneyCollarDomain,
      (∃ y ∈ close2SheetG, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw) →
      x ∈ thickModelSheetA')
    (hin_margin : ∀ x ∈ close2SheetF ∪ close2SheetG, ∀ y : Euc4,
      ‖(euc4ToEuc2Prod y).1‖ ≤ 1 / 2 → ‖(euc4ToEuc2Prod y).2‖ ≤ 1 → δ_in ≤ dist x y)
    (hUdp_sub : U_dp ⊆
      (fun w : Euc4 => handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))) ''
        twistedWhitneyCollarDomain)
    (hsep_margin : ∀ x ∈ close2SheetF, ∀ y ∈ close2SheetG,
      ‖(euc4ToEuc2Prod x).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod x).2‖ ≤ 9 / 8 →
      ‖(euc4ToEuc2Prod y).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod y).2‖ ≤ 9 / 8 →
      dist x y < δ_sep → Metric.ball x δ_sep ⊆ U_dp)
    (hδ_sep_pos : 0 < δ_sep)
    (hm_tw : m_col ≤ δ_tw) (hm_in : m_col ≤ δ_in) (hm_sep : m_col ≤ δ_sep / 4)
    (hA'_framing_eq : ∀ i (p : StandardHandle),
      (A'.F i).framing p = (pol.A_polar.F i).extMap (euc2ProdToEuc4 (p.1.1, boostRadialThinProfile (c i) (δ_bdy i) p.1.1 • p.2.1)))
    (hA'_on_C : ∀ (k : fam.D.κ) (side : Bool) (p : StandardHandle),
      (p.1 : Euc 2) ∈ (pol.patch k side).C_disc →
      let i := pairArcIndex A fam.D.pair (k, side)
      (A'.F i).framing p = (fam.item k).collarExt (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
        (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))))
    (hA'_inj_on_C : ∀ (k : fam.D.κ) (side : Bool),
      Set.InjOn (A'.F (pairArcIndex A fam.D.pair (k, side))).framing
        {p : StandardHandle | (p.1 : Euc 2) ∈ (pol.patch k side).C_disc})
    (hpolar_in_dom : ∀ (k : fam.D.κ) (side : Bool) {u : Euc 2} (_hu : u ∈ (pol.patch k side).C_disc)
      {w : Euc 2} (_hw : ‖w‖ ≤ 2 * pol.c_0 (pairArcIndex A fam.D.pair (k, side)) *
        c (pairArcIndex A fam.D.pair (k, side))),
      close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w ∈ close2CollarDomain ∧
      dist (close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w) ((pol.patch k side).γ_disc u) < m_col)
    (hExt_avoid_col : ∀ i (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_base i →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      (pol.A_polar.F i).extMap z ∉ ⋃ k : fam.D.κ, Set.range (fam.item k).outerCollar.collarMap)
    (hA'_in_collar_iff : ∀ i (p : StandardHandle) (k : fam.D.κ),
      (A'.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap ↔
        ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧ (p.1 : Euc 2) ∈ (pol.patch k side).K_disc)
    (hK_mem_col : ∀ i (p : StandardHandle), (p.1 : Euc 2) ∈ K_base i →
      (A'.F i).framing p ∈ ⋃ k : fam.D.κ, Set.range (fam.item k).outerCollar.collarMap)
    (htube1 : ∀ i, Set.InjOn (pol.A_polar.F i).extMap
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1})
    (htube2 : ∀ i, (pol.A_polar.F i).extMap ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆ U_vor i)
    (htube3 : ∀ i, (pol.A_polar.F i).extMap ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      (pol.A_polar.F i).framing '' handleInterior)
    (htube4 : ∀ i z, (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i →
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      (pol.A_polar.F i).extMap z ∈ ⋃ j, Set.range (pol.A_polar.F j).core → (euc4ToEuc2Prod z).2 = 0)
    (movingDisc : fam.D.κ → ι) (hmoving_idx : ∀ k, pairArcIndex A fam.D.pair (k, false) = movingDisc k)
    (movingPatch : fam.D.κ → Set StandardHandle)
    (hmp_open : ∀ k, IsOpen (movingPatch k))
    (hmp_inj : ∀ k, Set.InjOn (A'.F (movingDisc k)).framing (movingPatch k))
    (hmp_eq : ∀ k, movingPatch k =
      {p : StandardHandle | (p.1 : Euc 2) ∈ interior (pol.patch k false).C_disc} ∩
        (A'.F (movingDisc k)).framing ⁻¹' Set.range (swarmW04H1TwistedChart fam k))
    (Wd : ∀ k : fam.D.κ, CInfFramedDisc (fam.item k).b_W)
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    let S := swarmW04H1BuildStage3 fam A' hA'_core_eq hA'_disc_eq movingDisc movingPatch
      hmp_open hmp_inj Wd hsmall hlf hbij hdo hdf
    Nonempty S.Stage3FramingPushoutTubes ∧ S.OuterCollarMatchesTwistedModel := by
  let S := swarmW04H1BuildStage3 fam A' hA'_core_eq hA'_disc_eq movingDisc movingPatch
    hmp_open hmp_inj Wd hsmall hlf hbij hdo hdf
  have hpush_and_coll := exists_stage3FramingPushoutTubes_of_thinned_Boost
    (swarmW04H1MonoCasson (swarmW02_cassonRadius_le_piece η_fill) pol.A_polar) S
    (fun i => by
      change Set.range (A'.F i).core = Set.range (pol.A_polar.F i).core
      rw [hA'_core_eq i, pol.core_eq i])
    K_base hK_base_closed U_vor hU_vor_pw c δ_bdy hc_pos hc_lt1 hδ_pos
    (fun i => (hδ_lt4 i).trans (by norm_num))
    (fun i u v _ => hA'_framing_eq i (u, v))
    htube1 htube2 htube3 htube4 hK_mem_col
    (fun i z hu _ hv => hExt_avoid_col i z hu.2 (mem_ball_zero_iff.mp hu.1).le hv.le
      (hv.le.trans (boostTubeRadius_lt_one (hc_lt1 i) (hδ_pos i) (mem_ball_zero_iff.mp hu.1)).le))
    (fun i k => by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq_in, hq_eq⟩
      obtain ⟨side, hidx, huK⟩ := (hA'_in_collar_iff i p k).mp ⟨q, hq_eq⟩
      have huC : (p.1 : Euc 2) ∈ (pol.patch k side).C_disc := ((pol.patch k side).hK_eq ▸ huK).1
      let w : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
      have hnw : ‖w‖ ≤ 2 * pol.c_0 i * c i := by
        rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos i) (hc_pos i) (pol.patch k side).hσ p.2.1]
        have hprod : 0 < pol.c_0 i * c i := mul_pos (pol.hc0_pos i) (hc_pos i)
        nlinarith [norm_le_one_of_closedD2 p.2, hprod]
      obtain ⟨hpol_dom, hdist_m⟩ := hpolar_in_dom k side huC (by simpa [hidx] using hnw)
      have hfa_eq : (A'.F i).framing p = (fam.item k).collarExt (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w) := by
        rw [← hidx]; simpa [w, hidx] using hA'_on_C k side p huC
      have hzeq : handleToEuc4 q.1 = close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w :=
        (fam.item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain q) hpol_dom
          (((fam.item k).collarExt_eq q).trans (hq_eq.trans hfa_eq))
      have hdist_in : dist ((pol.patch k side).γ_disc p.1.1) (handleToEuc4 q.1) < δ_in := by
        rw [dist_comm, hzeq]; exact hdist_m.trans_le hm_in
      have hsh : (pol.patch k side).γ_disc p.1.1 ∈ close2SheetF ∪ close2SheetG := by
        have := (pol.patch k side).hγ_sheet p.1.1 huC; cases side <;> simp at this ⊢ <;> tauto
      have hge := hin_margin _ hsh (handleToEuc4 q.1)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hq_in)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 q.1.2)
      linarith)
  have htw_eq : ∀ k, S.outerCollarTwistedChart k = swarmW04H1TwistedChart fam k := fun _ => rfl
  refine ⟨hpush_and_coll.1, {
    moving_sheet := fun (k : fam.D.κ) => by
      rintro _ ⟨p, hp, rfl⟩
      change p ∈ movingPatch k at hp
      rw [hmp_eq k] at hp
      obtain ⟨x, hx_eq⟩ := hp.2
      refine ⟨x, ?_, hx_eq⟩
      have huC : (p.1 : Euc 2) ∈ (pol.patch k false).C_disc := interior_subset hp.1
      set i := movingDisc k
      let w : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k false).σ * (pol.c_0 i * (c i * p.2.1 1)))
      have hnw : ‖w‖ ≤ 2 * pol.c_0 i * c i := by
        rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos i) (hc_pos i) (pol.patch k false).hσ p.2.1]
        have hprod : 0 < pol.c_0 i * c i := mul_pos (pol.hc0_pos i) (hc_pos i)
        nlinarith [norm_le_one_of_closedD2 p.2, hprod]
      obtain ⟨hpol_dom, hdist_m⟩ := hpolar_in_dom k false huC (by simpa [hmoving_idx k] using hnw)
      let qx : outerCollarAnnulus := ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ x.2.2).le⟩
      have hfa : (A'.F i).framing p = (fam.item k).collarExt (close2PolarFrame true ((pol.patch k false).γ_disc p.1.1) w) := by
        have h0 := hA'_on_C k false p huC
        dsimp only at h0
        have h1 : ∀ (j : ι) (_ : pairArcIndex A fam.D.pair (k, false) = j),
            (A'.F j).framing p = (fam.item k).collarExt (close2PolarFrame true ((pol.patch k false).γ_disc p.1.1)
              (mkEuc2 (pol.c_0 j * (c j * p.2.1 0)) ((pol.patch k false).σ * (pol.c_0 j * (c j * p.2.1 1))))) := by
          rintro j rfl; exact h0
        exact h1 i (hmoving_idx k)
      have hzeq : handleToEuc4 qx.1 = close2PolarFrame true ((pol.patch k false).γ_disc p.1.1) w :=
        (fam.item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain qx) hpol_dom
          (((fam.item k).collarExt_eq qx).trans (hx_eq.trans hfa))
      exact htw_G x.1 x.2 ⟨(pol.patch k false).γ_disc p.1.1, (pol.patch k false).hγ_sheet p.1.1 huC,
        hzeq.symm ▸ hdist_m.trans_le hm_tw⟩
    moving_frontier := fun k p hp => by
      have hsub_K : movingPatch k ⊆ {q : StandardHandle | (q.1 : Euc 2) ∈ (pol.patch k false).K_disc} := by
        intro q hq
        rw [hmp_eq k] at hq
        obtain ⟨x, hx⟩ := hq.2
        have hcol : (A'.F (movingDisc k)).framing q ∈ Set.range (fam.item k).outerCollar.collarMap := ⟨_, hx⟩
        obtain ⟨side, hidx, hqK⟩ := (hA'_in_collar_iff (movingDisc k) q k).mp hcol
        cases side
        · exact hqK
        · exfalso
          have hdisj := swarmW04H1_stripBox_disjoint fam (a := (k, true)) (b := (k, false))
            (fun h => Bool.noConfusion (Prod.mk.inj h).2) (hidx.trans (hmoving_idx k).symm)
          exact Set.disjoint_left.mp hdisj
            ((pol.patch k true).hC_sub_box (((pol.patch k true).hK_eq ▸ hqK).1))
            ((pol.patch k false).hC_sub_box (interior_subset hq.1))
      have hcl_K : IsClosed {q : StandardHandle | (q.1 : Euc 2) ∈ (pol.patch k false).K_disc} :=
        (pol.patch k false).hK_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)
      have hpK : (p.1 : Euc 2) ∈ (pol.patch k false).K_disc :=
        closure_minimal hsub_K hcl_K hp.1
      intro hmem
      exact hp.2 (by change p ∈ movingPatch k; rw [hmp_eq k]; exact ⟨(pol.patch k false).hK_sub_intC hpK, hmem⟩)
    collisions_covered := fun i j p q hne hEq => by
      have hcol := hpush_and_coll.2 i j p q hne hEq
      obtain ⟨k, hk⟩ := mem_iUnion.mp hcol
      obtain ⟨side_p, hi_p, hpK⟩ := (hA'_in_collar_iff i p k).mp hk
      obtain ⟨side_q, hj_q, hqK⟩ := (hA'_in_collar_iff j q k).mp (hEq ▸ hk)
      have hside_ne : side_p ≠ side_q := by
        intro hsame; subst hsame
        have hij : i = j := hi_p.symm.trans hj_q
        subst hij
        have hEq' : (A'.F i).framing p = (A'.F i).framing q := hEq
        have hpq : p = q := hA'_inj_on_C k side_p (((pol.patch k side_p).hK_eq ▸ hpK).1)
          (((pol.patch k side_p).hK_eq ▸ hqK).1) (by rw [hi_p]; exact hEq')
        exact hne (by rw [hpq])
      have hpair_sep : ∀ (pF pG : StandardHandle),
          (pF.1 : Euc 2) ∈ (pol.patch k true).K_disc → (pG.1 : Euc 2) ∈ (pol.patch k false).K_disc →
          (A'.F (pairArcIndex A fam.D.pair (k, true))).framing pF =
            (A'.F (pairArcIndex A fam.D.pair (k, false))).framing pG →
          (A'.F (pairArcIndex A fam.D.pair (k, true))).framing pF ∈
            Set.range (S.outerCollarTwistedChart k) := by
        intro pF pG hpFK hqGK hFG
        set iF := pairArcIndex A fam.D.pair (k, true)
        set iG := pairArcIndex A fam.D.pair (k, false)
        have hpFC : (pF.1 : Euc 2) ∈ (pol.patch k true).C_disc := ((pol.patch k true).hK_eq ▸ hpFK).1
        have hpGC : (pG.1 : Euc 2) ∈ (pol.patch k false).C_disc := ((pol.patch k false).hK_eq ▸ hqGK).1
        have hboxF : (pol.patch k true).γ_disc pF.1.1 ∈ close2OuterCollarBox := ((pol.patch k true).hK_eq ▸ hpFK).2
        have hboxG : (pol.patch k false).γ_disc pG.1.1 ∈ close2OuterCollarBox := ((pol.patch k false).hK_eq ▸ hqGK).2
        let wF : Euc 2 := mkEuc2 (pol.c_0 iF * (c iF * pF.2.1 0)) ((pol.patch k true).σ * (pol.c_0 iF * (c iF * pF.2.1 1)))
        let wG : Euc 2 := mkEuc2 (pol.c_0 iG * (c iG * pG.2.1 0)) ((pol.patch k false).σ * (pol.c_0 iG * (c iG * pG.2.1 1)))
        have hnwF : ‖wF‖ ≤ 2 * pol.c_0 iF * c iF := by
          rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos iF) (hc_pos iF) (pol.patch k true).hσ pF.2.1]
          have hprod : 0 < pol.c_0 iF * c iF := mul_pos (pol.hc0_pos iF) (hc_pos iF)
          nlinarith [norm_le_one_of_closedD2 pF.2, hprod]
        have hnwG : ‖wG‖ ≤ 2 * pol.c_0 iG * c iG := by
          rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos iG) (hc_pos iG) (pol.patch k false).hσ pG.2.1]
          have hprod : 0 < pol.c_0 iG * c iG := mul_pos (pol.hc0_pos iG) (hc_pos iG)
          nlinarith [norm_le_one_of_closedD2 pG.2, hprod]
        obtain ⟨hdomF, hdistF⟩ := hpolar_in_dom k true hpFC hnwF
        obtain ⟨hdomG, hdistG⟩ := hpolar_in_dom k false hpGC hnwG
        have hzeq : close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF =
            close2PolarFrame true ((pol.patch k false).γ_disc pG.1.1) wG :=
          (fam.item k).collarExt_injOn hdomF hdomG
            ((hA'_on_C k true pF hpFC).symm.trans (hFG.trans (hA'_on_C k false pG hpGC)))
        have hdF_sep : dist (close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF)
            ((pol.patch k true).γ_disc pF.1.1) < δ_sep / 4 := hdistF.trans_le hm_sep
        have hdG_sep : dist (close2PolarFrame true ((pol.patch k false).γ_disc pG.1.1) wG)
            ((pol.patch k false).γ_disc pG.1.1) < δ_sep / 4 := hdistG.trans_le hm_sep
        have hxy_sep : dist ((pol.patch k true).γ_disc pF.1.1) ((pol.patch k false).γ_disc pG.1.1) < δ_sep := by
          have htri : dist ((pol.patch k true).γ_disc pF.1.1) ((pol.patch k false).γ_disc pG.1.1) ≤
              dist (close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF) ((pol.patch k true).γ_disc pF.1.1) +
              dist (close2PolarFrame true ((pol.patch k false).γ_disc pG.1.1) wG) ((pol.patch k false).γ_disc pG.1.1) := by
            calc dist ((pol.patch k true).γ_disc pF.1.1) ((pol.patch k false).γ_disc pG.1.1)
                ≤ dist ((pol.patch k true).γ_disc pF.1.1) (close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF) +
                  dist (close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF) ((pol.patch k false).γ_disc pG.1.1) :=
                  dist_triangle _ _ _
              _ = dist (close2PolarFrame false ((pol.patch k true).γ_disc pF.1.1) wF) ((pol.patch k true).γ_disc pF.1.1) +
                  dist (close2PolarFrame true ((pol.patch k false).γ_disc pG.1.1) wG) ((pol.patch k false).γ_disc pG.1.1) := by
                  rw [dist_comm ((pol.patch k true).γ_disc pF.1.1), hzeq]
          linarith
        have hball_sub := hsep_margin _ ((pol.patch k true).hγ_sheet pF.1.1 hpFC)
          _ ((pol.patch k false).hγ_sheet pG.1.1 hpGC)
          (hboxF.2.1.trans (by norm_num)) (hboxF.2.2.trans (by norm_num))
          (hboxG.2.1.trans (by norm_num)) (hboxG.2.2.trans (by norm_num)) hxy_sep
        have hz_in_tw := hUdp_sub (hball_sub (Metric.mem_ball.mpr (by linarith)))
        obtain ⟨x, hx_dom, hx_eq⟩ := hz_in_tw
        refine ⟨⟨x, hx_dom⟩, ?_⟩
        rw [htw_eq k]
        let qx : outerCollarAnnulus := ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x),
          (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ hx_dom.2).le⟩
        change (fam.item k).outerCollar.collarMap qx = _
        rw [← (fam.item k).collarExt_eq qx, show handleToEuc4 qx.1 = _ from hx_eq, hA'_on_C k true pF hpFC]
        rfl
      refine mem_iUnion.mpr ⟨k, ?_⟩
      cases side_p <;> cases side_q
      · exact (hside_ne rfl).elim
      · subst hi_p; subst hj_q; rw [hEq]; exact hpair_sep q p hqK hpK hEq.symm
      · subst hi_p; subst hj_q; exact hpair_sep p q hpK hqK hEq
      · exact (hside_ne rfl).elim
    stationary_sheet := fun k i p hmem hnot_mov => by
      obtain ⟨x, hx_eq⟩ := hmem
      have hcol : (A'.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap := ⟨_, hx_eq⟩
      obtain ⟨side, hidx, hpK⟩ := (hA'_in_collar_iff i p k).mp hcol
      have hside_true : side = true := by
        cases side
        · exfalso
          exact hnot_mov ⟨(hmoving_idx k).symm.trans hidx,
            by change p ∈ movingPatch k; rw [hmp_eq k]; exact ⟨(pol.patch k false).hK_sub_intC hpK,
              by rw [← hmoving_idx k, hidx]; exact ⟨x, hx_eq⟩⟩⟩
        · rfl
      subst hside_true
      refine ⟨x, ?_, hx_eq⟩
      have huC : (p.1 : Euc 2) ∈ (pol.patch k true).C_disc := ((pol.patch k true).hK_eq ▸ hpK).1
      let w : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k true).σ * (pol.c_0 i * (c i * p.2.1 1)))
      have hnw : ‖w‖ ≤ 2 * pol.c_0 i * c i := by
        rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos i) (hc_pos i) (pol.patch k true).hσ p.2.1]
        have hprod : 0 < pol.c_0 i * c i := mul_pos (pol.hc0_pos i) (hc_pos i)
        nlinarith [norm_le_one_of_closedD2 p.2, hprod]
      obtain ⟨hpol_dom, hdist_m⟩ := hpolar_in_dom k true huC (by simpa [hidx] using hnw)
      let qx : outerCollarAnnulus := ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (swarmW04H1_twisted_outer_of_one_lt _ x.2.2).le⟩
      have hfa : (A'.F i).framing p = (fam.item k).collarExt (close2PolarFrame false ((pol.patch k true).γ_disc p.1.1) w) := by
        rw [← hidx]; simpa [w, hidx] using hA'_on_C k true p huC
      have hzeq : handleToEuc4 qx.1 = close2PolarFrame false ((pol.patch k true).γ_disc p.1.1) w :=
        (fam.item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain qx) hpol_dom
          (((fam.item k).collarExt_eq qx).trans (hx_eq.trans hfa))
      exact htw_F x.1 x.2 ⟨(pol.patch k true).γ_disc p.1.1, (pol.patch k true).hγ_sheet p.1.1 huC,
        hzeq.symm ▸ hdist_m.trans_le hm_tw⟩
    stationary_injective := fun k i j p q hmem hnot_i hnot_j hEq => by
      obtain ⟨x, hx_eq⟩ := hmem
      obtain ⟨side_p, hi_p, hpK⟩ := (hA'_in_collar_iff i p k).mp ⟨_, hx_eq⟩
      obtain ⟨side_q, hj_q, hqK⟩ := (hA'_in_collar_iff j q k).mp ⟨_, hx_eq.trans hEq⟩
      have hp_true : side_p = true := by
        cases side_p
        · exact (hnot_i ⟨(hmoving_idx k).symm.trans hi_p,
            by change p ∈ movingPatch k; rw [hmp_eq k]; exact ⟨(pol.patch k false).hK_sub_intC hpK,
              by rw [← hmoving_idx k, hi_p]; exact ⟨x, hx_eq⟩⟩⟩).elim
        · rfl
      have hq_true : side_q = true := by
        cases side_q
        · exact (hnot_j ⟨(hmoving_idx k).symm.trans hj_q,
            by change q ∈ movingPatch k; rw [hmp_eq k]; exact ⟨(pol.patch k false).hK_sub_intC hqK,
              by rw [← hmoving_idx k, hj_q]; exact ⟨x, hx_eq.trans hEq⟩⟩⟩).elim
        · rfl
      subst hp_true; subst hq_true
      have hij : i = j := hi_p.symm.trans hj_q
      subst hij
      have hEq' : (A'.F i).framing p = (A'.F i).framing q := hEq
      exact ⟨rfl, hA'_inj_on_C k true (((pol.patch k true).hK_eq ▸ hpK).1)
        (((pol.patch k true).hK_eq ▸ hqK).1) (by rw [hi_p]; exact hEq')⟩
  }⟩

set_option maxHeartbeats 1600000 in
/-- **UNCONDITIONAL Polar Reframing + Radial Thinning → Pushout Tubes & Twisted Model Match**
for ANY `fam : Close2CollarCornerFamily A`! -/
theorem swarmW04H1_exists_reframedData (fam : Close2CollarCornerFamily A) :
    Nonempty (SwarmW04H1ReframedData fam) := by
  classical
  obtain ⟨pol⟩ := exists_swarmW04H1PolarData fam
  let A_polar := pol.A_polar
  let patch := pol.patch
  let Arcs (i : ι) : Finset (fam.D.κ × Bool) := (swarmW04H1_finite_arcs_on_disc fam i).toFinset
  have hArcs_mem : ∀ i a, a ∈ Arcs i ↔ pairArcIndex A fam.D.pair a = i := fun i a =>
    (swarmW04H1_finite_arcs_on_disc fam i).mem_toFinset
  let K_base (i : ι) : Set (Euc 2) := ⋃ a ∈ Arcs i, (patch a.1 a.2).K_disc
  have hK_base_cpt (i : ι) : IsCompact (K_base i) :=
    (Arcs i).finite_toSet.isCompact_biUnion fun a _ => (patch a.1 a.2).hK_cpt
  have hK_base_closed (i : ι) : IsClosed (K_base i) := (hK_base_cpt i).isClosed
  have hK_base_open (i : ι) : K_base i ⊆ OpenD2 := by
    rintro u hu
    obtain ⟨a, _, haK⟩ := mem_iUnion₂.mp hu
    exact swarmW04H1_stripBox_sub_openD2 fam a.1 a.2
      ((patch a.1 a.2).hC_sub_box (((patch a.1 a.2).hK_eq ▸ haK).1))
  let C_keep (i : ι) : Set ClosedD2 := {u : ClosedD2 | (u : Euc 2) ∉ interior (K_base i)}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have hAtt_cpt : IsCompact (Set.univ : Set attachingRegion) := by
    have hcl : IsClosed {p : StandardHandle | p.1.1 ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  have hColAnn_cpt : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hC_keep_cpt (i : ι) : IsCompact (C_keep i) :=
    (isOpen_interior.preimage continuous_subtype_val).isClosed_compl.isCompact
  have hC_keep_bdy (i : ι) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) : u ∈ C_keep i := fun hmem =>
    (mem_ball_zero_iff.mp (hK_base_open i (interior_subset hmem))).ne hu
  have hC_keep_clean (i : ι) (u : ClosedD2) (hu : u ∈ C_keep i) (j : ι) (w : ClosedD2)
      (hne : (i, u) ≠ (j, w)) : (A_polar.F i).core u ≠ (A_polar.F j).core w := by
    intro hEq
    rw [pol.core_eq i, pol.core_eq j] at hEq
    obtain ⟨k, s, h | h⟩ := fam.D.covers i j u w hne hEq
    · have hi : pairArcIndex A fam.D.pair (k, true) = i :=
        (pairArcIndex_sign_independent A fam.D.pair (k, true) s).symm.trans (congrArg Prod.fst h.1)
      have hu_ep : (u : Euc 2) = (((fam.D.pair k).endpoint true s).2 : Euc 2) :=
        congrArg Subtype.val (congrArg Prod.snd h.1).symm
      have hsub : (patch k true).K_disc ⊆ K_base i := fun x hx =>
        mem_iUnion₂.mpr ⟨(k, true), (hArcs_mem i _).mpr hi, hx⟩
      exact hu (interior_mono hsub (hu_ep ▸ (patch k true).hK_endpoints s))
    · have hi : pairArcIndex A fam.D.pair (k, false) = i :=
        (pairArcIndex_sign_independent A fam.D.pair (k, false) s).symm.trans (congrArg Prod.fst h.2)
      have hu_ep : (u : Euc 2) = (((fam.D.pair k).endpoint false s).2 : Euc 2) :=
        congrArg Subtype.val (congrArg Prod.snd h.2).symm
      have hsub : (patch k false).K_disc ⊆ K_base i := fun x hx =>
        mem_iUnion₂.mpr ⟨(k, false), (hArcs_mem i _).mpr hi, hx⟩
      exact hu (interior_mono hsub (hu_ep ▸ (patch k false).hK_endpoints s))
  -- Build Voronoi open neighborhoods `U_vor i` of `E_vor i := (A_polar.F i).core '' C_keep i ∪ range (P.boundary i).map`
  let E_vor (i : ι) : Set M := ((A_polar.F i).core '' C_keep i) ∪ Set.range (P.boundary i).map
  have hE_vor_sub (i : ι) : E_vor i ⊆ Set.range (A_polar.F i).framing := by
    rintro y (⟨u, _, rfl⟩ | ⟨p, rfl⟩)
    · exact (A_polar.F i).range_core_subset ⟨u, rfl⟩
    · exact ⟨p.1, (A_polar.F i).agrees_boundary p⟩
  have hE_vor_lf : LocallyFinite E_vor :=
    A_polar.FG_lf.subset fun i => (hE_vor_sub i).trans Set.subset_union_left
  have hE_vor_cl (i : ι) : IsClosed (E_vor i) := by
    have hb_cpt : IsCompact (Set.range (P.boundary i).map) := by
      rw [← Set.image_univ]; exact hAtt_cpt.image (P.boundary i).isEmbedding.continuous
    exact ((hC_keep_cpt i).image (A_polar.F i).core.continuous).isClosed.union hb_cpt.isClosed
  have hE_vor_ne (i : ι) : (E_vor i).Nonempty := by
    let x₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hx₀n : ‖x₀‖ = 1 := by simp [x₀, EuclideanSpace.single, PiLp.norm_single]
    let p₀ : attachingRegion :=
      ⟨(⟨x₀, mem_closedBall_zero_iff.mpr hx₀n.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hx₀n⟩
    exact ⟨(P.boundary i).map p₀, Or.inr ⟨p₀, rfl⟩⟩
  have hE_vor_pw : Pairwise (Disjoint on E_vor) := by
    intro i j hij
    change Disjoint (E_vor i) (E_vor j)
    rw [Set.disjoint_left]
    rintro y (⟨u, hu, rfl⟩ | ⟨p, rfl⟩) (⟨w, _, hEq⟩ | ⟨q, hEq⟩)
    · exact hC_keep_clean i u hu j w (fun h => hij (Prod.mk.inj h).1) hEq.symm
    · exact Set.disjoint_left.mp (A_polar.F_disj_bdy_ne i j hij)
        ((A_polar.F i).range_core_subset ⟨u, rfl⟩) ⟨q, hEq⟩
    · exact Set.disjoint_left.mp (A_polar.F_disj_bdy_ne j i hij.symm)
        ((A_polar.F j).range_core_subset ⟨w, rfl⟩) ⟨p, hEq.symm⟩
    · exact Set.disjoint_left.mp (A_polar.F_disj_bdy_ne i j hij)
        ⟨p.1, (A_polar.F i).agrees_boundary p⟩ ⟨q, hEq⟩
  obtain ⟨U_vor, hU_vor_open, hU_vor_sub, hU_vor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
      E_vor hE_vor_lf hE_vor_cl hE_vor_ne hE_vor_pw
  choose δ_tube c_tube hδt_pos hδt_lt4 hct_pos hct_le4 htube_props using fun i =>
    exists_boundary_collar_tube_params_Boost A_polar i (hC_keep_cpt i) (hC_keep_bdy i)
      (hC_keep_clean i) (hU_vor_open i) (hU_vor_sub i)
  -- Closed union `Z_col` of all outer collars and per-disc far-avoidance margin `ε_far i`
  let Z_col : Set M := ⋃ k : fam.D.κ, Set.range (fam.item k).outerCollar.collarMap
  have hZ_col_closed : IsClosed Z_col :=
    fam.outerCollar_lf.isClosed_iUnion fun k =>
      (isCompact_range (fam.item k).outerCollar.isEmbedding.continuous).isClosed
  have hε_far_ex : ∀ i : ι, ∃ ε_far : ℝ, 0 < ε_far ∧ ε_far < 1 / 4 ∧
      ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ (⋃ a ∈ Arcs i, interior (patch a.1 a.2).C_disc) →
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        (‖(euc4ToEuc2Prod z).2‖ < ε_far ∨ (1 - ε_far < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1)) →
        (A_polar.F i).extMap z ∉ Z_col := by
    intro i
    let K_far : Set ClosedD2 := {u : ClosedD2 | (u : Euc 2) ∉ ⋃ a ∈ Arcs i, interior (patch a.1 a.2).C_disc}
    have hK_far_cpt : IsCompact K_far := by
      have hopen : IsOpen (⋃ a ∈ Arcs i, interior (patch a.1 a.2).C_disc) :=
        isOpen_biUnion fun _ _ => isOpen_interior
      exact (hopen.preimage continuous_subtype_val).isClosed_compl.isCompact
    let K_far_4D : Set Euc4 :=
      ((fun u : ClosedD2 => euc2ProdToEuc4 (u.1, (0 : Euc 2))) '' K_far) ∪
      ((fun p : attachingRegion => handleToEuc4 p.1) '' Set.univ)
    have hK4D_cpt : IsCompact K_far_4D :=
      (hK_far_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMk continuous_const))).union
        (hAtt_cpt.image (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
    have hK4D_sub : K_far_4D ⊆ (A_polar.F i).extMap ⁻¹' Z_colᶜ := by
      rintro _ (⟨u, hu, rfl⟩ | ⟨p, _, rfl⟩) hmem
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        have hcore_mem : (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap := by
          rw [← pol.core_eq i]
          change (A_polar.F i).framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
          rw [← (A_polar.F i).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
          exact hk
        obtain ⟨side, hidx, huK⟩ := (swarmW04H1_core_in_collar_iff fam patch i u k).mp hcore_mem
        exact hu (mem_iUnion₂.mpr ⟨(k, side), (hArcs_mem i _).mpr hidx, (patch k side).hK_sub_intC huK⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        have hb : (A_polar.F i).extMap (handleToEuc4 p.1) = (P.boundary i).map p :=
          ((A_polar.F i).extMap_eq p.1).trans ((A_polar.F i).agrees_boundary p)
        rw [hb] at hk
        exact Set.disjoint_left.mp (fam.outerCollar_avoid_bdy k i) hk ⟨p, rfl⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hK4D_cpt.exists_thickening_subset_open
      (hZ_col_closed.isOpen_compl.preimage (A_polar.F i).contMDiff_extMap.continuous) hK4D_sub
    refine ⟨min (1 / 8) ε, lt_min (by norm_num) hε_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun z hu_far hu1 hcase => ?_⟩
    have hmem_th : z ∈ Metric.thickening ε K_far_4D := by
      rcases hcase with hv | ⟨hu_near, hv1⟩
      · rw [Metric.mem_thickening_iff]
        refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
          Or.inl ⟨⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩, hu_far, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, Real.norm_eq_abs]
        have hnorm : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ = ‖(euc4ToEuc2Prod z).2‖ := by
          nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
        rw [hnorm]; exact hv.trans_le (min_le_right _ _)
      · have hnu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by
          have : min (1 / 8) ε ≤ 1 / 8 := min_le_left _ _; linarith
        let u₀ : Euc 2 := (‖(euc4ToEuc2Prod z).1‖)⁻¹ • (euc4ToEuc2Prod z).1
        have hu₀_norm : ‖u₀‖ = 1 := by
          dsimp only [u₀]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu_pos), inv_mul_cancel₀ hnu_pos.ne']
        let p_b : attachingRegion :=
          ⟨(⟨u₀, mem_closedBall_zero_iff.mpr hu₀_norm.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv1⟩),
            mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
        rw [Metric.mem_thickening_iff]
        refine ⟨handleToEuc4 p_b.1, Or.inr ⟨p_b, mem_univ _, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖z - handleToEuc4 p_b.1‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [handleToEuc4, p_b, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, Real.norm_eq_abs]
        have hdiff_u : ‖(euc4ToEuc2Prod z).1 - u₀‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
          have hsub : (euc4ToEuc2Prod z).1 - u₀ = (1 - (‖(euc4ToEuc2Prod z).1‖)⁻¹) • (euc4ToEuc2Prod z).1 := by
            dsimp only [u₀]; rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs]
          have hle : (1 : ℝ) ≤ (‖(euc4ToEuc2Prod z).1‖)⁻¹ := (one_le_inv₀ hnu_pos).mpr hu1
          rw [abs_of_nonpos (by linarith)]
          field_simp [hnu_pos.ne']; ring
        have hnorm : ‖z - handleToEuc4 p_b.1‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
          nlinarith [norm_nonneg (z - handleToEuc4 p_b.1), norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), hdiff_u]
        rw [hnorm]
        have hlt : 1 - ‖(euc4ToEuc2Prod z).1‖ < min (1 / 8) ε := by linarith
        exact hlt.trans_le (min_le_right _ _)
    exact hε_sub hmem_th
  choose ε_far hε_far_pos hε_far_lt4 hε_far_prop using hε_far_ex
  -- Per-disc strip-collar injectivity thickness `ε_inj_C i > 0`
  have hε_injC_ex : ∀ i : ι, ∃ ε_inj : ℝ, 0 < ε_inj ∧
      ∀ a ∈ Arcs i, Set.InjOn (A_polar.F i).extMap
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ (patch a.1 a.2).C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ < ε_inj} := by
    intro i
    have hper : ∀ a : fam.D.κ × Bool, a ∈ Arcs i → ∃ ε > 0,
        Set.InjOn (A_polar.F i).extMap
          {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ (patch a.1 a.2).C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ < ε} := by
      intro a ha
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha
      let K_C : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) '' (patch a.1 a.2).C_disc
      have hKC_cpt : IsCompact K_C :=
        (patch a.1 a.2).hC_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
      have hKC_inj : Set.InjOn (A_polar.F i).extMap K_C := by
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
        have hbox1 := (patch a.1 a.2).hC_sub_box hu₁
        have hbox2 := (patch a.1 a.2).hC_sub_box hu₂
        have hcl : ∀ u ∈ swarmW04H1StripBox fam a.1 a.2, u ∈ swarmW04H1StripDiffeo fam a.1 a.2 ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + fam.D.stripMargin a.1 a.2 / 2 ∧
              |w 1| ≤ fam.D.stripMargin a.1 a.2 / 2} := by
          rintro _ ⟨w, ⟨h0, h1⟩, rfl⟩; exact ⟨w, ⟨h0.le, h1.le⟩, rfl⟩
        have hcore_eq : discCoreMap4D (A.F (pairArcIndex A fam.D.pair a)) u₁ =
            discCoreMap4D (A.F (pairArcIndex A fam.D.pair a)) u₂ := by
          rw [hi_eq, ← pol.discCoreMap_eq i]; exact hEq
        have hu_eq := swarmW04H1_core_injOn_stripClosedBox fam a.1 a.2 (hcl u₁ hbox1) (hcl u₂ hbox2) hcore_eq
        rw [hu_eq]
      have hKC_bij : ∀ z ∈ K_C, Function.Bijective (fderiv ℝ (chartAt Euc4 ((A_polar.F i).extMap z) ∘
          (A_polar.F i).extMap) z) := by
        rintro _ ⟨u, hu, rfl⟩
        have hu_open : u ∈ OpenD2 := swarmW04H1_stripBox_sub_openD2 fam a.1 a.2 ((patch a.1 a.2).hC_sub_box hu)
        let p : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu_open⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact A_polar.F_bij i p
      obtain ⟨ε, hε_pos, hε_inj⟩ :=
        exists_injOn_thickening_of_bijective_fderiv_Boost (A_polar.F i).contMDiff_extMap hKC_cpt hKC_inj hKC_bij
      refine ⟨ε, hε_pos, hε_inj.mono ?_⟩
      rintro z ⟨hz1, hz2⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0), ⟨_, hz1, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, Real.norm_eq_abs]
      nlinarith [norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)), norm_nonneg (euc4ToEuc2Prod z).2]
    by_cases hne : (Arcs i).Nonempty
    · let val : fam.D.κ × Bool → ℝ := fun a =>
        if h : a ∈ Arcs i then Classical.choose (hper a h) else 1
      have hval_pos : ∀ a ∈ Arcs i, 0 < val a := fun a ha => by
        simp only [val, ha, ↓reduceDIte]; exact (Classical.choose_spec (hper a ha)).1
      let m := (Arcs i).inf' hne val
      refine ⟨m, (Finset.lt_inf'_iff hne).mpr hval_pos, fun a ha => ?_⟩
      have hm_le : m ≤ Classical.choose (hper a ha) := by
        have h1 := Finset.inf'_le val ha; simp only [val, ha, ↓reduceDIte] at h1; exact h1
      exact (Classical.choose_spec (hper a ha)).2.mono (by rintro z ⟨hz1, hz2⟩; exact ⟨hz1, hz2.trans_le hm_le⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun a ha => by rw [hne] at ha; exact (Finset.notMem_empty a ha).elim⟩
  choose ε_inj_C hε_injC_pos hε_injC_prop using hε_injC_ex
  -- Uniform Close2_03A margins
  obtain ⟨δ_tw, hδ_tw_pos, htw_F, htw_G⟩ := close2_exists_twisted_pullback_margin
  obtain ⟨δ_in, hδ_in_pos, hin_margin⟩ := close2_exists_inner_half_margin
  obtain ⟨U_dp, δ_sep, _, hδ_sep_pos, hUdp_sub, hsep_margin⟩ := close2_exists_doublePoint_separation_margin
  -- Per-disc radial thinning parameters `δ_bdy i` and `c i`
  let δ_bdy (i : ι) : ℝ := min (δ_tube i) (min (pol.δ_0 i) (ε_far i / 2))
  have hδ_pos (i : ι) : 0 < δ_bdy i :=
    lt_min (hδt_pos i) (lt_min (pol.hδ0_pos i) (half_pos (hε_far_pos i)))
  have hδ_lt4 (i : ι) : δ_bdy i < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (hδt_lt4 i)
  have hδ_le_tube (i : ι) : δ_bdy i ≤ δ_tube i := min_le_left _ _
  have hδ_le_0 (i : ι) : δ_bdy i ≤ pol.δ_0 i := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_far (i : ι) : δ_bdy i ≤ ε_far i / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let m_col : ℝ := min (1 / 8) (min δ_tw (min δ_in (δ_sep / 4)))
  have hm_col_pos : 0 < m_col :=
    lt_min (by norm_num) (lt_min hδ_tw_pos (lt_min hδ_in_pos (by positivity)))
  let c (i : ι) : ℝ := min (c_tube i) (min (ε_far i / 5) (min (ε_inj_C i / 2)
    (min (1 / (200000 * pol.c_0 i)) (m_col / (400 * pol.c_0 i)))))
  have hc_pos (i : ι) : 0 < c i :=
    lt_min (hct_pos i) (lt_min (div_pos (hε_far_pos i) (by norm_num)) (lt_min (half_pos (hε_injC_pos i))
      (lt_min (div_pos zero_lt_one (mul_pos (by norm_num) (pol.hc0_pos i)))
        (div_pos hm_col_pos (mul_pos (by norm_num) (pol.hc0_pos i))))))
  have hc_le_tube (i : ι) : c i ≤ c_tube i := min_le_left _ _
  have hc_le4 (i : ι) : c i ≤ 1 / 4 := (hc_le_tube i).trans (hct_le4 i)
  have hc_lt1 (i : ι) : c i < 1 := lt_of_le_of_lt (hc_le4 i) (by norm_num)
  have hc_far (i : ι) : 2 * c i < ε_far i := by
    have h1 : c i ≤ ε_far i / 5 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hε_far_pos i]
  have hc_inj (i : ι) : c i < ε_inj_C i := by
    have h1 : c i ≤ ε_inj_C i / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [hε_injC_pos i]
  have hc_box (i : ι) : 2 * pol.c_0 i * c i < 1 / 60000 := by
    have h1 : c i ≤ 1 / (200000 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : pol.c_0 i * c i ≤ 1 / 200000 := by
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 200000) (pol.hc0_pos i))).mp h1
      linarith
    linarith
  have hc_170 (i : ι) : 170 * (2 * pol.c_0 i * c i) < m_col := by
    have h1 : c i ≤ m_col / (400 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : pol.c_0 i * c i ≤ m_col / 400 := by
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 400) (pol.hc0_pos i))).mp h1
      linarith
    linarith [hm_col_pos]
  -- Step 2: Pure radial thinning of `A_polar` into `A'`
  let ρ (i : ι) : Euc 2 → ℝ := boostRadialThinProfile (c i) (δ_bdy i)
  have hρ_cd (i : ι) : ContDiff ℝ ∞ (ρ i) :=
    contDiff_boostRadialThinProfile (hδ_pos i) ((hδ_lt4 i).trans (by norm_num))
  have hρ_pos (i : ι) (u : Euc 2) : 0 < ρ i u :=
    (hc_pos i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc_lt1 i).le u).1
  have hρ_le1 (i : ι) (u : Euc 2) : ρ i u ≤ 1 :=
    (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc_lt1 i).le u).2
  let Ψ_thin (i : ι) : Euc4 → Euc4 := normalThinMap4D (ρ i)
  have hΨ_thin_cd (i : ι) : ContDiff ℝ ∞ (Ψ_thin i) := contDiff_normalThinMap4D (hρ_cd i)
  have hΨ_thin_core (i : ι) (u : Euc 2) : Ψ_thin i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    simp [Ψ_thin, normalThinMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΨ_thin_bdy (i : ι) (p : attachingRegion) : Ψ_thin i (handleToEuc4 p.1) = handleToEuc4 p.1 := by
    have h1 : ρ i p.1.1 = 1 := boostRadialThinProfile_eq_one (hδ_pos i) (mem_sphere_zero_iff_norm.mp p.2).ge
    unfold Ψ_thin normalThinMap4D handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [h1, one_smul]
  let A' := A_polar.reframeFramings Ψ_thin hΨ_thin_cd hΨ_thin_core hΨ_thin_bdy
    (fun i => normalThinMap4D_maps_handle (hρ_pos i) (hρ_le1 i))
    (fun i p => bijective_fderiv_normalThinMap4D (hρ_cd i) (hρ_pos i) (handleToEuc4 p))
  have hA'_core_eq : ∀ i, (A'.F i).core = (A.F i).core := fun i =>
    (ContinuousMap.ext fun u => reframeCInfFramedDisc_core (A_polar.F i) (A_polar.F_bij i) (Ψ_thin i)
      (hΨ_thin_cd i) (hΨ_thin_bdy i) (normalThinMap4D_maps_handle (hρ_pos i) (hρ_le1 i))
      (fun p => bijective_fderiv_normalThinMap4D (hρ_cd i) (hρ_pos i) (handleToEuc4 p))
      (hΨ_thin_core i) u).trans (pol.core_eq i)
  have hA'_disc_eq : ∀ i, discCoreMap4D (A'.F i) = discCoreMap4D (A.F i) := fun i =>
    (reframeCInfFramedDisc_discCoreMap4D (A_polar.F i) (A_polar.F_bij i) (Ψ_thin i)
      (hΨ_thin_cd i) (hΨ_thin_bdy i) (normalThinMap4D_maps_handle (hρ_pos i) (hρ_le1 i))
      (fun p => bijective_fderiv_normalThinMap4D (hρ_cd i) (hρ_pos i) (handleToEuc4 p))
      (hΨ_thin_core i)).trans (pol.discCoreMap_eq i)
  have hA'_framing_eq : ∀ i (p : StandardHandle),
      (A'.F i).framing p = (A_polar.F i).extMap (euc2ProdToEuc4 (p.1.1, ρ i p.1.1 • p.2.1)) := fun i p => by
    change (A_polar.F i).extMap (Ψ_thin i (handleToEuc4 p)) = _
    simp [Ψ_thin, normalThinMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hA'_on_C : ∀ (k : fam.D.κ) (side : Bool) (p : StandardHandle),
      (p.1 : Euc 2) ∈ (patch k side).C_disc →
      let i := pairArcIndex A fam.D.pair (k, side)
      (A'.F i).framing p = (fam.item k).collarExt (close2PolarFrame (!side) ((patch k side).γ_disc p.1.1)
        (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))) := by
    intro k side p hp
    dsimp only
    set i := pairArcIndex A fam.D.pair (k, side)
    have hu_cb : ‖(p.1 : Euc 2)‖ ≤ 1 - 2 * pol.δ_0 i := mem_closedBall_zero_iff.mp (pol.hC_inside k side hp)
    have hρ_c : ρ i p.1.1 = c i := boostRadialThinProfile_eq_c (hδ_pos i) (by linarith [hδ_le_0 i, pol.hδ0_pos i])
    rw [hA'_framing_eq i p, hρ_c]
    have hv_le : ‖c i • (p.2 : Euc 2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      nlinarith [hc_lt1 i, hc_pos i, norm_nonneg (p.2 : Euc 2), norm_le_one_of_closedD2 p.2]
    simpa [PiLp.smul_apply] using pol.extMap_on_C k side p.1.1 (c i • p.2.1) hp hv_le
  have hA'_inj_on_C : ∀ (k : fam.D.κ) (side : Bool),
      Set.InjOn (A'.F (pairArcIndex A fam.D.pair (k, side))).framing
        {p : StandardHandle | (p.1 : Euc 2) ∈ (patch k side).C_disc} := by
    intro k side p₁ hp₁ p₂ hp₂ hEq
    set i := pairArcIndex A fam.D.pair (k, side)
    have hρ1 : ρ i p₁.1.1 = c i := boostRadialThinProfile_eq_c (hδ_pos i)
      (by linarith [mem_closedBall_zero_iff.mp (pol.hC_inside k side hp₁), hδ_le_0 i, pol.hδ0_pos i])
    have hρ2 : ρ i p₂.1.1 = c i := boostRadialThinProfile_eq_c (hδ_pos i)
      (by linarith [mem_closedBall_zero_iff.mp (pol.hC_inside k side hp₂), hδ_le_0 i, pol.hδ0_pos i])
    rw [hA'_framing_eq i p₁, hA'_framing_eq i p₂, hρ1, hρ2] at hEq
    have hlt1 : ‖c i • (p₁.2 : Euc 2)‖ < ε_inj_C i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      nlinarith [hc_inj i, hc_pos i, norm_nonneg (p₁.2 : Euc 2), norm_le_one_of_closedD2 p₁.2]
    have hlt2 : ‖c i • (p₂.2 : Euc 2)‖ < ε_inj_C i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      nlinarith [hc_inj i, hc_pos i, norm_nonneg (p₂.2 : Euc 2), norm_le_one_of_closedD2 p₂.2]
    have hz := hε_injC_prop i (k, side) ((hArcs_mem i _).mpr rfl)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hp₁ hlt1)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hp₂ hlt2) hEq
    have hz1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hz
    have hz2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hz
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hz1 hz2
    exact Prod.ext (Subtype.ext hz1) (Subtype.ext (smul_right_injective (Euc 2) (hc_pos i).ne' hz2))
  -- Polar displacement stays inside `close2CollarDomain` whenever `‖w‖ < 2 * c_0 i * c i`
  have hpolar_in_dom : ∀ (k : fam.D.κ) (side : Bool) {u : Euc 2} (hu : u ∈ (patch k side).C_disc)
      {w : Euc 2} (hw : ‖w‖ ≤ 2 * pol.c_0 (pairArcIndex A fam.D.pair (k, side)) *
        c (pairArcIndex A fam.D.pair (k, side))),
      close2PolarFrame (!side) ((patch k side).γ_disc u) w ∈ close2CollarDomain ∧
      dist (close2PolarFrame (!side) ((patch k side).γ_disc u) w) ((patch k side).γ_disc u) < m_col := by
    intro k side u hu w hw
    set i := pairArcIndex A fam.D.pair (k, side)
    obtain ⟨hdom, hlo, hhi1, hhi2⟩ := (patch k side).hγ_dom u hu
    have hdist : dist (close2PolarFrame (!side) ((patch k side).γ_disc u) w) ((patch k side).γ_disc u) < m_col :=
      (dist_close2PolarFrame_le (!side) hdom w).trans_lt
        ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_lt (hc_170 i))
    have hlt8 : dist (close2PolarFrame (!side) ((patch k side).γ_disc u) w) ((patch k side).γ_disc u) < 1 / 8 :=
      hdist.trans_le (min_le_left _ _)
    set x := (patch k side).γ_disc u
    set y := close2PolarFrame (!side) x w
    have hdu : ‖(euc4ToEuc2Prod y).1 - (euc4ToEuc2Prod x).1‖ ≤ dist y x := by
      rw [dist_eq_norm]; exact swarmW04H1_norm_fst_sub_le y x
    have hdv : ‖(euc4ToEuc2Prod y).2 - (euc4ToEuc2Prod x).2‖ ≤ dist y x := by
      rw [dist_eq_norm]; exact swarmW04H1_norm_snd_sub_le y x
    have hu_lo : 3 / 16 < ‖(euc4ToEuc2Prod y).1‖ := by
      have htri : ‖(euc4ToEuc2Prod x).1‖ ≤ ‖(euc4ToEuc2Prod y).1‖ + ‖(euc4ToEuc2Prod y).1 - (euc4ToEuc2Prod x).1‖ := by
        simpa [norm_sub_rev] using norm_add_le (euc4ToEuc2Prod y).1 ((euc4ToEuc2Prod x).1 - (euc4ToEuc2Prod y).1)
      linarith
    have hu_hi : ‖(euc4ToEuc2Prod y).1‖ < 5 / 4 := by
      have htri : ‖(euc4ToEuc2Prod y).1‖ ≤ ‖(euc4ToEuc2Prod x).1‖ + ‖(euc4ToEuc2Prod y).1 - (euc4ToEuc2Prod x).1‖ := by
        simpa using norm_add_le (euc4ToEuc2Prod x).1 ((euc4ToEuc2Prod y).1 - (euc4ToEuc2Prod x).1)
      linarith
    have hv_hi : ‖(euc4ToEuc2Prod y).2‖ < 5 / 4 := by
      have htri : ‖(euc4ToEuc2Prod y).2‖ ≤ ‖(euc4ToEuc2Prod x).2‖ + ‖(euc4ToEuc2Prod y).2 - (euc4ToEuc2Prod x).2‖ := by
        simpa using norm_add_le (euc4ToEuc2Prod x).2 ((euc4ToEuc2Prod y).2 - (euc4ToEuc2Prod x).2)
      linarith
    exact ⟨⟨hu_lo, hu_hi, hv_hi⟩, hdist⟩
  -- Key avoidance on ALL extended tube points over `ClosedD2 \ K_base i` (including `v = 0` and `‖u‖ = 1`!)
  have hExt_avoid_col : ∀ i (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_base i →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      (A_polar.F i).extMap z ∉ Z_col := by
    intro i z huK hu1 hv_tb hv1
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    by_cases hC : u ∈ ⋃ a ∈ Arcs i, interior (patch a.1 a.2).C_disc
    · obtain ⟨a, ha_in, ha_int⟩ := mem_iUnion₂.mp hC
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have huC : u ∈ (patch a.1 a.2).C_disc := interior_subset ha_int
      have hu_notK : u ∉ (patch a.1 a.2).K_disc := fun h => huK (mem_iUnion₂.mpr ⟨a, ha_in, h⟩)
      have hu_cb : ‖u‖ ≤ 1 - 2 * pol.δ_0 i := by
        rw [← hi_eq]; exact mem_closedBall_zero_iff.mp (pol.hC_inside a.1 a.2 huC)
      have htb_eq : boostTubeRadius (c i) (δ_bdy i) u = 2 * c i :=
        boostTubeRadius_eq_two_c (hc_le4 i) (hδ_pos i) (by linarith [hδ_le_0 i, pol.hδ0_pos i])
      have hv_2c : ‖v‖ ≤ 2 * c i := htb_eq ▸ hv_tb
      let w : Euc 2 := mkEuc2 (pol.c_0 i * v 0) ((patch a.1 a.2).σ * (pol.c_0 i * v 1))
      have hnw : ‖w‖ = pol.c_0 i * ‖v‖ :=
        swarmW04H1_norm_mkEuc2_scaled (pol.hc0_pos i) (patch a.1 a.2).hσ v
      have hnw_le : ‖w‖ ≤ 2 * pol.c_0 i * c i := by rw [hnw]; nlinarith [pol.hc0_pos i]
      have hext_eq : (A_polar.F i).extMap z =
          (fam.item a.1).collarExt (close2PolarFrame (!a.2) ((patch a.1 a.2).γ_disc u) w) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, ← hi_eq]
        simpa [u, v, w, hi_eq] using pol.extMap_on_C a.1 a.2 u v huC hv1
      have hpol_dom := (hpolar_in_dom a.1 a.2 huC (by simpa [hi_eq] using hnw_le)).1
      intro hmem
      obtain ⟨l, p, hp⟩ := mem_iUnion.mp hmem
      have hl_eq : l = a.1 := by
        by_contra hne
        have hm1 : (A_polar.F i).extMap z ∈ fam.N a.1 := by
          rw [hext_eq]; exact interior_subset ((fam.item a.1).collarExt_sub_N ⟨_, hpol_dom, rfl⟩)
        have hm2 : (A_polar.F i).extMap z ∈ fam.N l := by
          rw [← hp, ← (fam.item l).collarExt_eq p]
          exact interior_subset ((fam.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
        exact Set.disjoint_left.mp (fam.N_pw hne) hm2 hm1
      subst hl_eq
      rw [hext_eq, ← (fam.item a.1).collarExt_eq p] at hp
      have hzeq : handleToEuc4 p.1 = close2PolarFrame (!a.2) ((patch a.1 a.2).γ_disc u) w :=
        (fam.item a.1).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p) hpol_dom hp
      have hbox_pol : close2PolarFrame (!a.2) ((patch a.1 a.2).γ_disc u) w ∈ close2OuterCollarBox :=
        hzeq ▸ handleToEuc4_mem_close2OuterCollarBox p
      have hbox_γ : (patch a.1 a.2).γ_disc u ∈ close2OuterCollarBox :=
        (close2PolarFrame_mem_outerCollarBox_iff (!a.2) ((patch a.1 a.2).hγ_dom u huC).2.1
          (hnw_le.trans_lt (hc_box i))).mp hbox_pol
      exact hu_notK ((patch a.1 a.2).hK_eq ▸ ⟨huC, hbox_γ⟩)
    · refine hε_far_prop i z hC hu1 ?_
      by_cases hnear : 1 - δ_bdy i < ‖u‖
      · exact Or.inr ⟨by linarith [hδ_le_far i, hε_far_pos i], hv1⟩
      · push Not at hnear
        have htb_eq : boostTubeRadius (c i) (δ_bdy i) u = 2 * c i :=
          boostTubeRadius_eq_two_c (hc_le4 i) (hδ_pos i) hnear
        exact Or.inl (lt_of_le_of_lt (htb_eq ▸ hv_tb) (hc_far i))
  -- Master equivalence for `(A'.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap`!
  have hA'_in_collar_iff : ∀ i (p : StandardHandle) (k : fam.D.κ),
      (A'.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap ↔
        ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧ (p.1 : Euc 2) ∈ (patch k side).K_disc := by
    intro i p k
    constructor
    · intro hmem
      have huK : (p.1 : Euc 2) ∈ K_base i := by
        by_contra hnot
        have hv_le1 : ‖ρ i p.1.1 • (p.2 : Euc 2)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos i p.1.1)]
          nlinarith [hρ_pos i p.1.1, hρ_le1 i p.1.1, norm_nonneg (p.2 : Euc 2), norm_le_one_of_closedD2 p.2]
        have hv_tb : ‖ρ i p.1.1 • (p.2 : Euc 2)‖ ≤ boostTubeRadius (c i) (δ_bdy i) p.1.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos i p.1.1)]
          have h1 : ρ i p.1.1 * ‖(p.2 : Euc 2)‖ ≤ ρ i p.1.1 := by
            nlinarith [hρ_pos i p.1.1, norm_le_one_of_closedD2 p.2]
          by_cases hu1 : ‖(p.1 : Euc 2)‖ < 1
          · exact h1.trans (boostTubeRadius_gt_profile (hc_pos i) (hc_lt1 i) (hδ_pos i) hu1).le
          · have hge1 : 1 ≤ ‖(p.1 : Euc 2)‖ := le_of_not_gt hu1
            have hρ1 : ρ i p.1.1 = 1 := boostRadialThinProfile_eq_one (hδ_pos i) hge1
            have htb1 : boostTubeRadius (c i) (δ_bdy i) p.1.1 = 1 := by
              unfold boostTubeRadius; rw [show boostRadialThinProfile (c i) (δ_bdy i) p.1.1 = 1 from hρ1]; norm_num
            rw [htb1]; exact h1.trans hρ1.le
        have havoid := hExt_avoid_col i (euc2ProdToEuc4 (p.1.1, ρ i p.1.1 • p.2.1))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hnot)
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using norm_le_one_of_closedD2 p.1)
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_tb)
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv_le1)
        exact havoid (hA'_framing_eq i p ▸ mem_iUnion.mpr ⟨k, hmem⟩)
      obtain ⟨a, ha_in, haK⟩ := mem_iUnion₂.mp huK
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have huC : (p.1 : Euc 2) ∈ (patch a.1 a.2).C_disc := ((patch a.1 a.2).hK_eq ▸ haK).1
      let w : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((patch a.1 a.2).σ * (pol.c_0 i * (c i * p.2.1 1)))
      have hnw : ‖w‖ ≤ 2 * pol.c_0 i * c i := by
        rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos i) (hc_pos i) (patch a.1 a.2).hσ p.2.1]
        have hprod : 0 < pol.c_0 i * c i := mul_pos (pol.hc0_pos i) (hc_pos i)
        nlinarith [norm_le_one_of_closedD2 p.2, hprod]
      have hpol_dom := (hpolar_in_dom a.1 a.2 huC (by simpa [hi_eq] using hnw)).1
      have hfa_eq : (A'.F i).framing p = (fam.item a.1).collarExt (close2PolarFrame (!a.2) ((patch a.1 a.2).γ_disc p.1.1) w) := by
        rw [← hi_eq]; simpa [w, hi_eq] using hA'_on_C a.1 a.2 p huC
      have ha_k : a.1 = k := by
        by_contra hne
        have hm1 : (A'.F i).framing p ∈ fam.N a.1 := by
          rw [hfa_eq]; exact interior_subset ((fam.item a.1).collarExt_sub_N ⟨_, hpol_dom, rfl⟩)
        obtain ⟨q, hq⟩ := hmem
        have hm2 : (A'.F i).framing p ∈ fam.N k := by
          rw [← hq, ← (fam.item k).collarExt_eq q]
          exact interior_subset ((fam.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
        exact Set.disjoint_left.mp (fam.N_pw hne) hm1 hm2
      exact ⟨a.2, ha_k ▸ hi_eq, ha_k ▸ haK⟩
    · rintro ⟨side, rfl, huK⟩
      set i := pairArcIndex A fam.D.pair (k, side)
      have huC : (p.1 : Euc 2) ∈ (patch k side).C_disc := ((patch k side).hK_eq ▸ huK).1
      have hbox_γ : (patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox := ((patch k side).hK_eq ▸ huK).2
      let w : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
      have hnw : ‖w‖ ≤ 2 * pol.c_0 i * c i := by
        rw [swarmW04H1_norm_mkEuc2_scaled2 (pol.hc0_pos i) (hc_pos i) (patch k side).hσ p.2.1]
        have hprod : 0 < pol.c_0 i * c i := mul_pos (pol.hc0_pos i) (hc_pos i)
        nlinarith [norm_le_one_of_closedD2 p.2, hprod]
      have hbox_pol : close2PolarFrame (!side) ((patch k side).γ_disc p.1.1) w ∈ close2OuterCollarBox :=
        (close2PolarFrame_mem_outerCollarBox_iff (!side) ((patch k side).hγ_dom p.1.1 huC).2.1
          (hnw.trans_lt (hc_box i))).mpr hbox_γ
      obtain ⟨q, hq⟩ := (mem_close2OuterCollarBox_iff _).mp hbox_pol
      refine ⟨q, ?_⟩
      rw [← (fam.item k).collarExt_eq q, hq]
      exact (hA'_on_C k side p huC).symm
  -- Moving disc & open moving patch
  let movingDisc : fam.D.κ → ι := fun k => (fam.D.pair k).secondDisc
  have hmoving_idx : ∀ k, pairArcIndex A fam.D.pair (k, false) = movingDisc k := fun k => rfl
  let movingPatch : fam.D.κ → Set StandardHandle := fun k =>
    {p : StandardHandle | (p.1 : Euc 2) ∈ interior (patch k false).C_disc} ∩
      (A'.F (movingDisc k)).framing ⁻¹' Set.range (swarmW04H1TwistedChart fam k)
  have hmp_open : ∀ k, IsOpen (movingPatch k) := fun k =>
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_fst)).inter
      ((swarmW04H1_isOpen_range_twistedChart fam k).preimage (A'.F (movingDisc k)).framing.continuous)
  have hmp_inj : ∀ k, Set.InjOn (A'.F (movingDisc k)).framing (movingPatch k) := fun k =>
    (hA'_inj_on_C k false).mono fun p hp => show (p.1 : Euc 2) ∈ (patch k false).C_disc from interior_subset hp.1
  have hΩ_sub_tube : ∀ i, {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ K_base i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      {z : Euc4 | (∃ u ∈ C_keep i, u.1 = (euc4ToEuc2Prod z).1) ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_tube i) (euc4ToEuc2Prod z).1} := by
    intro i z ⟨⟨hu_op, hu_nK⟩, hv_tb⟩
    have hu1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := mem_ball_zero_iff.mp hu_op
    refine ⟨⟨⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1.le⟩,
        fun hmem => hu_nK (interior_subset hmem), rfl⟩, hu1,
      hv_tb.trans_le (swarmW04H1_boostTubeRadius_mono_delta (hc_lt1 i).le (hδ_pos i) (hδ_le_tube i) hu1)⟩
  -- Assemble `SwarmW04H1ReframedData`!
  refine ⟨{
    A' := A'
    core_eq := hA'_core_eq
    discCoreMap_eq := hA'_disc_eq
    G_eq := pol.G_eq
    movingDisc := movingDisc
    movingDisc_eq := fun _ => rfl
    movingPatch := movingPatch
    movingPatch_open := hmp_open
    moving_inj := hmp_inj
    pushout_and_charts := fun Wd hsmall hlf hbij hdo hdf =>
      swarmW04H1_verify_pushout_and_charts fam pol A' hA'_core_eq hA'_disc_eq
        K_base hK_base_closed U_vor hU_vor_pw c δ_bdy hc_pos hc_lt1 hδ_pos hδ_lt4
        htw_F htw_G hin_margin hUdp_sub hsep_margin hδ_sep_pos
        ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        hA'_framing_eq hA'_on_C hA'_inj_on_C hpolar_in_dom hExt_avoid_col hA'_in_collar_iff
        (fun i p hp => by
          obtain ⟨a, ha_in, haK⟩ := mem_iUnion₂.mp hp
          exact mem_iUnion.mpr ⟨a.1, (hA'_in_collar_iff i p a.1).mpr ⟨a.2, (hArcs_mem i a).mp ha_in, haK⟩⟩)
        (fun i => (htube_props i (hc_pos i) (hc_le_tube i)).1.mono (hΩ_sub_tube i))
        (fun i => (Set.image_mono (hΩ_sub_tube i)).trans (htube_props i (hc_pos i) (hc_le_tube i)).2.1)
        (fun i => (Set.image_mono (hΩ_sub_tube i)).trans (htube_props i (hc_pos i) (hc_le_tube i)).2.2.1)
        (fun i z hu hv => (htube_props i (hc_pos i) (hc_le_tube i)).2.2.2 z (hΩ_sub_tube i ⟨hu, hv⟩))
        movingDisc hmoving_idx movingPatch hmp_open hmp_inj (fun _ => rfl)
        Wd hsmall hlf hbij hdo hdf
  }⟩

end GlobalPolarThinning

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H1BuildStage3
#print axioms Poincare4DModern.Core.swarmW04H1_exists_reframedData



