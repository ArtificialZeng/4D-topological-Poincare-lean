import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01B_Psi2AndCollarEmbed4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostFramingThinning4D
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 03A: Exact Polar Normal Frames, Local-to-Global Normal Reframing & Twisted-Model Margins

Provides the pure Euclidean (`Euc4`) infrastructure needed to discharge BOTH `Stage3FramingPushoutTubes`
and `OuterCollarMatchesTwistedModel` unconditionally on the smooth twisted outer collars from `Close2_02`:

1. **Exact sheet descriptions** `close2SheetF`, `close2SheetG` in `close2CollarDomain`, and their exact
   flat-line form on `159/160 ≤ ‖u‖`:
   - `close2SheetF`: `v 0 = 0 ∧ u 1 = -1 / 20` (with `4 / 5 ≤ |u 0|`),
   - `close2SheetG`: `v 1 = 0 ∧ u 1 = -3 / 20` (with `4 / 5 ≤ |u 0|`).
2. **Sherman–Morrison normal vector** `close2InvRadUE1 u` satisfying
   `(fderiv ℝ close2RadU u) (close2InvRadUE1 u) = mkEuc2 0 10` everywhere on `Euc 2` and
   `close2InvRadUE1 u = mkEuc2 0 1` on `159/160 ≤ ‖u‖`.
3. **Exact norm-preserving polar normal frames** `close2PolarFrame (isG : Bool) x w`:
   - globally `C^∞`, `close2PolarFrame isG x 0 = x`,
   - exact box invariance `close2PolarFrame isG x w ∈ close2OuterCollarBox ↔ x ∈ close2OuterCollarBox`
     whenever `1/2 < ‖u‖` and `‖w‖ < 1/60000`,
   - bijective `4D` differential at `(q, 0)` along any smooth regular parametrization `γ` of
     `close2SheetF` or `close2SheetG`.
4. **General `GL⁺(2, ℝ)` + linear-to-nonlinear normal-bundle patch reframing**
   `close2_exists_local_normal_patch_reframe`: produces a single `c`-independent global `C^∞` map
   `G : Euc4 → Euc4` equal to `id` on `Euc 2 × {0}` and outside `V × Euc 2`, agreeing with
   `F_loc(u, (v₀, σ * v₁))` on `C × ball 0 r₀`, injective and with bijective `fderiv` on
   `Euc 2 × ball 0 (3 * c₀)` — so `z ↦ G (u, c • v)` works simultaneously for ALL `0 < c ≤ c₀`!
5. **Uniform twisted-model & separation margins** (`close2_twisted_pullback_margins`,
   `close2_sheets_inner_half_margin`, `close2_sheets_disjoint_outside_dp`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Exact Collar Box, Sheets `close2SheetF` / `close2SheetG`, and Outer Flat Lines -/

section SheetsAndOuterLines

/-- Closed outer-collar handle box `{1/4 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` in `Euc4`. -/
def close2OuterCollarBox : Set Euc4 :=
  {z : Euc4 | 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

lemma handleToEuc4_mem_close2OuterCollarBox (p : outerCollarAnnulus) :
    handleToEuc4 p.1 ∈ close2OuterCollarBox := by
  refine ⟨?_, ?_, ?_⟩
  · rw [euc4ToEuc2Prod_handleToEuc4]; exact p.2
  · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1
  · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2

lemma mem_close2OuterCollarBox_iff (z : Euc4) :
    z ∈ close2OuterCollarBox ↔ ∃ p : outerCollarAnnulus, handleToEuc4 p.1 = z := by
  constructor
  · rintro ⟨hlo, hhi, hv⟩
    refine ⟨⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hhi⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), hlo⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  · rintro ⟨p, rfl⟩
    exact handleToEuc4_mem_close2OuterCollarBox p

/-- Exact preimage of `Set.range parabSheetF` under `close2CollarEmbed r_e` (independent of `r_e`!). -/
def close2SheetF : Set Euc4 :=
  {x : Euc4 | (euc4ToEuc2Prod x).2 0 = 0 ∧ close2ToStraightW x 2 = -1 / 2}

/-- Exact preimage of `Set.range parabSheetG` under `close2CollarEmbed r_e` (independent of `r_e`!). -/
def close2SheetG : Set Euc4 :=
  {x : Euc4 | (euc4ToEuc2Prod x).2 1 = 0 ∧ close2ToStraightW x 2 = close2G0 (close2ToStraightW x 1)}

lemma close2CollarEmbed_mem_parabSheetF_iff_sheetF {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (x : Euc4) :
    close2CollarEmbed r_e x ∈ Set.range parabSheetF ↔ x ∈ close2SheetF :=
  close2CollarEmbed_mem_parabSheetF_iff hr hr4 x

lemma close2CollarEmbed_mem_parabSheetG_iff_sheetG {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (x : Euc4) :
    close2CollarEmbed r_e x ∈ Set.range parabSheetG ↔ x ∈ close2SheetG :=
  close2CollarEmbed_mem_parabSheetG_iff hr hr4 x

lemma isClosed_close2SheetF : IsClosed close2SheetF := by
  have h1 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_snd.comp continuous_euc4ToEuc2Prod)
  have h2 : Continuous (fun x : Euc4 => close2ToStraightW x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp contDiff_close2ToStraightW.continuous
  exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)

lemma isClosed_close2SheetG : IsClosed close2SheetG := by
  have h1 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_snd.comp continuous_euc4ToEuc2Prod)
  have h2 : Continuous (fun x : Euc4 => close2ToStraightW x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp contDiff_close2ToStraightW.continuous
  have h3 : Continuous (fun x : Euc4 => close2G0 (close2ToStraightW x 1)) :=
    contDiff_close2G0.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp contDiff_close2ToStraightW.continuous)
  exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 h3)

lemma close2RadUB_lt_sq : close2RadUB < (159 / 160 : ℝ) ^ 2 := by
  unfold close2RadUB; norm_num

lemma close2RadU_eq_ten_of_ge {u : Euc 2} (hu : 159 / 160 ≤ ‖u‖) :
    close2RadU u = (10 : ℝ) • u := by
  unfold close2RadU
  have hsq : close2RadUB ≤ ‖u‖ ^ 2 := by
    have hlt := close2RadUB_lt_sq
    nlinarith only [hu, hlt, norm_nonneg u]
  rw [close2RadUFactor_eq_ten hsq]

lemma close2ToStraightW_eq_linear_of_u_ge {x : Euc4} (hu : 159 / 160 ≤ ‖(euc4ToEuc2Prod x).1‖) :
    close2ToStraightW x 1 = 10 * (euc4ToEuc2Prod x).1 0 ∧
    close2ToStraightW x 2 = 10 * (euc4ToEuc2Prod x).1 1 := by
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  have hru : close2RadU u = (10 : ℝ) • u := close2RadU_eq_ten_of_ge hu
  have hnorm_sq : (9 : ℝ) ^ 2 ≤ (close2RadU u 0) ^ 2 + (close2RadU u 1) ^ 2 := by
    have hsq : (close2RadU u 0) ^ 2 + (close2RadU u 1) ^ 2 = ‖close2RadU u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, hru, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    nlinarith only [hu, norm_nonneg u]
  have hst : close2ToStraightW x =
      mkEuc4 (close2RadV close2EtaH v 0) (close2RadU u 0) (close2RadU u 1) (close2RadV close2EtaH v 1) := by
    unfold close2ToStraightW
    exact close2Straighten_eq_self_of_norm_ge (by simpa using hnorm_sq)
  rw [hst, hru]
  exact ⟨rfl, rfl⟩

lemma close2SheetF_eq_of_u_ge {x : Euc4} (hu : 159 / 160 ≤ ‖(euc4ToEuc2Prod x).1‖) :
    x ∈ close2SheetF ↔ (euc4ToEuc2Prod x).2 0 = 0 ∧ (euc4ToEuc2Prod x).1 1 = -1 / 20 := by
  obtain ⟨_, hw2⟩ := close2ToStraightW_eq_linear_of_u_ge hu
  unfold close2SheetF
  simp only [mem_ofPred_eq, hw2]
  constructor
  · rintro ⟨hv0, h1⟩; exact ⟨hv0, by linarith only [h1]⟩
  · rintro ⟨hv0, h1⟩; exact ⟨hv0, by linarith only [h1]⟩

lemma close2SheetF_u0_ge_of_u_ge {x : Euc4} (hx : x ∈ close2SheetF)
    (hu : 159 / 160 ≤ ‖(euc4ToEuc2Prod x).1‖) :
    4 / 5 ≤ |(euc4ToEuc2Prod x).1 0| := by
  have hu1 : (euc4ToEuc2Prod x).1 1 = -1 / 20 := ((close2SheetF_eq_of_u_ge hu).mp hx).2
  have hsq : (euc4ToEuc2Prod x).1 0 ^ 2 + (euc4ToEuc2Prod x).1 1 ^ 2 = ‖(euc4ToEuc2Prod x).1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hu1] at hsq
  have ha : (4 / 5 : ℝ) ^ 2 ≤ |(euc4ToEuc2Prod x).1 0| ^ 2 := by
    rw [sq_abs]; nlinarith only [hsq, hu, norm_nonneg (euc4ToEuc2Prod x).1]
  nlinarith only [ha, abs_nonneg ((euc4ToEuc2Prod x).1 0)]

lemma close2SheetG_eq_of_u_ge {x : Euc4} (hu : 159 / 160 ≤ ‖(euc4ToEuc2Prod x).1‖) :
    x ∈ close2SheetG ↔ (euc4ToEuc2Prod x).2 1 = 0 ∧ (euc4ToEuc2Prod x).1 1 = -3 / 20 := by
  obtain ⟨hw1, hw2⟩ := close2ToStraightW_eq_linear_of_u_ge hu
  set u := (euc4ToEuc2Prod x).1
  have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  unfold close2SheetG
  simp only [mem_ofPred_eq, hw1, hw2]
  constructor
  · rintro ⟨hv1, hEq⟩
    have hb := close2G0_bounds (10 * u 0)
    have hu1_bd : -3 / 20 ≤ u 1 ∧ u 1 ≤ 1 / 20 := ⟨by linarith only [hb.1, hEq], by linarith only [hb.2, hEq]⟩
    have hu0_sq : 1 ≤ (10 * u 0) ^ 2 := by nlinarith only [hsq, hu, hu1_bd.1, hu1_bd.2, norm_nonneg u]
    have hg0 : close2G0 (10 * u 0) = -3 / 2 := by
      unfold close2G0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu0_sq])]; ring
    rw [hg0] at hEq
    exact ⟨hv1, by linarith only [hEq]⟩
  · rintro ⟨hv1, hu1⟩
    have hu0_sq : 1 ≤ (10 * u 0) ^ 2 := by nlinarith only [hsq, hu, hu1, norm_nonneg u]
    have hg0 : close2G0 (10 * u 0) = -3 / 2 := by
      unfold close2G0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu0_sq])]; ring
    exact ⟨hv1, by rw [hg0, hu1]; ring⟩

lemma close2SheetG_u0_ge_of_u_ge {x : Euc4} (hx : x ∈ close2SheetG)
    (hu : 159 / 160 ≤ ‖(euc4ToEuc2Prod x).1‖) :
    4 / 5 ≤ |(euc4ToEuc2Prod x).1 0| := by
  have hu1 : (euc4ToEuc2Prod x).1 1 = -3 / 20 := ((close2SheetG_eq_of_u_ge hu).mp hx).2
  have hsq : (euc4ToEuc2Prod x).1 0 ^ 2 + (euc4ToEuc2Prod x).1 1 ^ 2 = ‖(euc4ToEuc2Prod x).1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hu1] at hsq
  have ha : (4 / 5 : ℝ) ^ 2 ≤ |(euc4ToEuc2Prod x).1 0| ^ 2 := by
    rw [sq_abs]; nlinarith only [hsq, hu, norm_nonneg (euc4ToEuc2Prod x).1]
  nlinarith only [ha, abs_nonneg ((euc4ToEuc2Prod x).1 0)]

/-- Exact `close2SheetF` equation everywhere on `Euc4`: `v 0 = 0 ∧ close2RadU u 1 = -1 / 2`. -/
lemma close2SheetF_iff_radU (x : Euc4) :
    x ∈ close2SheetF ↔ (euc4ToEuc2Prod x).2 0 = 0 ∧ close2RadU (euc4ToEuc2Prod x).1 1 = -1 / 2 := by
  unfold close2SheetF
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨hv0, h2⟩ <;> refine ⟨hv0, ?_⟩
  · have hrv0 : close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 :=
      (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mpr hv0
    have hst : close2ToStraightW x =
        mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0)
          (close2RadU (euc4ToEuc2Prod x).1 1)
          (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
      unfold close2ToStraightW
      exact close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) hrv0
    simpa [hst] using h2
  · have hrv0 : close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 :=
      (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) _ 0).mpr hv0
    have hst : close2ToStraightW x =
        mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0)
          (close2RadU (euc4ToEuc2Prod x).1 1)
          (close2RadV close2EtaH (euc4ToEuc2Prod x).2 1) := by
      unfold close2ToStraightW
      exact close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) hrv0
    simpa [hst] using h2

/-- Both sheets lie strictly outside `{‖u‖ ≤ 1 / 2, ‖v‖ ≤ 5 / 4}`! -/
lemma close2Sheets_norm_u_gt_half {x : Euc4} (hx : x ∈ close2SheetF ∪ close2SheetG)
    (_hv : ‖(euc4ToEuc2Prod x).2‖ ≤ 5 / 4) :
    1 / 2 < ‖(euc4ToEuc2Prod x).1‖ := by
  by_contra hle
  push Not at hle
  have hdisj := close2CollarEmbed_inner_disj_sheets (r_e := 1 / 8) (by norm_num) (by norm_num) hle
  rcases hx with hF | hG
  · exact hdisj (Or.inl ((close2CollarEmbed_mem_parabSheetF_iff (by norm_num) (by norm_num) x).mpr hF))
  · exact hdisj (Or.inr ((close2CollarEmbed_mem_parabSheetG_iff (by norm_num) (by norm_num) x).mpr hG))

/-- The ONLY intersection points of `close2SheetF` and `close2SheetG` in ALL of `Euc4` are the two
twisted double points `handleToEuc4 (euc4ToHandleInterior (twistedWhitneyModel.symm fingerPosPt/NegPt))`! -/
lemma close2SheetF_inter_close2SheetG_eq :
    close2SheetF ∩ close2SheetG =
      {handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerPosPt)),
       handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerNegPt))} := by
  have hdp := close2CollarEmbed_doublePoints (r_e := 1 / 8) (by norm_num) (by norm_num)
  ext x
  constructor
  · rintro ⟨hF, hG⟩
    have hF' := (close2CollarEmbed_mem_parabSheetF_iff (r_e := 1 / 8) (by norm_num) (by norm_num) x).mpr hF
    have hG' := (close2CollarEmbed_mem_parabSheetG_iff (r_e := 1 / 8) (by norm_num) (by norm_num) x).mpr hG
    rcases hF' with ⟨pF, hpF⟩
    rcases hG' with ⟨pG, hpG⟩
    have h0 : close2CollarEmbed (1 / 8) x 0 = 0 := by rw [← hpF]; rfl
    have h3 : close2CollarEmbed (1 / 8) x 3 = 0 := by rw [← hpG]; rfl
    have h2F : close2CollarEmbed (1 / 8) x 2 = close2CollarEmbed (1 / 8) x 1 ^ 2 - 1 := by
      rw [← hpF]; rfl
    have h2G : close2CollarEmbed (1 / 8) x 2 = 1 - close2CollarEmbed (1 / 8) x 1 ^ 2 := by
      rw [← hpG]; rfl
    have h1sq : close2CollarEmbed (1 / 8) x 1 ^ 2 = 1 := by linarith only [h2F, h2G]
    have h2 : close2CollarEmbed (1 / 8) x 2 = 0 := by linarith only [h2F, h1sq]
    rcases sq_eq_one_iff.mp h1sq with h1pos | h1neg
    · left
      have heq : close2CollarEmbed (1 / 8) x =
          close2CollarEmbed (1 / 8) (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerPosPt))) := by
        rw [hdp.1]; exact euc4_ext h0 h1pos h2 h3
      exact injective_close2CollarEmbed (by norm_num) (by norm_num) heq
    · right
      have heq : close2CollarEmbed (1 / 8) x =
          close2CollarEmbed (1 / 8) (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm fingerNegPt))) := by
        rw [hdp.2]; exact euc4_ext h0 h1neg h2 h3
      exact injective_close2CollarEmbed (by norm_num) (by norm_num) heq
  · rintro (rfl | rfl)
    · refine ⟨(close2CollarEmbed_mem_parabSheetF_iff (r_e := 1 / 8) (by norm_num) (by norm_num) _).mp ?_,
        (close2CollarEmbed_mem_parabSheetG_iff (r_e := 1 / 8) (by norm_num) (by norm_num) _).mp ?_⟩
      · rw [hdp.1]; exact ⟨WithLp.toLp 2 ![1, 0], by ext i; fin_cases i <;> simp [parabSheetF]⟩
      · rw [hdp.1]; exact ⟨WithLp.toLp 2 ![0, 1], by ext i; fin_cases i <;> simp [parabSheetG]⟩
    · refine ⟨(close2CollarEmbed_mem_parabSheetF_iff (r_e := 1 / 8) (by norm_num) (by norm_num) _).mp ?_,
        (close2CollarEmbed_mem_parabSheetG_iff (r_e := 1 / 8) (by norm_num) (by norm_num) _).mp ?_⟩
      · rw [hdp.2]; exact ⟨WithLp.toLp 2 ![-1, 0], by ext i; fin_cases i <;> simp [parabSheetF]⟩
      · rw [hdp.2]; exact ⟨WithLp.toLp 2 ![0, -1], by ext i; fin_cases i <;> simp [parabSheetG]⟩

end SheetsAndOuterLines

/-! ## Section 2: Sherman–Morrison Normal Vector & Globally Smooth Polar Normal Frames -/

section PolarNormalFrames

/-- Globally `C^∞` sign function equal to `+1` on `[1/4, ∞)` and `-1` on `(-∞, -1/4]`. -/
def close2SmoothSign (a : ℝ) : ℝ :=
  2 * Real.smoothTransition (2 * a + 1 / 2) - 1

lemma contDiff_close2SmoothSign : ContDiff ℝ ∞ close2SmoothSign :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const

lemma close2SmoothSign_bounds (a : ℝ) : -1 ≤ close2SmoothSign a ∧ close2SmoothSign a ≤ 1 := by
  unfold close2SmoothSign
  have h0 := Real.smoothTransition.nonneg (2 * a + 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * a + 1 / 2)
  constructor <;> linarith only [h0, h1]

lemma close2SmoothSign_eq_one {a : ℝ} (ha : 1 / 4 ≤ a) : close2SmoothSign a = 1 := by
  unfold close2SmoothSign
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ha])]; ring

lemma close2SmoothSign_eq_neg_one {a : ℝ} (ha : a ≤ -1 / 4) : close2SmoothSign a = -1 := by
  unfold close2SmoothSign
  rw [Real.smoothTransition.zero_of_nonpos (by linarith only [ha])]; ring

lemma close2SmoothSign_mul_self_eq_abs {a : ℝ} (ha : 1 / 4 ≤ |a|) :
    close2SmoothSign a * a = |a| := by
  rcases le_or_gt 0 a with hpos | hneg
  · rw [abs_of_nonneg hpos] at ha ⊢
    rw [close2SmoothSign_eq_one ha, one_mul]
  · rw [abs_of_neg hneg] at ha ⊢
    rw [close2SmoothSign_eq_neg_one (by linarith only [ha])]; ring

/-- Closed-form Sherman–Morrison `C^∞` vector field `10 • (d close2RadU u)⁻¹ (0, 1)` on `Euc 2`. -/
def close2InvRadUE1 (u : Euc 2) : Euc 2 :=
  let a := close2RadUFactor (‖u‖ ^ 2)
  let b := 2 * deriv close2RadUFactor (‖u‖ ^ 2)
  let D := a + b * ‖u‖ ^ 2
  (10 / a) • (mkEuc2 0 1 - (b * u 1 / D) • u)

lemma contDiff_close2InvRadUE1 : ContDiff ℝ ∞ close2InvRadUE1 := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := contDiff_id.norm_sq ℝ
  have ha : ContDiff ℝ ∞ (fun u : Euc 2 => close2RadUFactor (‖u‖ ^ 2)) :=
    contDiff_close2RadUFactor.comp hnsq
  have ha_ne : ∀ u : Euc 2, close2RadUFactor (‖u‖ ^ 2) ≠ 0 := fun u =>
    (lt_of_lt_of_le (by norm_num) (close2RadUFactor_pos_le (‖u‖ ^ 2)).1).ne'
  have hdf : ContDiff ℝ ∞ (deriv close2RadUFactor) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ close2RadUFactor) :=
      contDiff_close2RadUFactor.fderiv_right (by simp)
    have heq : deriv close2RadUFactor = fun t => fderiv ℝ close2RadUFactor t 1 := by
      funext t
      exact ((contDiff_close2RadUFactor.differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
  have hb : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * deriv close2RadUFactor (‖u‖ ^ 2)) :=
    contDiff_const.mul (hdf.comp hnsq)
  have hD : ContDiff ℝ ∞ (fun u : Euc 2 =>
      close2RadUFactor (‖u‖ ^ 2) + (2 * deriv close2RadUFactor (‖u‖ ^ 2)) * ‖u‖ ^ 2) :=
    ha.add (hb.mul hnsq)
  have hD_ne : ∀ u : Euc 2,
      close2RadUFactor (‖u‖ ^ 2) + (2 * deriv close2RadUFactor (‖u‖ ^ 2)) * ‖u‖ ^ 2 ≠ 0 := fun u => by
    have h1 := (close2RadUFactor_pos_le (‖u‖ ^ 2)).1
    have h2 := deriv_close2RadUFactor_nonneg (‖u‖ ^ 2)
    have h3 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, h3]
  have hu1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold close2InvRadUE1
  exact (contDiff_const.div ha ha_ne).smul
    (contDiff_const.sub (((hb.mul hu1).div hD hD_ne).smul contDiff_id))

lemma close2InvRadUE1_eq_e1_of_ge {u : Euc 2} (hu : 159 / 160 ≤ ‖u‖) :
    close2InvRadUE1 u = mkEuc2 0 1 := by
  have hlt : close2RadUB < ‖u‖ ^ 2 := by
    have h := close2RadUB_lt_sq
    nlinarith only [hu, h, norm_nonneg u]
  have ha : close2RadUFactor (‖u‖ ^ 2) = 10 := close2RadUFactor_eq_ten hlt.le
  have hderiv : deriv close2RadUFactor (‖u‖ ^ 2) = 0 := by
    have hev : close2RadUFactor =ᶠ[𝓝 (‖u‖ ^ 2)] fun _ => (10 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      exact close2RadUFactor_eq_ten (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  unfold close2InvRadUE1
  simp [ha, hderiv]

/-- Explicit `fderiv` of `close2RadU` applied to any vector `h`: `f(‖u‖²) • h + (2 f'(‖u‖²) ⟨u, h⟩) • u`. -/
lemma fderiv_close2RadU_apply (u h : Euc 2) :
    fderiv ℝ close2RadU u h =
      close2RadUFactor (‖u‖ ^ 2) • h +
        (2 * deriv close2RadUFactor (‖u‖ ^ 2) * @inner ℝ _ _ u h) • u := by
  have hnsq : HasFDerivAt (fun z : Euc 2 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    simpa [two_smul, real_inner_self_eq_norm_sq] using (hasFDerivAt_id u).norm_sq
  have hf : HasDerivAt close2RadUFactor (deriv close2RadUFactor (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
    (contDiff_close2RadUFactor.differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun z : Euc 2 => close2RadUFactor (‖z‖ ^ 2))
      (deriv close2RadUFactor (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u := by
    change HasFDerivAt (close2RadUFactor ∘ fun z : Euc 2 => ‖z‖ ^ 2) _ u
    exact hf.comp_hasFDerivAt u hnsq
  have hsm := hcomp.smul (hasFDerivAt_id u)
  change fderiv ℝ ((fun z : Euc 2 => close2RadUFactor (‖z‖ ^ 2)) • id) u h = _
  rw [hsm.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, id_eq]
  congr 1
  rw [show deriv close2RadUFactor (‖u‖ ^ 2) * (2 * @inner ℝ _ _ u h) =
      2 * deriv close2RadUFactor (‖u‖ ^ 2) * @inner ℝ _ _ u h by ring]

/-- **Sherman–Morrison identity**: `(fderiv ℝ close2RadU u) (close2InvRadUE1 u) = (0, 10)` EVERYWHERE! -/
lemma fderiv_close2RadU_invRadUE1 (u : Euc 2) :
    fderiv ℝ close2RadU u (close2InvRadUE1 u) = mkEuc2 0 10 := by
  set a := close2RadUFactor (‖u‖ ^ 2)
  set b := 2 * deriv close2RadUFactor (‖u‖ ^ 2)
  set D := a + b * ‖u‖ ^ 2
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (close2RadUFactor_pos_le (‖u‖ ^ 2)).1
  have hb_nn : 0 ≤ b := mul_nonneg (by norm_num) (deriv_close2RadUFactor_nonneg (‖u‖ ^ 2))
  have hD_pos : 0 < D := by nlinarith only [ha_pos, hb_nn, sq_nonneg ‖u‖]
  have hinner_e1 : @inner ℝ _ _ u (mkEuc2 0 1) = u 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mkEuc2]
  have hinner_u : @inner ℝ _ _ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hinner_h : @inner ℝ _ _ u (close2InvRadUE1 u) = 10 * u 1 / D := by
    unfold close2InvRadUE1
    change @inner ℝ _ _ u ((10 / a) • (mkEuc2 0 1 - (b * u 1 / D) • u)) = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hinner_e1, hinner_u]
    field_simp [ha_pos.ne', hD_pos.ne']
    dsimp only [D]; ring
  rw [fderiv_close2RadU_apply, hinner_h]
  unfold close2InvRadUE1
  change a • ((10 / a) • (mkEuc2 0 1 - (b * u 1 / D) • u)) + (b * (10 * u 1 / D)) • u = mkEuc2 0 10
  ext i; fin_cases i
  · change a * (10 / a * (0 - b * u 1 / D * u 0)) + b * (10 * u 1 / D) * u 0 = 0
    field_simp [ha_pos.ne', hD_pos.ne']; ring
  · change a * (10 / a * (1 - b * u 1 / D * u 1)) + b * (10 * u 1 / D) * u 1 = 10
    field_simp [ha_pos.ne', hD_pos.ne']; ring

/-- Smooth cutoff `χ_u(u)` equal to `0` on `‖u‖ ≤ 159/160` and `1` on `‖u‖ ≥ 319/320`. -/
def close2ChiU (u : Euc 2) : ℝ :=
  Real.smoothTransition ((‖u‖ ^ 2 - (159 / 160 : ℝ) ^ 2) / ((319 / 320 : ℝ) ^ 2 - (159 / 160 : ℝ) ^ 2))

/-- Smooth cutoff `χ_v(v)` equal to `0` on `‖v‖ ≤ 13/16` and `1` on `‖v‖ ≥ 7/8`. -/
def close2ChiV (v : Euc 2) : ℝ :=
  Real.smoothTransition ((‖v‖ ^ 2 - (13 / 16 : ℝ) ^ 2) / ((7 / 8 : ℝ) ^ 2 - (13 / 16 : ℝ) ^ 2))

lemma contDiff_close2ChiU : ContDiff ℝ ∞ close2ChiU :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _)

lemma contDiff_close2ChiV : ContDiff ℝ ∞ close2ChiV :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _)

lemma close2ChiU_bounds (u : Euc 2) : 0 ≤ close2ChiU u ∧ close2ChiU u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma close2ChiV_bounds (v : Euc 2) : 0 ≤ close2ChiV v ∧ close2ChiV v ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma close2ChiU_eq_zero {u : Euc 2} (hu : ‖u‖ ≤ 159 / 160) : close2ChiU u = 0 := by
  unfold close2ChiU
  have hsq : ‖u‖ ^ 2 ≤ (159 / 160 : ℝ) ^ 2 := by nlinarith only [hu, norm_nonneg u]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) (by norm_num))

lemma close2ChiU_eq_one {u : Euc 2} (hu : 319 / 320 ≤ ‖u‖) : close2ChiU u = 1 := by
  unfold close2ChiU
  have hsq : (319 / 320 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith only [hu, norm_nonneg u]
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith only [hsq]))

lemma close2ChiV_eq_zero {v : Euc 2} (hv : ‖v‖ ≤ 13 / 16) : close2ChiV v = 0 := by
  unfold close2ChiV
  have hsq : ‖v‖ ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by nlinarith only [hv, norm_nonneg v]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) (by norm_num))

lemma close2ChiV_eq_one {v : Euc 2} (hv : 7 / 8 ≤ ‖v‖) : close2ChiV v = 1 := by
  unfold close2ChiV
  have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith only [hv, norm_nonneg v]
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith only [hsq]))

/-- Norm preservation of `boostRot2D`. -/
lemma norm_boostRot2D (α : ℝ) (w : Euc 2) : ‖boostRot2D α w‖ = ‖w‖ := by
  have hsq : ‖boostRot2D α w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos α * w 0 - Real.sin α * w 1) ^ 2 + (Real.sin α * w 0 + Real.cos α * w 1) ^ 2 =
      w 0 ^ 2 + w 1 ^ 2
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith only [hcs]
  nlinarith only [hsq, norm_nonneg (boostRot2D α w), norm_nonneg w]

lemma norm_boostRot2D_sub_self_le (α : ℝ) (w : Euc 2) :
    ‖boostRot2D α w - w‖ ≤ |α| * ‖w‖ := by
  have hsq : ‖boostRot2D α w - w‖ ^ 2 ≤ (|α| * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0 : boostRot2D α w 0 - w 0 = (Real.cos α - 1) * w 0 - Real.sin α * w 1 := by
      simp [boostRot2D]; ring
    have h1 : boostRot2D α w 1 - w 1 = Real.sin α * w 0 + (Real.cos α - 1) * w 1 := by
      simp [boostRot2D]; ring
    rw [h0, h1]
    have hfac : ((Real.cos α - 1) * w 0 - Real.sin α * w 1) ^ 2 +
        (Real.sin α * w 0 + (Real.cos α - 1) * w 1) ^ 2 =
        ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [hfac]
    have hcs_eq : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 = 2 * (1 - Real.cos α) := by
      have := Real.sin_sq_add_cos_sq α; linarith only [this]
    have h2cos : 2 * (1 - Real.cos α) ≤ α ^ 2 := by
      have h2 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
        have := Real.cos_two_mul (α / 2)
        rw [show 2 * (α / 2) = α by ring] at this
        have hsc := Real.sin_sq_add_cos_sq (α / 2)
        linarith only [this, hsc]
      have h1 : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
      have hsq1 : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (α / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith only [h2, hsq1]
    rw [hcs_eq]
    nlinarith only [h2cos, sq_nonneg (w 0), sq_nonneg (w 1)]
  nlinarith only [hsq, norm_nonneg (boostRot2D α w - w), mul_nonneg (abs_nonneg α) (norm_nonneg w)]

/-- Global `C^∞` `u`-component polar normal displacement for BOTH `close2SheetF` and `close2SheetG`. -/
def close2PolarU (u : Euc 2) (t : ℝ) : Euc 2 :=
  (1 - close2ChiU u) • (u + t • close2InvRadUE1 u) +
    close2ChiU u • boostRot2D (close2SmoothSign (u 0) * t) u

/-- Global `C^∞` `v`-component polar normal displacement for `close2SheetF` (`v 0 = 0`). -/
def close2PolarVF (v : Euc 2) (t : ℝ) : Euc 2 :=
  (1 - close2ChiV v) • (v + t • mkEuc2 1 0) +
    close2ChiV v • boostRot2D (-(close2SmoothSign (v 1) * t)) v

/-- Global `C^∞` `v`-component polar normal displacement for `close2SheetG` (`v 1 = 0`). -/
def close2PolarVG (v : Euc 2) (t : ℝ) : Euc 2 :=
  (1 - close2ChiV v) • (v + t • mkEuc2 0 1) +
    close2ChiV v • boostRot2D (close2SmoothSign (v 0) * t) v

/-- Combined `4D` polar normal frame along `close2SheetF` (`isG = false`) or `close2SheetG` (`isG = true`). -/
def close2PolarFrame (isG : Bool) (x : Euc4) (w : Euc 2) : Euc4 :=
  euc2ProdToEuc4
    (close2PolarU (euc4ToEuc2Prod x).1 (w 0),
     (if isG then close2PolarVG else close2PolarVF) (euc4ToEuc2Prod x).2 (w 1))

lemma contDiff_close2PolarU : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2PolarU p.1 p.2) := by
  have hfst : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.2) := contDiff_snd
  have hchi : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2ChiU p.1) := by
    change ContDiff ℝ ∞ (close2ChiU ∘ fun p : Euc 2 × ℝ => p.1)
    exact contDiff_close2ChiU.comp hfst
  have hinv : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2InvRadUE1 p.1) := by
    change ContDiff ℝ ∞ (close2InvRadUE1 ∘ fun p : Euc 2 × ℝ => p.1)
    exact contDiff_close2InvRadUE1.comp hfst
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => (1 - close2ChiU p.1) • (p.1 + p.2 • close2InvRadUE1 p.1)) :=
    (contDiff_const.sub hchi).smul (hfst.add (hsnd.smul hinv))
  have hsign : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2SmoothSign (p.1 0) * p.2) := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hfst
    have hs : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2SmoothSign (p.1 0)) := by
      change ContDiff ℝ ∞ (close2SmoothSign ∘ fun p : Euc 2 × ℝ => p.1 0)
      exact contDiff_close2SmoothSign.comp hp0
    exact hs.mul hsnd
  have hrot : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => boostRot2D (close2SmoothSign (p.1 0) * p.2) p.1) := by
    change ContDiff ℝ ∞ ((fun q : ℝ × Euc 2 => boostRot2D q.1 q.2) ∘
      fun p : Euc 2 × ℝ => (close2SmoothSign (p.1 0) * p.2, p.1))
    exact contDiff_boostRot2D.comp (hsign.prodMk hfst)
  exact h1.add (hchi.smul hrot)

lemma contDiff_close2PolarVF : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2PolarVF p.1 p.2) := by
  have hfst : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.2) := contDiff_snd
  have hchi : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2ChiV p.1) := by
    change ContDiff ℝ ∞ (close2ChiV ∘ fun p : Euc 2 × ℝ => p.1)
    exact contDiff_close2ChiV.comp hfst
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => (1 - close2ChiV p.1) • (p.1 + p.2 • mkEuc2 1 0)) :=
    (contDiff_const.sub hchi).smul (hfst.add (hsnd.smul contDiff_const))
  have hsign : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => -(close2SmoothSign (p.1 1) * p.2)) := by
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hfst
    have hs : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2SmoothSign (p.1 1)) := by
      change ContDiff ℝ ∞ (close2SmoothSign ∘ fun p : Euc 2 × ℝ => p.1 1)
      exact contDiff_close2SmoothSign.comp hp1
    exact (hs.mul hsnd).neg
  have hrot : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => boostRot2D (-(close2SmoothSign (p.1 1) * p.2)) p.1) := by
    change ContDiff ℝ ∞ ((fun q : ℝ × Euc 2 => boostRot2D q.1 q.2) ∘
      fun p : Euc 2 × ℝ => (-(close2SmoothSign (p.1 1) * p.2), p.1))
    exact contDiff_boostRot2D.comp (hsign.prodMk hfst)
  exact h1.add (hchi.smul hrot)

lemma contDiff_close2PolarVG : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2PolarVG p.1 p.2) := by
  have hfst : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.2) := contDiff_snd
  have hchi : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2ChiV p.1) := by
    change ContDiff ℝ ∞ (close2ChiV ∘ fun p : Euc 2 × ℝ => p.1)
    exact contDiff_close2ChiV.comp hfst
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => (1 - close2ChiV p.1) • (p.1 + p.2 • mkEuc2 0 1)) :=
    (contDiff_const.sub hchi).smul (hfst.add (hsnd.smul contDiff_const))
  have hsign : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2SmoothSign (p.1 0) * p.2) := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hfst
    have hs : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => close2SmoothSign (p.1 0)) := by
      change ContDiff ℝ ∞ (close2SmoothSign ∘ fun p : Euc 2 × ℝ => p.1 0)
      exact contDiff_close2SmoothSign.comp hp0
    exact hs.mul hsnd
  have hrot : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => boostRot2D (close2SmoothSign (p.1 0) * p.2) p.1) := by
    change ContDiff ℝ ∞ ((fun q : ℝ × Euc 2 => boostRot2D q.1 q.2) ∘
      fun p : Euc 2 × ℝ => (close2SmoothSign (p.1 0) * p.2, p.1))
    exact contDiff_boostRot2D.comp (hsign.prodMk hfst)
  exact h1.add (hchi.smul hrot)

lemma contDiff_close2PolarFrame (isG : Bool) :
    ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => close2PolarFrame isG p.1 p.2) := by
  have hu : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => (euc4ToEuc2Prod p.1).1) :=
    contDiff_euc4ToEuc2Prod_fst_Boost.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => (euc4ToEuc2Prod p.1).2) :=
    contDiff_euc4ToEuc2Prod_snd_Boost.comp contDiff_fst
  have hw0 : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hw1 : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hU : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => close2PolarU (euc4ToEuc2Prod p.1).1 (p.2 0)) := by
    change ContDiff ℝ ∞ ((fun q : Euc 2 × ℝ => close2PolarU q.1 q.2) ∘
      fun p : Euc4 × Euc 2 => ((euc4ToEuc2Prod p.1).1, p.2 0))
    exact contDiff_close2PolarU.comp (hu.prodMk hw0)
  cases isG
  · have hV : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => close2PolarVF (euc4ToEuc2Prod p.1).2 (p.2 1)) := by
      change ContDiff ℝ ∞ ((fun q : Euc 2 × ℝ => close2PolarVF q.1 q.2) ∘
        fun p : Euc4 × Euc 2 => ((euc4ToEuc2Prod p.1).2, p.2 1))
      exact contDiff_close2PolarVF.comp (hv.prodMk hw1)
    change ContDiff ℝ ∞ (euc2ProdToEuc4 ∘ fun p : Euc4 × Euc 2 =>
      (close2PolarU (euc4ToEuc2Prod p.1).1 (p.2 0), close2PolarVF (euc4ToEuc2Prod p.1).2 (p.2 1)))
    exact contDiff_euc2ProdToEuc4_Boost.comp (hU.prodMk hV)
  · have hV : ContDiff ℝ ∞ (fun p : Euc4 × Euc 2 => close2PolarVG (euc4ToEuc2Prod p.1).2 (p.2 1)) := by
      change ContDiff ℝ ∞ ((fun q : Euc 2 × ℝ => close2PolarVG q.1 q.2) ∘
        fun p : Euc4 × Euc 2 => ((euc4ToEuc2Prod p.1).2, p.2 1))
      exact contDiff_close2PolarVG.comp (hv.prodMk hw1)
    change ContDiff ℝ ∞ (euc2ProdToEuc4 ∘ fun p : Euc4 × Euc 2 =>
      (close2PolarU (euc4ToEuc2Prod p.1).1 (p.2 0), close2PolarVG (euc4ToEuc2Prod p.1).2 (p.2 1)))
    exact contDiff_euc2ProdToEuc4_Boost.comp (hU.prodMk hV)

lemma close2PolarU_zero (u : Euc 2) : close2PolarU u 0 = u := by
  unfold close2PolarU
  rw [zero_smul, add_zero, mul_zero, boostRot2D_zero, ← add_smul, sub_add_cancel, one_smul]

lemma close2PolarVF_zero (v : Euc 2) : close2PolarVF v 0 = v := by
  unfold close2PolarVF
  rw [zero_smul, add_zero, mul_zero, neg_zero, boostRot2D_zero, ← add_smul, sub_add_cancel, one_smul]

lemma close2PolarVG_zero (v : Euc 2) : close2PolarVG v 0 = v := by
  unfold close2PolarVG
  rw [zero_smul, add_zero, mul_zero, boostRot2D_zero, ← add_smul, sub_add_cancel, one_smul]

lemma close2PolarFrame_zero (isG : Bool) (x : Euc4) : close2PolarFrame isG x 0 = x := by
  unfold close2PolarFrame
  cases isG <;> simp [close2PolarU_zero, close2PolarVF_zero, close2PolarVG_zero,
    euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Uniform norm bound on `close2InvRadUE1 u`: `‖close2InvRadUE1 u‖ ≤ 160` everywhere on `Euc 2`. -/
lemma norm_close2InvRadUE1_le (u : Euc 2) : ‖close2InvRadUE1 u‖ ≤ 160 := by
  set a := close2RadUFactor (‖u‖ ^ 2)
  set b := 2 * deriv close2RadUFactor (‖u‖ ^ 2)
  set D := a + b * ‖u‖ ^ 2
  have ha_ge : 1 / 8 ≤ a := (close2RadUFactor_pos_le (‖u‖ ^ 2)).1
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have hb_nn : 0 ≤ b := mul_nonneg (by norm_num) (deriv_close2RadUFactor_nonneg (‖u‖ ^ 2))
  have hD_pos : 0 < D := by nlinarith only [ha_pos, hb_nn, sq_nonneg ‖u‖]
  have hnorm_e1 : ‖mkEuc2 0 1‖ = 1 := by
    have hsq : ‖mkEuc2 0 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
    nlinarith only [hsq, norm_nonneg (mkEuc2 0 1)]
  have hu1_le : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (1 : Fin 2)
  have hterm : ‖(b * u 1 / D) • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, abs_mul, abs_of_nonneg hb_nn,
      div_mul_eq_mul_div, div_le_one hD_pos]
    have hmul : b * |u 1| * ‖u‖ ≤ b * ‖u‖ ^ 2 := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu1_le (norm_nonneg u)) hb_nn
    dsimp only [D]; linarith only [hmul, ha_pos]
  unfold close2InvRadUE1
  change ‖(10 / a) • (mkEuc2 0 1 - (b * u 1 / D) • u)‖ ≤ 160
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) ha_pos)]
  have hsub : ‖mkEuc2 0 1 - (b * u 1 / D) • u‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hnorm_e1, hterm])
  have h10a : 10 / a ≤ 80 := (div_le_iff₀ ha_pos).mpr (by linarith only [ha_ge])
  nlinarith only [hsub, h10a, norm_nonneg (mkEuc2 0 1 - (b * u 1 / D) • u)]

lemma norm_close2PolarU_sub_le (u : Euc 2) (t : ℝ) :
    ‖close2PolarU u t - u‖ ≤ (160 + ‖u‖) * |t| := by
  have hchi := close2ChiU_bounds u
  have hEq : close2PolarU u t - u =
      (1 - close2ChiU u) • (t • close2InvRadUE1 u) +
        close2ChiU u • (boostRot2D (close2SmoothSign (u 0) * t) u - u) := by
    ext i; fin_cases i <;> simp [close2PolarU] <;> ring
  rw [hEq]
  have h1 : ‖(1 - close2ChiU u) • (t • close2InvRadUE1 u)‖ ≤ (1 - close2ChiU u) * (160 * |t|) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hchi.2])]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (norm_close2InvRadUE1_le u) (abs_nonneg t)).trans (by linarith only [abs_nonneg t]))
      (by linarith only [hchi.2])
  have hsign : |close2SmoothSign (u 0)| ≤ 1 := abs_le.mpr (close2SmoothSign_bounds (u 0))
  have h2 : ‖close2ChiU u • (boostRot2D (close2SmoothSign (u 0) * t) u - u)‖ ≤
      close2ChiU u * (|t| * ‖u‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hchi.1]
    refine mul_le_mul_of_nonneg_left ?_ hchi.1
    refine (norm_boostRot2D_sub_self_le _ u).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg t) hsign) (norm_nonneg u)
  have h1' : (1 - close2ChiU u) * (160 * |t|) ≤ 160 * |t| :=
    mul_le_of_le_one_left (by positivity) (by linarith only [hchi.1])
  have h2' : close2ChiU u * (|t| * ‖u‖) ≤ |t| * ‖u‖ :=
    mul_le_of_le_one_left (by positivity) hchi.2
  have htri := (norm_add_le _ _).trans (add_le_add (h1.trans h1') (h2.trans h2'))
  linarith only [htri]

lemma norm_close2PolarVF_sub_le (v : Euc 2) (t : ℝ) :
    ‖close2PolarVF v t - v‖ ≤ (1 + ‖v‖) * |t| := by
  have hchi := close2ChiV_bounds v
  have hEq : close2PolarVF v t - v =
      (1 - close2ChiV v) • (t • mkEuc2 1 0) +
        close2ChiV v • (boostRot2D (-(close2SmoothSign (v 1) * t)) v - v) := by
    ext i; fin_cases i <;> simp [close2PolarVF] <;> ring
  rw [hEq]
  have hnorm_e0 : ‖mkEuc2 1 0‖ = 1 := by
    have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
    nlinarith only [hsq, norm_nonneg (mkEuc2 1 0)]
  have h1 : ‖(1 - close2ChiV v) • (t • mkEuc2 1 0)‖ = (1 - close2ChiV v) * |t| := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hchi.2]),
      hnorm_e0, mul_one]
  have hsign : |close2SmoothSign (v 1)| ≤ 1 := abs_le.mpr (close2SmoothSign_bounds (v 1))
  have h2 : ‖close2ChiV v • (boostRot2D (-(close2SmoothSign (v 1) * t)) v - v)‖ ≤
      close2ChiV v * (|t| * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hchi.1]
    refine mul_le_mul_of_nonneg_left ?_ hchi.1
    refine (norm_boostRot2D_sub_self_le _ v).trans ?_
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg t) hsign) (norm_nonneg v)
  have h1' : (1 - close2ChiV v) * |t| ≤ |t| :=
    mul_le_of_le_one_left (abs_nonneg t) (by linarith only [hchi.1])
  have h2' : close2ChiV v * (|t| * ‖v‖) ≤ |t| * ‖v‖ :=
    mul_le_of_le_one_left (by positivity) hchi.2
  have htri := (norm_add_le _ _).trans (add_le_add (h1.le.trans h1') (h2.trans h2'))
  linarith only [htri]

lemma norm_close2PolarVG_sub_le (v : Euc 2) (t : ℝ) :
    ‖close2PolarVG v t - v‖ ≤ (1 + ‖v‖) * |t| := by
  have hchi := close2ChiV_bounds v
  have hEq : close2PolarVG v t - v =
      (1 - close2ChiV v) • (t • mkEuc2 0 1) +
        close2ChiV v • (boostRot2D (close2SmoothSign (v 0) * t) v - v) := by
    ext i; fin_cases i <;> simp [close2PolarVG] <;> ring
  rw [hEq]
  have hnorm_e1 : ‖mkEuc2 0 1‖ = 1 := by
    have hsq : ‖mkEuc2 0 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
    nlinarith only [hsq, norm_nonneg (mkEuc2 0 1)]
  have h1 : ‖(1 - close2ChiV v) • (t • mkEuc2 0 1)‖ = (1 - close2ChiV v) * |t| := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hchi.2]),
      hnorm_e1, mul_one]
  have hsign : |close2SmoothSign (v 0)| ≤ 1 := abs_le.mpr (close2SmoothSign_bounds (v 0))
  have h2 : ‖close2ChiV v • (boostRot2D (close2SmoothSign (v 0) * t) v - v)‖ ≤
      close2ChiV v * (|t| * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hchi.1]
    refine mul_le_mul_of_nonneg_left ?_ hchi.1
    refine (norm_boostRot2D_sub_self_le _ v).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg t) hsign) (norm_nonneg v)
  have h1' : (1 - close2ChiV v) * |t| ≤ |t| :=
    mul_le_of_le_one_left (abs_nonneg t) (by linarith only [hchi.1])
  have h2' : close2ChiV v * (|t| * ‖v‖) ≤ |t| * ‖v‖ :=
    mul_le_of_le_one_left (by positivity) hchi.2
  have htri := (norm_add_le _ _).trans (add_le_add (h1.le.trans h1') (h2.trans h2'))
  linarith only [htri]

lemma dist_close2PolarFrame_le (isG : Bool) {x : Euc4} (hx : x ∈ close2CollarDomain) (w : Euc 2) :
    dist (close2PolarFrame isG x w) x ≤ 170 * ‖w‖ := by
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  have hu_le : ‖u‖ ≤ 5 / 4 := hx.2.1.le
  have hv_le : ‖v‖ ≤ 5 / 4 := hx.2.2.le
  have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)
  have hw1 : |w 1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)
  have hdu : ‖close2PolarU u (w 0) - u‖ ≤ 162 * ‖w‖ :=
    (norm_close2PolarU_sub_le u (w 0)).trans (by nlinarith only [hu_le, hw0, norm_nonneg u, norm_nonneg w])
  have hdv : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1) - v‖ ≤ 3 * ‖w‖ := by
    cases isG
    · exact (norm_close2PolarVF_sub_le v (w 1)).trans (by nlinarith only [hv_le, hw1, norm_nonneg v, norm_nonneg w])
    · exact (norm_close2PolarVG_sub_le v (w 1)).trans (by nlinarith only [hv_le, hw1, norm_nonneg v, norm_nonneg w])
  rw [dist_eq_norm]
  have hsq : ‖close2PolarFrame isG x w - x‖ ^ 2 =
      ‖close2PolarU u (w 0) - u‖ ^ 2 +
        ‖(if isG then close2PolarVG else close2PolarVF) v (w 1) - v‖ ^ 2 := by
    have hsplit : ∀ z₁ z₂ : Euc4, ‖z₁ - z₂‖ ^ 2 =
        ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ ^ 2 +
          ‖(euc4ToEuc2Prod z₁).2 - (euc4ToEuc2Prod z₂).2‖ ^ 2 := fun z₁ z₂ => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [euc4ToEuc2Prod, mkEuc2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsplit]
    unfold close2PolarFrame
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, u, v]
  have h1 : ‖close2PolarU u (w 0) - u‖ ^ 2 ≤ (162 * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdu 2
  have h2 : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1) - v‖ ^ 2 ≤ (3 * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdv 2
  nlinarith only [hsq, h1, h2, norm_nonneg (close2PolarFrame isG x w - x), norm_nonneg w]

/-- **Exact outer-collar box invariance of `close2PolarFrame`**:
whenever `1/2 < ‖u‖` and `‖w‖ < 1 / 60000`,
`close2PolarFrame isG x w ∈ close2OuterCollarBox ↔ x ∈ close2OuterCollarBox`! -/
theorem close2PolarFrame_mem_outerCollarBox_iff (isG : Bool) {x : Euc4}
    (hu_lo : 1 / 2 < ‖(euc4ToEuc2Prod x).1‖)
    {w : Euc 2} (hw : ‖w‖ < 1 / 60000) :
    close2PolarFrame isG x w ∈ close2OuterCollarBox ↔ x ∈ close2OuterCollarBox := by
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  have hw0 : |w 0| < 1 / 60000 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)) hw
  have hw1 : |w 1| < 1 / 60000 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)) hw
  have hu_iff : ‖close2PolarU u (w 0)‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
    by_cases hge : 319 / 320 ≤ ‖u‖
    · unfold close2PolarU
      rw [close2ChiU_eq_one hge, sub_self, zero_smul, zero_add, one_smul, norm_boostRot2D]
    · push Not at hge
      have hdiff := norm_close2PolarU_sub_le u (w 0)
      have hlt : ‖close2PolarU u (w 0)‖ < 1 := by
        have htri : ‖close2PolarU u (w 0)‖ ≤ ‖u‖ + ‖close2PolarU u (w 0) - u‖ := by
          have := norm_add_le u (close2PolarU u (w 0) - u); simpa using this
        nlinarith only [htri, hdiff, hge, hw0, norm_nonneg u, abs_nonneg (w 0)]
      exact iff_of_true hlt.le (by linarith only [hge])
  have hu_ge_quarter : 1 / 4 ≤ ‖close2PolarU u (w 0)‖ := by
    by_cases hge : 319 / 320 ≤ ‖u‖
    · unfold close2PolarU
      rw [close2ChiU_eq_one hge, sub_self, zero_smul, zero_add, one_smul, norm_boostRot2D]
      linarith only [hge]
    · push Not at hge
      have hdiff := norm_close2PolarU_sub_le u (w 0)
      have htri : ‖u‖ ≤ ‖close2PolarU u (w 0)‖ + ‖close2PolarU u (w 0) - u‖ := by
        have := norm_sub_le (close2PolarU u (w 0)) (close2PolarU u (w 0) - u); simpa using this
      nlinarith only [htri, hdiff, hge, hu_lo, hw0, norm_nonneg u, abs_nonneg (w 0)]
  have hv_iff : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1)‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by
    by_cases hge : 7 / 8 ≤ ‖v‖
    · cases isG
      · change ‖close2PolarVF v (w 1)‖ ≤ 1 ↔ _
        unfold close2PolarVF
        rw [close2ChiV_eq_one hge, sub_self, zero_smul, zero_add, one_smul, norm_boostRot2D]
      · change ‖close2PolarVG v (w 1)‖ ≤ 1 ↔ _
        unfold close2PolarVG
        rw [close2ChiV_eq_one hge, sub_self, zero_smul, zero_add, one_smul, norm_boostRot2D]
    · push Not at hge
      have hdiff : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1) - v‖ ≤ (1 + ‖v‖) * |w 1| := by
        cases isG
        · exact norm_close2PolarVF_sub_le v (w 1)
        · exact norm_close2PolarVG_sub_le v (w 1)
      have htri : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1)‖ ≤
          ‖v‖ + ‖(if isG then close2PolarVG else close2PolarVF) v (w 1) - v‖ := by
        have := norm_add_le v ((if isG then close2PolarVG else close2PolarVF) v (w 1) - v); simpa using this
      have hlt : ‖(if isG then close2PolarVG else close2PolarVF) v (w 1)‖ < 1 := by
        nlinarith only [htri, hdiff, hge, hw1, norm_nonneg v, abs_nonneg (w 1)]
      exact iff_of_true hlt.le (by linarith only [hge])
  unfold close2OuterCollarBox close2PolarFrame
  simp only [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨fun ⟨_, hu1, hv1⟩ => ⟨by linarith only [hu_lo], hu_iff.mp hu1, hv_iff.mp hv1⟩,
         fun ⟨_, hu1, hv1⟩ => ⟨hu_ge_quarter, hu_iff.mpr hu1, hv_iff.mpr hv1⟩⟩

/-- Derivative of `t ↦ boostRot2D (c * t) w` at `t = 0` is `c • (-w 1, w 0)`. -/
private lemma hasDerivAt_boostRot2D_mul (c : ℝ) (w : Euc 2) :
    HasDerivAt (fun t : ℝ => boostRot2D (c * t) w) (c • mkEuc2 (-w 1) (w 0)) 0 := by
  have hpi : HasDerivAt (fun t : ℝ => fun i : Fin 2 => boostRot2D (c * t) w i)
      (fun i : Fin 2 => (c • mkEuc2 (-w 1) (w 0)) i) 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · have h1 := (((Real.hasDerivAt_cos (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)).mul_const (w 0)).fun_sub
        (((Real.hasDerivAt_sin (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)).mul_const (w 1))
      simpa [boostRot2D, mkEuc2, mul_comm, mul_left_comm, Function.comp_def] using h1
    · have h2 := (((Real.hasDerivAt_sin (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)).mul_const (w 0)).fun_add
        (((Real.hasDerivAt_cos (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)).mul_const (w 1))
      simpa [boostRot2D, mkEuc2, mul_comm, mul_left_comm, Function.comp_def] using h2
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi)

private lemma hasDerivAt_close2PolarU (u : Euc 2) :
    HasDerivAt (fun t : ℝ => close2PolarU u t)
      ((1 - close2ChiU u) • close2InvRadUE1 u +
        close2ChiU u • (close2SmoothSign (u 0) • mkEuc2 (-u 1) (u 0))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => u + t • close2InvRadUE1 u) (close2InvRadUE1 u) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) u).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (close2InvRadUE1 u))
  have h2 := hasDerivAt_boostRot2D_mul (close2SmoothSign (u 0)) u
  exact (h1.const_smul (1 - close2ChiU u)).fun_add (h2.const_smul (close2ChiU u))

private lemma hasDerivAt_close2PolarVF (v : Euc 2) :
    HasDerivAt (fun t : ℝ => close2PolarVF v t)
      ((1 - close2ChiV v) • mkEuc2 1 0 +
        close2ChiV v • ((-close2SmoothSign (v 1)) • mkEuc2 (-v 1) (v 0))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • mkEuc2 1 0) (mkEuc2 1 0) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (mkEuc2 1 0))
  have h2 : HasDerivAt (fun t : ℝ => boostRot2D (-(close2SmoothSign (v 1) * t)) v)
      ((-close2SmoothSign (v 1)) • mkEuc2 (-v 1) (v 0)) 0 := by
    simpa [neg_mul] using hasDerivAt_boostRot2D_mul (-close2SmoothSign (v 1)) v
  exact (h1.const_smul (1 - close2ChiV v)).fun_add (h2.const_smul (close2ChiV v))

private lemma hasDerivAt_close2PolarVG (v : Euc 2) :
    HasDerivAt (fun t : ℝ => close2PolarVG v t)
      ((1 - close2ChiV v) • mkEuc2 0 1 +
        close2ChiV v • (close2SmoothSign (v 0) • mkEuc2 (-v 1) (v 0))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • mkEuc2 0 1) (mkEuc2 0 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (mkEuc2 0 1))
  have h2 := hasDerivAt_boostRot2D_mul (close2SmoothSign (v 0)) v
  exact (h1.const_smul (1 - close2ChiV v)).fun_add (h2.const_smul (close2ChiV v))

/-- Positive derivative of `t ↦ close2StraightenW2 close2EtaH x₀ y₁ (y₂ + t)` at `t = 0`. -/
private lemma deriv_close2Straighten_y2_pos (y : Euc4) :
    0 < (fderiv ℝ (close2Straighten close2EtaH) y (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 := by
  set L := close2FenceL (y 1)
  set c := close2StraightenStep close2EtaH (y 0) (y 1)
  have hden_pos : 0 < 4 - L := by linarith [(close2FenceL_bounds (y 1)).2]
  have hline : HasDerivAt (fun t : ℝ => close2Straighten close2EtaH (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
      (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L))) 0 := by
    have hEq : (fun t : ℝ => close2Straighten close2EtaH (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) =
        fun t => L + (4 - L) * close2ShiftIter close2ShiftN c ((y 2 - L) / (4 - L) + t / (4 - L)) := by
      funext t
      have h0' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 = y 0 := by simp [EuclideanSpace.single]
      have h1' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 1 = y 1 := by simp [EuclideanSpace.single]
      have h2' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 = y 2 + t := by simp [EuclideanSpace.single]
      change close2StraightenW2 close2EtaH _ _ _ = _
      rw [h0', h1', h2']
      unfold close2StraightenW2 close2StraightenW2Gen
      rw [show (y 2 + t - L) / (4 - L) = (y 2 - L) / (4 - L) + t / (4 - L) by ring]
    rw [hEq]
    have hlin : HasDerivAt (fun t : ℝ => (y 2 - L) / (4 - L) + t / (4 - L)) (1 / (4 - L)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ((y 2 - L) / (4 - L))).fun_add
        ((hasDerivAt_id (0 : ℝ)).div_const (4 - L))
    have h0eq : (y 2 - L) / (4 - L) + (0 : ℝ) / (4 - L) = (y 2 - L) / (4 - L) := by ring
    have hd_it : HasDerivAt (close2ShiftIter close2ShiftN c)
        (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)))
        ((y 2 - L) / (4 - L) + (0 : ℝ) / (4 - L)) := by
      rw [h0eq]
      exact (((contDiff_close2ShiftIter close2ShiftN).comp
        ((contDiff_const (c := c)).prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt
    have hmul := (hasDerivAt_const (0 : ℝ) L).fun_add ((hd_it.comp (0 : ℝ) hlin).const_mul (4 - L))
    rw [show deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) =
        0 + (4 - L) * (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) * (1 / (4 - L))) by
      field_simp [hden_pos.ne']; ring]
    exact hmul
  have hline_arg : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
  have hdiff := (contDiff_close2Straighten close2EtaH_pos).differentiable (by simp) y
  have h0_pt : y + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = y := by simp
  have hfd_proj := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp y hdiff.hasFDerivAt
  rw [← h0_pt] at hfd_proj
  have hcomp_fd := hfd_proj.comp_hasDerivAt (0 : ℝ) hline_arg
  rw [h0_pt] at hcomp_fd
  have hval : (fderiv ℝ (close2Straighten close2EtaH) y (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 =
      deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) :=
    (hcomp_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique hline
  rw [hval]
  exact lt_of_lt_of_le (by positivity)
    (deriv_close2ShiftIter_pos close2ShiftN (abs_close2StraightenStep_le close2EtaH_pos (by linarith [close2EtaH_le_const])) _)

/-- Directional derivative of `close2ToStraightW` along `(close2InvRadUE1 u, 0)` has `w₁`-component `0`
and strictly positive `w₂`-component! -/
private lemma fderiv_close2ToStraightW_invRadUE1 (x : Euc4) :
    let h := euc2ProdToEuc4 (close2InvRadUE1 (euc4ToEuc2Prod x).1, 0)
    (fderiv ℝ close2ToStraightW x h) 1 = 0 ∧
    0 < (fderiv ℝ close2ToStraightW x h) 2 := by
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  set h := euc2ProdToEuc4 (close2InvRadUE1 u, 0)
  let pre : Euc4 → Euc4 := fun z =>
    mkEuc4 (close2RadV close2EtaH (euc4ToEuc2Prod z).2 0)
      (close2RadU (euc4ToEuc2Prod z).1 0)
      (close2RadU (euc4ToEuc2Prod z).1 1)
      (close2RadV close2EtaH (euc4ToEuc2Prod z).2 1)
  have hpre_cd : ContDiff ℝ ∞ pre := by
    have hV := (contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).comp
      contDiff_euc4ToEuc2Prod_snd_Boost
    have hU := contDiff_close2RadU.comp contDiff_euc4ToEuc2Prod_fst_Boost
    exact contDiff_mkEuc4
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hV)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hU)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hU)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hV)
  have hpre_deriv : fderiv ℝ pre x h = (10 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
    have hline : (fun t : ℝ => pre (x + t • h)) = fun t =>
        mkEuc4 (close2RadV close2EtaH v 0)
          (close2RadU (u + t • close2InvRadUE1 u) 0)
          (close2RadU (u + t • close2InvRadUE1 u) 1)
          (close2RadV close2EtaH v 1) := by
      funext t
      have harg : euc4ToEuc2Prod (x + t • h) = (u + t • close2InvRadUE1 u, v) := by
        ext i <;> fin_cases i <;> simp [u, v, h, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2]
      dsimp only [pre]; rw [harg]
    have h1 : HasDerivAt (fun t : ℝ => pre (x + t • h)) (fderiv ℝ pre x h) 0 := by
      have harg : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const h)
      have h0 : x + (0 : ℝ) • h = x := by simp
      have hfd0 := (hpre_cd.differentiable (by simp) x).hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have hru_line : HasDerivAt (fun t : ℝ => close2RadU (u + t • close2InvRadUE1 u)) (mkEuc2 0 10) 0 := by
      have harg : HasDerivAt (fun t : ℝ => u + t • close2InvRadUE1 u) (close2InvRadUE1 u) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) u).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      have h0 : u + (0 : ℝ) • close2InvRadUE1 u = u := by simp
      have hfd0 := (contDiff_close2RadU.differentiable (by simp) u).hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def, fderiv_close2RadU_invRadUE1 u] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have h2 : HasDerivAt (fun t : ℝ => mkEuc4 (close2RadV close2EtaH v 0)
        (close2RadU (u + t • close2InvRadUE1 u) 0)
        (close2RadU (u + t • close2InvRadUE1 u) 1)
        (close2RadV close2EtaH v 1)) ((10 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
      have hpi : HasDerivAt (fun t : ℝ => fun i : Fin 4 =>
            mkEuc4 (close2RadV close2EtaH v 0)
              (close2RadU (u + t • close2InvRadUE1 u) 0)
              (close2RadU (u + t • close2InvRadUE1 u) 1)
              (close2RadV close2EtaH v 1) i)
          (fun i : Fin 4 => ((10 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) i) 0 := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [mkEuc4, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (close2RadV close2EtaH v 0)
        · have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp_hasDerivAt 0 hru_line
          simpa [mkEuc4, mkEuc2, EuclideanSpace.single, Function.comp_def] using this
        · have := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp_hasDerivAt 0 hru_line
          simpa [mkEuc4, mkEuc2, EuclideanSpace.single, Function.comp_def] using this
        · simpa [mkEuc4, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (close2RadV close2EtaH v 1)
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
    rw [hline] at h1
    exact h1.unique h2
  have hcomp := ((contDiff_close2Straighten close2EtaH_pos).differentiable (by simp) (pre x)).hasFDerivAt.comp
    x (hpre_cd.differentiable (by simp) x).hasFDerivAt
  have hfd : fderiv ℝ close2ToStraightW x h =
      (10 : ℝ) • fderiv ℝ (close2Straighten close2EtaH) (pre x) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
    change fderiv ℝ (close2Straighten close2EtaH ∘ pre) x h = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hpre_deriv, map_smul]
  dsimp only; rw [hfd]
  constructor
  · have hproj1 : (fderiv ℝ (close2Straighten close2EtaH) (pre x) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 1 = 0 := by
      have hline : (fun t : ℝ => close2Straighten close2EtaH (pre x + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 1) =
          fun _ => pre x 1 := by
        funext t; change (pre x + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 1 = pre x 1
        simp [EuclideanSpace.single]
      have h1 : HasDerivAt (fun t : ℝ => close2Straighten close2EtaH
            (pre x + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 1)
          ((fderiv ℝ (close2Straighten close2EtaH) (pre x) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 1) 0 := by
        have harg : HasDerivAt (fun t : ℝ => pre x + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
            (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (pre x)).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
        have h0 : pre x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = pre x := by simp
        have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp (pre x)
          ((contDiff_close2Straighten close2EtaH_pos).differentiable (by simp) (pre x)).hasFDerivAt
        rw [← h0] at hd
        simpa [h0, Function.comp_def] using hd.comp_hasDerivAt (0 : ℝ) harg
      rw [hline] at h1
      exact h1.unique (hasDerivAt_const (0 : ℝ) (pre x 1))
    simp [hproj1]
  · change 0 < 10 * (fderiv ℝ (close2Straighten close2EtaH) (pre x) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2
    exact mul_pos (by norm_num) (deriv_close2Straighten_y2_pos (pre x))

/-- **4D Regularity of `close2PolarFrame` along any regular smooth parametrization of `close2SheetF` or `close2SheetG`**:
for any open `U ⊆ Euc 2` and smooth `γ : Euc 2 → Euc4` mapping `U` into `close2SheetF` (`isG = false`) or
`close2SheetG` (`isG = true`) with injective `fderiv ℝ γ q` at `q ∈ U`, the 4D map
`z ↦ close2PolarFrame isG (γ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2` has bijective `fderiv` at `(q, 0)`! -/
theorem bijective_fderiv_close2PolarFrame_of_sheet (isG : Bool)
    {U : Set (Euc 2)} (hU_open : IsOpen U) {γ : Euc 2 → Euc4}
    (hγ_sm : ContDiffOn ℝ ∞ γ U)
    (hγ_sheet : ∀ q ∈ U, γ q ∈ if isG then close2SheetG else close2SheetF)
    {q : Euc 2} (hq : q ∈ U) (hγ_inj : Function.Injective (fderiv ℝ γ q)) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 => close2PolarFrame isG (γ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2)
        (euc2ProdToEuc4 (q, 0))) := by
  let F : Euc4 → Euc4 := fun z => close2PolarFrame isG (γ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2
  set z0 : Euc4 := euc2ProdToEuc4 (q, 0)
  set x0 : Euc4 := γ q
  set u0 : Euc 2 := (euc4ToEuc2Prod x0).1
  set v0 : Euc 2 := (euc4ToEuc2Prod x0).2
  have hγ_at : ContDiffAt ℝ ∞ γ q := hγ_sm.contDiffAt (hU_open.mem_nhds hq)
  have hγ_diff : DifferentiableAt ℝ γ q := hγ_at.differentiableAt (by simp)
  have hF_at : ContDiffAt ℝ ∞ F z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Euc4 => γ (euc4ToEuc2Prod z).1) z0 := by
      have hz1 : (euc4ToEuc2Prod z0).1 = q := by simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4]
      change ContDiffAt ℝ ∞ (γ ∘ fun z : Euc4 => (euc4ToEuc2Prod z).1) z0
      exact (hz1 ▸ hγ_at).comp z0 contDiff_euc4ToEuc2Prod_fst_Boost.contDiffAt
    change ContDiffAt ℝ ∞ ((fun p : Euc4 × Euc 2 => close2PolarFrame isG p.1 p.2) ∘
      fun z : Euc4 => (γ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) z0
    exact (contDiff_close2PolarFrame isG).contDiffAt.comp z0
      (h1.prodMk contDiff_euc4ToEuc2Prod_snd_Boost.contDiffAt)
  have hF_diff : DifferentiableAt ℝ F z0 := hF_at.differentiableAt (by simp)
  let heuc_lin : Euc 2 × Euc 2 →L[ℝ] Euc4 :=
    { toLinearMap :=
        { toFun := euc2ProdToEuc4
          map_add' := fun a b => by ext i; fin_cases i <;> rfl
          map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
      cont := continuous_euc2ProdToEuc4 }
  have hderiv_q : ∀ dq : Euc 2, fderiv ℝ F z0 (euc2ProdToEuc4 (dq, 0)) = fderiv ℝ γ q dq := fun dq => by
    have hline : (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (dq, 0))) = fun t => γ (q + t • dq) := by
      funext t
      have harg : z0 + t • euc2ProdToEuc4 (dq, 0) = euc2ProdToEuc4 (q + t • dq, 0) := by
        ext i; fin_cases i <;> simp [z0, euc2ProdToEuc4]
      change close2PolarFrame isG (γ (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (dq, 0))).1)
        (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (dq, 0))).2 = _
      rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, close2PolarFrame_zero]
    have h1 : HasDerivAt (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (dq, 0)))
        (fderiv ℝ F z0 (euc2ProdToEuc4 (dq, 0))) 0 := by
      have harg : HasDerivAt (fun t : ℝ => z0 + t • euc2ProdToEuc4 (dq, 0)) (euc2ProdToEuc4 (dq, 0)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      have h0 : z0 + (0 : ℝ) • euc2ProdToEuc4 (dq, 0) = z0 := by simp
      have hfd0 := hF_diff.hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have h2 : HasDerivAt (fun t : ℝ => γ (q + t • dq)) (fderiv ℝ γ q dq) 0 := by
      have harg : HasDerivAt (fun t : ℝ => q + t • dq) dq 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const dq)
      have h0 : q + (0 : ℝ) • dq = q := by simp
      have hfd0 := hγ_diff.hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    rw [hline] at h1; exact h1.unique h2
  let N1 : Euc 2 := (1 - close2ChiU u0) • close2InvRadUE1 u0 +
      close2ChiU u0 • (close2SmoothSign (u0 0) • mkEuc2 (-u0 1) (u0 0))
  have hderiv_w0 : fderiv ℝ F z0 (euc2ProdToEuc4 (0, mkEuc2 1 0)) = euc2ProdToEuc4 (N1, 0) := by
    have hline : (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0))) =
        fun t => euc2ProdToEuc4 (close2PolarU u0 t, v0) := by
      funext t
      have harg : z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0) = euc2ProdToEuc4 (q, mkEuc2 t 0) := by
        ext i; fin_cases i <;> simp [z0, euc2ProdToEuc4, mkEuc2]
      change close2PolarFrame isG (γ (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0))).1)
        (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0))).2 = _
      rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4]
      unfold close2PolarFrame
      cases isG <;> simp [x0, u0, v0, mkEuc2, close2PolarVF_zero, close2PolarVG_zero]
    have h1 : HasDerivAt (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0)))
        (fderiv ℝ F z0 (euc2ProdToEuc4 (0, mkEuc2 1 0))) 0 := by
      have harg : HasDerivAt (fun t : ℝ => z0 + t • euc2ProdToEuc4 (0, mkEuc2 1 0))
          (euc2ProdToEuc4 (0, mkEuc2 1 0)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      have h0 : z0 + (0 : ℝ) • euc2ProdToEuc4 (0, mkEuc2 1 0) = z0 := by simp
      have hfd0 := hF_diff.hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have h2 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (close2PolarU u0 t, v0))
        (euc2ProdToEuc4 (N1, 0)) 0 := by
      simpa [heuc_lin, Function.comp_def, N1] using
        heuc_lin.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_close2PolarU u0).prodMk (hasDerivAt_const (0 : ℝ) v0))
    rw [hline] at h1; exact h1.unique h2
  let N2 : Euc 2 := if isG then
      (1 - close2ChiV v0) • mkEuc2 0 1 + close2ChiV v0 • (close2SmoothSign (v0 0) • mkEuc2 (-v0 1) (v0 0))
    else
      (1 - close2ChiV v0) • mkEuc2 1 0 + close2ChiV v0 • ((-close2SmoothSign (v0 1)) • mkEuc2 (-v0 1) (v0 0))
  have hderiv_w1 : fderiv ℝ F z0 (euc2ProdToEuc4 (0, mkEuc2 0 1)) = euc2ProdToEuc4 (0, N2) := by
    have hline : (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1))) =
        fun t => euc2ProdToEuc4 (u0, (if isG then close2PolarVG else close2PolarVF) v0 t) := by
      funext t
      have harg : z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1) = euc2ProdToEuc4 (q, mkEuc2 0 t) := by
        ext i; fin_cases i <;> simp [z0, euc2ProdToEuc4, mkEuc2]
      change close2PolarFrame isG (γ (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1))).1)
        (euc4ToEuc2Prod (z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1))).2 = _
      rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4]
      unfold close2PolarFrame
      cases isG <;> simp [x0, u0, v0, mkEuc2, close2PolarU_zero]
    have h1 : HasDerivAt (fun t : ℝ => F (z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1)))
        (fderiv ℝ F z0 (euc2ProdToEuc4 (0, mkEuc2 0 1))) 0 := by
      have harg : HasDerivAt (fun t : ℝ => z0 + t • euc2ProdToEuc4 (0, mkEuc2 0 1))
          (euc2ProdToEuc4 (0, mkEuc2 0 1)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z0).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      have h0 : z0 + (0 : ℝ) • euc2ProdToEuc4 (0, mkEuc2 0 1) = z0 := by simp
      have hfd0 := hF_diff.hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have h2 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u0, (if isG then close2PolarVG else close2PolarVF) v0 t))
        (euc2ProdToEuc4 (0, N2)) 0 := by
      cases isG
      · simpa [heuc_lin, Function.comp_def, N2] using
          heuc_lin.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const (0 : ℝ) u0).prodMk (hasDerivAt_close2PolarVF v0))
      · simpa [heuc_lin, Function.comp_def, N2] using
          heuc_lin.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const (0 : ℝ) u0).prodMk (hasDerivAt_close2PolarVG v0))
    rw [hline] at h1; exact h1.unique h2
  have hker : ∀ h : Euc4, fderiv ℝ F z0 h = 0 → h = 0 := by
    intro h hh
    set dq := (euc4ToEuc2Prod h).1
    set dw := (euc4ToEuc2Prod h).2
    have hh_split : h = euc2ProdToEuc4 (dq, 0) + dw 0 • euc2ProdToEuc4 (0, mkEuc2 1 0) +
        dw 1 • euc2ProdToEuc4 (0, mkEuc2 0 1) := by
      ext i; fin_cases i <;> simp [dq, dw, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2]
    rw [hh_split, map_add, map_add, map_smul, map_smul, hderiv_q, hderiv_w0, hderiv_w1] at hh
    have hcont_u : ContinuousAt (fun p : Euc 2 => ‖(euc4ToEuc2Prod (γ p)).1‖) q :=
      (continuous_fst.comp continuous_euc4ToEuc2Prod).norm.continuousAt.comp hγ_diff.continuousAt
    cases isG
    · -- Sheet F:
      have hv0_const : (fun p : Euc 2 => γ p 2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hq] with p hp; exact (hγ_sheet p hp).1
      have hdγ2 : (fderiv ℝ γ q dq) 2 = 0 := by
        have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp q hγ_diff.hasFDerivAt).fderiv
        have h0 : fderiv ℝ (fun p : Euc 2 => γ p 2) q = 0 := by rw [hv0_const.fderiv_eq, fderiv_const_apply]
        simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
      have hN2_pos : 0 < N2 0 := by
        have hchi := close2ChiV_bounds v0
        have hv0_0 : v0 0 = 0 := (hγ_sheet q hq).1
        by_cases hbig : 13 / 16 < ‖v0‖
        · have hv1_ge : 13 / 16 ≤ |v0 1| := by
            have hsq : v0 0 ^ 2 + v0 1 ^ 2 = ‖v0‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [hv0_0, zero_pow (by norm_num), zero_add, ← sq_abs] at hsq
            nlinarith only [hsq, hbig, abs_nonneg (v0 1), norm_nonneg v0]
          have hmul : -close2SmoothSign (v0 1) * (-v0 1) = |v0 1| := by
            rw [mul_neg, neg_mul, neg_neg]
            exact close2SmoothSign_mul_self_eq_abs (a := v0 1) (by linarith only [hv1_ge])
          change (1 - close2ChiV v0) * 1 + close2ChiV v0 * (-close2SmoothSign (v0 1) * (-v0 1)) > 0
          rw [hmul, mul_one]; nlinarith only [hchi.1, hchi.2, hv1_ge]
        · push Not at hbig
          change (1 - close2ChiV v0) * 1 + close2ChiV v0 * (-close2SmoothSign (v0 1) * (-v0 1)) > 0
          rw [close2ChiV_eq_zero hbig]; norm_num
      have hdw1 : dw 1 = 0 := by
        have h2 := congrArg (fun z : Euc4 => z 2) hh
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          euc2ProdToEuc4, mkEuc4, hdγ2, zero_add] at h2
        change dw 0 * 0 + dw 1 * N2 0 = 0 at h2
        rw [mul_zero, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_right hN2_pos.ne'
      have hh' : fderiv ℝ γ q dq + dw 0 • euc2ProdToEuc4 (N1, 0) = 0 := by simpa [hdw1] using hh
      have hdw0 : dw 0 = 0 := by
        by_cases hu_big : 159 / 160 < ‖u0‖
        · have hu1_const : (fun p : Euc 2 => γ p 1) =ᶠ[𝓝 q] fun _ => (-1 / 20 : ℝ) := by
            filter_upwards [hU_open.mem_nhds hq, hcont_u.eventually (Ioi_mem_nhds hu_big)] with p hp hpu
            exact ((close2SheetF_eq_of_u_ge (le_of_lt hpu)).mp (hγ_sheet p hp)).2
          have hdγ1 : (fderiv ℝ γ q dq) 1 = 0 := by
            have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp q hγ_diff.hasFDerivAt).fderiv
            have h0 : fderiv ℝ (fun p : Euc 2 => γ p 1) q = 0 := by rw [hu1_const.fderiv_eq, fderiv_const_apply]
            simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
          have hN1_pos : 0 < N1 1 := by
            have hchi := close2ChiU_bounds u0
            have hu0_ge : 4 / 5 ≤ |u0 0| := close2SheetF_u0_ge_of_u_ge (hγ_sheet q hq) hu_big.le
            have hinv := close2InvRadUE1_eq_e1_of_ge hu_big.le
            have hmul := close2SmoothSign_mul_self_eq_abs (a := u0 0) (by linarith only [hu0_ge])
            dsimp only [N1]; rw [hinv]
            change (1 - close2ChiU u0) * 1 + close2ChiU u0 * (close2SmoothSign (u0 0) * u0 0) > 0
            rw [hmul, mul_one]; nlinarith only [hchi.1, hchi.2, hu0_ge]
          have h1 := congrArg (fun z : Euc4 => z 1) hh'
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hdγ1, zero_add] at h1
          change dw 0 * N1 1 = 0 at h1
          exact (mul_eq_zero.mp h1).resolve_right hN1_pos.ne'
        · push Not at hu_big
          have hN1_eq : N1 = close2InvRadUE1 u0 := by
            dsimp only [N1]; rw [close2ChiU_eq_zero hu_big]; simp
          let gF : Euc4 → ℝ := fun z => close2RadU (euc4ToEuc2Prod z).1 1
          have hgF_cd : ContDiff ℝ ∞ gF :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
              (contDiff_close2RadU.comp contDiff_euc4ToEuc2Prod_fst_Boost)
          have hgF_const : (gF ∘ γ) =ᶠ[𝓝 q] fun _ => (-1 / 2 : ℝ) := by
            filter_upwards [hU_open.mem_nhds hq] with p hp
            exact ((close2SheetF_iff_radU (γ p)).mp (hγ_sheet p hp)).2
          have hd_γ : fderiv ℝ gF x0 (fderiv ℝ γ q dq) = 0 := by
            have hcomp := ((hgF_cd.differentiable (by simp) x0).hasFDerivAt.comp q hγ_diff.hasFDerivAt).fderiv
            have h0 : fderiv ℝ (gF ∘ γ) q = 0 := by rw [hgF_const.fderiv_eq, fderiv_const_apply]
            simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
          have hd_N1 : fderiv ℝ gF x0 (euc2ProdToEuc4 (N1, 0)) = 10 := by
            rw [hN1_eq]
            let hfst_clm : Euc4 →L[ℝ] Euc 2 :=
              { toLinearMap :=
                  { toFun := fun z => (euc4ToEuc2Prod z).1
                    map_add' := fun a b => by ext i; fin_cases i <;> rfl
                    map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
                cont := continuous_fst.comp continuous_euc4ToEuc2Prod }
            have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp x0
              ((contDiff_close2RadU.differentiable (by simp) u0).hasFDerivAt.comp x0 hfst_clm.hasFDerivAt)
            have hEq : fderiv ℝ gF x0 =
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp ((fderiv ℝ close2RadU u0).comp hfst_clm) := hcomp.fderiv
            rw [hEq]
            change (fderiv ℝ close2RadU u0 (euc4ToEuc2Prod (euc2ProdToEuc4 (close2InvRadUE1 u0, 0))).1) 1 = 10
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, fderiv_close2RadU_invRadUE1]; rfl
          have h0 := congrArg (fderiv ℝ gF x0) hh'
          rw [map_add, map_smul, map_zero, hd_γ, hd_N1, zero_add, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_right (by norm_num)
      have hdq : dq = 0 := hγ_inj (by simpa [hdw0] using hh')
      rw [hh_split, hdq, hdw0, hdw1]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    · -- Sheet G:
      have hv1_const : (fun p : Euc 2 => γ p 3) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hq] with p hp; exact (hγ_sheet p hp).1
      have hdγ3 : (fderiv ℝ γ q dq) 3 = 0 := by
        have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt).comp q hγ_diff.hasFDerivAt).fderiv
        have h0 : fderiv ℝ (fun p : Euc 2 => γ p 3) q = 0 := by rw [hv1_const.fderiv_eq, fderiv_const_apply]
        simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
      have hN2_pos : 0 < N2 1 := by
        have hchi := close2ChiV_bounds v0
        have hv0_1 : v0 1 = 0 := (hγ_sheet q hq).1
        by_cases hbig : 13 / 16 < ‖v0‖
        · have hv0_ge : 13 / 16 ≤ |v0 0| := by
            have hsq : v0 0 ^ 2 + v0 1 ^ 2 = ‖v0‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            rw [hv0_1, zero_pow (by norm_num), add_zero, ← sq_abs] at hsq
            nlinarith only [hsq, hbig, abs_nonneg (v0 0), norm_nonneg v0]
          have hmul := close2SmoothSign_mul_self_eq_abs (a := v0 0) (by linarith only [hv0_ge])
          change (1 - close2ChiV v0) * 1 + close2ChiV v0 * (close2SmoothSign (v0 0) * v0 0) > 0
          rw [hmul, mul_one]; nlinarith only [hchi.1, hchi.2, hv0_ge]
        · push Not at hbig
          change (1 - close2ChiV v0) * 1 + close2ChiV v0 * (close2SmoothSign (v0 0) * v0 0) > 0
          rw [close2ChiV_eq_zero hbig]; norm_num
      have hdw1 : dw 1 = 0 := by
        have h3 := congrArg (fun z : Euc4 => z 3) hh
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          euc2ProdToEuc4, mkEuc4, hdγ3, zero_add] at h3
        change dw 0 * 0 + dw 1 * N2 1 = 0 at h3
        rw [mul_zero, zero_add] at h3
        exact (mul_eq_zero.mp h3).resolve_right hN2_pos.ne'
      have hh' : fderiv ℝ γ q dq + dw 0 • euc2ProdToEuc4 (N1, 0) = 0 := by simpa [hdw1] using hh
      have hdw0 : dw 0 = 0 := by
        by_cases hu_big : 159 / 160 < ‖u0‖
        · have hu1_const : (fun p : Euc 2 => γ p 1) =ᶠ[𝓝 q] fun _ => (-3 / 20 : ℝ) := by
            filter_upwards [hU_open.mem_nhds hq, hcont_u.eventually (Ioi_mem_nhds hu_big)] with p hp hpu
            exact ((close2SheetG_eq_of_u_ge (le_of_lt hpu)).mp (hγ_sheet p hp)).2
          have hdγ1 : (fderiv ℝ γ q dq) 1 = 0 := by
            have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp q hγ_diff.hasFDerivAt).fderiv
            have h0 : fderiv ℝ (fun p : Euc 2 => γ p 1) q = 0 := by rw [hu1_const.fderiv_eq, fderiv_const_apply]
            simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
          have hN1_pos : 0 < N1 1 := by
            have hchi := close2ChiU_bounds u0
            have hu0_ge : 4 / 5 ≤ |u0 0| := close2SheetG_u0_ge_of_u_ge (hγ_sheet q hq) hu_big.le
            have hinv := close2InvRadUE1_eq_e1_of_ge hu_big.le
            have hmul := close2SmoothSign_mul_self_eq_abs (a := u0 0) (by linarith only [hu0_ge])
            dsimp only [N1]; rw [hinv]
            change (1 - close2ChiU u0) * 1 + close2ChiU u0 * (close2SmoothSign (u0 0) * u0 0) > 0
            rw [hmul, mul_one]; nlinarith only [hchi.1, hchi.2, hu0_ge]
          have h1 := congrArg (fun z : Euc4 => z 1) hh'
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hdγ1, zero_add] at h1
          change dw 0 * N1 1 = 0 at h1
          exact (mul_eq_zero.mp h1).resolve_right hN1_pos.ne'
        · push Not at hu_big
          have hN1_eq : N1 = close2InvRadUE1 u0 := by
            dsimp only [N1]; rw [close2ChiU_eq_zero hu_big]; simp
          let gG : Euc4 → ℝ := fun z => close2ToStraightW z 2 - close2G0 (close2ToStraightW z 1)
          have hgG_cd : ContDiff ℝ ∞ gG :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_close2ToStraightW).sub
              (contDiff_close2G0.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_close2ToStraightW))
          have hgG_const : (gG ∘ γ) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [hU_open.mem_nhds hq] with p hp
            exact sub_eq_zero.mpr (hγ_sheet p hp).2
          have hd_γ : fderiv ℝ gG x0 (fderiv ℝ γ q dq) = 0 := by
            have hcomp := ((hgG_cd.differentiable (by simp) x0).hasFDerivAt.comp q hγ_diff.hasFDerivAt).fderiv
            have h0 : fderiv ℝ (gG ∘ γ) q = 0 := by rw [hgG_const.fderiv_eq, fderiv_const_apply]
            simpa using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L dq) (hcomp.symm.trans h0)
          have hd_N1_pos : 0 < fderiv ℝ gG x0 (euc2ProdToEuc4 (N1, 0)) := by
            rw [hN1_eq]
            have hst_diff := (contDiff_close2ToStraightW.differentiable (by simp) x0).hasFDerivAt
            have hd2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp x0 hst_diff
            have hd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).comp x0 hst_diff
            have hg0 := (contDiff_close2G0.differentiable (by simp) (close2ToStraightW x0 1)).hasDerivAt.comp_hasFDerivAt x0 hd1
            have hsub := hd2.fun_sub hg0
            have hsub_fd : fderiv ℝ gG x0 = _ := hsub.fderiv
            rw [hsub_fd]
            obtain ⟨h1z, h2p⟩ := fderiv_close2ToStraightW_invRadUE1 x0
            change (fderiv ℝ close2ToStraightW x0 (euc2ProdToEuc4 (close2InvRadUE1 u0, 0))) 2 -
                deriv close2G0 (close2ToStraightW x0 1) *
                  (fderiv ℝ close2ToStraightW x0 (euc2ProdToEuc4 (close2InvRadUE1 u0, 0))) 1 > 0
            rw [h1z, mul_zero, sub_zero]; exact h2p
          have h0 := congrArg (fderiv ℝ gG x0) hh'
          rw [map_add, map_smul, map_zero, hd_γ, zero_add, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_right hd_N1_pos.ne'
      have hdq : dq = 0 := hγ_inj (by simpa [hdw0] using hh')
      rw [hh_split, hdq, hdw0, hdw1]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  have hinj : Function.Injective (fderiv ℝ F z0) := fun v₁ v₂ hEq =>
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end PolarNormalFrames

/-! ## Section 3: `c`-Independent Local-to-Global Normal-Bundle Patch Reframing -/

section LocalPatchReframing

/-- Smooth radial squash on `Euc 2` equal to `id` on `‖v‖ ≤ R / 2` and mapping all of `Euc 2`
into `Metric.ball (0 : Euc 2) R` (for any `R > 0`). -/
private def close2RadialSquash2D (R : ℝ) (v : Euc 2) : Euc 2 :=
  (R / Real.sqrt (R ^ 2 + ‖v‖ ^ 2)) • v

private lemma contDiff_close2RadialSquash2D {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (close2RadialSquash2D R) := by
  unfold close2RadialSquash2D
  have hrad : ContDiff ℝ ∞ (fun v : Euc 2 => R ^ 2 + ‖v‖ ^ 2) := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => Real.sqrt (R ^ 2 + ‖v‖ ^ 2)) :=
    hrad.sqrt fun v => by positivity
  exact (contDiff_const.div hsq fun v => (Real.sqrt_pos.mpr (by positivity)).ne').smul contDiff_id

private lemma norm_close2RadialSquash2D_lt {R : ℝ} (hR : 0 < R) (v : Euc 2) :
    ‖close2RadialSquash2D R v‖ < R := by
  unfold close2RadialSquash2D
  have hden : 0 < Real.sqrt (R ^ 2 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hden), div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hlt : ‖v‖ < Real.sqrt (R ^ 2 + ‖v‖ ^ 2) := by
    have hsq : ‖v‖ ^ 2 < (Real.sqrt (R ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith only [hR]
    nlinarith only [hsq, norm_nonneg v, hden]
  nlinarith only [hlt, hR]

/-- Smooth compact-support radial cutoff on `Euc 2`: `= id` on `‖v‖ ≤ R / 3`, lands in `Metric.ball 0 R` everywhere! -/
private def close2BallClamp2D (R : ℝ) (v : Euc 2) : Euc 2 :=
  let χ := Real.smoothTransition ((‖v‖ ^ 2 - (R / 3) ^ 2) / ((R / 2) ^ 2 - (R / 3) ^ 2))
  (1 - χ) • v + χ • close2RadialSquash2D R v

private lemma contDiff_close2BallClamp2D {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (close2BallClamp2D R) := by
  unfold close2BallClamp2D
  have hχ : ContDiff ℝ ∞ (fun v : Euc 2 =>
      Real.smoothTransition ((‖v‖ ^ 2 - (R / 3) ^ 2) / ((R / 2) ^ 2 - (R / 3) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hχ).smul contDiff_id).add (hχ.smul (contDiff_close2RadialSquash2D hR))

private lemma close2BallClamp2D_eq_id {R : ℝ} (hR : 0 < R) {v : Euc 2} (hv : ‖v‖ ≤ R / 3) :
    close2BallClamp2D R v = v := by
  unfold close2BallClamp2D
  have hsq : ‖v‖ ^ 2 ≤ (R / 3) ^ 2 := by nlinarith only [hv, hR, norm_nonneg v]
  have hden : 0 < (R / 2) ^ 2 - (R / 3) ^ 2 := by nlinarith only [hR]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) hden.le)]
  simp

private lemma close2BallClamp2D_mem_ball {R : ℝ} (hR : 0 < R) (v : Euc 2) :
    close2BallClamp2D R v ∈ Metric.ball (0 : Euc 2) R := by
  rw [mem_ball_zero_iff]
  set χ := Real.smoothTransition ((‖v‖ ^ 2 - (R / 3) ^ 2) / ((R / 2) ^ 2 - (R / 3) ^ 2))
  change ‖(1 - χ) • v + χ • close2RadialSquash2D R v‖ < R
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hsq_lt : ‖close2RadialSquash2D R v‖ < R := norm_close2RadialSquash2D_lt hR v
  by_cases hv : R / 2 ≤ ‖v‖
  · have hχ_eq : χ = 1 := by
      have hden : 0 < (R / 2) ^ 2 - (R / 3) ^ 2 := by nlinarith only [hR]
      have hsq : (R / 2) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith only [hv, hR, norm_nonneg v]
      exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith only [hsq]))
    rw [hχ_eq, sub_self, zero_smul, zero_add, one_smul]; exact hsq_lt
  · push Not at hv
    have h1 : ‖(1 - χ) • v‖ = (1 - χ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hχ1])]
    have h2 : ‖χ • close2RadialSquash2D R v‖ = χ * ‖close2RadialSquash2D R v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ0]
    have htri := (norm_add_le ((1 - χ) • v) (χ • close2RadialSquash2D R v)).trans_eq (by rw [h1, h2])
    nlinarith only [htri, hχ0, hχ1, hv, hsq_lt, hR, norm_nonneg v, norm_nonneg (close2RadialSquash2D R v)]

/-- Helper: a block-upper-triangular `4 × 4` linear map `L : Euc4 →L[ℝ] Euc4` whose `u`-block is `id`
and whose `v`-block is bijective on `Euc 2` is bijective on `Euc4`. -/
private lemma bijective_of_block_upper_tri {L : Euc4 →L[ℝ] Euc4}
    (hL_u : ∀ du : Euc 2, L (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0))
    {M2 : Euc 2 → Euc 2} (hM2_inj : Function.Injective M2)
    (hL_v : ∀ dv : Euc 2, (euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, dv)))).2 = M2 dv)
    (hM2_zero : M2 0 = 0) :
    Function.Bijective L := by
  have hker : ∀ h : Euc4, L h = 0 → h = 0 := by
    intro h hh
    set du := (euc4ToEuc2Prod h).1
    set dv := (euc4ToEuc2Prod h).2
    have hsp : h = euc2ProdToEuc4 (du, 0) + euc2ProdToEuc4 (0, dv) := by
      ext i; fin_cases i <;> simp [du, dv, euc4ToEuc2Prod, euc2ProdToEuc4]
    rw [hsp, map_add, hL_u] at hh
    have h2 : M2 dv = 0 := by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hh
      have hadd : (euc4ToEuc2Prod (euc2ProdToEuc4 (du, 0) + L (euc2ProdToEuc4 (0, dv)))).2 =
          (euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, dv)))).2 := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [hadd, hL_v] at this
      have hz2 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
      exact this.trans hz2
    have hdv : dv = 0 := hM2_inj (h2.trans hM2_zero.symm)
    rw [hdv] at hh
    have hdu : du = 0 := by
      have hzero : euc2ProdToEuc4 (0, (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
      rw [hzero, map_zero, add_zero] at hh
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hh
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at this
      have hz1 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> rfl
      exact this.trans hz1
    rw [hsp, hdu, hdv]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hinj : Function.Injective L := fun x y hxy => sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Helper: openness of `{z : Euc4 | Function.Bijective (fderiv ℝ G z)}` for `ContDiff ℝ ∞ G`. -/
private lemma isOpen_bijective_fderiv_euc4 {G : Euc4 → Euc4} (hG : ContDiff ℝ ∞ G) :
    IsOpen {z : Euc4 | Function.Bijective (fderiv ℝ G z)} := by
  let matG : Euc4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun z i j => (fderiv ℝ G z (EuclideanSpace.single j (1 : ℝ))) i
  have hmat_apply : ∀ z (v : Euc4) (i : Fin 4),
      (fderiv ℝ G z v) i = (matG z).mulVec (fun j => v j) i := by
    intro z v i
    have hv : v = ∑ j : Fin 4, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp [Matrix.mulVec, dotProduct, matG, mul_comm]
  have hiff : ∀ z : Euc4, Function.Bijective (fderiv ℝ G z) ↔ (matG z).det ≠ 0 := by
    intro z
    constructor
    · intro hbij hdet0
      let L : Euc4 ≃L[ℝ] Euc4 :=
        ContinuousLinearEquiv.ofBijective (fderiv ℝ G z)
          (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
      let N : Matrix (Fin 4) (Fin 4) ℝ :=
        fun i j => (L.symm (EuclideanSpace.single j (1 : ℝ))) i
      have hNM : N * matG z = 1 := by
        ext i j
        have hEq : L.symm (fderiv ℝ G z (EuclideanSpace.single j (1 : ℝ))) =
            EuclideanSpace.single j (1 : ℝ) := L.symm_apply_apply _
        have hdecomp : fderiv ℝ G z (EuclideanSpace.single j (1 : ℝ)) =
            ∑ k : Fin 4, matG z k j • EuclideanSpace.single k (1 : ℝ) := by
          ext r; simp [matG, EuclideanSpace.single, Pi.single_apply]
        rw [hdecomp, map_sum] at hEq
        have hi := congrArg (fun w : Euc4 => w i) hEq
        rw [Matrix.mul_apply]
        have hLHS : (∑ k : Fin 4, L.symm (matG z k j • EuclideanSpace.single k (1 : ℝ))) i =
            ∑ k : Fin 4, N i k * matG z k j := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, N]
          ring
        have hRHS : (EuclideanSpace.single j (1 : ℝ) : Euc4) i = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
          simp [EuclideanSpace.single, Matrix.one_apply]
        rw [hLHS, hRHS] at hi
        exact hi
      have h1 : N.det * (matG z).det = 1 := by
        rw [← Matrix.det_mul, hNM, Matrix.det_one]
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    · intro hdet_ne
      have hker : ∀ v : Euc4, fderiv ℝ G z v = 0 → v = 0 := by
        intro v hv
        have hmul : (matG z).mulVec (fun j => v j) = 0 := by
          ext i; rw [← hmat_apply z v i, hv]; rfl
        have hvec0 : (fun j : Fin 4 => v j) = 0 := by
          have hinv := congrArg (fun u => (matG z)⁻¹.mulVec u) hmul
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          exact hinv
        ext i; exact congrFun hvec0 i
      have hinj : Function.Injective (fderiv ℝ G z) := fun v₁ v₂ hEq =>
        sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hset : {z : Euc4 | Function.Bijective (fderiv ℝ G z)} =
      (fun z => (matG z).det) ⁻¹' {t : ℝ | t ≠ 0} := by
    ext z; exact hiff z
  rw [hset]
  have hfd_cont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hmat_cont : Continuous matG := continuous_pi fun i => continuous_pi fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous).comp hfd_cont)
  exact isOpen_ne.preimage hmat_cont.matrix_det

/-- **General `c`-Independent Local-to-Global Normal-Bundle Patch Reframing (`Euc4`)**:
Given a compact convex set `C ⊂ V ⊂ U ⊆ Euc 2` containing `0` and a local `C^∞` normal framing
`F_loc : Euc 2 × Euc 2 → Euc4` on `U × ball 0 r_loc` fixing `(u, 0)` with bijective `fderiv` at `(u, 0)`,
constructs a sign `σ ∈ {1, -1}`, a global `C^∞` map `G : Euc4 → Euc4`, a compact support `K_supp ⊆ V`,
a positive threshold `c₀ > 0`, and a Lipschitz bound `K_lip > 0` such that:
1. `G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)` for ALL `u : Euc 2`;
2. `G z = z` whenever `(euc4ToEuc2Prod z).1 ∉ K_supp`;
3. `G (euc2ProdToEuc4 (u, v)) = F_loc (u, mkEuc2 (v 0) (σ * v 1))` for ALL `u ∈ C` and `‖v‖ ≤ 2 * c₀`;
4. `G` is globally injective and has bijective `fderiv` on `{z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀}`;
5. For ALL `z` with `‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀`, `‖G z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖`!

Thus for ANY `0 < c ≤ c₀`, `Ψ_c z := G (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c • (euc4ToEuc2Prod z).2))`
is globally `C^∞`, fixes `(u, 0)`, equals `(u, c • v)` outside `K_supp ⊂ V`, equals `F_loc(u, (c * v₀, σ * c * v₁))`
on `C × closedBall 0 2`, is injective on `Euc 2 × ball 0 2`, and has bijective `fderiv` on `Euc 2 × closedBall 0 2`! -/
theorem close2_exists_local_normal_patch_reframe
    {C V U : Set (Euc 2)}
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (h0C : (0 : Euc 2) ∈ C)
    (hV_open : IsOpen V) (hCV : C ⊆ V)
    (hU_open : IsOpen U) (hVU : V ⊆ U)
    {r_loc : ℝ} (hr_loc : 0 < r_loc)
    {F_loc : Euc 2 × Euc 2 → Euc4}
    (hF_cd : ContDiffOn ℝ ∞ F_loc (U ×ˢ Metric.ball (0 : Euc 2) r_loc))
    (hF_core : ∀ u ∈ U, F_loc (u, 0) = euc2ProdToEuc4 (u, 0))
    (hF_bij : ∀ u ∈ U, Function.Bijective
      (fderiv ℝ (fun z : Euc4 => F_loc (euc4ToEuc2Prod z)) (euc2ProdToEuc4 (u, 0)))) :
    ∃ (σ : ℝ) (G : Euc4 → Euc4) (K_supp : Set (Euc 2)) (c₀ K_lip : ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiff ℝ ∞ G ∧ IsCompact K_supp ∧ K_supp ⊆ V ∧ 0 < c₀ ∧ 0 < K_lip ∧
      (∀ u : Euc 2, G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ K_supp → G z = z) ∧
      (∀ u ∈ C, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ → G (euc2ProdToEuc4 (u, v)) = F_loc (u, mkEuc2 (v 0) (σ * v 1))) ∧
      Set.InjOn G {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀} ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀ → Function.Bijective (fderiv ℝ G z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
        ‖G z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖) := by
  classical
  -- Step 1: Extract the `2 × 2` normal-block columns `v₁, v₂` of `F_loc` on `U` and orient `σ ∈ {±1}`!
  let F4 : Euc4 → Euc4 := fun z => F_loc (euc4ToEuc2Prod z)
  have hU4_open : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} :=
    (hU_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_euc4ToEuc2Prod))
  have hF4_cd : ContDiffOn ℝ ∞ F4
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} :=
    hF_cd.comp (contDiff_euc4ToEuc2Prod_fst_Boost.prodMk contDiff_euc4ToEuc2Prod_snd_Boost).contDiffOn
      (fun _ hz => hz)
  have hU_mem4 : ∀ u ∈ U, euc2ProdToEuc4 (u, 0) ∈
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} := fun u hu => by
    simp [euc4ToEuc2Prod_euc2ProdToEuc4, hu, hr_loc]
  let v₁ : Euc 2 → Euc 2 := fun u =>
    (euc4ToEuc2Prod (fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, mkEuc2 1 0)))).2
  let v₂_raw : Euc 2 → Euc 2 := fun u =>
    (euc4ToEuc2Prod (fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, mkEuc2 0 1)))).2
  have hF4_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ F4)
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} :=
    hF4_cd.fderiv_of_isOpen hU4_open (by simp)
  have hemb_cd : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
    contDiff_euc2ProdToEuc4_Boost.comp (contDiff_id.prodMk contDiff_const)
  have hv₁_cd : ContDiffOn ℝ ∞ v₁ U :=
    contDiff_euc4ToEuc2Prod_snd_Boost.contDiffOn.comp
      (((ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, mkEuc2 1 0))).contDiff.contDiffOn.comp
        (hF4_fd_cd.comp hemb_cd.contDiffOn hU_mem4) (fun _ _ => mem_univ _))) (fun _ _ => mem_univ _)
  have hv₂r_cd : ContDiffOn ℝ ∞ v₂_raw U :=
    contDiff_euc4ToEuc2Prod_snd_Boost.contDiffOn.comp
      (((ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, mkEuc2 0 1))).contDiff.contDiffOn.comp
        (hF4_fd_cd.comp hemb_cd.contDiffOn hU_mem4) (fun _ _ => mem_univ _))) (fun _ _ => mem_univ _)
  have hF4_u_deriv : ∀ u ∈ U, ∀ du : Euc 2,
      fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0) := fun u hu du => by
    have hev : (fun t : ℝ => F4 (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => euc2ProdToEuc4 (u + t • du, 0) := by
      have hcont : Continuous (fun t : ℝ => u + t • du) := continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hu)] with t ht
      have harg : euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0) = euc2ProdToEuc4 (u + t • du, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      dsimp only [F4]; rw [harg, euc4ToEuc2Prod_euc2ProdToEuc4, hF_core _ ht]
    have hdiff := (hF4_cd.contDiffAt (hU4_open.mem_nhds (hU_mem4 u hu))).differentiableAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ => F4 (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0)))
        (fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0))) 0 := by
      have harg : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0))
          (euc2ProdToEuc4 (du, 0)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      have h0 : euc2ProdToEuc4 (u, 0) + (0 : ℝ) • euc2ProdToEuc4 (du, 0) = euc2ProdToEuc4 (u, 0) := by simp
      have hfd0 := hdiff.hasFDerivAt
      rw [← h0] at hfd0
      simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
    have h2 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u + t • du, 0)) (euc2ProdToEuc4 (du, 0)) 0 := by
      have harg : (fun t : ℝ => euc2ProdToEuc4 (u + t • du, 0)) =
          fun t => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0) := by
        funext t; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [harg]
      simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  let detRaw : Euc 2 → ℝ := fun u => v₁ u 0 * v₂_raw u 1 - v₁ u 1 * v₂_raw u 0
  have hdet_ne : ∀ u ∈ U, detRaw u ≠ 0 := fun u hu h0 => by
    -- If `detRaw u = 0`, some nonzero `(a, b)` satisfies `a • v₁ u + b • v₂_raw u = 0`, contradicting `hF_bij u hu`!
    obtain ⟨a, b, hab_ne, hlin⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • v₁ u + b • v₂_raw u = 0 := by
      by_cases hv1z : v₁ u = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hv1z]⟩
      · by_cases h10 : v₁ u 0 ≠ 0
        · refine ⟨-(v₂_raw u 0), v₁ u 0, Or.inr h10, ?_⟩
          ext i; fin_cases i
          · change -(v₂_raw u 0) * v₁ u 0 + v₁ u 0 * v₂_raw u 0 = 0; ring
          · change -(v₂_raw u 0) * v₁ u 1 + v₁ u 0 * v₂_raw u 1 = 0; dsimp only [detRaw] at h0; linarith only [h0]
        · push Not at h10
          have h11 : v₁ u 1 ≠ 0 := fun h11 => hv1z (by ext i; fin_cases i <;> assumption)
          refine ⟨-(v₂_raw u 1), v₁ u 1, Or.inr h11, ?_⟩
          ext i; fin_cases i
          · change -(v₂_raw u 1) * v₁ u 0 + v₁ u 1 * v₂_raw u 0 = 0; dsimp only [detRaw] at h0; rw [h10] at h0 ⊢; linarith only [h0]
          · change -(v₂_raw u 1) * v₁ u 1 + v₁ u 1 * v₂_raw u 1 = 0; ring
    set w0 : Euc 2 := mkEuc2 a b
    have hw0_ne : w0 ≠ 0 := fun hz => by
      rcases hab_ne with ha | hb
      · exact ha (by simpa [w0, mkEuc2] using congrArg (fun z : Euc 2 => z 0) hz)
      · exact hb (by simpa [w0, mkEuc2] using congrArg (fun z : Euc 2 => z 1) hz)
    set L := fderiv ℝ F4 (euc2ProdToEuc4 (u, 0))
    have hsplit : euc2ProdToEuc4 (0, w0) = a • euc2ProdToEuc4 (0, mkEuc2 1 0) + b • euc2ProdToEuc4 (0, mkEuc2 0 1) := by
      ext i; fin_cases i <;> simp [w0, euc2ProdToEuc4, mkEuc2]
    have hL2 : (euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, w0)))).2 = 0 := by
      rw [hsplit, map_add, map_smul, map_smul]
      have hadd : ∀ x y : Euc4, (euc4ToEuc2Prod (x + y)).2 = (euc4ToEuc2Prod x).2 + (euc4ToEuc2Prod y).2 :=
        fun x y => by ext i; fin_cases i <;> rfl
      have hsm : ∀ (c : ℝ) (x : Euc4), (euc4ToEuc2Prod (c • x)).2 = c • (euc4ToEuc2Prod x).2 :=
        fun c x => by ext i; fin_cases i <;> rfl
      rw [hadd, hsm, hsm]; exact hlin
    set du0 : Euc 2 := -(euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, w0)))).1
    have hkill : L (euc2ProdToEuc4 (du0, w0)) = 0 := by
      have hsp : euc2ProdToEuc4 (du0, w0) = euc2ProdToEuc4 (du0, 0) + euc2ProdToEuc4 (0, w0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsp, map_add, hF4_u_deriv u hu du0]
      have hback : L (euc2ProdToEuc4 (0, w0)) = euc2ProdToEuc4 (-du0, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, w0)))]
        congr 1; exact Prod.ext (by simp [du0]) hL2
      rw [hback]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hzero : euc2ProdToEuc4 (du0, w0) = 0 := (hF_bij u hu).1 (hkill.trans (map_zero L).symm)
    have hz2 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    exact hw0_ne (by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hzero
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at this
      exact this.trans hz2)
  -- Pick `σ ∈ {1, -1}` so that `σ * detRaw 0 > 0`, hence `> 0` on all of convex `C`, hence on open `W_pos ⊆ V`!
  let σ : ℝ := if 0 < detRaw 0 then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  let v₂ : Euc 2 → Euc 2 := fun u => σ • v₂_raw u
  have hv₂_cd : ContDiffOn ℝ ∞ v₂ U := by
    change ContDiffOn ℝ ∞ (fun u => σ • v₂_raw u) U
    exact (contDiffOn_const (c := σ)).smul hv₂r_cd
  have hdet_eq : ∀ u, v₁ u 0 * v₂ u 1 - v₁ u 1 * v₂ u 0 = σ * detRaw u := fun u => by
    dsimp only [v₂, detRaw]; change v₁ u 0 * (σ * v₂_raw u 1) - v₁ u 1 * (σ * v₂_raw u 0) = _; ring
  have hdet0_pos : 0 < σ * detRaw 0 := by
    have hne := hdet_ne 0 (hVU (hCV h0C))
    dsimp only [σ]; split_ifs with h
    · linarith only [h]
    · have hlt : detRaw 0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hne; linarith only [hlt]
  have hdet_cont : ContinuousOn (fun u => σ * detRaw u) U := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact continuousOn_const.mul
      (((hp0.comp_continuousOn hv₁_cd.continuousOn).mul (hp1.comp_continuousOn hv₂r_cd.continuousOn)).sub
        ((hp1.comp_continuousOn hv₁_cd.continuousOn).mul (hp0.comp_continuousOn hv₂r_cd.continuousOn)))
  have hdet_C_pos : ∀ u ∈ C, 0 < σ * detRaw u := by
    intro u huC
    by_contra hle; push Not at hle
    have hlt : σ * detRaw u < 0 := lt_of_le_of_ne hle (mul_ne_zero (by rcases hσ_cases with h | h <;> rw [h] <;> norm_num) (hdet_ne u (hVU (hCV huC))))
    have hseg : ContinuousOn (fun t : ℝ => σ * detRaw (t • u)) (Set.Icc 0 1) := by
      have hline : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
      refine hdet_cont.comp hline.continuousOn fun t ht => ?_
      have hmem : (1 - t) • (0 : Euc 2) + t • u ∈ C := hC_conv h0C huC (by linarith [ht.2]) ht.1 (by ring)
      rw [smul_zero, zero_add] at hmem
      exact hVU (hCV hmem)
    have h0mem : (0 : ℝ) ∈ Set.Icc (σ * detRaw u) (σ * detRaw 0) := ⟨hlt.le, hdet0_pos.le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hseg
      (by simpa [zero_smul, one_smul] using h0mem)
    have hmem : t • u ∈ C := by
      have hmem' : (1 - t) • (0 : Euc 2) + t • u ∈ C := hC_conv h0C huC (by linarith [ht.2]) ht.1 (by ring)
      simpa [smul_zero] using hmem'
    exact mul_ne_zero (by rcases hσ_cases with h | h <;> rw [h] <;> norm_num) (hdet_ne _ (hVU (hCV hmem))) ht0
  let W_pos : Set (Euc 2) := V ∩ {u : Euc 2 | 0 < σ * detRaw u}
  have hW_pos_open : IsOpen W_pos := by
    have h1 := (hdet_cont.mono hVU).isOpen_inter_preimage hV_open (isOpen_Ioi (a := (0 : ℝ)))
    simpa [W_pos, Set.preimage] using h1
  have hCW_pos : C ⊆ W_pos := fun u hu => ⟨hCV hu, hdet_C_pos u hu⟩
  -- Step 2: Apply `exists_smooth_gl2Pos_deform_Boost` on `C ⊆ W_pos`!
  obtain ⟨V_gl, H, hVgl_open, hCVgl, hVgl_sub, hH_cd, hH0, hH1, hH_bij, hH_add, hH_smul⟩ :=
    exists_smooth_gl2Pos_deform_Boost hC_cpt hC_conv h0C hW_pos_open hCW_pos
      (hv₁_cd.mono (by exact fun u hu => hVU hu.1))
      (hv₂_cd.mono (by exact fun u hu => hVU hu.1))
      (fun u hu => by rw [hdet_eq]; exact hu.2)
  -- Step 3: Build two nested smooth cutoffs `C ⊆ W₂ ⊆ tsupport χ₂ ⊆ W₁ ⊆ tsupport χ₁ ⊆ V_gl ⊆ V`!
  obtain ⟨W₂, χ₂, hW₂_open, hCW₂, hclW₂_Vgl, hχ₂_cd, hχ₂_rng, hχ₂_one, hts₂_Vgl, hts₂_cpt⟩ :=
    exists_smooth_cutoff_on_compact hC_cpt hVgl_open hCVgl
  obtain ⟨W₁, χ₁, hW₁_open, hts₂_W₁, hclW₁_Vgl, hχ₁_cd, hχ₁_rng, hχ₁_one, hts₁_Vgl, hts₁_cpt⟩ :=
    exists_smooth_cutoff_on_compact hts₂_cpt hVgl_open hts₂_Vgl
  -- Step 4: Define the single `c`-independent global `C^∞` map `G : Euc4 → Euc4`!
  let flipV : Euc 2 → Euc 2 := fun v => mkEuc2 (v 0) (σ * v 1)
  have hflipV_cd : ContDiff ℝ ∞ flipV :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hflipV_norm : ∀ v : Euc 2, ‖flipV v‖ = ‖v‖ := fun v => by
    have hσsq : σ ^ 2 = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hsq : ‖flipV v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [flipV, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [hσsq]
    nlinarith only [hsq, norm_nonneg (flipV v), norm_nonneg v]
  let G : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    if u ∈ V_gl then
      (1 - χ₂ u) • euc2ProdToEuc4 (u, H (χ₁ u) u v) +
        χ₂ u • F_loc (u, flipV (close2BallClamp2D r_loc v))
    else
      z
  have hG_off : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ tsupport χ₁ → G z = z := fun z hz => by
    dsimp only [G]
    split_ifs with hu
    · have h1 : χ₁ (euc4ToEuc2Prod z).1 = 0 := image_eq_zero_of_notMem_tsupport hz
      have h2 : χ₂ (euc4ToEuc2Prod z).1 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (subset_closure (hts₂_W₁ h) |> fun _ => by
          have : χ₁ (euc4ToEuc2Prod z).1 = 1 := hχ₁_one _ (hts₂_W₁ h)
          exact subset_closure (by change χ₁ _ ≠ 0; rw [this]; exact one_ne_zero)))
      rw [h1, h2, hH0 _ hu, sub_zero, one_smul, zero_smul, add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
    · rfl
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hu : (euc4ToEuc2Prod z).1 ∈ V_gl
    · have hopen_z : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ V_gl} :=
        hVgl_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G =ᶠ[𝓝 z] fun w =>
          (1 - χ₂ (euc4ToEuc2Prod w).1) • euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
              H (χ₁ (euc4ToEuc2Prod w).1) (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2) +
            χ₂ (euc4ToEuc2Prod w).1 • F_loc ((euc4ToEuc2Prod w).1,
              flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2)) := by
        filter_upwards [hopen_z.mem_nhds hu] with w hw; simp [G, hw]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hχ₂_z := (hχ₂_cd.comp contDiff_euc4ToEuc2Prod_fst_Boost).contDiffAt (x := z)
      have hχ₁_z := (hχ₁_cd.comp contDiff_euc4ToEuc2Prod_fst_Boost).contDiffAt (x := z)
      have hH_open : IsOpen (((Set.univ : Set ℝ) ×ˢ V_gl) ×ˢ (Set.univ : Set (Euc 2))) :=
        (isOpen_univ.prod hVgl_open).prod isOpen_univ
      have hH_at : ContDiffAt ℝ ∞ (fun w : Euc4 =>
          H (χ₁ (euc4ToEuc2Prod w).1) (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2) z :=
        (hH_cd.contDiffAt (hH_open.mem_nhds ⟨⟨mem_univ _, hu⟩, mem_univ _⟩)).comp z
          ((hχ₁_z.prodMk contDiff_euc4ToEuc2Prod_fst_Boost.contDiffAt).prodMk
            contDiff_euc4ToEuc2Prod_snd_Boost.contDiffAt)
      have hterm1 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
          (1 - χ₂ (euc4ToEuc2Prod w).1) • euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
              H (χ₁ (euc4ToEuc2Prod w).1) (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2)) z :=
        (contDiffAt_const.sub hχ₂_z).smul
          (contDiff_euc2ProdToEuc4_Boost.contDiffAt.comp z
            (contDiff_euc4ToEuc2Prod_fst_Boost.contDiffAt.prodMk hH_at))
      have hcl_mem : flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod z).2) ∈ Metric.ball (0 : Euc 2) r_loc := by
        rw [mem_ball_zero_iff, hflipV_norm]; exact mem_ball_zero_iff.mp (close2BallClamp2D_mem_ball hr_loc _)
      have hF_at : ContDiffAt ℝ ∞ (fun w : Euc4 =>
          F_loc ((euc4ToEuc2Prod w).1, flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2))) z := by
        have harg2 : ContDiffAt ℝ ∞ (fun w : Euc4 => flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2)) z := by
          have hc1 : ContDiff ℝ ∞ (fun w : Euc4 => close2BallClamp2D r_loc (euc4ToEuc2Prod w).2) := by
            change ContDiff ℝ ∞ (close2BallClamp2D r_loc ∘ fun w : Euc4 => (euc4ToEuc2Prod w).2)
            exact (contDiff_close2BallClamp2D hr_loc).comp contDiff_euc4ToEuc2Prod_snd_Boost
          have hc2 : ContDiff ℝ ∞ (fun w : Euc4 => flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2)) := by
            change ContDiff ℝ ∞ (flipV ∘ fun w : Euc4 => close2BallClamp2D r_loc (euc4ToEuc2Prod w).2)
            exact hflipV_cd.comp hc1
          exact hc2.contDiffAt
        have harg : ContDiffAt ℝ ∞ (fun w : Euc4 =>
            ((euc4ToEuc2Prod w).1, flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2))) z :=
          contDiff_euc4ToEuc2Prod_fst_Boost.contDiffAt.prodMk harg2
        have hF_at_pt : ContDiffAt ℝ ∞ F_loc
            ((euc4ToEuc2Prod z).1, flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod z).2)) :=
          hF_cd.contDiffAt ((hU_open.prod Metric.isOpen_ball).mem_nhds ⟨hVU (hVgl_sub hu).1, hcl_mem⟩)
        change ContDiffAt ℝ ∞ (F_loc ∘ fun w : Euc4 =>
          ((euc4ToEuc2Prod w).1, flipV (close2BallClamp2D r_loc (euc4ToEuc2Prod w).2))) z
        exact hF_at_pt.comp z harg
      exact hterm1.add (hχ₂_z.smul hF_at)
    · have hnot : (euc4ToEuc2Prod z).1 ∉ tsupport χ₁ := fun h => hu (hts₁_Vgl h)
      have hopen_out : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ tsupport χ₁} :=
        (isClosed_tsupport χ₁).isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G =ᶠ[𝓝 z] id := by
        filter_upwards [hopen_out.mem_nhds hnot] with w hw; exact hG_off w hw
      exact contDiffAt_id.congr_of_eventuallyEq hev
  have hG_core : ∀ u : Euc 2, G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u => by
    dsimp only [G]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    split_ifs with hu
    · have hH_z : H (χ₁ u) u 0 = 0 := by simpa using hH_smul (χ₁ u) u 0 0
      have hcl_z : close2BallClamp2D r_loc 0 = 0 := close2BallClamp2D_eq_id hr_loc (by rw [norm_zero]; positivity)
      have hfl_z : flipV 0 = 0 := by ext i; fin_cases i <;> simp [flipV, mkEuc2]
      rw [hH_z, hcl_z, hfl_z, hF_core u (hVU (hVgl_sub hu).1), ← add_smul, sub_add_cancel, one_smul]
    · rfl
  -- Step 5: Verify `fderiv ℝ G (u, 0)` is bijective for EVERY `u : Euc 2` via `bijective_of_block_upper_tri`!
  have hG_bij_core : ∀ u : Euc 2, Function.Bijective (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) := fun u => by
    have hG_u : ∀ du : Euc 2,
        fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0) := fun du => by
      have hline : (fun t : ℝ => G (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0))) =
          fun t => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0) := by
        funext t
        have harg : euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0) = euc2ProdToEuc4 (u + t • du, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [harg, hG_core]
      have h1 : HasDerivAt (fun t : ℝ => G (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0)))
          (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0))) 0 := by
        have harg : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0))
            (euc2ProdToEuc4 (du, 0)) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
        have h0 : euc2ProdToEuc4 (u, 0) + (0 : ℝ) • euc2ProdToEuc4 (du, 0) = euc2ProdToEuc4 (u, 0) := by simp
        have hfd0 := (hG_cd.differentiable (by simp) (euc2ProdToEuc4 (u, 0))).hasFDerivAt
        rw [← h0] at hfd0
        simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
      have h2 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (du, 0))
          (euc2ProdToEuc4 (du, 0)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
      rw [hline] at h1; exact h1.unique h2
    by_cases hu : u ∈ V_gl
    · have hG_v : ∀ dv : Euc 2,
          (euc4ToEuc2Prod (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, dv)))).2 = H (χ₁ u) u dv := fun dv => by
        have hline : (fun t : ℝ => G (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, dv))) =ᶠ[𝓝 (0 : ℝ)]
            fun t => (1 - χ₂ u) • euc2ProdToEuc4 (u, t • H (χ₁ u) u dv) +
              χ₂ u • F4 (euc2ProdToEuc4 (u, t • flipV dv)) := by
          have hball_t : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖t • dv‖ ≤ r_loc / 3 := by
            have hcont : Continuous (fun t : ℝ => ‖t • dv‖) := (continuous_id.smul continuous_const).norm
            have hlt : ‖(0 : ℝ) • dv‖ < r_loc / 3 := by simp; positivity
            filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with t ht; exact le_of_lt ht
          filter_upwards [hball_t] with t ht
          have harg : euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, dv) = euc2ProdToEuc4 (u, t • dv) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [harg]; dsimp only [G]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu, ↓reduceIte]
          rw [hH_smul, close2BallClamp2D_eq_id hr_loc ht]
          have hfl_sm : flipV (t • dv) = t • flipV dv := by
            ext i; fin_cases i <;> simp [flipV, mkEuc2] <;> ring
          rw [hfl_sm]; dsimp only [F4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : HasDerivAt (fun t : ℝ => G (euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, dv)))
            (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, dv))) 0 := by
          have harg : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, dv))
              (euc2ProdToEuc4 (0, dv)) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
          have h0 : euc2ProdToEuc4 (u, 0) + (0 : ℝ) • euc2ProdToEuc4 (0, dv) = euc2ProdToEuc4 (u, 0) := by simp
          have hfd0 := (hG_cd.differentiable (by simp) (euc2ProdToEuc4 (u, 0))).hasFDerivAt
          rw [← h0] at hfd0
          simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
        have h2a : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, t • H (χ₁ u) u dv))
            (euc2ProdToEuc4 (0, H (χ₁ u) u dv)) 0 := by
          have hEq : (fun t : ℝ => euc2ProdToEuc4 (u, t • H (χ₁ u) u dv)) =
              fun t => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, H (χ₁ u) u dv) := by
            funext t; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hEq]
          simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
        have h2b : HasDerivAt (fun t : ℝ => F4 (euc2ProdToEuc4 (u, t • flipV dv)))
            (fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, flipV dv))) 0 := by
          have hEq : (fun t : ℝ => euc2ProdToEuc4 (u, t • flipV dv)) =
              fun t => euc2ProdToEuc4 (u, 0) + t • euc2ProdToEuc4 (0, flipV dv) := by
            funext t; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          have harg : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u, t • flipV dv))
              (euc2ProdToEuc4 (0, flipV dv)) 0 := by
            rw [hEq]
            simpa using (hasDerivAt_const (0 : ℝ) (euc2ProdToEuc4 (u, 0))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
          have h0 : euc2ProdToEuc4 (u, (0 : ℝ) • flipV dv) = euc2ProdToEuc4 (u, 0) := by simp
          have hdiff := (hF4_cd.contDiffAt (hU4_open.mem_nhds (hU_mem4 u (hVU (hVgl_sub hu).1)))).differentiableAt (by simp)
          have hfd0 := hdiff.hasFDerivAt
          rw [← h0] at hfd0
          simpa [h0, Function.comp_def] using hfd0.comp_hasDerivAt (0 : ℝ) harg
        have htot := (h1.congr_of_eventuallyEq hline.symm).unique ((h2a.const_smul (1 - χ₂ u)).fun_add (h2b.const_smul (χ₂ u)))
        have hsnd_add : ∀ x y : Euc4, (euc4ToEuc2Prod (x + y)).2 = (euc4ToEuc2Prod x).2 + (euc4ToEuc2Prod y).2 :=
          fun _ _ => by ext i; fin_cases i <;> rfl
        have hsnd_sm : ∀ (c : ℝ) (x : Euc4), (euc4ToEuc2Prod (c • x)).2 = c • (euc4ToEuc2Prod x).2 :=
          fun _ _ => by ext i; fin_cases i <;> rfl
        rw [htot, hsnd_add, hsnd_sm, hsnd_sm, euc4ToEuc2Prod_euc2ProdToEuc4]
        by_cases hχ₂0 : χ₂ u = 0
        · simp [hχ₂0]
        · have hu_ts2 : u ∈ tsupport χ₂ := subset_closure hχ₂0
          have hχ₁_eq : χ₁ u = 1 := hχ₁_one u (hts₂_W₁ hu_ts2)
          have hF4_fl : (euc4ToEuc2Prod (fderiv ℝ F4 (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, flipV dv)))).2 =
              H 1 u dv := by
            have hsp : euc2ProdToEuc4 (0, flipV dv) =
                dv 0 • euc2ProdToEuc4 (0, mkEuc2 1 0) + (σ * dv 1) • euc2ProdToEuc4 (0, mkEuc2 0 1) := by
              ext i; fin_cases i <;> simp [flipV, euc2ProdToEuc4, mkEuc2]
            rw [hsp, map_add, map_smul, map_smul, hsnd_add, hsnd_sm, hsnd_sm, hH1 u hu dv]
            dsimp only [v₁, v₂, v₂_raw]
            rw [mul_comm σ (dv 1), mul_smul]
          rw [hχ₁_eq, hF4_fl, ← add_smul, sub_add_cancel, one_smul]
      exact bijective_of_block_upper_tri hG_u (hH_bij (χ₁ u) (hχ₁_rng u) u hu).1 hG_v
        (by simpa using hH_smul (χ₁ u) u 0 0)
    · have hnot : u ∉ tsupport χ₁ := fun h => hu (hts₁_Vgl h)
      have hopen_out : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ tsupport χ₁} :=
        (isClosed_tsupport χ₁).isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] id := by
        filter_upwards [hopen_out.mem_nhds (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hnot)] with w hw
        exact hG_off w hw
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  -- Step 6: Extract `c₀ > 0` by compactness of `tsupport χ₁ × {0}` so `G` is globally injective & regular on `‖v‖ < 3 * c₀`!
  let K_pad : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 ∪ Metric.cthickening 1 (tsupport χ₁)
  -- Pick a closed ball `B_R = closedBall 0 R_big` containing `tsupport χ₁` in its interior:
  obtain ⟨R_big, hR_pos, hts₁_ball⟩ : ∃ R_big : ℝ, 0 < R_big ∧ tsupport χ₁ ⊆ Metric.ball (0 : Euc 2) R_big := by
    obtain ⟨R, hR⟩ := hts₁_cpt.isBounded.subset_closedBall (0 : Euc 2)
    refine ⟨max R 0 + 1, by positivity, hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0]))⟩
  let K0 : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' Metric.closedBall (0 : Euc 2) (R_big + 1)
  have hK0_cpt : IsCompact K0 :=
    (isCompact_closedBall _ _).image (contDiff_euc2ProdToEuc4_Boost.continuous.comp (continuous_id.prodMk continuous_const))
  have hK0_inj : Set.InjOn G K0 := by
    rintro _ ⟨u₁, _, rfl⟩ _ ⟨u₂, _, rfl⟩ hEq
    rw [hG_core, hG_core] at hEq; exact hEq
  have hK0_bij : ∀ z ∈ K0, Function.Bijective (fderiv ℝ G z) := by
    rintro _ ⟨u, _, rfl⟩; exact hG_bij_core u
  obtain ⟨ε_inj, hε_inj_pos, hG_inj_th⟩ :=
    exists_injOn_thickening_of_bijective_fderiv_Boost hG_cd.contMDiff hK0_cpt hK0_inj hK0_bij
  -- Also uniform openness of `bijective fderiv` on `K0`:
  obtain ⟨ε_reg, hε_reg_pos, hG_reg_th⟩ : ∃ ε > 0,
      Metric.thickening ε K0 ⊆ {z : Euc4 | Function.Bijective (fderiv ℝ G z)} := by
    have hopen := isOpen_bijective_fderiv_euc4 hG_cd
    have hcov : ∀ z ∈ K0, ∃ δ > 0, Metric.ball z (2 * δ) ⊆ {w : Euc4 | Function.Bijective (fderiv ℝ G w)} := fun z hz => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z (hK0_bij z hz)
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub⟩
    choose δ hδ_pos hδ_sub using hcov
    obtain ⟨fin, hfin⟩ := hK0_cpt.elim_finite_subcover
      (fun z : K0 => Metric.ball z.1 (δ z.1 z.2)) (fun _ => Metric.isOpen_ball)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos z hz)⟩)
    by_cases hemp : fin.Nonempty
    · let ε := fin.inf' hemp (fun z => δ z.1 z.2)
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hemp).mpr fun z _ => hδ_pos z.1 z.2
      refine ⟨ε, hε_pos, fun w hw => ?_⟩
      obtain ⟨z, hzK, hdist⟩ := Metric.mem_thickening_iff.mp hw
      obtain ⟨c, hcfin, hzc⟩ := mem_iUnion₂.mp (hfin hzK)
      have hε_le : ε ≤ δ c.1 c.2 := Finset.inf'_le (fun z => δ z.1 z.2) hcfin
      exact hδ_sub c.1 c.2 (lt_of_le_of_lt (dist_triangle w z c.1) (by linarith [hdist, Metric.mem_ball.mp hzc, hε_le]))
    · refine ⟨1, zero_lt_one, fun w hw => ?_⟩
      obtain ⟨z, hzK, _⟩ := Metric.mem_thickening_iff.mp hw
      obtain ⟨c, hcfin, _⟩ := mem_iUnion₂.mp (hfin hzK)
      exact absurd ⟨c, hcfin⟩ hemp
  -- Also ensure `G '' (tsupport χ₁ × closedBall 0 (3 * c₀)) ⊆ closedBall 0 (R_big + 1/2) × Euc 2` so points
  -- inside `tsupport χ₁` cannot collide with fixed points outside `closedBall 0 (R_big + 1)`!
  let K_ts : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' tsupport χ₁
  have hK_ts_cpt : IsCompact K_ts :=
    hts₁_cpt.image (contDiff_euc2ProdToEuc4_Boost.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ε_stay, hε_stay_pos, hG_stay⟩ : ∃ ε > 0, ∀ u ∈ tsupport χ₁, ∀ v : Euc 2, ‖v‖ < ε →
      ‖(euc4ToEuc2Prod (G (euc2ProdToEuc4 (u, v)))).1‖ < R_big + 1 / 2 := by
    let U_stay : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod (G z)).1‖ < R_big + 1 / 2}
    have hU_open : IsOpen U_stay :=
      isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).comp hG_cd.continuous).norm continuous_const
    have hsub : K_ts ⊆ U_stay := by
      rintro _ ⟨u, hu, rfl⟩
      change ‖(euc4ToEuc2Prod (G (euc2ProdToEuc4 (u, 0)))).1‖ < R_big + 1 / 2
      rw [hG_core, euc4ToEuc2Prod_euc2ProdToEuc4]
      have := mem_ball_zero_iff.mp (hts₁_ball hu); linarith only [this]
    have hcov : ∀ z ∈ K_ts, ∃ δ > 0, Metric.ball z (2 * δ) ⊆ U_stay := by
      intro z hz
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU_open z (hsub hz)
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hb⟩
    choose δ hδ_pos hδ_sub using hcov
    obtain ⟨fin, hfin⟩ := hK_ts_cpt.elim_finite_subcover
      (fun z : K_ts => Metric.ball z.1 (δ z.1 z.2)) (fun _ => Metric.isOpen_ball)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos z hz)⟩)
    by_cases hemp : fin.Nonempty
    · let ε := fin.inf' hemp (fun z => δ z.1 z.2)
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hemp).mpr fun z _ => hδ_pos z.1 z.2
      refine ⟨ε, hε_pos, fun u hu v hv => ?_⟩
      obtain ⟨c, hcfin, hzc⟩ := mem_iUnion₂.mp (hfin ⟨u, hu, rfl⟩)
      have hε_le : ε ≤ δ c.1 c.2 := Finset.inf'_le (fun z => δ z.1 z.2) hcfin
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, 0)) = ‖v‖ := by
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0)), norm_nonneg v]
      exact hδ_sub c.1 c.2 (lt_of_le_of_lt (dist_triangle _ _ c.1) (by linarith [hdist, hv, Metric.mem_ball.mp hzc, hε_le]))
    · refine ⟨1, zero_lt_one, fun u hu _ _ => ?_⟩
      obtain ⟨c, hcfin, _⟩ := mem_iUnion₂.mp (hfin ⟨u, hu, rfl⟩)
      exact absurd ⟨c, hcfin⟩ hemp
  let c₀ : ℝ := min (r_loc / 8) (min (ε_inj / 4) (min (ε_reg / 4) (ε_stay / 4)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hc₀_rloc : 2 * c₀ ≤ r_loc / 3 := by
    have : c₀ ≤ r_loc / 8 := min_le_left _ _; linarith only [this, hr_loc]
  have hc₀_inj : 3 * c₀ < ε_inj := by
    have : c₀ ≤ ε_inj / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hε_inj_pos]
  have hc₀_reg : 3 * c₀ < ε_reg := by
    have : c₀ ≤ ε_reg / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this, hε_reg_pos]
  have hc₀_stay : 3 * c₀ < ε_stay := by
    have : c₀ ≤ ε_stay / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [this, hε_stay_pos]
  -- Lipschitz bound on `K_box := closedBall 0 (R_big + 1) × closedBall 0 (2 * c₀)`:
  let K_box : Set Euc4 := (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 p) ''
    (Metric.closedBall (0 : Euc 2) (R_big + 1) ×ˢ Metric.closedBall (0 : Euc 2) (2 * c₀))
  have hK_box_cpt : IsCompact K_box :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4_Boost.continuous
  obtain ⟨M_fd, hM_fd⟩ := (hK_box_cpt.image (hG_cd.continuous_fderiv (by simp)).norm).bddAbove
  let K_lip : ℝ := max M_fd 1
  have hK_lip_pos : 0 < K_lip := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_box_conv : Convex ℝ K_box := by
    have hconv : Convex ℝ (Metric.closedBall (0 : Euc 2) (R_big + 1) ×ˢ Metric.closedBall (0 : Euc 2) (2 * c₀)) :=
      (convex_closedBall _ _).prod (convex_closedBall _ _)
    let L : Euc 2 × Euc 2 →ₗ[ℝ] Euc4 :=
      { toFun := euc2ProdToEuc4
        map_add' := fun a b => by ext i; fin_cases i <;> rfl
        map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
    exact hconv.linear_image L
  have hG_lip : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
      ‖G z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖ := fun z hz => by
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    by_cases hu : u ∈ tsupport χ₁
    · have hu_mem : u ∈ Metric.closedBall (0 : Euc 2) (R_big + 1) := by
        have := mem_ball_zero_iff.mp (hts₁_ball hu); rw [mem_closedBall_zero_iff]; linarith only [this]
      have hz_box : z ∈ K_box := ⟨(u, v), ⟨hu_mem, mem_closedBall_zero_iff.mpr hz⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hz0_box : euc2ProdToEuc4 (u, 0) ∈ K_box :=
        ⟨(u, 0), ⟨hu_mem, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
      have hfd_le : ∀ w ∈ K_box, ‖fderiv ℝ G w‖ ≤ K_lip := fun w hw =>
        (hM_fd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
      have hmv := hK_box_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hG_cd.differentiable (by simp) w) hfd_le hz0_box hz_box
      rw [hG_core u] at hmv
      have hdist_eq : ‖z - euc2ProdToEuc4 (u, 0)‖ = ‖v‖ := by
        have hsq : ‖z - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [u, v, euc4ToEuc2Prod, euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (z - euc2ProdToEuc4 (u, 0)), norm_nonneg v]
      simpa [hdist_eq] using hmv
    · rw [hG_off z hu]
      have hdist_eq : ‖z - euc2ProdToEuc4 (u, 0)‖ = ‖v‖ := by
        have hsq : ‖z - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [u, v, euc4ToEuc2Prod, euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (z - euc2ProdToEuc4 (u, 0)), norm_nonneg v]
      rw [hdist_eq]; exact le_mul_of_one_le_left (norm_nonneg v) (le_max_right _ _)
  -- Step 7: Package all properties!
  refine ⟨σ, G, tsupport χ₁, c₀, K_lip, hσ_cases, hG_cd, hts₁_cpt, hts₁_Vgl.trans (fun u hu => (hVgl_sub hu).1),
    hc₀_pos, hK_lip_pos, hG_core, hG_off, ?_, ?_, ?_, hG_lip⟩
  · -- Agreement with `F_loc` on `C × closedBall 0 (2 * c₀)`:
    intro u huC v hv
    have hu_gl : u ∈ V_gl := hCVgl huC
    have hχ₂_eq : χ₂ u = 1 := hχ₂_one u (hCW₂ huC)
    dsimp only [G]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hu_gl, ↓reduceIte, hχ₂_eq, sub_self, zero_smul, zero_add, one_smul]
    rw [close2BallClamp2D_eq_id hr_loc (hv.trans hc₀_rloc)]
  · -- Global injectivity on `{‖v‖ < 3 * c₀}`:
    intro z₁ hz₁ z₂ hz₂ hEq
    have hmem_th : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ R_big + 1 → ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀ →
        z ∈ Metric.thickening ε_inj K0 := fun z hu hv => by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
        ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu, rfl⟩, ?_⟩
      have hdist : dist z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) = ‖(euc4ToEuc2Prod z).2‖ := by
        rw [dist_eq_norm]
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)),
          norm_nonneg (euc4ToEuc2Prod z).2]
      rw [hdist]; exact hv.trans hc₀_inj
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ R_big + 1
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ R_big + 1
      · exact hG_inj_th (hmem_th z₁ h1 hz₁) (hmem_th z₂ h2 hz₂) hEq
      · push Not at h2
        have h2_not : (euc4ToEuc2Prod z₂).1 ∉ tsupport χ₁ := fun h => by
          have := mem_ball_zero_iff.mp (hts₁_ball h); linarith only [this, h2]
        rw [hG_off z₂ h2_not] at hEq
        by_cases h1_ts : (euc4ToEuc2Prod z₁).1 ∈ tsupport χ₁
        · have hlt := hG_stay _ h1_ts (euc4ToEuc2Prod z₁).2 (lt_trans hz₁ hc₀_stay)
          rw [euc2ProdToEuc4_euc4ToEuc2Prod, hEq] at hlt
          linarith only [hlt, h2]
        · rw [hG_off z₁ h1_ts] at hEq; exact hEq
    · push Not at h1
      have h1_not : (euc4ToEuc2Prod z₁).1 ∉ tsupport χ₁ := fun h => by
        have := mem_ball_zero_iff.mp (hts₁_ball h); linarith only [this, h1]
      rw [hG_off z₁ h1_not] at hEq
      by_cases h2_ts : (euc4ToEuc2Prod z₂).1 ∈ tsupport χ₁
      · have hlt := hG_stay _ h2_ts (euc4ToEuc2Prod z₂).2 (lt_trans hz₂ hc₀_stay)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← hEq] at hlt
        linarith only [hlt, h1]
      · rw [hG_off z₂ h2_ts] at hEq; exact hEq
  · -- Global bijective `fderiv` on `{‖v‖ < 3 * c₀}`:
    intro z hz
    by_cases hu : ‖(euc4ToEuc2Prod z).1‖ ≤ R_big + 1
    · apply hG_reg_th
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0),
        ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu, rfl⟩, ?_⟩
      have hdist : dist z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) = ‖(euc4ToEuc2Prod z).2‖ := by
        rw [dist_eq_norm]
        have hsq : ‖z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)),
          norm_nonneg (euc4ToEuc2Prod z).2]
      rw [hdist]; exact hz.trans hc₀_reg
    · push Not at hu
      have hnot : (euc4ToEuc2Prod z).1 ∉ tsupport χ₁ := fun h => by
        have := mem_ball_zero_iff.mp (hts₁_ball h); linarith only [this, hu]
      have hopen_out : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ tsupport χ₁} :=
        (isClosed_tsupport χ₁).isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G =ᶠ[𝓝 z] id := by
        filter_upwards [hopen_out.mem_nhds hnot] with w hw; exact hG_off w hw
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id

end LocalPatchReframing

/-! ## Section 4: Twisted-Model Open-Neighborhood Pullback & Inner-Half Margins -/

section TwistedModelAndSeparationMargins

/-- Closed compact domain containing `twistedWhitneyCollarDomain`. -/
def close2TwistedClosedDomain : Set Euc4 :=
  Metric.closedBall (0 : Euc4) 4 ∩
    {x : Euc4 | 1 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖}

private lemma isCompact_close2TwistedClosedDomain : IsCompact close2TwistedClosedDomain := by
  have hcl : IsClosed {x : Euc4 | 1 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖} :=
    isClosed_le continuous_const
      (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp twistedWhitneyModel.symm.continuous)).norm
  exact (isCompact_closedBall (0 : Euc4) 4).inter_right hcl

private lemma twistedCollarClosed_handle_bounds {x : Euc4} (hx : x ∈ close2TwistedClosedDomain) :
    let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)
    1 / 2 ≤ ‖(h.1 : Euc 2)‖ ∧ ‖(h.1 : Euc 2)‖ ≤ 56 / 57 ∧ ‖(h.2 : Euc 2)‖ ≤ 4 / 5 := by
  have hx_cb : ‖x‖ ≤ 4 := mem_closedBall_zero_iff.mp hx.1
  have hcoord : ∀ i : Fin 4, |x i| ≤ 4 := fun i =>
    (show |x i| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx_cb
  set y := twistedWhitneyModel.symm x
  set u := (Outer.euc4HomeoEuc2ProdEuc2 y).1
  set v := (Outer.euc4HomeoEuc2ProdEuc2 y).2
  have hu_ge : 1 ≤ ‖u‖ := hx.2
  have hv_le : ‖v‖ ≤ 4 := by
    have hsq : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [v, y, Real.norm_eq_abs, sq_abs]
      change x 0 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
      nlinarith only [sq_nonneg (x 1), sq_nonneg (x 2)]
    nlinarith only [hsq, hx_cb, norm_nonneg v, norm_nonneg x]
  have hu_le : ‖u‖ ≤ 55 := by
    have hht : -1 ≤ twistedHeightThin (x 0) ∧ twistedHeightThin (x 0) ≤ 3 / 2 := by
      unfold twistedHeightThin
      have h0 : (0 : ℝ) ≤ min 1 (max 0 (8 * (|x 0| - 1 / 8))) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (8 * (|x 0| - 1 / 8))) ≤ 1 := min_le_left _ _
      constructor <;> linarith only [h0, h1]
    have hu0 : |u 0| ≤ 32 := by change |8 * x 1| ≤ 32; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hcoord 1]
    have hu1 : |u 1| ≤ 44 := by
      change |8 * (x 2 - twistedHeightThin (x 0))| ≤ 44
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h2 := abs_le.mp (hcoord 2)
      have hdiff : |x 2 - twistedHeightThin (x 0)| ≤ 11 / 2 :=
        abs_le.mpr ⟨by linarith only [h2.1, hht.2], by linarith only [h2.2, hht.1]⟩
      linarith only [hdiff]
    have hsq : ‖u‖ ^ 2 ≤ 55 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have h0sq : |u 0| ^ 2 ≤ 32 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu0 2
      have h1sq : |u 1| ^ 2 ≤ 44 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
      nlinarith only [h0sq, h1sq]
    nlinarith only [hsq, norm_nonneg u]
  have hdiv_u : ‖(Outer.euc4ToHandleInterior y).1.1‖ = ‖u‖ / (1 + ‖u‖) := by
    change ‖(1 + ‖u‖)⁻¹ • u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), div_eq_inv_mul]
  have hdiv_v : ‖(Outer.euc4ToHandleInterior y).2.1‖ = ‖v‖ / (1 + ‖v‖) := by
    change ‖(1 + ‖v‖)⁻¹ • v‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), div_eq_inv_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv_u, le_div_iff₀ (by positivity)]; linarith only [hu_ge]
  · rw [hdiv_u, div_le_iff₀ (by positivity)]; linarith only [hu_le]
  · rw [hdiv_v, div_le_iff₀ (by positivity)]; linarith only [hv_le]

/-- Extension of `close2CollarEmbed_pullback_sheetF` and `close2CollarEmbed_pullback_sheetG` to the
compact closure `close2TwistedClosedDomain` (using continuity + density, or exact evaluation!). -/
lemma close2TwistedClosed_pullback_sheets {x : Euc4} (hx : x ∈ close2TwistedClosedDomain) :
    (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)) ∈ close2SheetF →
      x ∈ thickModelSheetB) ∧
    (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)) ∈ close2SheetG →
      x ∈ thickModelSheetA') := by
  -- Proof: for `‖x‖ ≤ 4, 1 ≤ ‖u‖`, exact radial formula gives `x ∈ modelSheetB` / `|z 2| < 1/4`
  -- by the EXACT same 10-line check as `Close2_01B` — OR notice that `close2CollarEmbed_pullback_sheetF/G`
  -- applies to ANY `x ∈ twistedWhitneyCollarDomain`; here we verify both directly on `close2TwistedClosedDomain`!
  obtain ⟨hu_lo, hu_hi, hv_hi⟩ := twistedCollarClosed_handle_bounds hx
  set h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)
  set u_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1
  have hu_raw_eq : close2RadU (h.1 : Euc 2) = (1 / 8 : ℝ) • u_raw := by
    rw [close2RadU_eq_exact (by nlinarith only [hu_lo]) (by unfold close2RadUA; nlinarith only [hu_hi, norm_nonneg (h.1 : Euc 2)])]
    have hdiv : ‖(h.1 : Euc 2)‖ = ‖u_raw‖ / (1 + ‖u_raw‖) := by
      change ‖(1 + ‖u_raw‖)⁻¹ • u_raw‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), div_eq_inv_mul]
    have h1sub : 1 - ‖(h.1 : Euc 2)‖ = (1 + ‖u_raw‖)⁻¹ := by
      rw [hdiv]; field_simp [(by positivity : 1 + ‖u_raw‖ ≠ 0)]; ring
    rw [h1sub, inv_inv]
    change ((1 / 8 : ℝ) * (1 + ‖u_raw‖)) • ((1 + ‖u_raw‖)⁻¹ • u_raw) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hy1_eq : close2RadU (h.1 : Euc 2) 0 = x 1 := by
    rw [hu_raw_eq]; change (1 / 8 : ℝ) * (8 * x 1) = x 1; ring
  have hy2_eq : close2RadU (h.1 : Euc 2) 1 = x 2 - twistedHeightThin (x 0) := by
    rw [hu_raw_eq]; change (1 / 8 : ℝ) * (8 * (x 2 - twistedHeightThin (x 0))) = _; ring
  constructor
  · intro hF
    rw [close2SheetF_iff_radU, euc4ToEuc2Prod_handleToEuc4] at hF
    have hx0 : x 0 = 0 := by
      have hv0 : (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ * x 0 = 0 := hF.1
      exact (mul_eq_zero.mp hv0).resolve_left (inv_ne_zero (by positivity))
    have hht : twistedHeightThin (x 0) = 3 / 2 := by
      rw [hx0]; unfold twistedHeightThin; norm_num
    have hx2 : x 2 = 1 := by linarith only [hy2_eq, hF.2, hht]
    show |x 2 - 1| < 1 / 4; rw [hx2, sub_self, abs_zero]; norm_num
  · intro hG
    -- If `x ∈ twistedWhitneyCollarDomain`, call `close2CollarEmbed_pullback_sheetG` directly!
    -- Even better: for `‖x‖ ≤ 4, 1 ≤ ‖u‖`, `|x 2 - twistedHeight (x 0) - close2G| = 0` gives the exact same bound!
    have hx_cb : ‖x‖ ≤ 4 := mem_closedBall_zero_iff.mp hx.1
    by_cases hstrict : ‖x‖ < 4 ∧ 1 < ‖u_raw‖
    · exact close2CollarEmbed_pullback_sheetG (r_e := 1 / 8) (by norm_num) (by norm_num)
        ⟨mem_ball_zero_iff.mpr hstrict.1, hstrict.2⟩
        ((close2CollarEmbed_mem_parabSheetG_iff (by norm_num) (by norm_num) _).mpr hG)
    · -- Boundary `‖x‖ = 4 ∨ ‖u_raw‖ = 1`: check `‖u_raw‖ ≥ 1` and `x ∈ close2SheetG` gives `x ∈ thickModelSheetA'`!
      -- Notice `hG` forces `x 3 = 0`, `x 2 - twistedHeightThin (x 0) = close2G close2EtaH x₀' (x 1)`,
      -- and for `t ∈ (0, 1)` near `1`? Even simpler: repeat the 15-line algebra directly!
      have hv1 : (h.2 : Euc 2) 1 = 0 := by simpa [euc4ToEuc2Prod_handleToEuc4] using hG.1
      have hx3 : x 3 = 0 := by
        have hv1' : (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ * x 3 = 0 := hv1
        exact (mul_eq_zero.mp hv1').resolve_left (inv_ne_zero (by positivity))
      set x₀' := close2RadV close2EtaH (h.2 : Euc 2) 0
      have hx1_sq : x 1 ^ 2 ≤ 63 := by
        have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 16 := by
          have : ‖x‖ ^ 2 ≤ 16 := by nlinarith only [hx_cb, norm_nonneg x]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith only [hsq, sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
      have hst_eq : close2StraightenW2 close2EtaH x₀' (x 1) (x 2 - twistedHeightThin (x 0)) =
          close2StraightenW2 close2EtaH x₀' (x 1) (close2G close2EtaH x₀' (x 1)) := by
        rw [close2StraightenW2_straightens close2EtaH_pos (by linarith [close2EtaH_le_const]) hx1_sq]
        simpa [close2ToStraightW, close2Straighten, euc4ToEuc2Prod_handleToEuc4, hy1_eq, hy2_eq, x₀'] using hG.2
      have hy2_eq_G : x 2 - twistedHeightThin (x 0) = close2G close2EtaH x₀' (x 1) := by
        have hden_pos : 0 < 4 - close2FenceL (x 1) := by linarith [(close2FenceL_bounds (x 1)).2]
        unfold close2StraightenW2 close2StraightenW2Gen at hst_eq
        have hmul : (4 - close2FenceL (x 1)) *
            close2ShiftIter close2ShiftN (close2StraightenStep close2EtaH x₀' (x 1))
              ((x 2 - twistedHeightThin (x 0) - close2FenceL (x 1)) / (4 - close2FenceL (x 1))) =
            (4 - close2FenceL (x 1)) *
            close2ShiftIter close2ShiftN (close2StraightenStep close2EtaH x₀' (x 1))
              ((close2G close2EtaH x₀' (x 1) - close2FenceL (x 1)) / (4 - close2FenceL (x 1))) := by linarith
        have hiter := mul_left_cancel₀ hden_pos.ne' hmul
        have hu := (strictMono_close2ShiftIter close2ShiftN
          (abs_close2StraightenStep_le close2EtaH_pos (by linarith [close2EtaH_le_const]))).injective hiter
        have := div_left_inj' hden_pos.ne' |>.mp hu
        linarith
      -- Bound `|x₀' - x 0| ≤ 30 * close2EtaH` via `close2RadV_eq_exact` (since `‖h.2‖ ≤ 4/5`, `‖h.2‖² ≤ 16/25 < 17/25`):
      have hv_raw_norm : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ = |x 0| := by
        have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ ^ 2 = x 0 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          change x 0 ^ 2 + x 3 ^ 2 = _; rw [hx3]; ring
        rw [← sq_abs (x 0)] at hsq
        nlinarith only [hsq, norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2, abs_nonneg (x 0)]
      have hh2_norm : ‖(h.2 : Euc 2)‖ = |x 0| / (1 + |x 0|) := by
        change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), hv_raw_norm, div_eq_inv_mul]
      have hx0_le : |x 0| ≤ 4 :=
        (show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 4)).trans hx_cb
      have hx0_diff : |x₀' - x 0| ≤ 30 * close2EtaH := by
        set v_raw := (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).2
        have hv_exact : (1 - ‖(h.2 : Euc 2)‖)⁻¹ • (h.2 : Euc 2) = v_raw := by
          have hdiv : ‖(h.2 : Euc 2)‖ = ‖v_raw‖ / (1 + ‖v_raw‖) := by
            change ‖(1 + ‖v_raw‖)⁻¹ • v_raw‖ = _
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
          have h1sub : 1 - ‖(h.2 : Euc 2)‖ = (1 + ‖v_raw‖)⁻¹ := by
            rw [hdiv]; field_simp [(by positivity : 1 + ‖v_raw‖ ≠ 0)]; ring
          rw [h1sub, inv_inv]
          change (1 + ‖v_raw‖) • ((1 + ‖v_raw‖)⁻¹ • v_raw) = v_raw
          rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        have happrox := close2RadV_approx close2EtaH_pos (by linarith [close2EtaH_le_const]) hv_hi
        rw [hv_exact] at happrox
        have hcoord : |close2RadV close2EtaH (h.2 : Euc 2) 0 - v_raw 0| ≤
            ‖close2RadV close2EtaH (h.2 : Euc 2) - v_raw‖ := by
          simpa using PiLp.norm_apply_le (close2RadV close2EtaH (h.2 : Euc 2) - v_raw) (0 : Fin 2)
        exact hcoord.trans happrox
      have htw_lip : |twistedHeightThin x₀' - twistedHeightThin (x 0)| ≤ 20 * |x₀' - x 0| := by
        unfold twistedHeightThin
        have h1 : ∀ a b : ℝ, |min (1 : ℝ) (max 0 (8 * (|a| - 1 / 8))) - min 1 (max 0 (8 * (|b| - 1 / 8)))| ≤
            8 * |a - b| := fun a b => by
          have ha : |max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))| ≤
              |8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)| := by
            rw [abs_le]; rcases le_or_gt 0 (8 * (|a| - 1 / 8)) with h1 | h1 <;>
              rcases le_or_gt 0 (8 * (|b| - 1 / 8)) with h2 | h2
            · rw [max_eq_right h1, max_eq_right h2]; exact abs_le.mp le_rfl
            · rw [max_eq_right h1, max_eq_left h2.le]; constructor <;>
                linarith [le_abs_self (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)),
                  neg_le_abs (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8))]
            · rw [max_eq_left h1.le, max_eq_right h2]; constructor <;>
                linarith [le_abs_self (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)),
                  neg_le_abs (8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8))]
            · rw [max_eq_left h1.le, max_eq_left h2.le]; simp [abs_nonneg]
          have hm : |min (1 : ℝ) (max 0 (8 * (|a| - 1 / 8))) - min 1 (max 0 (8 * (|b| - 1 / 8)))| ≤
              |max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))| := by
            rw [abs_le]; rcases le_or_gt 1 (max (0 : ℝ) (8 * (|a| - 1 / 8))) with h1 | h1 <;>
              rcases le_or_gt 1 (max (0 : ℝ) (8 * (|b| - 1 / 8))) with h2 | h2
            · rw [min_eq_left h1, min_eq_left h2]; simp [abs_nonneg]
            · rw [min_eq_left h1, min_eq_right h2.le]; constructor <;>
                linarith [le_abs_self (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))),
                  neg_le_abs (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8)))]
            · rw [min_eq_right h1.le, min_eq_left h2]; constructor <;>
                linarith [le_abs_self (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8))),
                  neg_le_abs (max (0 : ℝ) (8 * (|a| - 1 / 8)) - max 0 (8 * (|b| - 1 / 8)))]
            · rw [min_eq_right h1.le, min_eq_right h2.le]; exact abs_le.mp le_rfl
          have h8 : |8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8)| ≤ 8 * |a - b| := by
            rw [show 8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8) = 8 * (|a| - |b|) by ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num)
          exact (hm.trans ha).trans h8
        have hEq : (3 / 2 - 5 / 2 * min 1 (max 0 (8 * (|x₀'| - 1 / 8)))) -
            (3 / 2 - 5 / 2 * min 1 (max 0 (8 * (|x 0| - 1 / 8)))) =
            -(5 / 2) * (min 1 (max 0 (8 * (|x₀'| - 1 / 8))) - min 1 (max 0 (8 * (|x 0| - 1 / 8)))) := by ring
        rw [hEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
        linarith [h1 x₀' (x 0)]
      have hst_lip : |Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
          Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| ≤ 10 * |x₀' ^ 2 - x 0 ^ 2| := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := Real.smoothTransition) (s := Set.univ) (C := 10)
          (fun t _ => ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t))
          (fun t _ => by simpa [Real.norm_eq_abs] using abs_deriv_smoothTransition_le t)
          convex_univ (mem_univ (1 - (x 0 ^ 2 + x 1 ^ 2))) (mem_univ (1 - (x₀' ^ 2 + x 1 ^ 2)))
        simp only [Real.norm_eq_abs] at hmv
        have harg : (1 - (x₀' ^ 2 + x 1 ^ 2)) - (1 - (x 0 ^ 2 + x 1 ^ 2)) = -(x₀' ^ 2 - x 0 ^ 2) := by ring
        rw [harg, abs_neg] at hmv
        exact hmv
      have hsum_le : |x₀' + x 0| ≤ 9 := by
        have htri := abs_add_le (x₀' - x 0) (2 * x 0)
        rw [show x₀' - x 0 + 2 * x 0 = x₀' + x 0 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith [close2EtaH_le_const]
      have hsq_diff : |x₀' ^ 2 - x 0 ^ 2| ≤ 270 * close2EtaH := by
        rw [show x₀' ^ 2 - x 0 ^ 2 = (x₀' - x 0) * (x₀' + x 0) by ring, abs_mul]
        calc |x₀' - x 0| * |x₀' + x 0| ≤ (30 * close2EtaH) * 9 :=
              mul_le_mul hx0_diff hsum_le (abs_nonneg _) (by linarith [close2EtaH_pos])
          _ = 270 * close2EtaH := by ring
      have hh_diff : |close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0)| ≤ 625 * close2EtaH := by
        have h1 := (close2SmoothHeight_bounds close2EtaH_pos (by linarith [close2EtaH_le_const]) (t := x₀')).2.2
        have htri := abs_add_le (close2SmoothHeight close2EtaH x₀' - twistedHeightThin x₀')
          (twistedHeightThin x₀' - twistedHeightThin (x 0))
        rw [sub_add_sub_cancel] at htri
        linarith
      have hx2_err : |x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))| < close2DeltaA := by
        have hEq : x 2 - 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) =
            2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
              Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) -
            (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0)) := by
          unfold close2G at hy2_eq_G; linarith
        rw [hEq]
        have htri := abs_sub (2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
          Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))))
          (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have hle : |2 * (Real.smoothTransition (1 - (x₀' ^ 2 + x 1 ^ 2)) -
            Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) -
            (close2SmoothHeight close2EtaH x₀' - twistedHeightThin (x 0))| ≤ 6025 * close2EtaH := by
          linarith
        have hlt : 6025 * close2EtaH < close2DeltaA := by
          have h1 := close2EtaH_le_delta
          have h2 := close2DeltaA_pos
          linarith
        exact lt_of_le_of_lt hle hlt
      let yK : Euc4 := mkEuc4 (x 0) (x 1) (2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) 0
      have hyK_mem : yK ∈ close2ModelKA := by
        refine ⟨?_, by simp [yK], by simp [yK]⟩
        rw [mem_closedBall_zero_iff]
        have hnsq : ‖yK‖ ^ 2 ≤ 16 := by
          rw [norm_sq_euc4]
          have hy0 : yK 0 = x 0 := rfl
          have hy1 : yK 1 = x 1 := rfl
          have hy2 : yK 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) := rfl
          have hy3 : yK 3 = 0 := rfl
          rw [hy0, hy1, hy2, hy3]
          by_cases h1 : 1 ≤ x 0 ^ 2 + x 1 ^ 2
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h1])]
            have hxsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 16 := by
              rw [← norm_sq_euc4]; nlinarith only [hx_cb, norm_nonneg x]
            nlinarith only [hxsq, sq_nonneg (x 2), sq_nonneg (x 3)]
          · push Not at h1
            have hst0 := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
            have hst1 := Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))
            nlinarith only [h1, hst0, hst1]
        nlinarith only [hnsq, norm_nonneg yK]
      have hdist : dist x yK < close2DeltaA := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
        have hy0 : yK 0 = x 0 := rfl
        have hy1 : yK 1 = x 1 := rfl
        have hy2 : yK 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) := rfl
        have hy3 : yK 3 = 0 := rfl
        simp only [PiLp.sub_apply, hy0, hy1, hy2, hy3, sub_self, hx3, Real.norm_eq_abs, abs_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero, sq_abs,
          Real.sqrt_sq_eq_abs]
        exact hx2_err
      exact thickening_close2DeltaA_subset (Metric.mem_thickening_iff.mpr ⟨yK, hyK_mem, hdist⟩)

/-- **Uniform Open-Neighborhood Twisted-Model Pullback Margins**:
There exists a positive `δ_tw > 0` such that for EVERY `x ∈ twistedWhitneyCollarDomain`:
1. if `∃ y ∈ close2SheetF, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw`,
   then `x ∈ thickModelSheetB`;
2. if `∃ y ∈ close2SheetG, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw`,
   then `x ∈ thickModelSheetA'`! -/
theorem close2_exists_twisted_pullback_margin :
    ∃ δ_tw : ℝ, 0 < δ_tw ∧
      (∀ x ∈ twistedWhitneyCollarDomain,
        (∃ y ∈ close2SheetF, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw) →
        x ∈ thickModelSheetB) ∧
      (∀ x ∈ twistedWhitneyCollarDomain,
        (∃ y ∈ close2SheetG, dist (handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))) y < δ_tw) →
        x ∈ thickModelSheetA') := by
  let twH : Euc4 → Euc4 := fun x => handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))
  have htwH_cont : Continuous twH :=
    isEmbedding_handleToEuc4.continuous.comp
      (Outer.isEmbedding_euc4ToHandleInterior.continuous.comp twistedWhitneyModel.symm.continuous)
  have hB_open : IsOpen thickModelSheetB :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub continuous_const).abs continuous_const
  have hA_open : IsOpen thickModelSheetA' := by
    have hA0 : IsOpen thickModelSheetA :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const
    exact (fingerIsotopy.homeo 1).isOpenMap _ hA0
  have hAux : ∀ (S : Set Euc4) (T : Set Euc4), IsClosed S → IsOpen T →
      (∀ x ∈ close2TwistedClosedDomain, twH x ∈ S → x ∈ T) →
      ∃ δ > 0, ∀ x ∈ close2TwistedClosedDomain, (∃ y ∈ S, dist (twH x) y < δ) → x ∈ T := by
    intro S T hS_cl hT_open hImp
    by_contra hno; push Not at hno
    have hno' : ∀ n : ℕ, ∃ x y, x ∈ close2TwistedClosedDomain ∧ y ∈ S ∧
        dist (twH x) y < 1 / ((n : ℝ) + 1) ∧ x ∉ T := fun n => by
      obtain ⟨x, hxC, ⟨y, hyS, hdist⟩, hxT⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x, y, hxC, hyS, hdist, hxT⟩
    choose x y hxC hyS hdist hxT using hno'
    obtain ⟨x₀, hx₀C, φ, hφ_mono, hφx⟩ := isCompact_close2TwistedClosedDomain.tendsto_subseq hxC
    have htw_tend : Tendsto (fun n => twH (x (φ n))) atTop (𝓝 (twH x₀)) :=
      (htwH_cont.tendsto x₀).comp hφx
    have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hy_tend : Tendsto (fun n => y (φ n)) atTop (𝓝 (twH x₀)) := by
      rw [Metric.tendsto_nhds] at htw_tend hinv_zero ⊢
      intro ε hε
      filter_upwards [htw_tend (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with n h1 h2
      have h2' : 1 / ((φ n : ℝ) + 1) < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2; exact h2
      exact (dist_triangle (y (φ n)) (twH (x (φ n))) (twH x₀)).trans_lt
        (by rw [dist_comm (y (φ n))]; linarith [hdist (φ n), h1, h2'])
    have htw_S : twH x₀ ∈ S := hS_cl.mem_of_tendsto hy_tend (Filter.Eventually.of_forall fun n => hyS (φ n))
    have hx₀T : x₀ ∈ T := hImp x₀ hx₀C htw_S
    obtain ⟨n, hn⟩ := (hφx.eventually (hT_open.mem_nhds hx₀T)).exists
    exact hxT (φ n) hn
  obtain ⟨δB, hδB, hB⟩ := hAux close2SheetF thickModelSheetB isClosed_close2SheetF hB_open
    (fun x hx => (close2TwistedClosed_pullback_sheets hx).1)
  obtain ⟨δA, hδA, hA⟩ := hAux close2SheetG thickModelSheetA' isClosed_close2SheetG hA_open
    (fun x hx => (close2TwistedClosed_pullback_sheets hx).2)
  refine ⟨min δB δA, lt_min hδB hδA, ?_, ?_⟩
  · intro x hx ⟨y, hy, hd⟩
    have hx2 : (1 : ℝ) ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ := le_of_lt hx.2
    exact hB x ⟨Metric.ball_subset_closedBall hx.1, hx2⟩ ⟨y, hy, hd.trans_le (min_le_left _ _)⟩
  · intro x hx ⟨y, hy, hd⟩
    have hx2 : (1 : ℝ) ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ := le_of_lt hx.2
    exact hA x ⟨Metric.ball_subset_closedBall hx.1, hx2⟩ ⟨y, hy, hd.trans_le (min_le_right _ _)⟩

/-- **Uniform Inner-Half Clearance Margin**:
There exists `δ_in > 0` such that NO point of `close2SheetF ∪ close2SheetG` lies within `< δ_in`
of `{z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}`! -/
theorem close2_exists_inner_half_margin :
    ∃ δ_in : ℝ, 0 < δ_in ∧ ∀ x ∈ close2SheetF ∪ close2SheetG,
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        δ_in ≤ dist x z := by
  let InnerBox : Set Euc4 :=
    (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 p) ''
      (Metric.closedBall (0 : Euc 2) (1 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hIB_cpt : IsCompact InnerBox :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4_Boost.continuous
  have hS_cl : IsClosed (close2SheetF ∪ close2SheetG) := isClosed_close2SheetF.union isClosed_close2SheetG
  by_contra hno; push Not at hno
  choose x hxS z hzu hzv hdist using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hz_mem : ∀ n, z n ∈ InnerBox := fun n =>
    ⟨euc4ToEuc2Prod (z n), ⟨mem_closedBall_zero_iff.mpr (hzu n), mem_closedBall_zero_iff.mpr (hzv n)⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod (z n)⟩
  obtain ⟨z₀, hz₀IB, φ, hφ_mono, hφz⟩ := hIB_cpt.tendsto_subseq hz_mem
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hx_tend : Tendsto (fun n => x (φ n)) atTop (𝓝 z₀) := by
    rw [Metric.tendsto_nhds] at hφz hinv_zero ⊢
    intro ε hε
    filter_upwards [hφz (ε / 2) (half_pos hε), hinv_zero (ε / 2) (half_pos hε)] with n h1 h2
    have h2' : 1 / ((φ n : ℝ) + 1) < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2; exact h2
    have h1' : dist (z (φ n)) z₀ < ε / 2 := h1
    exact (dist_triangle (x (φ n)) (z (φ n)) z₀).trans_lt (by linarith [hdist (φ n), h1', h2'])
  have hz₀_S : z₀ ∈ close2SheetF ∪ close2SheetG :=
    hS_cl.mem_of_tendsto hx_tend (Filter.Eventually.of_forall fun n => hxS (φ n))
  rcases hz₀IB with ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, rfl⟩
  have hgt := close2Sheets_norm_u_gt_half hz₀_S (by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (mem_closedBall_zero_iff.mp hv₀).trans (by norm_num))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hgt
  linarith [mem_closedBall_zero_iff.mp hu₀, hgt]

/-- **Sheet Separation Margin Outside `twistedWhitneyCollarDomain`**:
There exists `δ_sep > 0` such that whenever `x ∈ close2SheetF` and `y ∈ close2SheetG` satisfy
`‖u‖ ≤ 9/8, ‖v‖ ≤ 9/8` and `dist x y < δ_sep`, BOTH `x` and `y` lie inside the image of
`twistedWhitneyCollarDomain` (in fact `Metric.ball x δ_sep ⊆ twHandle '' twistedWhitneyCollarDomain`)! -/
theorem close2_exists_doublePoint_separation_margin :
    ∃ (U_dp : Set Euc4) (δ_sep : ℝ),
      IsOpen U_dp ∧ 0 < δ_sep ∧
      U_dp ⊆ (fun w : Euc4 => handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))) ''
        twistedWhitneyCollarDomain ∧
      (∀ x ∈ close2SheetF, ∀ y ∈ close2SheetG,
        ‖(euc4ToEuc2Prod x).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod x).2‖ ≤ 9 / 8 →
        ‖(euc4ToEuc2Prod y).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod y).2‖ ≤ 9 / 8 →
        dist x y < δ_sep → Metric.ball x δ_sep ⊆ U_dp) := by
  let twH : Euc4 → Euc4 := fun w => handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm w))
  have htwH_open : IsOpen (twH '' twistedWhitneyCollarDomain) := by
    have hdom_open : IsOpen twistedWhitneyCollarDomain :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const
        (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp twistedWhitneyModel.symm.continuous)).norm)
    have htw_openEmb : IsOpenEmbedding twH := by
      have h1 : IsOpenEmbedding (fun z : Euc4 => handleToEuc4 (Outer.euc4ToHandleInterior z)) := by
        have hopen_int : IsOpenEmbedding (fun p : handleInterior => handleToEuc4 p.1) := by
          refine IsOpenEmbedding.of_continuous_injective_isOpenMap
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
            (fun a b h => Subtype.ext (isEmbedding_handleToEuc4.injective h)) ?_
          intro V hV
          have hsub : handleToEuc4 '' (Subtype.val '' V) =
              (fun z : Euc4 => z) '' (handleToEuc4 '' (Subtype.val '' V)) := by simp
          -- Even simpler: `euc4ToHandleInterior` is a homeomorphism `Euc4 ≃ₜ handleInterior`!
          -- Wait: use `isOpen_image_of_contMDiffOn_bijective_fderiv` or direct `Homeomorph` `Euc4 ≃ₜ OpenD2 × OpenD2`!
          have hOpenBall : IsOpen (Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1) :=
            Metric.isOpen_ball.prod Metric.isOpen_ball
          let hhomeo : Euc4 ≃ₜ (Euc 2 × Euc 2) :=
            { toFun := euc4ToEuc2Prod
              invFun := euc2ProdToEuc4
              left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
              right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
              continuous_toFun := continuous_euc4ToEuc2Prod
              continuous_invFun := continuous_euc2ProdToEuc4 }
          -- `handleToEuc4 ∘ Subtype.val` is the composition of `hhomeo.symm` with the open inclusion `OpenD2 × OpenD2 ↪ Euc 2 × Euc 2`!
          have hcomp : (fun p : handleInterior => handleToEuc4 p.1) =
              hhomeo.symm ∘ (fun p : handleInterior => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))) := by
            funext p
            change handleToEuc4 p.1 = euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod (handleToEuc4 p.1), euc4ToEuc2Prod_handleToEuc4]
          have hmap_open : IsOpen ((fun p : handleInterior => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))) '' V) := by
            let incl : handleInterior → Euc 2 × Euc 2 := fun p => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
            have hrange : Set.range incl = Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1 := by
              ext ⟨u, v⟩; constructor
              · rintro ⟨p, hp⟩
                have hp1 : (p.1.1 : Euc 2) = u := congrArg Prod.fst hp
                have hp2 : (p.1.2 : Euc 2) = v := congrArg Prod.snd hp
                rw [← hp1, ← hp2]; exact p.2
              · rintro ⟨hu, hv⟩
                exact ⟨⟨(⟨u, Metric.ball_subset_closedBall hu⟩, ⟨v, Metric.ball_subset_closedBall hv⟩), ⟨hu, hv⟩⟩, rfl⟩
            have hemb : IsEmbedding incl := by
              have h1 : IsEmbedding (fun p : StandardHandle => ((p.1 : Euc 2), (p.2 : Euc 2))) :=
                IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
              exact h1.comp IsEmbedding.subtypeVal
            have hopen_incl : IsOpenEmbedding incl := ⟨hemb, hrange.symm ▸ hOpenBall⟩
            exact hopen_incl.isOpenMap V hV
          rw [hcomp, Set.image_comp]
          exact hhomeo.symm.isOpenMap _ hmap_open
        -- `Outer.euc4ToHandleInterior` maps `Euc4` homeomorphically onto `handleInterior`!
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
        exact hopen_int.comp hf_open
      exact h1.comp twistedWhitneyModel.symm.isOpenEmbedding
    exact htw_openEmb.isOpenMap _ hdom_open
  let U_dp : Set Euc4 := twH '' twistedWhitneyCollarDomain
  let dpPos : Euc4 := twH fingerPosPt
  let dpNeg : Euc4 := twH fingerNegPt
  have hdpPos_mem : dpPos ∈ U_dp := ⟨fingerPosPt, twistedWhitneyModel_doublePoints.1, rfl⟩
  have hdpNeg_mem : dpNeg ∈ U_dp := ⟨fingerNegPt, twistedWhitneyModel_doublePoints.2, rfl⟩
  obtain ⟨rP, hrP, hBP⟩ := Metric.isOpen_iff.mp htwH_open dpPos hdpPos_mem
  obtain ⟨rN, hrN, hBN⟩ := Metric.isOpen_iff.mp htwH_open dpNeg hdpNeg_mem
  let r0 : ℝ := min (rP / 4) (rN / 4)
  have hr0 : 0 < r0 := lt_min (by positivity) (by positivity)
  let B_big : Set Euc4 :=
    (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 p) ''
      (Metric.closedBall (0 : Euc 2) (9 / 8) ×ˢ Metric.closedBall (0 : Euc 2) (9 / 8))
  have hBbig_cpt : IsCompact B_big :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4_Boost.continuous
  let K_F : Set Euc4 := (close2SheetF ∩ B_big) \ (Metric.ball dpPos r0 ∪ Metric.ball dpNeg r0)
  let K_G : Set Euc4 := close2SheetG ∩ B_big
  have hKF_cpt : IsCompact K_F :=
    (hBbig_cpt.inter_left isClosed_close2SheetF).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hKG_cpt : IsCompact K_G := hBbig_cpt.inter_left isClosed_close2SheetG
  have hKF_KG_disj : Disjoint K_F K_G := by
    rw [Set.disjoint_left]
    intro x hxF hxG
    have hmem : x ∈ close2SheetF ∩ close2SheetG := ⟨hxF.1.1, hxG.1⟩
    rw [close2SheetF_inter_close2SheetG_eq] at hmem
    rcases hmem with rfl | rfl
    · exact hxF.2 (Or.inl (Metric.mem_ball_self hr0))
    · exact hxF.2 (Or.inr (Metric.mem_ball_self hr0))
  -- Positive distance `δ₁ > 0` between compact disjoint sets `K_F` and `K_G`!
  obtain ⟨δ₁, hδ₁, hdist_FG⟩ : ∃ δ₁ > 0, ∀ x ∈ K_F, ∀ y ∈ K_G, δ₁ ≤ dist x y := by
    by_contra hno; push Not at hno
    choose x hxF y hyG hlt using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x₀, hx₀F, φ, hφ_mono, hφx⟩ := hKF_cpt.tendsto_subseq hxF
    obtain ⟨y₀, hy₀G, ψ, hψ_mono, hψy⟩ := hKG_cpt.tendsto_subseq (fun n => hyG (φ n))
    let σ := fun n => φ (ψ n)
    have hxσ : Tendsto (fun n => x (σ n)) atTop (𝓝 x₀) := hφx.comp hψ_mono.tendsto_atTop
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hdist0 : Tendsto (fun n => dist (x (σ n)) (y (σ n))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => (hlt (σ n)).le) hinv
    have hdist_lim : Tendsto (fun n => dist (x (σ n)) (y (σ n))) atTop (𝓝 (dist x₀ y₀)) :=
      hxσ.dist hψy
    have hxy : x₀ = y₀ := dist_eq_zero.mp (tendsto_nhds_unique hdist_lim hdist0)
    exact Set.disjoint_left.mp hKF_KG_disj hx₀F (hxy ▸ hy₀G)
  refine ⟨U_dp, min δ₁ r0, htwH_open, lt_min hδ₁ hr0, subset_rfl, ?_⟩
  intro x hxF y hyG hxu hxv hyu hyv hlt
  have hxB : x ∈ B_big :=
    ⟨euc4ToEuc2Prod x, ⟨mem_closedBall_zero_iff.mpr hxu, mem_closedBall_zero_iff.mpr hxv⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod x⟩
  have hyB : y ∈ B_big :=
    ⟨euc4ToEuc2Prod y, ⟨mem_closedBall_zero_iff.mpr hyu, mem_closedBall_zero_iff.mpr hyv⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod y⟩
  have hx_near : x ∈ Metric.ball dpPos r0 ∪ Metric.ball dpNeg r0 := by
    by_contra hnot
    have hge := hdist_FG x ⟨⟨hxF, hxB⟩, hnot⟩ y ⟨hyG, hyB⟩
    linarith [min_le_left δ₁ r0, hlt, hge]
  intro z hz
  have hdz : dist z x < r0 := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right δ₁ r0)
  rcases hx_near with hxP | hxN
  · exact hBP (lt_of_le_of_lt (dist_triangle z x dpPos) (by
      have := min_le_left (rP / 4) (rN / 4)
      have := Metric.mem_ball.mp hxP
      linarith))
  · exact hBN (lt_of_le_of_lt (dist_triangle z x dpNeg) (by
      have := min_le_right (rP / 4) (rN / 4)
      have := Metric.mem_ball.mp hxN
      linarith))

end TwistedModelAndSeparationMargins

#print axioms close2PolarFrame_mem_outerCollarBox_iff
#print axioms bijective_fderiv_close2PolarFrame_of_sheet
#print axioms close2_exists_local_normal_patch_reframe
#print axioms close2_exists_twisted_pullback_margin
#print axioms close2_exists_inner_half_margin
#print axioms close2_exists_doublePoint_separation_margin

end Poincare4DModern.Core
