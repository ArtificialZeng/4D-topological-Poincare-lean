import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_1Builder4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Stage 4 Whitney charts with fixed outer-collar coordinates -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

private def twistedHeight (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|t| - 1 / 8)))

private lemma continuous_twistedHeight : Continuous twistedHeight := by
  unfold twistedHeight
  fun_prop

private lemma continuous_twisted_mkEuc4 {X : Type*} [TopologicalSpace X]
    {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun p => mkEuc4 (a p) (b p) (c p) (d p)) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  exact continuous_pi fun i => by fin_cases i <;> assumption

/-- Coordinates putting the two standard double points on the outer half
of a Whitney collar. -/
def twistedWhitneyModel : Euc 4 ≃ₜ Euc 4 where
  toFun x := mkEuc4 (x 2) (x 0 / 8) (twistedHeight (x 2) + x 1 / 8) (x 3)
  invFun x := mkEuc4 (8 * x 1) (8 * (x 2 - twistedHeight (x 0))) (x 0) (x 3)
  left_inv x := by
    apply euc4_ext <;> simp <;> ring
  right_inv x := by
    apply euc4_ext <;> simp
  continuous_toFun := by
    have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact continuous_twisted_mkEuc4 (h 2) ((h 0).div_const 8)
      ((continuous_twistedHeight.comp (h 2)).add ((h 1).div_const 8)) (h 3)
  continuous_invFun := by
    have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact continuous_twisted_mkEuc4 ((h 1).const_mul 8)
      (((h 2).sub (continuous_twistedHeight.comp (h 0))).const_mul 8) (h 0) (h 3)

/-- The fixed domain in model coordinates on which evaluation uses the outer collar. -/
def twistedWhitneyCollarDomain : Set (Euc 4) :=
  Metric.ball 0 4 ∩ {x | 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖}

private lemma split_norm_sq (x : Euc 4) :
    ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ ^ 2 +
      ‖(Outer.euc4HomeoEuc2ProdEuc2 x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
  change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) = _
  ring

private lemma norm_first_split_sq (x : Euc 4) :
    ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma twisted_outer_of_one_lt (x : Euc 4)
    (hx : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) :
    1 / 2 < ‖(Outer.euc4ToHandleInterior x).1.1‖ := by
  change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖)⁻¹ •
    (Outer.euc4HomeoEuc2ProdEuc2 x).1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

private lemma twisted_one_lt_of_outer (x : Euc 4)
    (hx : 1 / 2 < ‖(Outer.euc4ToHandleInterior x).1.1‖) :
    1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ := by
  change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖)⁻¹ •
    (Outer.euc4HomeoEuc2ProdEuc2 x).1‖ at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul] at hx
  linarith [(lt_div_iff₀ (by positivity)).1 hx]

/-- Both model double points belong to the collar-controlled portion of the chart. -/
theorem twistedWhitneyModel_doublePoints :
    fingerPosPt ∈ twistedWhitneyCollarDomain ∧ fingerNegPt ∈ twistedWhitneyCollarDomain := by
  have hb (x : Euc 4) (hx : (x 1) ^ 2 = 1 / 2) :
      1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ := by
    have h := norm_first_split_sq (twistedWhitneyModel.symm x)
    change _ = ‖8 * x 1‖ ^ 2 + ‖8 * (x 2 - twistedHeight (x 0))‖ ^ 2 at h
    rw [Real.norm_eq_abs, sq_abs] at h
    have hsq : (8 * x 1) ^ 2 = 32 := by nlinarith
    rw [hsq] at h
    by_contra! hn
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1,
      sq_nonneg ‖8 * (x 2 - twistedHeight (x 0))‖]
  exact ⟨⟨fingerPosPt_mem_ball, hb _ fingerRoot_sq⟩,
    ⟨fingerNegPt_mem_ball, hb _ (by change (-fingerRoot) ^ 2 = _; rw [neg_sq, fingerRoot_sq])⟩⟩

def twistedInnerRegion : Set (Euc 4) :=
  {x | ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ ≤ 1}

private lemma twistedInnerRegion_closed : IsClosed twistedInnerRegion :=
  isClosed_le (continuous_fst.comp
    (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp twistedWhitneyModel.symm.continuous)).norm
    continuous_const

private lemma twistedInnerRegion_bounds {x : Euc 4} (hx : x ∈ twistedInnerRegion) :
    |x 1| ≤ 1 / 8 ∧ |x 2 - twistedHeight (x 0)| ≤ 1 / 8 := by
  have h := norm_first_split_sq (twistedWhitneyModel.symm x)
  change _ = ‖8 * x 1‖ ^ 2 + ‖8 * (x 2 - twistedHeight (x 0))‖ ^ 2 at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  have hn : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ ≤ 1 := hx
  have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1]
  constructor <;> rw [abs_le] <;> constructor <;> by_contra! hv <;>
    nlinarith [sq_nonneg (8 * x 1), sq_nonneg (8 * (x 2 - twistedHeight (x 0)))]

private lemma transition_seven_eighths :
    13 / 16 < Real.smoothTransition (7 / 8 : ℝ) := by
  unfold Real.smoothTransition
  rw [lt_div_iff₀ (Real.smoothTransition.pos_denom _)]
  unfold expNegInvGlue
  norm_num
  have hl : (13 / 3 : ℝ) < Real.exp (48 / 7) := by
    linarith [Real.add_one_le_exp (48 / 7 : ℝ)]
  have hm := mul_lt_mul_of_pos_right hl (Real.exp_pos (-8))
  rw [← Real.exp_add, show (48 / 7 : ℝ) + -8 = -(8 / 7) by norm_num] at hm
  linarith

private lemma twistedInnerRegion_disjoint_sheetA :
    Disjoint (fingerIsotopy.homeo 1 '' modelSheetA) twistedInnerRegion := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hx
  rw [fingerIsotopy_one_on_sheetA hy] at hx
  have ⟨h₁, h₂⟩ := twistedInnerRegion_bounds hx
  simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_two] at h₁ h₂
  by_cases h : (1 / 4 : ℝ) ≤ |y 0|
  · have hz : twistedHeight (y 0) = -1 := by
      unfold twistedHeight
      rw [min_eq_left ((show (1 : ℝ) ≤ 8 * (|y 0| - 1 / 8) by linarith).trans (le_max_right _ _))]
      norm_num
    rw [hz, abs_le] at h₂
    linarith [Real.smoothTransition.nonneg (1 - (y 0 ^ 2 + y 1 ^ 2))]
  · have hy₀sq : y 0 ^ 2 ≤ 1 / 16 := by
      nlinarith [(abs_le.mp (le_of_lt (lt_of_not_ge h))).1,
        (abs_le.mp (le_of_lt (lt_of_not_ge h))).2]
    have hy₁sq : y 1 ^ 2 ≤ 1 / 64 := by
      nlinarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2]
    have ha := Real.smoothTransition.monotone (show (7 / 8 : ℝ) ≤ 1 - (y 0 ^ 2 + y 1 ^ 2) by
      linarith)
    have hz : twistedHeight (y 0) ≤ 3 / 2 := by
      unfold twistedHeight
      have hmin : 0 ≤ min 1 (max 0 (8 * (|y 0| - 1 / 8))) :=
        le_min zero_le_one (le_max_left _ _)
      linarith
    rw [abs_le] at h₂
    linarith [transition_seven_eighths]

/-- Open thickenings of the model sheets whose images miss the inner part of
the switched coordinates. The thickening of sheet A uses continuity of the
actual time-one homeomorphism. -/
theorem exists_twistedWhitneyModel_thin_sheets :
    ∃ A B : Set (Euc 4), IsOpen A ∧ IsOpen B ∧
      modelSheetA ⊆ A ∧ A ⊆ thickModelSheetA ∧
      modelSheetB ⊆ B ∧ B ⊆ thickModelSheetB ∧
      Disjoint (fingerIsotopy.homeo 1 '' A) twistedInnerRegion ∧
      Disjoint B twistedInnerRegion := by
  let A := thickModelSheetA ∩ (fingerIsotopy.homeo 1) ⁻¹' twistedInnerRegionᶜ
  let B : Set (Euc 4) := {x | |x 0| < 1 / 8} ∩ thickModelSheetB
  have hcoord (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ⟨A, B, (isOpen_lt (hcoord 2).abs continuous_const).inter
      (twistedInnerRegion_closed.isOpen_compl.preimage (fingerIsotopy.homeo 1).continuous),
    (isOpen_lt (hcoord 0).abs continuous_const).inter
      (isOpen_lt ((hcoord 2).sub continuous_const).abs continuous_const),
    ?_, inter_subset_left, ?_, inter_subset_right, ?_, ?_⟩
  · intro x hx
    exact ⟨modelSheetA_subset_thick hx, Set.disjoint_left.mp twistedInnerRegion_disjoint_sheetA ⟨x, hx, rfl⟩⟩
  · intro x hx
    exact ⟨by change |x 0| < _; rw [hx.1, abs_zero]; norm_num, modelSheetB_subset_thick hx⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx.2 h
  · rw [Set.disjoint_left]
    intro x hx h
    have hh : |x 0| < 1 / 8 := hx.1
    have hz : twistedHeight (x 0) = 3 / 2 := by
      unfold twistedHeight
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      ring
    have hB : |x 2 - 1| < 1 / 4 := hx.2
    have h2 := (twistedInnerRegion_bounds h).2
    rw [hz, abs_le] at h2
    linarith [(abs_lt.mp hB).2, h2.1]

private def compactRadial (u : Euc 2) : Euc 2 :=
  (max (1 - ‖u‖) (1 / 5))⁻¹ • u

private def compactRadialInv (u : Euc 2) : Euc 2 :=
  (min (1 + ‖u‖) 5)⁻¹ • u

private lemma compactRadial_norm (u : Euc 2) :
    ‖compactRadial u‖ = ‖u‖ / max (1 - ‖u‖) (1 / 5) := by
  have hm : 0 < max (1 - ‖u‖) (1 / 5) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [compactRadial, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm]
  exact (div_eq_inv_mul _ _).symm

private lemma compactRadialInv_norm (u : Euc 2) :
    ‖compactRadialInv u‖ = ‖u‖ / min (1 + ‖u‖) 5 := by
  have hm : 0 < min (1 + ‖u‖) 5 := lt_min (by positivity) (by norm_num)
  rw [compactRadialInv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm, div_eq_inv_mul]

private def compactRadialHomeo : Euc 2 ≃ₜ Euc 2 where
  toFun := compactRadial
  invFun := compactRadialInv
  left_inv u := by
    have hm : 0 < max (1 - ‖u‖) (1 / 5) :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h : min (1 + ‖compactRadial u‖) 5 = (max (1 - ‖u‖) (1 / 5))⁻¹ := by
      rw [compactRadial_norm]
      by_cases hu : ‖u‖ ≤ 4 / 5
      · rw [max_eq_left (by linarith), min_eq_left]
        · have hpos : 0 < 1 - ‖u‖ := by linarith
          field_simp [hpos.ne']
          ring
        · have hh : ‖u‖ / (1 - ‖u‖) ≤ 4 :=
            (div_le_iff₀ (by linarith)).2 (by linarith)
          linarith
      · rw [max_eq_right (by linarith), min_eq_right]
        · norm_num
        · have hh : (4 : ℝ) ≤ ‖u‖ / (1 / 5) :=
            (le_div_iff₀ (by norm_num)).2 (by linarith)
          linarith
    rw [compactRadialInv, h, inv_inv, compactRadial, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  right_inv u := by
    have hm : 0 < min (1 + ‖u‖) 5 := lt_min (by positivity) (by norm_num)
    have h : max (1 - ‖compactRadialInv u‖) (1 / 5) = (min (1 + ‖u‖) 5)⁻¹ := by
      rw [compactRadialInv_norm]
      by_cases hu : ‖u‖ ≤ 4
      · rw [min_eq_left (by linarith), max_eq_left]
        · field_simp
          ring
        · have hpos : 0 < (1 : ℝ) + ‖u‖ := by positivity
          have hh : ‖u‖ / (1 + ‖u‖) ≤ 4 / 5 := (div_le_iff₀ hpos).2 (by linarith)
          linarith
      · rw [min_eq_right (by linarith), max_eq_right]
        · norm_num
        · linarith
    rw [compactRadial, h, inv_inv, compactRadialInv, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  continuous_toFun := by
    unfold compactRadial
    exact (((continuous_const.sub continuous_norm).max continuous_const).inv₀
      (fun u => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 5) (le_max_right (1 - ‖u‖) _)).ne')).smul
        continuous_id
  continuous_invFun := by
    unfold compactRadialInv
    exact (((continuous_const.add continuous_norm).min continuous_const).inv₀
      (fun u => (lt_min (by positivity : 0 < (1 : ℝ) + ‖u‖) (by norm_num : (0:ℝ) < 5)).ne')).smul
        continuous_id

def handleCoordinateEmbedding : StandardHandle → Euc 4 :=
  Outer.euc4HomeoEuc2ProdEuc2.symm ∘ (compactRadialHomeo.prodCongr compactRadialHomeo) ∘
    Prod.map Subtype.val Subtype.val

private lemma handleCoordinateEmbedding_isEmbedding : IsEmbedding handleCoordinateEmbedding :=
  Outer.euc4HomeoEuc2ProdEuc2.symm.isEmbedding.comp
    ((compactRadialHomeo.prodCongr compactRadialHomeo).isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))

private lemma handleCoordinateEmbedding_open :
    IsOpen (handleCoordinateEmbedding '' handleInterior) := by
  have heq : Prod.map Subtype.val Subtype.val '' handleInterior = OpenD2 ×ˢ OpenD2 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · rintro ⟨h₁, h₂⟩
      exact ⟨(⟨p.1, ball_subset_closedBall h₁⟩, ⟨p.2, ball_subset_closedBall h₂⟩), ⟨h₁, h₂⟩, rfl⟩
  rw [handleCoordinateEmbedding, Set.image_comp, Set.image_comp, heq]
  exact Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenMap _
    ((compactRadialHomeo.prodCongr compactRadialHomeo).isOpenMap _ (isOpen_ball.prod isOpen_ball))

private lemma compactRadial_on_radial (u : Euc 2) (hu : ‖u‖ ≤ 4) :
    compactRadial ((Outer.euc2HomeoOpenD2 u).1) = u := by
  have hpos : 0 < (1 : ℝ) + ‖u‖ := by positivity
  have heq : (Outer.euc2HomeoOpenD2 u).1 = compactRadialInv u := by
    change (1 + ‖u‖)⁻¹ • u = _
    rw [compactRadialInv, min_eq_left (by linarith)]
  rw [heq]
  exact compactRadialHomeo.apply_symm_apply u

/-- The compact coordinate embedding agrees with the inverse of the full
radial chart throughout the ball of radius four. -/
theorem handleCoordinateEmbedding_radial (x : Euc 4) (hx : x ∈ Metric.ball (0 : Euc 4) 4) :
    handleCoordinateEmbedding (Outer.euc4ToHandleInterior x) = x := by
  have h := split_norm_sq x
  have hx := mem_ball_zero_iff.mp hx
  have hu : ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ ≤ 4 := by
    nlinarith [norm_nonneg x, norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 x).1,
      sq_nonneg ‖(Outer.euc4HomeoEuc2ProdEuc2 x).2‖]
  have hv : ‖(Outer.euc4HomeoEuc2ProdEuc2 x).2‖ ≤ 4 := by
    nlinarith [norm_nonneg x, norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 x).2,
      sq_nonneg ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖]
  change Outer.euc4HomeoEuc2ProdEuc2.symm
    (compactRadial (Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 x).1).1,
      compactRadial (Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 x).2).1) = x
  rw [compactRadial_on_radial _ hu, compactRadial_on_radial _ hv]
  exact Outer.euc4HomeoEuc2ProdEuc2.symm_apply_apply x

private def radialPushScale (R a b t : ℝ) : ℝ :=
  1 + (b - a) * max 0 (R - max a t) / ((R - a) * max a t)

private lemma radialPushScale_small {R a b t : ℝ} (ha : 0 < a) (haR : a < R) (ht : t ≤ a) :
    radialPushScale R a b t = b / a := by
  rw [radialPushScale, max_eq_left ht, max_eq_right (sub_nonneg.mpr haR.le)]
  field_simp [ha.ne', (sub_pos.mpr haR).ne']
  ring

private lemma radialPushScale_middle {R a b t : ℝ} (ha : 0 < a) (haR : a < R)
    (ht : a ≤ t) (htR : t ≤ R) :
    radialPushScale R a b t = (b + (R - b) * (t - a) / (R - a)) / t := by
  rw [radialPushScale, max_eq_right ht, max_eq_right (sub_nonneg.mpr htR)]
  field_simp [(ha.trans_le ht).ne', (sub_pos.mpr haR).ne']
  ring

private lemma radialPushScale_large {R a b t : ℝ} (haR : a < R) (ht : R ≤ t) :
    radialPushScale R a b t = 1 := by
  rw [radialPushScale, max_eq_right (haR.le.trans ht), max_eq_left (sub_nonpos.mpr ht)]
  simp

private lemma radialPushScale_pos {R a b t : ℝ} (ha : 0 < a) (haR : a < R)
    (hb : 0 < b) (hbR : b < R) : 0 < radialPushScale R a b t := by
  rcases le_or_gt t a with h | h
  · rw [radialPushScale_small ha haR h]
    positivity
  rcases le_or_gt t R with hR | hR
  · rw [radialPushScale_middle ha haR h.le hR]
    exact div_pos (add_pos_of_pos_of_nonneg hb (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hbR.le) (sub_nonneg.mpr h.le)) (sub_nonneg.mpr haR.le)))
      (ha.trans h)
  · rw [radialPushScale_large haR hR.le]
    norm_num

private def radialPush (R a b : ℝ) (v : Euc 2) : Euc 2 :=
  radialPushScale R a b ‖v‖ • v

private lemma norm_radialPush {R a b : ℝ} (ha : 0 < a) (haR : a < R)
    (hb : 0 < b) (hbR : b < R) (v : Euc 2) :
    ‖radialPush R a b v‖ = radialPushScale R a b ‖v‖ * ‖v‖ := by
  rw [radialPush, norm_smul, Real.norm_eq_abs,
    abs_of_pos (radialPushScale_pos ha haR hb hbR)]

private lemma radialPush_mid_norm {R a b : ℝ} (ha : 0 < a) (haR : a < R)
    (hb : 0 < b) (hbR : b < R) (v : Euc 2) (hv : a ≤ ‖v‖) (hR : ‖v‖ ≤ R) :
    ‖radialPush R a b v‖ = b + (R - b) * (‖v‖ - a) / (R - a) := by
  rw [norm_radialPush ha haR hb hbR, radialPushScale_middle ha haR hv hR,
    div_mul_cancel₀ _ (ha.trans_le hv).ne']

private lemma radialPush_mid_le {R a b t : ℝ} (haR : a < R) (hbR : b < R) (ht : t ≤ R) :
    b + (R - b) * (t - a) / (R - a) ≤ R := by
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) (sub_nonneg.mpr hbR.le))
    (sub_nonneg.mpr haR.le)
  rw [mul_div_cancel_right₀ _ (sub_pos.mpr haR).ne'] at h
  linarith

private lemma radialPush_inverse {R a b : ℝ} (ha : 0 < a) (haR : a < R)
    (hb : 0 < b) (hbR : b < R) (v : Euc 2) :
    radialPush R b a (radialPush R a b v) = v := by
  have hn := norm_radialPush ha haR hb hbR v
  rcases le_or_gt ‖v‖ a with hv | hv
  · rw [radialPushScale_small ha haR hv] at hn
    have h : ‖radialPush R a b v‖ ≤ b := by
      rw [hn]
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (div_mul_cancel₀ _ ha.ne')
    unfold radialPush at *
    rw [radialPushScale_small hb hbR h, radialPushScale_small ha haR hv, smul_smul]
    rw [show a / b * (b / a) = 1 by field_simp [ha.ne', hb.ne'], one_smul]
  rcases le_or_gt ‖v‖ R with hR | hR
  · have hx := radialPush_mid_norm ha haR hb hbR v hv.le hR
    have hlow : b ≤ ‖radialPush R a b v‖ := by
      rw [hx]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hbR.le)
        (sub_nonneg.mpr hv.le)) (sub_nonneg.mpr haR.le))
    have hhigh : ‖radialPush R a b v‖ ≤ R := by
      rw [hx]
      exact radialPush_mid_le haR hbR hR
    have ht : ‖radialPush R a b v‖ ≠ 0 := (hb.trans_le hlow).ne'
    have hcoeff : radialPushScale R b a ‖radialPush R a b v‖ * radialPushScale R a b ‖v‖ = 1 := by
      rw [radialPushScale_middle hb hbR hlow hhigh]
      have hh : a + (R - a) * (‖radialPush R a b v‖ - b) / (R - b) = ‖v‖ := by
        rw [hx]
        field_simp [(sub_pos.mpr haR).ne', (sub_pos.mpr hbR).ne']
        ring
      rw [hh, hn]
      field_simp [((ha.trans hv).ne'), (radialPushScale_pos ha haR hb hbR).ne']
    change radialPushScale R b a ‖radialPush R a b v‖ •
      (radialPushScale R a b ‖v‖ • v) = v
    rw [smul_smul, hcoeff, one_smul]
  · have heq : radialPush R a b v = v := by
      rw [radialPush, radialPushScale_large haR hR.le, one_smul]
    rw [heq, radialPush, radialPushScale_large hbR hR.le, one_smul]

private lemma continuous_radialPush {X : Type*} [TopologicalSpace X]
    {R : ℝ} {a b : X → ℝ} (hca : Continuous a) (hcb : Continuous b)
    (ha : ∀ x, 0 < a x) (haR : ∀ x, a x < R) :
    Continuous (fun p : X × Euc 2 => radialPush R (a p.1) (b p.1) p.2) := by
  have hden (p : X × Euc 2) : (R - a p.1) * max (a p.1) ‖p.2‖ ≠ 0 :=
    (mul_pos (sub_pos.mpr (haR _)) ((ha _).trans_le (le_max_left _ _))).ne'
  unfold radialPush radialPushScale
  fun_prop (disch := exact hden _)

private lemma radialPush_mem_ball {R B a b : ℝ} (ha : 0 < a) (haR : a < R)
    (hb : 0 < b) (hbR : b < R) (hRB : R < B) (v : ball (0 : Euc 2) B) :
    radialPush R a b v.1 ∈ ball (0 : Euc 2) B := by
  rw [mem_ball_zero_iff]
  rcases le_or_gt ‖v.1‖ a with hv | hv
  · rw [norm_radialPush ha haR hb hbR, radialPushScale_small ha haR hv]
    have h := (mul_le_mul_of_nonneg_left hv (show 0 ≤ b / a from by positivity)).trans_eq
      (div_mul_cancel₀ _ ha.ne')
    exact h.trans_lt (hbR.trans hRB)
  rcases le_or_gt ‖v.1‖ R with hR | hR
  · rw [radialPush_mid_norm ha haR hb hbR v.1 hv.le hR]
    exact (radialPush_mid_le haR hbR hR).trans_lt hRB
  · rw [radialPush, radialPushScale_large haR hR.le, one_smul]
    exact mem_ball_zero_iff.mp v.2

private def fiberPush {X : Type*} [TopologicalSpace X] (R B a : ℝ) (b : C(X, ℝ))
    (ha : 0 < a) (haR : a < R) (hb : ∀ x, 0 < b x) (hbR : ∀ x, b x < R) (hRB : R < B) :
    (X × ball (0 : Euc 2) B) ≃ₜ (X × ball (0 : Euc 2) B) where
  toFun p := (p.1, ⟨radialPush R a (b p.1) p.2.1, radialPush_mem_ball ha haR (hb _) (hbR _) hRB p.2⟩)
  invFun p := (p.1, ⟨radialPush R (b p.1) a p.2.1, radialPush_mem_ball (hb _) (hbR _) ha haR hRB p.2⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (radialPush_inverse ha haR (hb _) (hbR _) p.2.1))
  right_inv p := Prod.ext rfl (Subtype.ext (radialPush_inverse (hb _) (hbR _) ha haR p.2.1))
  continuous_toFun := continuous_fst.prodMk
    (((continuous_radialPush continuous_const b.continuous (fun _ => ha) (fun _ => haR)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    (((continuous_radialPush b.continuous continuous_const hb hbR).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

private def disjointTubeMap {X I : Type*} [TopologicalSpace X]
    (U : I → Set X) (e : ∀ i, U i ≃ₜ U i) (x : X) : X := by
  classical
  exact if h : ∃ i, x ∈ U i then (e h.choose ⟨x, h.choose_spec⟩).1 else x

private lemma disjointTubeMap_on {X I : Type*} [TopologicalSpace X]
    {U : I → Set X} (hpw : Pairwise (Disjoint on U))
    (e : ∀ i, U i ≃ₜ U i) (i : I) (x : U i) :
    disjointTubeMap U e x.1 = (e i x).1 := by
  classical
  have h : ∃ j, x.1 ∈ U j := ⟨i, x.2⟩
  have heq : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hpw hne) h.choose_spec x.2
  unfold disjointTubeMap
  rw [dite_eq_left h]
  have eval (j : I) (hj : x.1 ∈ U j) (hji : j = i) : (e j ⟨x.1, hj⟩).1 = (e i x).1 := by
    subst j
    rfl
  exact eval _ _ heq

private lemma disjointTubeMap_off {X I : Type*} [TopologicalSpace X]
    {U : I → Set X} (e : ∀ i, U i ≃ₜ U i) {x : X} (hx : ¬ ∃ i, x ∈ U i) :
    disjointTubeMap U e x = x := by
  classical
  simp only [disjointTubeMap, dite_eq_right hx]

private lemma continuous_disjointTubeMap {X I : Type*} [TopologicalSpace X]
    {U C : I → Set X} (hU : ∀ i, IsOpen (U i)) (hpw : Pairwise (Disjoint on U))
    (hC : IsClosed (⋃ i, C i)) (hCU : ∀ i, C i ⊆ U i) (e : ∀ i, U i ≃ₜ U i)
    (he : ∀ i (x : U i), x.1 ∉ C i → e i x = x) :
    Continuous (disjointTubeMap U e) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hx
    have hOn : ContinuousOn (disjointTubeMap U e) (U i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (e i).continuous).congr
        (fun y => (disjointTubeMap_on hpw e i y).symm)
    exact hOn.continuousAt ((hU i).mem_nhds hi)
  · by_cases hxC : x ∈ ⋃ i, C i
    · have heq : disjointTubeMap U e x = x := disjointTubeMap_off e hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxC
      exact (hx ⟨i, hCU i hi⟩).elim
    · refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      by_cases hyU : ∃ i, y ∈ U i
      · obtain ⟨i, hi⟩ := hyU
        have hyC : y ∉ C i := fun hc => hy (Set.mem_iUnion.mpr ⟨i, hc⟩)
        exact (disjointTubeMap_on hpw e i ⟨y, hi⟩).trans
          (congrArg Subtype.val (he i ⟨y, hi⟩ hyC))
      · exact disjointTubeMap_off e hyU

private def disjointTubeHomeomorph {X I : Type*} [TopologicalSpace X]
    {U C : I → Set X} (hU : ∀ i, IsOpen (U i)) (hpw : Pairwise (Disjoint on U))
    (hC : IsClosed (⋃ i, C i)) (hCU : ∀ i, C i ⊆ U i)
    (e : ∀ i, U i ≃ₜ U i) (he : ∀ i (x : U i), x.1 ∉ C i → e i x = x) : X ≃ₜ X where
  toFun := disjointTubeMap U e
  invFun := disjointTubeMap U (fun i => (e i).symm)
  left_inv x := by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      change disjointTubeMap U (fun j => (e j).symm) (disjointTubeMap U e (⟨x, hi⟩ : U i).1) = x
      rw [disjointTubeMap_on hpw e i ⟨x, hi⟩, disjointTubeMap_on hpw _ i (e i ⟨x, hi⟩)]
      exact congrArg Subtype.val ((e i).symm_apply_apply ⟨x, hi⟩)
    · rw [disjointTubeMap_off e h, disjointTubeMap_off _ h]
  right_inv x := by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := h
      change disjointTubeMap U e (disjointTubeMap U (fun j => (e j).symm) (⟨x, hi⟩ : U i).1) = x
      rw [disjointTubeMap_on hpw _ i ⟨x, hi⟩, disjointTubeMap_on hpw e i ((e i).symm ⟨x, hi⟩)]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨x, hi⟩)
    · rw [disjointTubeMap_off _ h, disjointTubeMap_off _ h]
  continuous_toFun := continuous_disjointTubeMap hU hpw hC hCU e he
  continuous_invFun := continuous_disjointTubeMap hU hpw hC hCU _ fun i x hx =>
    (e i).injective ((e i).apply_symm_apply x |>.trans (he i x hx).symm)

private lemma continuous_euc4ToEuc2Prod_pipe : Continuous euc4ToEuc2Prod := by
  have h1 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have h2 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  exact h1.prodMk h2

private lemma contDiff_euc2ProdToEuc4_pipe : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
      fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma isOpen_handleToEuc4_handleInterior : IsOpen (handleToEuc4 '' handleInterior) := by
  have hEq : handleToEuc4 '' handleInterior =
      {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
        And.intro hp1 hp2
    · rintro ⟨h1, h2⟩
      refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
        ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
        ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod x⟩
  rw [hEq]
  exact (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod_pipe).norm continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod_pipe).norm continuous_const)

private lemma exists_angle_of_boundaryS1 (z : BoundaryS1) :
    ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
      Real.cos θ = (z : Euc 2) 0 ∧ Real.sin θ = (z : Euc 2) 1 := by
  have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
  have hsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
    have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [hz1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hx_ge : -1 ≤ (z : Euc 2) 0 := by nlinarith [sq_nonneg ((z : Euc 2) 1)]
  have hx_le : (z : Euc 2) 0 ≤ 1 := by nlinarith [sq_nonneg ((z : Euc 2) 1)]
  have hcos : Real.cos (Real.arccos ((z : Euc 2) 0)) = (z : Euc 2) 0 :=
    Real.cos_arccos hx_ge hx_le
  have hsin : Real.sin (Real.arccos ((z : Euc 2) 0)) = |(z : Euc 2) 1| := by
    rw [Real.sin_arccos]
    have hsub : 1 - (z : Euc 2) 0 ^ 2 = (z : Euc 2) 1 ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq_eq_abs]
  have h0 : 0 ≤ Real.arccos ((z : Euc 2) 0) := Real.arccos_nonneg _
  have hpi : Real.arccos ((z : Euc 2) 0) ≤ Real.pi := Real.arccos_le_pi _
  by_cases hy : 0 ≤ (z : Euc 2) 1
  · refine ⟨Real.arccos ((z : Euc 2) 0), ⟨by linarith [Real.pi_pos], hpi⟩, hcos, ?_⟩
    rw [hsin, abs_of_nonneg hy]
  · refine ⟨-Real.arccos ((z : Euc 2) 0), ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · rw [Real.cos_neg, hcos]
    · rw [Real.sin_neg, hsin, abs_of_neg (not_le.mp hy), neg_neg]

private lemma euc2_circle_param_contDiff :
    ContDiff ℝ ∞ (fun t : Euc 1 => (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)] : Euc 2)) := by
  have ht0 : ContDiff ℝ ∞ (fun t : Euc 1 => t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hpi : ContDiff ℝ ∞ (fun t : Euc 1 => fun i : Fin 2 =>
      ![Real.cos (t 0), Real.sin (t 0)] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos.comp ht0
    · exact Real.contDiff_sin.comp ht0
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma sphereS2HemispherePlus_zero :
    sphereS2HemispherePlus 0 = northPoleS2.1 := by
  ext i
  fin_cases i
  · change 2 * (0 : Euc 2) 0 / stereoDenom 0 = 0
    simp [stereoDenom]
  · change 2 * (0 : Euc 2) 1 / stereoDenom 0 = 0
    simp [stereoDenom]
  · change (1 - (0 : Euc 2) 0 ^ 2 - (0 : Euc 2) 1 ^ 2) / stereoDenom 0 = 1
    simp [stereoDenom]

private lemma trans_symm_mem_maximalAtlas_local
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e₀ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {ph : OpenPartialHomeomorph Euc4 Euc4}
    (hph_cd : ContDiffOn ℝ ∞ ph ph.source)
    (hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target) :
    e₀.trans ph.symm ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := by
  refine (e₀.trans ph.symm).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact hph_symm_cd.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas he₀).mono Set.inter_subset_left) (fun _ hx => hx.2)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he₀).comp
      (hph_cd.contMDiffOn.mono Set.inter_subset_left) (fun _ hz => hz.2)

set_option maxHeartbeats 1200000 in
/-- Relative form of the clean dual chart construction with an extra closed obstacle. -/
private theorem exists_geometricDualSystem_avoiding
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ₂ : ControlRadius)
    {K A : Set M} (hKA : IsClosed (K ∪ A)) {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i : ι, CInfFramedDisc (b i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (G' : ι → CInfFramedSphere M K)
    (hGavoid : ∀ i, Disjoint (Set.range (G' i).core) A)
    (hG'_small : ∀ i, HasControlDiameter r δ₂ (Set.range (G' i).framing))
    (y₀ : ι → ClosedD2)
    (hy₀_open : ∀ i, (y₀ i : Euc 2) ∈ OpenD2)
    (x₀ : ι → SphereS2)
    (hEq : ∀ i, (F' i).core (y₀ i) = (G' i).core (x₀ i))
    (hunique : ∀ i (u : SphereS2),
      (G' i).core u ∈ (⋃ j : ι, Set.range (F' j).core) → u = x₀ i)
    (hclean : ∀ i (l : ι) (z : ClosedD2),
      (l ≠ i ∨ y₀ i ≠ z) → (F' i).core (y₀ i) ≠ (F' l).core z)
    (htrans : ∀ i,
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => (F' i).extMap (euc2ProdToEuc4 (u, 0)))
        (fun v : Euc 2 => (G' i).extMap (sphereReflectTo (x₀ i) (sphereS2HemispherePlus v), 0))
        (y₀ i).1 0) :
    ∃ GD : GeometricDualSystem r δ₂ K b F',
      GD.dual = G' ∧ ∀ i, Disjoint (GD.chart i).chart.imgBall A := by
  classical
  have hone : ∀ i : ι,
      ∃ (T : SmoothTransverseChart r δ₂ K (Set.range (F' i).core) (Set.range (G' i).core)
          ((F' i).core (y₀ i)))
        (latR : ℝ) (hlatR : 0 < latR),
        Disjoint T.chart.imgBall A ∧
        ((⋃ j : ι, Set.range (F' j).core) ∩
          (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
          T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1)) ∧
        (∀ z : BoundaryS1,
          (G' i).core (puncturedSphereCap (x₀ i) hlatR (boundaryS1ToD2 z)) =
            T.chart.scaledEmbed (euc2ProdToEuc4 (0, (1 : ℝ) • (z : Euc 2)))) := by
    intro i
    let p : M := (F' i).core (y₀ i)
    let g₁ : Euc 2 → M := fun u => (F' i).extMap (euc2ProdToEuc4 (u, 0))
    let g₂ : Euc 2 → M := fun v =>
      (G' i).extMap (sphereReflectTo (x₀ i) (sphereS2HemispherePlus v), 0)
    have hg₁_eq : g₁ (y₀ i).1 = p := (F' i).extMap_eq (y₀ i, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hg₂_eq : g₂ 0 = p := by
      change (G' i).extMap (sphereReflectTo (x₀ i) (sphereS2HemispherePlus 0), 0) = p
      rw [sphereS2HemispherePlus_zero, sphereReflectTo_northPole]
      exact ((G' i).extMap_eq (x₀ i) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hEq i).symm
    have hg₁_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ := by
      have heuc24 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
        have hpi : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => fun k : Fin 4 =>
            ![q.1 0, q.1 1, q.2 0, q.2 1] k) := by
          refine contDiff_pi.mpr fun k => ?_
          fin_cases k
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
      exact (F' i).contMDiff_extMap.comp
        (heuc24.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hg₂_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ :=
      (G' i).contMDiff_extMap.comp
        (((contDiff_sphereReflectTo (x₀ i)).comp contDiff_sphereS2HemispherePlus).prodMk
          contDiff_const).contMDiff

    obtain ⟨s₁, hs₁_pos, hs₁_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball : IsOpen OpenD2)
      (y₀ i).1 (hy₀_open i)

    let A_other : Set M := ⋃ j : {j : ι // j ≠ i}, Set.range (F' j.1).core
    have hAother_closed : IsClosed A_other := by
      have hlf_core : LocallyFinite (fun j : {j : ι // j ≠ i} => Set.range (F' j.1).core) :=
        (hF'_lf.comp_injective Subtype.val_injective).subset fun j => (F' j.1).range_core_subset
      exact hlf_core.isClosed_iUnion fun j => (isCompact_range (F' j.1).core.continuous).isClosed
    have hp_not_other : p ∉ A_other := by
      rintro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨j, hj⟩, z, hz⟩
      exact hclean i j z (Or.inl hj) hz.symm
    have hp_notK : p ∉ K :=
      Set.disjoint_left.mp ((F' i).disjoint_K.mono_left (F' i).range_core_subset) ⟨y₀ i, rfl⟩

    have hp_notA : p ∉ A := Set.disjoint_left.mp (hGavoid i) ⟨x₀ i, (hEq i).symm⟩
    let e₀ := chartAt Euc4 p
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p
    have hp_src : p ∈ e₀.source := mem_chart_source Euc4 p
    let V₁ : Set (Euc 2) := Metric.ball (y₀ i).1 s₁ ∩ g₁ ⁻¹' e₀.source
    let V₂ : Set (Euc 2) := g₂ ⁻¹' e₀.source
    have hV₁_open : IsOpen V₁ := Metric.isOpen_ball.inter (e₀.open_source.preimage hg₁_sm.continuous)
    have hV₂_open : IsOpen V₂ := e₀.open_source.preimage hg₂_sm.continuous
    have hx₁V : (y₀ i).1 ∈ V₁ := ⟨Metric.mem_ball_self hs₁_pos, by
      change g₁ (y₀ i).1 ∈ e₀.source; rw [hg₁_eq]; exact hp_src⟩
    have hx₂V : (0 : Euc 2) ∈ V₂ := by change g₂ 0 ∈ e₀.source; rw [hg₂_eq]; exact hp_src
    have h1_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₁) V₁ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he₀).comp hg₁_sm.contMDiffOn Set.inter_subset_right)
    have h2_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₂) V₂ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he₀).comp hg₂_sm.contMDiffOn (fun _ hx => hx))
    have hη_pos : 0 < δ₂ (r p) / 3 := by linarith [δ₂.pos (r p)]
    let W_ctrl : Set M :=
      {x : M | dist (r x) (r p) < δ₂ (r p) / 3 ∧ 2 / 3 * δ₂ (r p) < δ₂ (r x)}
    have hW_ctrl_open : IsOpen W_ctrl :=
      (isOpen_lt (hr.dist continuous_const) continuous_const).inter
        (isOpen_lt continuous_const (δ₂.continuous_toFun.comp hr))
    have hp_ctrl : p ∈ W_ctrl :=
      ⟨by simpa [dist_self] using hη_pos, by linarith [δ₂.pos (r p)]⟩
    let W_M : Set M := (e₀.source ∩ ((K ∪ A) ∪ A_other)ᶜ) ∩ W_ctrl
    have hW_M_open : IsOpen W_M :=
      (e₀.open_source.inter (hKA.union hAother_closed).isOpen_compl).inter hW_ctrl_open
    have hp_WM : p ∈ W_M := ⟨⟨hp_src, fun h => h.elim (fun ha => ha.elim hp_notK hp_notA) hp_not_other⟩, hp_ctrl⟩
    let W_euc : Set Euc4 := e₀.target ∩ e₀.symm ⁻¹' W_M
    have hW_euc_open : IsOpen W_euc :=
      e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hW_M_open
    have hp_Weuc : (e₀ ∘ g₁) (y₀ i).1 ∈ W_euc := by
      change e₀ (g₁ (y₀ i).1) ∈ W_euc
      rw [hg₁_eq]
      exact ⟨e₀.map_source hp_src, by change e₀.symm (e₀ p) ∈ W_M; rw [e₀.left_inv hp_src]; exact hp_WM⟩
    have htr_euc : IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) (y₀ i).1 0 := fun _ => by
      have h := htrans i (hg₁_eq.trans hg₂_eq.symm)
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 (g₁ (y₀ i).1)) ∘ g₁) (y₀ i).1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ ((chartAt Euc4 (g₁ (y₀ i).1)) ∘ g₂) 0).toLinearMap = ⊤ at h
      rw [hg₁_eq] at h
      exact h

    obtain ⟨ph, R, hR_pos, hph_cd, hph_symm_cd, hR_src, hph0, hR_W, hPlaneA, hPlaneB⟩ :=
      exists_euc4_smooth_transverse_straightening hV₁_open hV₂_open h1_cd h2_cd
        hx₁V hx₂V (congrArg e₀ (hg₁_eq.trans hg₂_eq.symm)) htr_euc hW_euc_open hp_Weuc

    let s_tail : ℝ := min (s₁ / 2) (R / 2)
    have hs_tail_pos : 0 < s_tail := lt_min (half_pos hs₁_pos) (half_pos hR_pos)
    let K_tail : Set M := (F' i).core '' {z : ClosedD2 | s_tail ≤ dist (z : Euc 2) (y₀ i).1}
    have hKtail_closed : IsClosed K_tail := by
      have hc : IsClosed {z : ClosedD2 | s_tail ≤ dist (z : Euc 2) (y₀ i).1} :=
        isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
      exact (hc.isCompact.image (F' i).core.continuous).isClosed
    have hp_not_tail : p ∉ K_tail := by
      rintro ⟨z, hz, hzp⟩
      have hzeq : y₀ i = z := by
        by_contra hne
        exact hclean i i z (Or.inr hne) hzp.symm
      rw [← hzeq, mem_ofPred_eq, dist_self] at hz
      linarith
    let U_avoid : Set Euc4 := Metric.ball (0 : Euc4) R ∩ (fun z => e₀.symm (ph z)) ⁻¹' K_tailᶜ
    have hUavoid_open : IsOpen U_avoid := by
      have hcont : ContinuousOn (fun z => e₀.symm (ph z)) (Metric.ball (0 : Euc4) R) := by
        refine e₀.continuousOn_symm.comp (hph_cd.continuousOn.mono
          (Metric.ball_subset_closedBall.trans hR_src)) fun z hz =>
          (hR_W ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).1
      exact hcont.isOpen_inter_preimage Metric.isOpen_ball hKtail_closed.isOpen_compl
    have h0_avoid : (0 : Euc4) ∈ U_avoid := by
      refine ⟨Metric.mem_ball_self hR_pos, ?_⟩
      change e₀.symm (ph 0) ∉ K_tail
      rw [hph0]
      change e₀.symm (e₀ (g₁ (y₀ i).1)) ∉ K_tail
      rw [hg₁_eq, e₀.left_inv hp_src]
      exact hp_not_tail
    obtain ⟨r_av, hr_av_pos, hr_av_sub⟩ := Metric.isOpen_iff.mp hUavoid_open 0 h0_avoid
    let r_s : ℝ := min (r_av / 2) (s_tail / 2)
    have hr_s_pos : 0 < r_s := lt_min (half_pos hr_av_pos) (half_pos hs_tail_pos)
    have hr_s_lt_R : r_s < R := by
      have h1 : r_s ≤ s_tail / 2 := min_le_right _ _
      have h2 : s_tail ≤ R / 2 := min_le_right _ _
      linarith
    have hr_s_lt_rav : r_s < r_av := by
      have h1 : r_s ≤ r_av / 2 := min_le_left _ _
      linarith
    let e_new : OpenPartialHomeomorph M Euc4 := e₀.trans ph.symm
    have he_new_max : e_new ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      trans_symm_mem_maximalAtlas_local he₀ hph_cd hph_symm_cd
    have hcb_rs_sub_R : Metric.closedBall (0 : Euc4) r_s ⊆ Metric.closedBall (0 : Euc4) R :=
      Metric.closedBall_subset_closedBall hr_s_lt_R.le
    have hcb_tgt : Metric.closedBall (0 : Euc4) r_s ⊆ e_new.target := fun z hz =>
      ⟨hR_src (hcb_rs_sub_R hz), (hR_W ⟨z, hcb_rs_sub_R hz, rfl⟩).1⟩
    have hdisj_K : Disjoint (e_new.symm '' Metric.closedBall (0 : Euc4) r_s) K := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmemK
      exact (hR_W ⟨z, hcb_rs_sub_R hz, rfl⟩).2.1.2 (Or.inl (Or.inl hmemK))
    let C : SmoothChart4D M K :=
      { e := e_new
        e_mem_atlas := he_new_max
        center := 0
        radius := r_s
        radius_pos := hr_s_pos
        scale := r_s / 8
        scale_pos := by linarith
        closedBall_subset_target := hcb_tgt
        disjoint_K := hdisj_K }
    have hC_center : C.scaledEmbed 0 = p := by
      change e₀.symm (ph ((0 : Euc4) + (r_s / 8) • 0)) = p
      rw [smul_zero, add_zero, hph0]
      change e₀.symm (e₀ (g₁ (y₀ i).1)) = p
      rw [hg₁_eq, e₀.left_inv hp_src]
    have hC_small : HasControlDiameter r δ₂ C.imgBall := by
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      have hw1 : e₀.symm (ph z₁) ∈ W_ctrl := (hR_W ⟨z₁, hcb_rs_sub_R hz₁, rfl⟩).2.2
      have hw2 : e₀.symm (ph z₂) ∈ W_ctrl := (hR_W ⟨z₂, hcb_rs_sub_R hz₂, rfl⟩).2.2
      calc dist (r (e₀.symm (ph z₁))) (r (e₀.symm (ph z₂)))
          ≤ dist (r (e₀.symm (ph z₁))) (r p) + dist (r p) (r (e₀.symm (ph z₂))) := dist_triangle _ _ _
        _ = dist (r (e₀.symm (ph z₁))) (r p) + dist (r (e₀.symm (ph z₂))) (r p) := by
            rw [dist_comm (r p)]
        _ < δ₂ (r p) / 3 + δ₂ (r p) / 3 := add_lt_add hw1.1 hw2.1
        _ = 2 / 3 * δ₂ (r p) := by ring
        _ < δ₂ (r (e₀.symm (ph z₁))) := hw1.2
    have hscale_in_rs : ∀ z ∈ Metric.closedBall (0 : Euc4) 1,
        C.scaledAffine z ∈ Metric.closedBall (0 : Euc4) r_s := fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      change ‖(0 : Euc4) + (r_s / 8) • z‖ ≤ r_s
      rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r_s / 8)]
      nlinarith
    have hA_sub : C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆
        Set.range (F' i).core := by
      rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
      have hzR : C.scaledAffine z ∈ Metric.closedBall (0 : Euc4) R :=
        hcb_rs_sub_R (hscale_in_rs z hz1)
      have haffA : C.scaledAffine z ∈ DiffTop.PlaneA :=
        ⟨by change ((0 : Euc4) + (r_s / 8) • z) 2 = 0; simp [hzA.1],
         by change ((0 : Euc4) + (r_s / 8) • z) 3 = 0; simp [hzA.2]⟩
      obtain ⟨hmemV1, hph_eq⟩ := hPlaneA (C.scaledAffine z) hzR haffA
      have hu_open : (y₀ i).1 + projLeft (rfl : 2 + 2 = 4) (C.scaledAffine z) ∈ OpenD2 :=
        hs₁_sub hmemV1.1
      let uPt : ClosedD2 := ⟨_, Metric.ball_subset_closedBall hu_open⟩
      refine ⟨uPt, ?_⟩
      change (F' i).core uPt = e₀.symm (ph (C.scaledAffine z))
      rw [hph_eq]
      change (F' i).core uPt = e₀.symm (e₀ (g₁ uPt.1))
      rw [e₀.left_inv hmemV1.2]
      exact ((F' i).extMap_eq (uPt, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hB_sub : C.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆
        Set.range (G' i).core := by
      rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
      have hzR : C.scaledAffine z ∈ Metric.closedBall (0 : Euc4) R :=
        hcb_rs_sub_R (hscale_in_rs z hz1)
      have haffB : C.scaledAffine z ∈ DiffTop.PlaneB :=
        ⟨by change ((0 : Euc4) + (r_s / 8) • z) 0 = 0; simp [hzB.1],
         by change ((0 : Euc4) + (r_s / 8) • z) 1 = 0; simp [hzB.2]⟩
      obtain ⟨hmemV2, hph_eq⟩ := hPlaneB (C.scaledAffine z) hzR haffB
      let sPt : SphereS2 :=
        ⟨sphereReflectTo (x₀ i) (sphereS2HemispherePlus (0 + projRight (rfl : 2 + 2 = 4) (C.scaledAffine z))),
         sphereReflectTo_mem_sphere (x₀ i) (sphereS2HemispherePlus_mem_sphere _)⟩
      refine ⟨sPt, ?_⟩
      change (G' i).core sPt = e₀.symm (ph (C.scaledAffine z))
      rw [hph_eq]
      change (G' i).core sPt = e₀.symm (e₀ (g₂ (0 + projRight (rfl : 2 + 2 = 4) (C.scaledAffine z))))
      rw [e₀.left_inv hmemV2]
      exact ((G' i).extMap_eq sPt ⟨0, mem_closedBall_self zero_le_one⟩).symm
    let T : SmoothTransverseChart r δ₂ K (Set.range (F' i).core) (Set.range (G' i).core) p :=
      { chart := C
        center_eq := hC_center
        scale_four := by change 4 * (r_s / 8) < r_s; linarith
        imgBall_small := hC_small
        planeA_subset := hA_sub
        planeB_subset := hB_sub }
    have hav : Disjoint T.chart.imgBall A := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzA
      exact (hR_W ⟨z, hcb_rs_sub_R hz, rfl⟩).2.1.2 (Or.inl (Or.inr hzA))
    refine ⟨T, r_s / 8, by linarith, hav, ?_, ?_⟩
    · -- Prove `chart_excl i` using `ph.injOn` on `closedBall 0 R` + avoidance of `A_other ∪ K_tail`!
      rintro y ⟨hyU, w, hw1, rfl⟩
      have hw_rs : C.scaledAffine w ∈ Metric.closedBall (0 : Euc4) r_s := hscale_in_rs w hw1
      have hw_R : C.scaledAffine w ∈ Metric.closedBall (0 : Euc4) R := hcb_rs_sub_R hw_rs
      have hw_not_other : C.scaledEmbed w ∉ A_other := fun h =>
        (hR_W ⟨C.scaledAffine w, hw_R, rfl⟩).2.1.2 (Or.inr h)
      have hw_not_tail : C.scaledEmbed w ∉ K_tail := by
        have hw_rav : C.scaledAffine w ∈ Metric.ball (0 : Euc4) r_av :=
          Metric.closedBall_subset_ball hr_s_lt_rav hw_rs
        exact (hr_av_sub hw_rav).2
      rcases mem_iUnion.mp hyU with ⟨j, u, hu_eq⟩
      have hji : j = i := by
        by_contra hne
        exact hw_not_other (mem_iUnion.mpr ⟨⟨j, hne⟩, u, hu_eq⟩)
      rw [hji] at hu_eq
      have hu_lt : dist (u : Euc 2) (y₀ i).1 < s_tail := by
        by_contra hge
        push Not at hge
        exact hw_not_tail ⟨u, hge, hu_eq⟩
      let zA : Euc4 := euc2ProdToEuc4 ((u : Euc 2) - (y₀ i).1, 0)
      have hzA_plane : zA ∈ DiffTop.PlaneA := ⟨rfl, rfl⟩
      have hzA_norm : ‖zA‖ = dist (u : Euc 2) (y₀ i).1 := by
        rw [dist_eq_norm]
        have hsq : ‖zA‖ ^ 2 = ‖(u : Euc 2) - (y₀ i).1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [zA, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hzA_R : zA ∈ Metric.closedBall (0 : Euc4) R := by
        rw [mem_closedBall_zero_iff, hzA_norm]
        have : s_tail ≤ R / 2 := min_le_right _ _
        linarith
      obtain ⟨_, hph_zA⟩ := hPlaneA zA hzA_R hzA_plane
      have hproj_zA : (y₀ i).1 + projLeft (rfl : 2 + 2 = 4) zA = (u : Euc 2) := by
        ext k; fin_cases k
        · change (y₀ i).1 0 + ((u : Euc 2) 0 - (y₀ i).1 0) = (u : Euc 2) 0; ring
        · change (y₀ i).1 1 + ((u : Euc 2) 1 - (y₀ i).1 1) = (u : Euc 2) 1; ring
      rw [hproj_zA] at hph_zA
      have hg1_u : g₁ u.1 = (F' i).core u :=
        (F' i).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hph_eq : ph (C.scaledAffine w) = ph zA := by
        have h1 : ph (C.scaledAffine w) ∈ e₀.target := (hR_W ⟨C.scaledAffine w, hw_R, rfl⟩).1
        have h2 : e₀ (C.scaledEmbed w) = ph (C.scaledAffine w) := e₀.right_inv h1
        rw [hph_zA]
        change ph (C.scaledAffine w) = e₀ (g₁ u.1)
        rw [hg1_u, hu_eq, h2]
      have hz_eq : C.scaledAffine w = zA :=
        ph.injOn (hR_src hw_R) (hR_src hzA_R) hph_eq
      have hwA : w ∈ DiffTop.PlaneA := by
        have h2 : (C.scaledAffine w) 2 = 0 := by rw [hz_eq]; exact hzA_plane.1
        have h3 : (C.scaledAffine w) 3 = 0 := by rw [hz_eq]; exact hzA_plane.2
        change (0 : Euc4) 2 + (r_s / 8) * w 2 = 0 at h2
        change (0 : Euc4) 3 + (r_s / 8) * w 3 = 0 at h3
        have hr8 : (r_s / 8 : ℝ) ≠ 0 := by linarith
        exact ⟨(mul_eq_zero.mp (by simpa using h2)).resolve_left hr8,
          (mul_eq_zero.mp (by simpa using h3)).resolve_left hr8⟩
      exact ⟨w, ⟨hwA, hw1⟩, rfl⟩
    · -- Prove `meridian_match i` identically via `hPlaneB` + `puncturedSphereCap_boundary`!
      intro z
      let w : Euc4 := euc2ProdToEuc4 (0, (1 : ℝ) • (z : Euc 2))
      have hw1 : w ∈ Metric.closedBall (0 : Euc4) 1 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖w‖ ^ 2 = 1 := by
          have hz1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz1
          simpa [w, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs] using hz1
        exact ((sq_le_sq₀ (norm_nonneg w) zero_le_one).mp (by linarith)).trans le_rfl
      have haff_R : C.scaledAffine w ∈ Metric.closedBall (0 : Euc4) R :=
        hcb_rs_sub_R (hscale_in_rs w hw1)
      have haff_B : C.scaledAffine w ∈ DiffTop.PlaneB :=
        ⟨by change ((0 : Euc4) + (r_s / 8) • w) 0 = 0; simp [w, euc2ProdToEuc4],
         by change ((0 : Euc4) + (r_s / 8) • w) 1 = 0; simp [w, euc2ProdToEuc4]⟩
      obtain ⟨hmemV2, hph_eq⟩ := hPlaneB (C.scaledAffine w) haff_R haff_B
      have hprojR : 0 + projRight (rfl : 2 + 2 = 4) (C.scaledAffine w) = (r_s / 8) • (z : Euc 2) := by
        ext k; fin_cases k
        · change (0 : ℝ) + ((0 : ℝ) + (r_s / 8) * (1 * (z : Euc 2) 0)) = (r_s / 8) * (z : Euc 2) 0; ring
        · change (0 : ℝ) + ((0 : ℝ) + (r_s / 8) * (1 * (z : Euc 2) 1)) = (r_s / 8) * (z : Euc 2) 1; ring
      rw [hprojR] at hph_eq
      change (G' i).core (puncturedSphereCap (x₀ i) (by linarith) (boundaryS1ToD2 z)) =
        e₀.symm (ph (C.scaledAffine w))
      rw [hph_eq]
      change (G' i).core (puncturedSphereCap (x₀ i) (by linarith) (boundaryS1ToD2 z)) =
        e₀.symm (e₀ (g₂ ((r_s / 8) • (z : Euc 2))))
      rw [e₀.left_inv (by rw [hprojR] at hmemV2; exact hmemV2)]
      change (G' i).framing (puncturedSphereCap (x₀ i) (by linarith) (boundaryS1ToD2 z),
        ⟨0, mem_closedBall_self zero_le_one⟩) = g₂ ((r_s / 8) • (z : Euc 2))
      rw [← (G' i).extMap_eq (puncturedSphereCap (x₀ i) (by linarith) (boundaryS1ToD2 z))
        ⟨0, mem_closedBall_self zero_le_one⟩]
      congr 1
      exact Prod.ext (puncturedSphereCap_boundary (x₀ i) (by linarith) z) rfl
  choose T latR hlatR hTavoid hchart_excl hmer_match using hone
  let GD : GeometricDualSystem r δ₂ K b F' :=
    { dual := G'
      dual_small := hG'_small
      pole := x₀
      hitPt := fun i => (F' i).core (y₀ i)
      hitPt_eq_dual := fun i => (hEq i).symm
      hitPt_mem_disc := fun i => ⟨y₀ i, rfl⟩
      chart := T
      chart_excl := hchart_excl
      unique_inter := hunique
      latR := latR
      latR_pos := hlatR
      merCenter := fun _ => 0
      merRad := fun _ => 1
      merRad_pos := fun _ => zero_lt_one
      mer_in_ball := fun _ => by simp
      meridian_match := hmer_match }
  exact ⟨GD, rfl, hTavoid⟩

set_option maxHeartbeats 600000 in
private lemma exists_interior_non_dp_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ₁ : ControlRadius} {K : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i : ι, CInfFramedDisc (b i))
    (GD : GeometricDualSystem r δ₁ K b F')
    (j : ι)
    {dp_j : Set ClosedD2} (hdp_fin : dp_j.Finite) :
    ∃ x₁ : ClosedD2,
      (x₁ : Euc 2) ∈ OpenD2 ∧
      x₁ ∉ dp_j ∧
      (F' j).core x₁ ∈ (GD.chart j).chart.scaledEmbed '' Metric.ball (0 : Euc4) (1 / 2) := by
  let Cj := (GD.chart j).chart
  have h1le : 1 * Cj.scale ≤ Cj.radius := by linarith [(GD.chart j).scale_four, Cj.scale_pos]
  let invSc : M → Euc 2 := fun q =>
    (euc4ToEuc2Prod (Cj.scale⁻¹ • (Cj.e q - Cj.center))).1
  have hinv_eq : ∀ w : Euc 2, ‖w‖ < 1 / 2 →
      invSc (Cj.scaledEmbed (euc2ProdToEuc4 (w, 0))) = w := fun w hw => by
    have hnorm : ‖euc2ProdToEuc4 (w, (0 : Euc 2))‖ ≤ 1 := by
      have hsq : ‖euc2ProdToEuc4 (w, (0 : Euc 2))‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg w, norm_nonneg (euc2ProdToEuc4 (w, (0 : Euc 2)))]
    have htgt : Cj.scaledAffine (euc2ProdToEuc4 (w, 0)) ∈ Cj.e.target :=
      Cj.closedBall_subset_target (by
        rw [SmoothChart4D.scaledAffine, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos Cj.scale_pos]
        nlinarith [Cj.scale_pos])
    dsimp only [invSc, SmoothChart4D.scaledEmbed, Function.comp_apply]
    rw [Cj.e.right_inv htgt, SmoothChart4D.scaledAffine, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ Cj.scale_pos.ne', one_smul, euc4ToEuc2Prod_euc2ProdToEuc4]

  let γBdy : Euc 1 → M := fun t =>
    (F' j).extMap (euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)], 0))
  have hγBdy_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ γBdy :=
    (F' j).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4_pipe.comp (euc2_circle_param_contDiff.prodMk contDiff_const)).contMDiff
  let U_bdy : Set (Euc 1) := γBdy ⁻¹' Cj.e.source
  have hUbdy_diff : DifferentiableOn ℝ (invSc ∘ γBdy) U_bdy := by
    have hchart_cd : ContDiffOn ℝ ∞ (Cj.e ∘ γBdy) U_bdy :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas Cj.e_mem_atlas).comp hγBdy_sm.contMDiffOn (fun _ ht => ht))
    have hlin : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod (Cj.scale⁻¹ • (z - Cj.center))).1) := by
      have h1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
        have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 0, z 1] i) := by
          refine contDiff_pi.mpr fun i => ?_
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
      exact h1.comp ((contDiff_id.sub contDiff_const).const_smul Cj.scale⁻¹)
    exact (hlin.contDiffOn.comp hchart_cd (fun _ _ => mem_univ _)).differentiableOn (by simp)
  have hbad_bdy : volume ((invSc ∘ γBdy) '' U_bdy) = 0 :=
    volume_image_eq_zero_of_lt (by decide : 1 < 2) hUbdy_diff
  have hbad_dp : volume ((invSc ∘ (F' j).core) '' dp_j) = 0 :=
    (hdp_fin.image (invSc ∘ (F' j).core)).measure_zero volume
  have hbad_zero : volume (((invSc ∘ γBdy) '' U_bdy) ∪ ((invSc ∘ (F' j).core) '' dp_j)) = 0 :=
    measure_union_null hbad_bdy hbad_dp
  have hball_pos : 0 < volume (Metric.ball (0 : Euc 2) (1 / 2)) :=
    Metric.measure_ball_pos volume (0 : Euc 2) (by norm_num)
  have hnot_sub : ¬ (Metric.ball (0 : Euc 2) (1 / 2) ⊆
      ((invSc ∘ γBdy) '' U_bdy) ∪ ((invSc ∘ (F' j).core) '' dp_j)) := fun hsub =>
    hball_pos.ne' (measure_mono_null hsub hbad_zero)
  rcases Set.not_subset.mp hnot_sub with ⟨w, hw_ball, hw_not⟩
  have hw_lt : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  let z4 : Euc4 := euc2ProdToEuc4 (w, 0)
  have hz4_norm : ‖z4‖ < 1 / 2 := by
    have hsq : ‖z4‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [z4, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg w, norm_nonneg z4]
  have hz4_ball : z4 ∈ Metric.ball (0 : Euc4) (1 / 2) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz4_norm
  have hz4_planeA : z4 ∈ DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1 :=
    ⟨⟨rfl, rfl⟩, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz4_ball)⟩
  have hq_mem : Cj.scaledEmbed z4 ∈ Set.range (F' j).core :=
    (GD.chart j).planeA_subset ⟨z4, hz4_planeA, rfl⟩
  rcases hq_mem with ⟨x₁, hx₁_eq⟩
  have hx₁_open : (x₁ : Euc 2) ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    by_contra hge
    have hx₁_norm : ‖(x₁ : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 x₁) (not_lt.mp hge)
    let zS : BoundaryS1 := ⟨x₁.1, by rw [mem_sphere_zero_iff_norm]; exact hx₁_norm⟩
    obtain ⟨θ, _, hcos, hsin⟩ := exists_angle_of_boundaryS1 zS
    let t1 : Euc 1 := WithLp.toLp 2 ![θ]
    have hγ_eq : γBdy t1 = (F' j).core x₁ := by
      have hvec : (WithLp.toLp 2 ![Real.cos (t1 0), Real.sin (t1 0)] : Euc 2) = x₁.1 := by
        ext i; fin_cases i
        · simpa [t1, zS] using hcos
        · simpa [t1, zS] using hsin
      change (F' j).extMap (euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (t1 0), Real.sin (t1 0)], 0)) =
        (F' j).framing (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hvec, ← (F' j).extMap_eq]; rfl
    have ht1_src : t1 ∈ U_bdy := by
      change γBdy t1 ∈ Cj.e.source
      rw [hγ_eq, hx₁_eq]
      exact Cj.e.map_target (Cj.closedBall_subset_target (by
        rw [SmoothChart4D.scaledAffine, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos Cj.scale_pos]
        nlinarith [Cj.scale_pos]))
    apply hw_not
    left
    refine ⟨t1, ht1_src, ?_⟩
    change invSc (γBdy t1) = w
    rw [hγ_eq, hx₁_eq]
    exact hinv_eq w hw_lt
  have hx₁_not_dp : x₁ ∉ dp_j := fun hdp => by
    apply hw_not
    right
    refine ⟨x₁, hdp, ?_⟩
    change invSc ((F' j).core x₁) = w
    rw [hx₁_eq]
    exact hinv_eq w hw_lt
  exact ⟨x₁, hx₁_open, hx₁_not_dp, ⟨z4, hz4_ball, hx₁_eq.symm⟩⟩

set_option maxHeartbeats 1500000 in
/-- The local meridian cap in the complement of the cores and an extra obstacle. -/
private lemma exists_relative_meridional_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K A : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i : ι, CInfFramedDisc (b i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (GD : GeometricDualSystem r (chainControlRadius η 5 (by omega)) K b F')
    (hA : ∀ i, Disjoint ((F' i).framing '' handleInterior) A)
    (hChartA : ∀ i, Disjoint (GD.chart i).chart.imgBall A)
    (hDualA : ∀ i, Disjoint (Set.range (GD.dual i).core) A)
    (j : ι)
    (y₀ : ClosedD2) (hy₀_open : (y₀ : Euc 2) ∈ OpenD2)
    (hdp_fin : {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ j ∨ x ≠ z) ∧
      (F' j).core x = (F' l).core z}.Finite)
    (hy₀_not_dp : y₀ ∉ {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ j ∨ x ≠ z) ∧
      (F' j).core x = (F' l).core z})
    (hbij_y₀ : Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F' j).core y₀) ∘ (F' j).extMap)
        (handleToEuc4 (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)))) :
    ∃ W_nbhd : Set M, IsOpen W_nbhd ∧ (F' j).core y₀ ∈ W_nbhd ∧
      ∀ (γ_loc : C(BoundaryS1, M)),
        (∀ z : BoundaryS1, γ_loc z ∈ W_nbhd) →
        (∀ z : BoundaryS1, γ_loc z ∉ (K ∪ A) ∪ ⋃ l : ι, Set.range (F' l).core) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range (F' j).framing ∪ (GD.chart j).chart.imgBall ∪
            Set.range (GD.dual j).core ∧
          Disjoint (Set.range H) ((K ∪ A) ∪ ⋃ l : ι, Set.range (F' l).core) := by
  classical
  let δ₁ := chainControlRadius η 5 (by omega)
  let dp_j : Set ClosedD2 :=
    {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ j ∨ x ≠ z) ∧ (F' j).core x = (F' l).core z}
  let obstacleW : Set M := (K ∪ A) ∪ ⋃ l : ι, Set.range (F' l).core


  obtain ⟨x₁, hx₁_open, hx₁_not_dp, hx₁_chart⟩ :=
    exists_interior_non_dp_in_chart F' GD j hdp_fin
  let B_dp : Set (Euc 2) := Subtype.val '' dp_j
  have hBdp_fin : B_dp.Finite := hdp_fin.image Subtype.val
  have hy₀_B : (y₀ : Euc 2) ∉ B_dp := fun ⟨x, hx, hEq⟩ => hy₀_not_dp (Subtype.ext hEq ▸ hx)
  have hx₁_B : (x₁ : Euc 2) ∉ B_dp := fun ⟨x, hx, hEq⟩ => hx₁_not_dp (Subtype.ext hEq ▸ hx)
  obtain ⟨α, hα0, hα1, hα_good⟩ :=
    exists_path_in_openD2_avoiding_finite hy₀_open hx₁_open hBdp_fin hy₀_B hx₁_B
  have hα_not_dp : ∀ t : unitInterval, α t ∉ dp_j := fun t hdp =>
    (hα_good t).2 ⟨α t, hdp, rfl⟩

  have htube_clear : ∃ ε_tube : ℝ, 0 < ε_tube ∧ ε_tube < 1 ∧
      (∀ (t : unitInterval) (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube →
        (F' j).framing (α t, v) ∉ obstacleW) ∧
      (∀ (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube →
        (F' j).framing (x₁, v) ∈ (GD.chart j).chart.scaledEmbed ''
          {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA}) := by

    have hε1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 ∧
        ∀ (t : unitInterval) (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε₁ →
          (F' j).framing (α t, v) ∉ obstacleW := by
      by_contra hno
      push Not at hno
      choose t v hv_pos hv_le hv_hit using fun n : ℕ =>
        hno (1 / ((n : ℝ) + 2)) (by positivity) (by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨t₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := t) (fun _ => mem_univ _)
      have hv_tend : Tendsto (fun k => v (φ k)) atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [tendsto_subtype_rng]
        refine squeeze_zero_norm (fun k => hv_le (φ k)) ?_
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa [Function.comp_def] using h1.comp hφ_mono.tendsto_atTop
      have hfr_tend : Tendsto (fun k => (F' j).framing (α (t (φ k)), v (φ k))) atTop
          (𝓝 ((F' j).core (α t₀))) :=
        (F' j).framing.continuous.continuousAt.tendsto.comp
          ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend)

      obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := hF'_lf ((F' j).core (α t₀))
      let S₀ := hU₀_fin.toFinset.erase j
      let BadOther : Set M := ⋃ l ∈ S₀, Set.range (F' l).core
      have hBadOther_cl : IsClosed BadOther :=
        Set.Finite.isClosed_biUnion S₀.finite_toSet fun l _ => (isCompact_range (F' l).core.continuous).isClosed
      have hnot_other : (F' j).core (α t₀) ∉ BadOther := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨l, hlS, z, hz⟩
        have hne : l ≠ j := (Finset.mem_erase.mp hlS).1
        exact hα_not_dp t₀ ⟨l, z, Or.inl hne, hz.symm⟩
      have hW₁_nhds : U₀ ∩ BadOtherᶜ ∈ 𝓝 ((F' j).core (α t₀)) :=
        Filter.inter_mem hU₀_nhds (hBadOther_cl.isOpen_compl.mem_nhds hnot_other)
      have hev_j : ∀ᶠ k in atTop, ∃ z : ClosedD2, (F' j).framing (α (t (φ k)), v (φ k)) = (F' j).core z := by
        filter_upwards [hfr_tend.eventually hW₁_nhds] with k hk
        rcases hv_hit (φ k) with hK | hF
        · exfalso
          rcases hK with hK | hA'
          · exact Set.disjoint_left.mp (F' j).disjoint_K ⟨_, rfl⟩ hK
          · have hvlt : ‖(v (φ k) : Euc 2)‖ < 1 := (hv_le (φ k)).trans_lt (by
              rw [div_lt_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
            have hpt : (α (t (φ k)), v (φ k)) ∈ handleInterior :=
              ⟨(hα_good (t (φ k))).1, mem_ball_zero_iff.mpr hvlt⟩
            exact Set.disjoint_left.mp (hA j) (Set.mem_image_of_mem (F' j).framing hpt) hA'
        · rcases mem_iUnion.mp hF with ⟨l, z, hz⟩
          by_cases hlj : l = j
          · subst hlj; exact ⟨z, hz.symm⟩
          · exfalso
            have hl_in : l ∈ S₀ := Finset.mem_erase.mpr ⟨hlj, hU₀_fin.mem_toFinset.mpr
              ⟨(F' j).framing (α (t (φ k)), v (φ k)), (F' l).range_core_subset ⟨z, hz⟩, hk.1⟩⟩
            exact hk.2 (mem_iUnion₂.mpr ⟨l, hl_in, z, hz⟩)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_j
      choose z_seq hz_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hcptD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      obtain ⟨z₀, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := z_seq) (fun _ => mem_univ _)
      have hcore_lim : Tendsto (fun m => (F' j).core (z_seq (ψ m))) atTop (𝓝 ((F' j).core z₀)) :=
        (F' j).core.continuous.continuousAt.tendsto.comp hψ_tend
      have hfr_lim2 : Tendsto (fun m => (F' j).core (z_seq (ψ m))) atTop (𝓝 ((F' j).core (α t₀))) :=
        (hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr
          fun m => hz_eq (ψ m)
      have hcore_eq : (F' j).core (α t₀) = (F' j).core z₀ := tendsto_nhds_unique hfr_lim2 hcore_lim
      have hz₀_eq : z₀ = α t₀ := by
        by_contra hne
        exact hα_not_dp t₀ ⟨j, z₀, Or.inr (Ne.symm hne), hcore_eq⟩
      subst hz₀_eq
      obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := (F' j).locally_injective (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hpair1 : Tendsto (fun m => (α (t (φ (ψ m + N₀))), v (φ (ψ m + N₀)))) atTop
          (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend).comp
          ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
      have hpair2 : Tendsto (fun m => (z_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
          atTop (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        hψ_tend.prodMk_nhds tendsto_const_nhds
      obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
      have hEq_m : (F' j).framing (α (t (φ (ψ m + N₀))), v (φ (ψ m + N₀))) =
          (F' j).framing (z_seq (ψ m), ⟨0, mem_closedBall_self zero_le_one⟩) := hz_eq (ψ m)
      have hv0 : v (φ (ψ m + N₀)) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        congrArg Prod.snd (hUinj hm1 hm2 hEq_m)
      have hpos := hv_pos (φ (ψ m + N₀))
      rw [hv0] at hpos; simp at hpos
    obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := hε1

    let Cj := (GD.chart j).chart
    have h1le : 1 * Cj.scale ≤ Cj.radius := by linarith [(GD.chart j).scale_four, Cj.scale_pos]
    have hUchart_open : IsOpen (Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1) := by
      have hEq : Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 =
          Cj.e.source ∩ Cj.e ⁻¹' Metric.ball Cj.center Cj.scale := by
        ext q
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw_s : Cj.scaledAffine w ∈ Metric.ball Cj.center Cj.scale := by
            rw [SmoothChart4D.scaledAffine, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs, abs_of_pos Cj.scale_pos]
            have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            nlinarith [Cj.scale_pos]
          have hw_t : Cj.scaledAffine w ∈ Cj.e.target :=
            Cj.closedBall_subset_target (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith) hw_s))
          exact ⟨Cj.e.map_target hw_t, by
            change Cj.e (Cj.e.symm (Cj.scaledAffine w)) ∈ Metric.ball Cj.center Cj.scale
            rwa [Cj.e.right_inv hw_t]⟩
        · rintro ⟨hq_src, hq_ball⟩
          let w : Euc4 := Cj.scale⁻¹ • (Cj.e q - Cj.center)
          refine ⟨w, ?_, ?_⟩
          · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Cj.scale_pos,
              inv_mul_lt_iff₀ Cj.scale_pos, mul_one]
            simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
          · change Cj.e.symm (Cj.center + Cj.scale • w) = q
            dsimp only [w]
            rw [smul_smul, mul_inv_cancel₀ Cj.scale_pos.ne', one_smul, add_sub_cancel, Cj.e.left_inv hq_src]
      rw [hEq]
      exact Cj.e.continuousOn.isOpen_inter_preimage Cj.e.open_source Metric.isOpen_ball
    have hx₁_in_open : (F' j).framing (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
        Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 :=
      (Set.image_mono (Metric.ball_subset_ball (by norm_num))) hx₁_chart
    have hcont_x₁ : Continuous (fun v : ClosedD2 => (F' j).framing (x₁, v)) :=
      (F' j).framing.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp (hUchart_open.preimage hcont_x₁)
      ⟨0, mem_closedBall_self zero_le_one⟩ hx₁_in_open
    let ε_tube := min ε₁ (ε₂ / 2)
    refine ⟨ε_tube, lt_min hε₁_pos (half_pos hε₂_pos), lt_of_le_of_lt (min_le_left _ _) hε₁_lt,
      fun t v hv0 hvle => hε₁ t v hv0 (hvle.trans (min_le_left _ _)), fun v hv0 hvle => ?_⟩
    have hv_in : v ∈ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) ε₂ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt (hvle.trans (min_le_right _ _)) (half_lt_self hε₂_pos)
    rcases hε₂_sub hv_in with ⟨w, hw_ball, hw_eq⟩
    refine ⟨w, ⟨Metric.ball_subset_closedBall hw_ball, fun hwA => ?_⟩, hw_eq⟩
    have hmemF : (F' j).framing (x₁, v) ∈ Set.range (F' j).core := by
      have hw_eq' : Cj.scaledEmbed w = (F' j).framing (x₁, v) := hw_eq
      rw [← hw_eq']
      exact (GD.chart j).planeA_subset ⟨w, ⟨hwA, Metric.ball_subset_closedBall hw_ball⟩, rfl⟩
    have hα1_eq : α 1 = x₁ := Subtype.ext hα1
    exact hε₁ 1 v hv0 (hvle.trans (min_le_left _ _)) (Or.inr (mem_iUnion.mpr ⟨j, hα1_eq ▸ hmemF⟩))
  obtain ⟨ε_tube, hεtube_pos, hεtube_lt, htube_avoid, htube_chart⟩ := htube_clear

  have hclear_y₀ : ∃ r_clear : ℝ, 0 < r_clear ∧ r_clear < 1 ∧
      Metric.closedBall (y₀ : Euc 2) r_clear ⊆ OpenD2 ∧
      ∀ (a : ClosedD2) (v : ClosedD2),
        (a : Euc 2) ∈ Metric.closedBall (y₀ : Euc 2) r_clear →
        0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ r_clear →
        (F' j).framing (a, v) ∉ obstacleW := by
    obtain ⟨r_o, hro_pos, hro_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (y₀ : Euc 2) hy₀_open
    by_contra hno
    push Not at hno
    choose a v ha_cb hv_pos hv_le hv_hit using fun n : ℕ =>
      hno (min (min (r_o / 2) (1 / 2)) (1 / ((n : ℝ) + 2)))
        (lt_min (lt_min (half_pos hro_pos) (by norm_num)) (by positivity))
        (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
        ((Metric.closedBall_subset_ball (by
          have h1 := (min_le_left (min (r_o / 2) (1 / 2)) (1 / ((n : ℝ) + 2))).trans (min_le_left _ _)
          linarith)).trans hro_sub)
    have ha_tend : Tendsto a atTop (𝓝 y₀) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : dist (a n : Euc 2) (y₀ : Euc 2) ≤ 1 / ((n : ℝ) + 2) :=
        (Metric.mem_closedBall.mp (ha_cb n)).trans (min_le_right _ _)
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlt : 1 / ε < (n : ℝ) + 2 := by linarith
        rw [div_lt_iff₀ hε, mul_comm] at hlt
        exact hlt
      exact lt_of_le_of_lt h1 h2
    have hv_tend : Tendsto v atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      refine squeeze_zero_norm (fun n => (hv_le n).trans (min_le_right _ _)) ?_
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have hfr_tend : Tendsto (fun n => (F' j).framing (a n, v n)) atTop (𝓝 ((F' j).core y₀)) :=
      (F' j).framing.continuous.continuousAt.tendsto.comp (ha_tend.prodMk_nhds hv_tend)
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := hF'_lf ((F' j).core y₀)
    let S₀ := hU₀_fin.toFinset.erase j
    let BadOther : Set M := ⋃ l ∈ S₀, Set.range (F' l).core
    have hBadOther_cl : IsClosed BadOther :=
      Set.Finite.isClosed_biUnion S₀.finite_toSet fun l _ => (isCompact_range (F' l).core.continuous).isClosed
    have hnot_other : (F' j).core y₀ ∉ BadOther := by
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨l, hlS, z, hz⟩
      exact hy₀_not_dp ⟨l, z, Or.inl (Finset.mem_erase.mp hlS).1, hz.symm⟩
    have hW₁_nhds : U₀ ∩ BadOtherᶜ ∈ 𝓝 ((F' j).core y₀) :=
      Filter.inter_mem hU₀_nhds (hBadOther_cl.isOpen_compl.mem_nhds hnot_other)
    have hev_j : ∀ᶠ n in atTop, ∃ z : ClosedD2, (F' j).framing (a n, v n) = (F' j).core z := by
      filter_upwards [hfr_tend.eventually hW₁_nhds] with n hn
      rcases hv_hit n with hK | hF
      · exfalso
        rcases hK with hK | hA'
        · exact Set.disjoint_left.mp (F' j).disjoint_K ⟨_, rfl⟩ hK
        · have halt : (a n : Euc 2) ∈ OpenD2 := hro_sub (closedBall_subset_ball
            (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hro_pos)) (ha_cb n))
          have hvlt : ‖(v n : Euc 2)‖ < 1 :=
            ((hv_le n).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by norm_num)
          have hpt : (a n, v n) ∈ handleInterior := ⟨halt, mem_ball_zero_iff.mpr hvlt⟩
          exact Set.disjoint_left.mp (hA j) (Set.mem_image_of_mem (F' j).framing hpt) hA'
      · rcases mem_iUnion.mp hF with ⟨l, z, hz⟩
        by_cases hlj : l = j
        · subst hlj; exact ⟨z, hz.symm⟩
        · exfalso
          have hl_in : l ∈ S₀ := Finset.mem_erase.mpr ⟨hlj, hU₀_fin.mem_toFinset.mpr
            ⟨(F' j).framing (a n, v n), (F' l).range_core_subset ⟨z, hz⟩, hn.1⟩⟩
          exact hn.2 (mem_iUnion₂.mpr ⟨l, hl_in, z, hz⟩)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_j
    choose z_seq hz_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hcptD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    obtain ⟨z₀, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := z_seq) (fun _ => mem_univ _)
    have hcore_lim : Tendsto (fun m => (F' j).core (z_seq (ψ m))) atTop (𝓝 ((F' j).core z₀)) :=
      (F' j).core.continuous.continuousAt.tendsto.comp hψ_tend
    have hfr_lim2 : Tendsto (fun m => (F' j).core (z_seq (ψ m))) atTop (𝓝 ((F' j).core y₀)) :=
      (hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr fun m => hz_eq (ψ m)
    have hcore_eq : (F' j).core y₀ = (F' j).core z₀ := tendsto_nhds_unique hfr_lim2 hcore_lim
    have hz₀_eq : z₀ = y₀ := by
      by_contra hne
      exact hy₀_not_dp ⟨j, z₀, Or.inr (Ne.symm hne), hcore_eq⟩
    rw [hz₀_eq] at hψ_tend
    obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := (F' j).locally_injective (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpair1 : Tendsto (fun m => (a (ψ m + N₀), v (ψ m + N₀))) atTop
        (𝓝 (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      (ha_tend.prodMk_nhds hv_tend).comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    have hpair2 : Tendsto (fun m => (z_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
        atTop (𝓝 (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      hψ_tend.prodMk_nhds tendsto_const_nhds
    obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
    have hEq_m : (F' j).framing (a (ψ m + N₀), v (ψ m + N₀)) =
        (F' j).framing (z_seq (ψ m), ⟨0, mem_closedBall_self zero_le_one⟩) := hz_eq (ψ m)
    have hv0 : v (ψ m + N₀) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      congrArg Prod.snd (hUinj hm1 hm2 hEq_m)
    have hpos := hv_pos (ψ m + N₀)
    rw [hv0] at hpos; simp at hpos
  obtain ⟨r_clear, hrclear_pos, hrclear_lt, hrclear_open, hrclear_avoid⟩ := hclear_y₀

  let e := chartAt Euc4 ((F' j).core y₀)
  let z_y : Euc4 := handleToEuc4 (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  have he_src_zy : (F' j).extMap z_y ∈ e.source := by
    have hEq : (F' j).extMap z_y = (F' j).core y₀ := (F' j).extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hEq]; exact mem_chart_source Euc4 ((F' j).core y₀)
  have hcd_zy : ContDiffAt ℝ ∞ (e ∘ (F' j).extMap) z_y := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ (F' j).extMap) z_y :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas ((F' j).core y₀))).contMDiffAt
        (e.open_source.mem_nhds he_src_zy)).comp z_y (F' j).contMDiff_extMap.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hmd
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ (F' j).extMap) z_y).toLinearMap hbij_y₀).toContinuousLinearEquiv
  have hfd_L : HasFDerivAt (e ∘ (F' j).extMap) (L_eq : Euc4 →L[ℝ] Euc4) z_y := by
    have hEq : (L_eq : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ (F' j).extMap) z_y :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hcd_zy.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd_zy.toOpenPartialHomeomorph (e ∘ (F' j).extMap) hfd_L (by simp)
  have hzy_ph : z_y ∈ ph.source := hcd_zy.mem_toOpenPartialHomeomorph_source hfd_L (by simp)
  have hUift_open : IsOpen (ph.source ∩ (F' j).extMap ⁻¹' e.source) :=
    ph.open_source.inter (e.open_source.preimage (F' j).contMDiff_extMap.continuous)
  obtain ⟨r_ift, hrift_pos, hrift_sub⟩ := Metric.isOpen_iff.mp hUift_open z_y ⟨hzy_ph, he_src_zy⟩
  let r_loc : ℝ := min (min r_clear ε_tube) (r_ift / 3)
  have hrloc_pos : 0 < r_loc := lt_min (lt_min hrclear_pos hεtube_pos) (by positivity)
  have hrloc_rclear : r_loc ≤ r_clear := (min_le_left _ _).trans (min_le_left _ _)
  have hrloc_etube : r_loc ≤ ε_tube := (min_le_left _ _).trans (min_le_right _ _)
  have hrloc_lt1 : r_loc < 1 := lt_of_le_of_lt hrloc_rclear hrclear_lt
  let B_euc : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ Metric.ball (y₀ : Euc 2) r_loc ∧
                (euc4ToEuc2Prod w).2 ∈ Metric.ball (0 : Euc 2) r_loc}
  have hBeuc_open : IsOpen B_euc :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod_pipe)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_euc4ToEuc2Prod_pipe))
  have hBeuc_sub : B_euc ⊆ ph.source ∩ (F' j).extMap ⁻¹' e.source := by
    intro w ⟨hw1, hw2⟩
    apply hrift_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ‖w - z_y‖ ^ 2 = ‖(euc4ToEuc2Prod w).1 - (y₀ : Euc 2)‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [z_y, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      ring
    have h1 : ‖(euc4ToEuc2Prod w).1 - (y₀ : Euc 2)‖ < r_loc := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw1
    have h2 : ‖(euc4ToEuc2Prod w).2‖ < r_loc := by
      simpa [Metric.mem_ball, dist_zero_right] using hw2
    have hle_rift : r_loc ≤ r_ift / 3 := min_le_right _ _
    have hsq_lt : ‖w - z_y‖ ^ 2 < r_ift ^ 2 := by
      rw [hsub]
      nlinarith [norm_nonneg ((euc4ToEuc2Prod w).1 - (y₀ : Euc 2)),
        norm_nonneg (euc4ToEuc2Prod w).2, hrift_pos]
    nlinarith [norm_nonneg (w - z_y), hrift_pos]
  let W_nbhd : Set M := e.source ∩ e ⁻¹' (ph.target ∩ ph.symm ⁻¹' B_euc)
  have hW_open : IsOpen W_nbhd :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hBeuc_open)
  have hW_mem : (F' j).core y₀ ∈ W_nbhd := by
    have hzy_eq : (F' j).extMap z_y = (F' j).core y₀ :=
      (F' j).extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨mem_chart_source Euc4 ((F' j).core y₀), ?_, ?_⟩
    · rw [← hzy_eq]
      exact ph.map_source hzy_ph
    · change ph.symm (e ((F' j).core y₀)) ∈ B_euc
      rw [← hzy_eq]
      have hli : ph.symm (e ((F' j).extMap z_y)) = z_y := ph.left_inv hzy_ph
      rw [hli]
      refine ⟨?_, ?_⟩
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (y₀.1, 0))).1 ∈ Metric.ball (y₀ : Euc 2) r_loc
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (y₀.1, 0))).2 ∈ Metric.ball (0 : Euc 2) r_loc
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos

  refine ⟨W_nbhd, hW_open, hW_mem, fun γ_loc hγ_W hγ_avoid => ?_⟩
  let lift4 : BoundaryS1 → Euc4 := fun z => ph.symm (e (γ_loc z))
  have hlift4_cont : Continuous lift4 := by
    have heγ : Continuous (fun z : BoundaryS1 => e (γ_loc z)) :=
      e.continuousOn.comp_continuous γ_loc.continuous fun z => (hγ_W z).1
    exact ph.continuousOn_symm.comp_continuous heγ fun z => (hγ_W z).2.1
  have hlift4_B : ∀ z : BoundaryS1, lift4 z ∈ B_euc := fun z => (hγ_W z).2.2
  let aLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).1
  let bLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).2
  have haLift_cont : Continuous aLift := continuous_fst.comp (continuous_euc4ToEuc2Prod_pipe.comp hlift4_cont)
  have hbLift_cont : Continuous bLift := continuous_snd.comp (continuous_euc4ToEuc2Prod_pipe.comp hlift4_cont)
  have hlift_eq : ∀ z : BoundaryS1, (F' j).extMap (euc2ProdToEuc4 (aLift z, bLift z)) = γ_loc z := fun z => by
    have h4 : euc2ProdToEuc4 (aLift z, bLift z) = lift4 z := euc2ProdToEuc4_euc4ToEuc2Prod (lift4 z)
    rw [h4]
    have hsrc_l : (F' j).extMap (lift4 z) ∈ e.source := (hBeuc_sub (hlift4_B z)).2
    have hri : e ((F' j).extMap (lift4 z)) = e (γ_loc z) := ph.right_inv (hγ_W z).2.1
    rw [← e.left_inv hsrc_l, hri, e.left_inv (hγ_W z).1]
  have hbLift_ne : ∀ z : BoundaryS1, bLift z ≠ 0 := fun z h0 => by
    have ha_cb : aLift z ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hrclear_open (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hrloc_rclear (hlift4_B z).1)))
    have hmem : γ_loc z ∈ Set.range (F' j).core := by
      refine ⟨⟨aLift z, ha_cb⟩, ?_⟩
      change (F' j).framing (⟨aLift z, ha_cb⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = γ_loc z
      rw [← (F' j).extMap_eq]
      have h0' : (0 : Euc 2) = bLift z := h0.symm
      simpa [handleToEuc4, h0'] using hlift_eq z
    exact hγ_avoid z (Or.inr (mem_iUnion.mpr ⟨j, hmem⟩))

  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z => ⟨‖bLift z‖⁻¹ • bLift z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr (hbLift_ne z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne z))]⟩,
      Continuous.subtype_mk
        ((hbLift_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hbLift_ne z)).smul hbLift_cont)
        fun z => by
          change ‖bLift z‖⁻¹ • bLift z ∈ BoundaryS1
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr (hbLift_ne z)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne z))]⟩
  let ε_p : ℝ := r_loc / 2
  have hεp_pos : 0 < ε_p := half_pos hrloc_pos
  have hεp_rloc : ε_p ≤ r_loc := by dsimp only [ε_p]; linarith
  have hεp_etube : ε_p ≤ ε_tube := hεp_rloc.trans hrloc_etube
  have hεp_le1 : ε_p ≤ 1 := (hεp_rloc.trans hrloc_lt1.le)

  let γ_in : C(BoundaryS1, M) :=
    ⟨fun z => (F' j).framing (x₁, ⟨ε_p • (φ z : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
          norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩),
      (F' j).framing.continuous.comp
        (continuous_const.prodMk
          (Continuous.subtype_mk ((continuous_subtype_val.comp φ.continuous).const_smul ε_p)
            fun z => by
              change ε_p • (φ z : Euc 2) ∈ ClosedD2
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
                norm_eq_one_of_boundaryS1, mul_one]
              exact hεp_le1))⟩
  have hγin_chart : ∀ z : BoundaryS1,
      γ_in z ∈ (GD.chart j).chart.scaledEmbed ''
        {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA} := fun z => by
    apply htube_chart
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]
      exact hεp_pos
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]
      exact hεp_etube

  let η_aux : ControlRadius :=
    ⟨fun t => 16 * δ₁ t, continuous_const.mul δ₁.continuous_toFun, fun t => by linarith [δ₁.pos t]⟩
  have hδ₁_le_aux : ∀ t : HalfLine, δ₁ t ≤ chainControlRadius η_aux 2 (by omega) t := by
    intro t
    unfold chainControlRadius lipschitzControlRadius infConvFun
    refine le_ciInf fun z => ?_
    change δ₁ t ≤ η_aux z / (4 * (2 : ℝ)) + (1 / (4 * (2 : ℝ))) * dist t z
    have hlip := chainControlRadius_lipschitz η (N := 5) (by omega) t z
    have h1 : (1 / (4 * (5 : ℝ))) * dist t z ≤ (1 / (4 * (2 : ℝ))) * dist t z :=
      mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg
    have h2 : δ₁ t - δ₁ z ≤ (1 / (4 * (5 : ℝ))) * dist t z := (abs_le.mp hlip).2
    have h3 : η_aux z / (4 * (2 : ℝ)) = 2 * δ₁ z := by
      change 16 * δ₁ z / (4 * (2 : ℝ)) = 2 * δ₁ z; ring
    rw [h3]; linarith [δ₁.pos z]
  let Tj : SmoothTransverseChart r (chainControlRadius η_aux 2 (by omega)) K
      (Set.range (F' j).core) (Set.range (GD.dual j).core) (GD.hitPt j) :=
    { chart := (GD.chart j).chart
      center_eq := (GD.chart j).center_eq
      scale_four := (GD.chart j).scale_four
      imgBall_small := hasControlDiameter_mono_radius hδ₁_le_aux (GD.chart j).imgBall_small
      planeA_subset := (GD.chart j).planeA_subset
      planeB_subset := (GD.chart j).planeB_subset }
  obtain ⟨H_in, hHin_bdy, hHin_ran, hHin_disj, _⟩ :=
    pi1_negligible_meridian_of_geometric_dual F' j (GD.dual j) (GD.pole j) (GD.hitPt_eq_dual j) Tj
      (hasControlDiameter_mono_radius hδ₁_le_aux ((GD.dual_small j).mono (GD.dual j).range_core_subset))
      (GD.chart_excl j) (GD.unique_inter j) (GD.latR_pos j) (GD.merCenter j) (GD.merRad_pos j)
      (GD.mer_in_ball j) (GD.meridian_match j) γ_in hγin_chart

  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · simp [dite_eq_left h]
      · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let A1 : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 3}
  let A2 : Set ClosedD2 := {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖ ∧ ‖(w : Euc 2)‖ ≤ 2 / 3}
  let A3 : Set ClosedD2 := {w : ClosedD2 | 2 / 3 ≤ ‖(w : Euc 2)‖}
  have hA1_cl : IsClosed A1 := isClosed_le continuous_subtype_val.norm continuous_const
  have hA2_cl : IsClosed A2 := (isClosed_le continuous_const continuous_subtype_val.norm).inter
    (isClosed_le continuous_subtype_val.norm continuous_const)
  have hA3_cl : IsClosed A3 := isClosed_le continuous_const continuous_subtype_val.norm
  let scale3 : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 3
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H1 : ClosedD2 → M := fun w => H_in (scale3 w)
  let tMid : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let H2 : ClosedD2 → M := fun w =>
    (F' j).framing (α (tMid w), ⟨ε_p • (φ (uDir w) : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
        norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩)
  let sOut : ClosedD2 → ℝ := fun w => max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖))
  have hsOut_01 : ∀ w : ClosedD2, 0 ≤ sOut w ∧ sOut w ≤ 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have haOut_mem : ∀ w : ClosedD2,
      (1 - sOut w) • aLift (uDir w) + sOut w • (y₀ : Euc 2) ∈ Metric.ball (y₀ : Euc 2) r_loc := fun w =>
    convex_ball (y₀ : Euc 2) r_loc (hlift4_B (uDir w)).1 (Metric.mem_ball_self hrloc_pos)
      (sub_nonneg.mpr (hsOut_01 w).2) (hsOut_01 w).1 (sub_add_cancel _ _)
  have hbOut_norm : ∀ w : ClosedD2,
      ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ =
        (1 - sOut w) * ‖bLift (uDir w)‖ + sOut w * ε_p := fun w => by
    have hb_eq : bLift (uDir w) = ‖bLift (uDir w)‖ • (φ (uDir w) : Euc 2) := by
      change bLift (uDir w) = ‖bLift (uDir w)‖ • (‖bLift (uDir w)‖⁻¹ • bLift (uDir w))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne (uDir w))), one_smul]
    have hcomb : (1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2)) =
        ((1 - sOut w) * ‖bLift (uDir w)‖ + sOut w * ε_p) • (φ (uDir w) : Euc 2) := by
      conv_lhs => rw [hb_eq]
      rw [smul_smul, smul_smul, ← add_smul]
    rw [hcomb, norm_smul, Real.norm_eq_abs, norm_eq_one_of_boundaryS1, mul_one, abs_of_nonneg]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hsOut_01 w).2) (norm_nonneg _))
      (mul_nonneg (hsOut_01 w).1 hεp_pos.le)
  have hbOut_bounds : ∀ w : ClosedD2,
      0 < ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ ∧
      ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ ≤ r_loc := fun w => by
    rw [hbOut_norm w]
    have hb_pos : 0 < ‖bLift (uDir w)‖ := norm_pos_iff.mpr (hbLift_ne (uDir w))
    have hb_lt : ‖bLift (uDir w)‖ < r_loc := by
      simpa [Metric.mem_ball, dist_zero_right] using (hlift4_B (uDir w)).2
    have h0 := (hsOut_01 w).1
    have h1 := (hsOut_01 w).2
    constructor
    · by_cases hs0 : sOut w = 0
      · rw [hs0]; linarith
      · have hs_pos : 0 < sOut w := lt_of_le_of_ne h0 (Ne.symm hs0)
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb_pos.le]
    · nlinarith [sub_nonneg.mpr h1]
  let a3Pt : ClosedD2 → ClosedD2 := fun w =>
    ⟨(1 - sOut w) • aLift (uDir w) + sOut w • (y₀ : Euc 2),
      Metric.ball_subset_closedBall (hrclear_open (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hrloc_rclear (haOut_mem w))))⟩
  let b3Pt : ClosedD2 → ClosedD2 := fun w =>
    ⟨(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2)),
      mem_closedBall_zero_iff.mpr ((hbOut_bounds w).2.trans hrloc_lt1.le)⟩
  let H3 : ClosedD2 → M := fun w => (F' j).framing (a3Pt w, b3Pt w)
  let Hfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 3 then H1 w
    else if ‖(w : Euc 2)‖ ≤ 2 / 3 then H2 w
    else H3 w

  have huDir_cont : ContinuousOn uDir {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖} := by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    have hne : ∀ w ∈ {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖}, (w : Euc 2) ≠ 0 := fun w hw h0 => by
      have : (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw
      rw [h0, norm_zero] at this; linarith
    exact ((continuous_subtype_val.norm.continuousOn.inv₀
      fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr
      fun w hw => by
        change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) =
          ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
        rw [dite_eq_right (hne w hw)]
  have hH1_cont : ContinuousOn H1 A1 := by
    have hs3_cont : ContinuousOn scale3 A1 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (3 : ℝ)).continuousOn.congr fun w hw => by
        have hw' : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) = (3 : ℝ) • (w : Euc 2)
        rw [dite_eq_left hw']
    exact H_in.continuous.comp_continuousOn hs3_cont
  have hH2_cont : ContinuousOn H2 A2 := by
    have hu2 : ContinuousOn uDir A2 := huDir_cont.mono (by exact fun _ hw => hw.1)
    have ht_cont : Continuous tMid :=
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))).subtype_mk _
    have hp1 : ContinuousOn (fun w : ClosedD2 => α (tMid w)) A2 := (α.continuous.comp ht_cont).continuousOn
    have hp2 : ContinuousOn (fun w : ClosedD2 =>
        (⟨ε_p • (φ (uDir w) : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
            norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩ : ClosedD2)) A2 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact ((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu2).const_smul ε_p
    exact (F' j).framing.continuous.comp_continuousOn (hp1.prodMk hp2)
  have hH3_cont : ContinuousOn H3 A3 := by
    have hu3 : ContinuousOn uDir A3 := huDir_cont.mono fun w hw => by
      have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; change (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖; linarith
    have hs_cont : Continuous sOut :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))
    have hp1 : ContinuousOn a3Pt A3 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (((continuous_const.sub hs_cont).continuousOn.smul (haLift_cont.comp_continuousOn hu3)).add
        (hs_cont.continuousOn.smul continuousOn_const))
    have hp2 : ContinuousOn b3Pt A3 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (((continuous_const.sub hs_cont).continuousOn.smul (hbLift_cont.comp_continuousOn hu3)).add
        (hs_cont.continuousOn.smul
          (((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu3).const_smul ε_p)))
    exact (F' j).framing.continuous.comp_continuousOn (hp1.prodMk hp2)
  have hseam12 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 3 → H1 w = H2 w := by
    intro w hw
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hsc : scale3 w = boundaryS1ToD2 (uDir w) := by
      ext1
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num
    have ht1 : tMid w = 1 := by ext1; change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num
    have hα1' : α 1 = x₁ := Subtype.ext hα1
    change H_in (scale3 w) = H2 w
    rw [hsc, hHin_bdy (uDir w)]
    dsimp only [γ_in, ContinuousMap.coe_mk, H2]
    rw [ht1, hα1']
  have hseam23 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 2 / 3 → H2 w = H3 w := by
    intro w hw
    have ht0 : tMid w = 0 := by ext1; change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 0; rw [hw]; norm_num
    have hs1 : sOut w = 1 := by change max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num
    have hα0' : α 0 = y₀ := Subtype.ext hα0
    dsimp only [H2, H3]
    congr 1
    refine Prod.ext ?_ ?_
    · ext1
      change (α (tMid w) : Euc 2) = (1 - sOut w) • aLift (uDir w) + sOut w • (y₀ : Euc 2)
      rw [ht0, hα0', hs1]; simp
    · ext1
      change ε_p • (φ (uDir w) : Euc 2) =
        (1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))
      rw [hs1]; simp
  have hHfun_cont : Continuous Hfun := by
    have hcov : (A1 ∪ A2) ∪ A3 = Set.univ := by
      ext w
      simp only [A1, A2, A3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA1_cl.union hA2_cl) hA3_cl
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hA1_cl hA2_cl
      · exact hH1_cont.congr fun w hw => by
          have h1 : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw
          dsimp only [Hfun]; rw [ite_eq_left h1]
      · exact hH2_cont.congr fun w hw => by
          by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
          · dsimp only [Hfun]; rw [ite_eq_left h1]; exact hseam12 w (le_antisymm h1 hw.1)
          · dsimp only [Hfun]; rw [ite_eq_right h1, ite_eq_left hw.2]
    · exact hH3_cont.congr fun w hw => by
        have hnot1 : ¬ ‖(w : Euc 2)‖ ≤ 1 / 3 := by
          have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; linarith
        by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_left h2]
          exact hseam23 w (le_antisymm h2 hw)
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_right h2]
  refine ⟨⟨Hfun, hHfun_cont⟩, ?_, ?_, ?_⟩
  · -- Boundary agrees with `γ_loc`!
    intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz0 : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot1 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 3; linarith
    have hnot2 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 2 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 2 / 3; linarith
    change Hfun (boundaryS1ToD2 z) = γ_loc z
    dsimp only [Hfun]
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hu : uDir (boundaryS1ToD2 z) = z := by
      ext1
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      have hzb : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 := hz0
      rw [dite_eq_right hzb]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); rw [hz1, inv_one, one_smul]
    have hs0 : sOut (boundaryS1ToD2 z) = 0 := by
      change max 0 (min 1 (3 - 3 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num
    dsimp only [H3]
    rw [← (F' j).extMap_eq]
    have harg : handleToEuc4 (a3Pt (boundaryS1ToD2 z), b3Pt (boundaryS1ToD2 z)) =
        euc2ProdToEuc4 (aLift z, bLift z) := by
      change euc2ProdToEuc4
        ((1 - sOut (boundaryS1ToD2 z)) • aLift (uDir (boundaryS1ToD2 z)) + sOut (boundaryS1ToD2 z) • (y₀ : Euc 2),
         (1 - sOut (boundaryS1ToD2 z)) • bLift (uDir (boundaryS1ToD2 z)) + sOut (boundaryS1ToD2 z) • (ε_p • (φ (uDir (boundaryS1ToD2 z)) : Euc 2))) =
        euc2ProdToEuc4 (aLift z, bLift z)
      rw [hs0, hu]; simp
    rw [harg, hlift_eq z]
  · -- Range contained in `Set.range (F' j).framing ∪ (GD.chart j).chart.imgBall ∪ Set.range (GD.dual j).core`!
    rintro _ ⟨w, rfl⟩
    change Hfun w ∈ _
    dsimp only [Hfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1]
      rcases hHin_ran ⟨scale3 w, rfl⟩ with hC | hG
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hG
    · rw [ite_eq_right h1]
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [ite_eq_right h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
  · -- Completely disjoint from `obstacleW`!
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ hmem
    change Hfun w ∈ obstacleW at hmem
    dsimp only [Hfun] at hmem
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1] at hmem
      rcases hmem with (hK | hA') | hF
      · exact Set.disjoint_left.mp hHin_disj ⟨scale3 w, rfl⟩ (Or.inl hK)
      · rcases hHin_ran ⟨scale3 w, rfl⟩ with hC | hG
        · exact Set.disjoint_left.mp (hChartA j) hC hA'
        · exact Set.disjoint_left.mp (hDualA j) hG hA'
      · exact Set.disjoint_left.mp hHin_disj ⟨scale3 w, rfl⟩ (Or.inr hF)
    · rw [ite_eq_right h1] at hmem
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2] at hmem
        exact htube_avoid (tMid w) _
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_pos)
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_etube)
          hmem
      · rw [ite_eq_right h2] at hmem
        dsimp only [H3] at hmem
        exact hrclear_avoid (a3Pt w) (b3Pt w)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrloc_rclear (haOut_mem w)))
          (hbOut_bounds w).1 ((hbOut_bounds w).2.trans hrloc_rclear) hmem

set_option maxHeartbeats 2000000 in
/-- Relative version of the two-scale meridional piping construction. -/
private theorem isDeltaEtaOneConnected_compl_of_geometricDualSystem_relative
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (δ_loop η : ControlRadius) {K A : Set M} (hK : IsClosed (K ∪ A)) {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i : ι, CInfFramedDisc (b i))
    (hF'_small : ∀ i, HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range (F' i).framing))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (hF'_bij : ∀ (i : ι) (y : ClosedD2), (y : Euc 2) ∈ OpenD2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((F' i).core y) ∘ (F' i).extMap)
        (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))))
    (hF'_dp : ∀ i : ι, {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ i ∨ x ≠ z) ∧
      (F' i).core x = (F' l).core z}.Finite)
    (GD : GeometricDualSystem r (chainControlRadius η 5 (by omega)) K b F')
    (hA : ∀ i, Disjoint ((F' i).framing '' handleInterior) A)
    (hChartA : ∀ i, Disjoint (GD.chart i).chart.imgBall A)
    (hDualA : ∀ i, Disjoint (Set.range (GD.dual i).core) A)
    (h1c_K : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ (K ∪ A)} => r x.1)
      δ_loop (chainControlRadius η 5 (by omega))) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ (K ∪ A) ∪ ⋃ i : ι, Set.range (F' i).core} => r x.1)
      δ_loop η := by
  classical
  let δ₁ : ControlRadius := chainControlRadius η 5 (by omega)
  let obstacleW : Set M := (K ∪ A) ∪ ⋃ i : ι, Set.range (F' i).core
  have hW_closed : IsClosed obstacleW :=
    hK.union ((hF'_lf.subset fun i => (F' i).range_core_subset).isClosed_iUnion
      fun i => (isCompact_range (F' i).core.continuous).isClosed)
  intro γ hγ_small

  let γK : C(BoundaryS1, {y : M // y ∉ (K ∪ A)}) :=
    ⟨fun z => ⟨(γ z).1, fun hKmem => (γ z).2 (Or.inl hKmem)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hγK_small : HasControlDiameter (fun x : {y : M // y ∉ (K ∪ A)} => r x.1) δ_loop (Set.range γK) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hγ_small (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
  obtain ⟨D₀K, hD₀K_bdy, hD₀K_small⟩ := h1c_K γK hγK_small
  let D₀ : C(ClosedD2, M) := ⟨fun x => (D₀K x).1, continuous_subtype_val.comp D₀K.continuous⟩
  have hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = (γ z).1 := fun z =>
    congrArg Subtype.val (hD₀K_bdy z)
  have hD₀_disjK : Disjoint (Set.range D₀) (K ∪ A) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxK; exact (D₀K x).2 hxK
  have hD₀_small : HasControlDiameter r δ₁ (Set.range D₀) := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩; exact hD₀K_small (D₀K x₁) ⟨x₁, rfl⟩ (D₀K x₂) ⟨x₂, rfl⟩

  by_cases hD₀_good : ∀ x : ClosedD2, D₀ x ∉ obstacleW
  · refine ⟨⟨fun x => ⟨D₀ x, hD₀_good x⟩, D₀.continuous.subtype_mk _⟩,
      fun z => Subtype.ext (hD₀_bdy z), ?_⟩
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    exact lt_of_lt_of_le (hD₀_small (D₀ x₁) ⟨x₁, rfl⟩ (D₀ x₂) ⟨x₂, rfl⟩)
      (chainControlRadius_le_self η (by omega) _)

  push Not at hD₀_good
  let S_bad : Set ClosedD2 := {x : ClosedD2 | D₀ x ∈ obstacleW}
  have hSbad_cl : IsClosed S_bad := hW_closed.preimage D₀.continuous
  have hcptD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hSbad_cpt : IsCompact S_bad := hSbad_cl.isCompact
  have hSbad_lt1 : ∀ x ∈ S_bad, ‖(x : Euc 2)‖ < 1 := fun x hx => by
    by_contra hge
    have hnorm1 : ‖(x : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 x) (not_lt.mp hge)
    let zS : BoundaryS1 := ⟨x.1, by rw [mem_sphere_zero_iff_norm]; exact hnorm1⟩
    have hx_eq : x = boundaryS1ToD2 zS := Subtype.ext rfl
    have hDx : D₀ x = (γ zS).1 := by rw [hx_eq, hD₀_bdy zS]
    exact (γ zS).2 (hDx ▸ hx)
  obtain ⟨x_max, hx_max, hxmax_max⟩ :=
    hSbad_cpt.exists_isMaxOn hD₀_good continuous_subtype_val.norm.continuousOn
  let m₀ : ℝ := ‖(x_max : Euc 2)‖
  have hm₀_nn : 0 ≤ m₀ := norm_nonneg _
  have hm₀_lt1 : m₀ < 1 := hSbad_lt1 x_max hx_max
  let r₁ : ℝ := m₀ + (1 - m₀) / 5
  let r₂' : ℝ := m₀ + 2 * (1 - m₀) / 5
  let r₂ : ℝ := m₀ + 3 * (1 - m₀) / 5
  let r₃ : ℝ := m₀ + 4 * (1 - m₀) / 5
  have hr_ord : m₀ < r₁ ∧ r₁ < r₂' ∧ r₂' < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [r₁, r₂', r₂, r₃] <;> linarith
  have hr₁_pos : 0 < r₁ := by linarith

  let A_col : Set ClosedD2 := {x : ClosedD2 | r₁ ≤ ‖(x : Euc 2)‖}
  have hAcol_cpt : IsCompact A_col :=
    (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have hD₀_col_avoid : Disjoint (D₀ '' A_col) obstacleW := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxA, rfl⟩ hxW
    have hle : ‖(x : Euc 2)‖ ≤ m₀ := hxmax_max hxW
    have hge : r₁ ≤ ‖(x : Euc 2)‖ := hxA
    linarith [hr_ord.1]


  let retr : Euc 2 → ClosedD2 := fun x =>
    ⟨(1 / max 1 ‖x‖) • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have hden_pos : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (div_pos zero_lt_one hden_pos), one_div, inv_mul_le_iff₀ hden_pos, mul_one]
      exact le_max_right _ _⟩
  have hretr_cont : Continuous retr := by
    refine Continuous.subtype_mk ?_ _
    have hden_ne : ∀ x : Euc 2, max (1 : ℝ) ‖x‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hden_ne).smul continuous_id
  have hretr_id : ∀ x (hx : x ∈ Metric.closedBall (0 : Euc 2) 1), retr x = ⟨x, hx⟩ := fun x hx => by
    apply Subtype.ext
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    change (1 / max (1 : ℝ) ‖x‖) • x = x
    rw [max_eq_left h1, div_one, one_smul]
  let D_ext : Euc 2 → M := fun x => D₀ (retr x)
  have hDext_cont : Continuous D_ext := D₀.continuous.comp hretr_cont
  have hDext_eq : ∀ x : ClosedD2, D_ext x.1 = D₀ x := fun x => by
    change D₀ (retr x.1) = D₀ x; rw [hretr_id x.1 x.2]
  have hDext_img : D_ext '' Metric.closedBall (0 : Euc 2) 1 = Set.range D₀ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (hDext_eq ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, hDext_eq x⟩

  have : Nonempty M := ⟨D₀ ⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨T⟩ := exists_compactSubmanifoldTube (n := 4) (isCompact_range D₀.continuous)

  obtain ⟨ε_ctrl0, hεctrl0_pos, hεctrl0⟩ :=
    exists_c0_margin_preserve_hasControlDiameter hr isCompact_univ D₀.continuous
      (by simpa [Set.image_univ] using hD₀_small)
  have hmargin_open : ∀ (S : Set ClosedD2) (U : Set M), IsCompact S → IsOpen U → D₀ '' S ⊆ U →
      ∃ ε > 0, ∀ x ∈ S, Metric.ball (D₀ x) ε ⊆ U := by
    intro S U hS hU hSU
    by_cases hSne : S.Nonempty
    · have hpt : ∀ p : M, ∃ r > 0, (p ∈ D₀ '' S → Metric.ball p (2 * r) ⊆ U) := by
        intro p
        by_cases hp : p ∈ D₀ '' S
        · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU p (hSU hp)
          exact ⟨ρ / 2, half_pos hρ_pos, fun _ => by simpa [mul_div_cancel₀] using hρ_sub⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
      choose rad hrad_pos hrad_sub using hpt
      obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hS.image D₀.continuous).elim_finite_subcover_image
        (fun _ _ => Metric.isOpen_ball) (fun p hp => mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (hrad_pos p)⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hSne
        rcases mem_iUnion₂.mp (hs_cov ⟨x₀, hx₀, rfl⟩) with ⟨p, hp, _⟩
        exact ⟨p, hp⟩
      let sFin := hs_fin.toFinset
      have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨p, hp⟩; exact ⟨p, hs_fin.mem_toFinset.mpr hp⟩
      let ε := sFin.inf' hsFin_ne rad
      refine ⟨ε, (Finset.lt_inf'_iff hsFin_ne).mpr fun p _ => hrad_pos p, fun x hx w hw => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hxc⟩
      have hεc : ε ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hcs)
      refine hrad_sub c (hs_sub hcs) ?_
      rw [Metric.mem_ball] at hw hxc ⊢
      exact lt_of_le_of_lt (dist_triangle w (D₀ x) c) (by linarith)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, zero_lt_one, fun x hx => False.elim (by rw [hSne] at hx; exact hx)⟩
  obtain ⟨ε_K0, hεK0_pos, hεK0⟩ :=
    hmargin_open Set.univ (K ∪ A)ᶜ isCompact_univ hK.isOpen_compl
      (Set.subset_compl_iff_disjoint_right.mpr (by simpa [Set.image_univ] using hD₀_disjK))
  obtain ⟨ε_col0, hεcol0_pos, hεcol0⟩ :=
    hmargin_open A_col obstacleWᶜ hAcol_cpt hW_closed.isOpen_compl
      (Set.subset_compl_iff_disjoint_right.mpr hD₀_col_avoid)
  obtain ⟨ε_U1, hεU1_pos, hεU1⟩ :=
    hmargin_open Set.univ T.U₁ isCompact_univ T.isOpen_U₁
      (by simpa [Set.image_univ] using T.K_subset_U₁)
  let ε_gl : ℝ := min (min (ε_ctrl0 / 2) (ε_K0 / 2)) (min (ε_col0 / 2) ε_U1)
  have hεgl_pos : 0 < ε_gl := lt_min (lt_min (half_pos hεctrl0_pos) (half_pos hεK0_pos))
    (lt_min (half_pos hεcol0_pos) hεU1_pos)

  have htube_tol : ∃ ε_sm > 0,
      (∀ x : ClosedD2, Metric.ball (D₀ x) ε_sm ⊆ T.U₁) ∧
      ∀ (x : ClosedD2) (q : M), dist q (D₀ x) < ε_sm →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (t • T.Φ q + (1 - t) • T.Φ (D₀ x)) ∈ T.W ∧
          dist (T.π (t • T.Φ q + (1 - t) • T.Φ (D₀ x))) (D₀ x) < ε_gl := by
    have hptW : ∀ p : M, ∃ rW > 0, (p ∈ Set.range D₀ →
        Metric.ball (T.Φ p) (2 * rW) ⊆ T.W ∧
        ∀ z ∈ Metric.ball (T.Φ p) (2 * rW), dist (T.π z) p < ε_gl / 2) := by
      intro p
      by_cases hp : p ∈ Set.range D₀
      · have hpU1 : p ∈ T.U₁ := T.K_subset_U₁ hp
        have hΦW : T.Φ p ∈ T.W := T.Φ_U₁_subset_W ⟨p, hpU1, rfl⟩
        obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp T.isOpen_W (T.Φ p) hΦW
        have hπ_at : ContinuousAt T.π (T.Φ p) :=
          T.contMDiffOn_π.continuousOn.continuousAt (T.isOpen_W.mem_nhds hΦW)
        obtain ⟨r2, hr2_pos, hr2⟩ := Metric.continuousAt_iff.mp hπ_at (ε_gl / 2) (half_pos hεgl_pos)
        refine ⟨min r1 r2 / 2, by positivity, fun _ => ⟨?_, ?_⟩⟩
        · exact (Metric.ball_subset_ball (by
            have := min_le_left r1 r2; linarith)).trans hr1_sub
        · intro z hz
          rw [← T.π_comp_Φ p hpU1]
          exact hr2 (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by have := min_le_right r1 r2; linarith))
      · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
    choose rW hrW_pos hrW_spec using hptW
    have hptM : ∀ p : M, ∃ rM > 0, (p ∈ Set.range D₀ →
        ∀ q ∈ Metric.ball p (2 * rM), dist (T.Φ q) (T.Φ p) < rW p ∧ dist q p < ε_gl / 2) := by
      intro p
      by_cases hp : p ∈ Set.range D₀
      · obtain ⟨r1, hr1_pos, hr1⟩ := Metric.continuousAt_iff.mp
          (T.contMDiff_Φ.continuous.continuousAt (x := p)) (rW p) (hrW_pos p)
        refine ⟨min r1 (ε_gl / 2) / 2, by positivity, fun _ q hq => ⟨?_, ?_⟩⟩
        · exact hr1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (by have := min_le_left r1 (ε_gl / 2); linarith))
        · exact lt_of_lt_of_le (Metric.mem_ball.mp hq) (by have := min_le_right r1 (ε_gl / 2); linarith)
      · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
    choose rM hrM_pos hrM_spec using hptM
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_range D₀.continuous).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun p hp => mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (hrM_pos p)⟩)
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩) with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨p, hp⟩; exact ⟨p, hs_fin.mem_toFinset.mpr hp⟩
    let ε_s := min (sFin.inf' hsFin_ne rM) ε_U1
    have hεs_pos : 0 < ε_s := lt_min ((Finset.lt_inf'_iff hsFin_ne).mpr fun p _ => hrM_pos p) hεU1_pos
    refine ⟨ε_s, hεs_pos, fun x => (Metric.ball_subset_ball (min_le_right _ _)).trans (hεU1 x (mem_univ _)),
      fun x q hq t ht => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, rfl⟩) with ⟨c, hcs, hxc⟩
    have hεc : ε_s ≤ rM c := (min_le_left _ _).trans (Finset.inf'_le rM (hs_fin.mem_toFinset.mpr hcs))
    have hx2 : D₀ x ∈ Metric.ball c (2 * rM c) := Metric.ball_subset_ball (by linarith [hrM_pos c]) hxc
    have hq2 : q ∈ Metric.ball c (2 * rM c) := by
      rw [Metric.mem_ball] at hxc ⊢
      exact lt_of_le_of_lt (dist_triangle q (D₀ x) c) (by linarith)
    have hΦx := (hrM_spec c (hs_sub hcs) (D₀ x) hx2).1
    have hΦq := (hrM_spec c (hs_sub hcs) q hq2).1
    have hdx := (hrM_spec c (hs_sub hcs) (D₀ x) hx2).2
    have hconv_in : t • T.Φ q + (1 - t) • T.Φ (D₀ x) ∈ Metric.ball (T.Φ c) (2 * rW c) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : t • T.Φ q + (1 - t) • T.Φ (D₀ x) - T.Φ c =
          t • (T.Φ q - T.Φ c) + (1 - t) • (T.Φ (D₀ x) - T.Φ c) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [hsplit]
      calc ‖t • (T.Φ q - T.Φ c) + (1 - t) • (T.Φ (D₀ x) - T.Φ c)‖
          ≤ ‖t • (T.Φ q - T.Φ c)‖ + ‖(1 - t) • (T.Φ (D₀ x) - T.Φ c)‖ := norm_add_le _ _
        _ = t * dist (T.Φ q) (T.Φ c) + (1 - t) * dist (T.Φ (D₀ x)) (T.Φ c) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), dist_eq_norm, dist_eq_norm]
        _ ≤ t * rW c + (1 - t) * rW c := by
            nlinarith [ht.1, sub_nonneg.mpr ht.2]
        _ = rW c := by ring
        _ < 2 * rW c := by linarith [hrW_pos c]
    refine ⟨(hrW_spec c (hs_sub hcs)).1 hconv_in, ?_⟩
    have hπc := (hrW_spec c (hs_sub hcs)).2 _ hconv_in
    calc dist (T.π (t • T.Φ q + (1 - t) • T.Φ (D₀ x))) (D₀ x)
        ≤ dist (T.π (t • T.Φ q + (1 - t) • T.Φ (D₀ x))) c + dist c (D₀ x) := dist_triangle _ _ _
      _ = dist (T.π (t • T.Φ q + (1 - t) • T.Φ (D₀ x))) c + dist (D₀ x) c := by rw [dist_comm c]
      _ < ε_gl / 2 + ε_gl / 2 := add_lt_add hπc hdx
      _ = ε_gl := add_halves ε_gl
  obtain ⟨ε_sm, hεsm_pos, hεsm_U1, hεsm_tube⟩ := htube_tol
  obtain ⟨D_sm, V_sm, hVsm_open, hD2_Vsm, _, hDsm_cont, hDsm_sm, _, _, _, hDsm_close⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK hDext_cont (by rw [hDext_img]; exact hD₀_disjK)
      (by rw [hDext_img]; exact hD₀_small) isClosed_empty isOpen_empty Subset.rfl
      (fun _ h => False.elim h) hεsm_pos
  obtain ⟨χ, hχ_sm, hχ_bounds, hχ_one, hχ_zero⟩ :=
    exists_smooth_cutoff_between_compact_open (isCompact_closedBall (0 : Euc 2) r₂)
      Metric.isOpen_ball (Metric.closedBall_subset_ball hr_ord.2.2.2.1)
  let Z_gl : ClosedD2 → Euc T.N := fun x => χ x.1 • T.Φ (D_sm x.1) + (1 - χ x.1) • T.Φ (D₀ x)
  have hZ_inW : ∀ x : ClosedD2, Z_gl x ∈ T.W := fun x =>
    (hεsm_tube x (D_sm x.1) (by rw [← hDext_eq x]; exact hDsm_close x.1 x.2) (χ x.1) (hχ_bounds x.1)).1
  let D₁ : C(ClosedD2, M) :=
    ⟨fun x => T.π (Z_gl x),
      T.contMDiffOn_π.continuousOn.comp_continuous
        (((hχ_sm.continuous.comp continuous_subtype_val).smul
          (T.contMDiff_Φ.continuous.comp (hDsm_cont.comp continuous_subtype_val))).add
         ((continuous_const.sub (hχ_sm.continuous.comp continuous_subtype_val)).smul
          (T.contMDiff_Φ.continuous.comp D₀.continuous))) hZ_inW⟩
  have hD₁_close : ∀ x : ClosedD2, dist (D₁ x) (D₀ x) < ε_gl := fun x =>
    (hεsm_tube x (D_sm x.1) (by rw [← hDext_eq x]; exact hDsm_close x.1 x.2) (χ x.1) (hχ_bounds x.1)).2
  have hD₁_eq_sm : ∀ x : ClosedD2, (x : Euc 2) ∈ Metric.closedBall (0 : Euc 2) r₂ → D₁ x = D_sm x.1 := by
    intro x hx
    have h1 : χ x.1 = 1 := hχ_one x.1 hx
    change T.π (χ x.1 • T.Φ (D_sm x.1) + (1 - χ x.1) • T.Φ (D₀ x)) = D_sm x.1
    rw [h1, one_smul, sub_self, zero_smul, add_zero]
    exact T.π_comp_Φ (D_sm x.1) (hεsm_U1 x (by rw [Metric.mem_ball, ← hDext_eq x]; exact hDsm_close x.1 x.2))
  have hD₁_bdy : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = (γ z).1 := by
    intro z
    have hnot : (z : Euc 2) ∉ Metric.ball (0 : Euc 2) r₃ := by
      rw [Metric.mem_ball, dist_zero_right, norm_eq_one_of_boundaryS1 z]; linarith [hr_ord.2.2.2.2]
    have h0 : χ z.1 = 0 := hχ_zero z.1 hnot
    change T.π (χ z.1 • T.Φ (D_sm z.1) + (1 - χ z.1) • T.Φ (D₀ (boundaryS1ToD2 z))) = (γ z).1
    rw [h0, zero_smul, sub_zero, one_smul, zero_add,
      T.π_comp_Φ (D₀ (boundaryS1ToD2 z)) (T.K_subset_U₁ ⟨_, rfl⟩), hD₀_bdy z]

  have hfin_nbhd : ∃ (S_fin : Finset ι) (U_fin : Set M),
      IsOpen U_fin ∧ D_sm '' Metric.closedBall (0 : Euc 2) r₁ ⊆ U_fin ∧
      ∀ k : ι, k ∉ S_fin → Disjoint U_fin (Set.range (F' k).framing) := by
    have hcpt : IsCompact (D_sm '' Metric.closedBall (0 : Euc 2) r₁) :=
      (isCompact_closedBall (0 : Euc 2) r₁).image hDsm_cont
    choose U_y hUy_nhds hUy_fin using hF'_lf
    obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
      (fun y _ => isOpen_interior) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, mem_interior_iff_mem_nhds.mpr (hUy_nhds y)⟩)
    let U_fin : Set M := ⋃ y ∈ t, interior (U_y y)
    have hS_fin : (⋃ y ∈ t, {k : ι | (Set.range (F' k).framing ∩ U_y y).Nonempty}).Finite :=
      ht_fin.biUnion fun y _ => hUy_fin y
    refine ⟨hS_fin.toFinset, U_fin, isOpen_biUnion fun _ _ => isOpen_interior, ht_cov, fun k hk => ?_⟩
    rw [Set.disjoint_left]
    intro p hpU hpF
    rcases mem_iUnion₂.mp hpU with ⟨y, hyt, hpy⟩
    exact hk (hS_fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨y, hyt, ⟨p, hpF, interior_subset hpy⟩⟩))
  obtain ⟨S_fin, U_fin, hUfin_open, hDsm_Ufin, hUfin_disj⟩ := hfin_nbhd

  have hε_Ufin_ex : ∃ ε_u > 0, ∀ x ∈ Metric.closedBall (0 : Euc 2) r₁,
      Metric.ball (D_sm x) ε_u ⊆ U_fin := by
    have hpt : ∀ p : M, ∃ r > 0, (p ∈ D_sm '' Metric.closedBall (0 : Euc 2) r₁ → Metric.ball p (2 * r) ⊆ U_fin) := by
      intro p
      by_cases hp : p ∈ D_sm '' Metric.closedBall (0 : Euc 2) r₁
      · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hUfin_open p (hDsm_Ufin hp)
        exact ⟨ρ / 2, half_pos hρ_pos, fun _ => by simpa [mul_div_cancel₀] using hρ_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := ((isCompact_closedBall (0 : Euc 2) r₁).image hDsm_cont).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun p hp => mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (hrad_pos p)⟩)
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨0, Metric.mem_closedBall_self hr₁_pos.le, rfl⟩) with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨p, hp⟩; exact ⟨p, hs_fin.mem_toFinset.mpr hp⟩
    let ε := sFin.inf' hsFin_ne rad
    refine ⟨ε, (Finset.lt_inf'_iff hsFin_ne).mpr fun p _ => hrad_pos p, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hxc⟩
    have hεc : ε ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hcs)
    refine hrad_sub c (hs_sub hcs) ?_
    rw [Metric.mem_ball] at hw hxc ⊢
    exact lt_of_le_of_lt (dist_triangle w (D_sm x) c) (by linarith)
  obtain ⟨ε_u, hεu_pos, hεu_sub⟩ := hε_Ufin_ex

  let B_fin := S_fin.card
  let eS : Fin B_fin ≃ S_fin := S_fin.equivFin.symm
  let idxOf : Fin B_fin → ι := fun a => (eS a).1
  let surf : Fin B_fin → Euc 2 → M := fun a x => (F' (idxOf a)).extMap (euc2ProdToEuc4 (x, 0))
  have hsurf_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf a) := fun a =>
    (F' (idxOf a)).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4_pipe.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let P_dp : Set M := ⋃ a : Fin B_fin, (F' (idxOf a)).core ''
    {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ idxOf a ∨ x ≠ z) ∧ (F' (idxOf a)).core x = (F' l).core z}
  have hPdp_fin : P_dp.Finite :=
    Set.finite_iUnion fun a => (hF'_dp (idxOf a)).image (F' (idxOf a)).core
  let K_bdy : Fin B_fin → Set (Euc 1) := fun _ => {t : Euc 1 | t 0 ∈ Set.Icc (-Real.pi) Real.pi}
  have hKbdy_cpt : ∀ a, IsCompact (K_bdy a) := fun a => by
    let iso : ℝ ≃ₜ Euc 1 :=
      { toFun := fun t => WithLp.toLp 2 ![t]
        invFun := fun v => v 0
        left_inv := fun _ => rfl
        right_inv := fun v => by ext i; fin_cases i; rfl
        continuous_toFun := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact continuous_id)
        continuous_invFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous }
    have hEq : K_bdy a = iso '' Set.Icc (-Real.pi) Real.pi := by
      ext v; constructor
      · intro hv; exact ⟨v 0, hv, by ext i; fin_cases i; rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    exact isCompact_Icc.image iso.continuous
  let bdyCurve : Fin B_fin → Euc 1 → M := fun a t =>
    (F' (idxOf a)).extMap (euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)], 0))
  have hbdyCurve_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (bdyCurve a) := fun a =>
    (F' (idxOf a)).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4_pipe.comp (euc2_circle_param_contDiff.prodMk contDiff_const)).contMDiff
  have hV_r₂' : Metric.closedBall (0 : Euc 2) r₂' ⊆ V_sm :=
    (Metric.closedBall_subset_closedBall (by linarith [hr_ord.2.2.1, hr_ord.2.2.2.1, hr_ord.2.2.2.2])).trans hD2_Vsm
  let ε_pert : ℝ := min ε_u (min (ε_ctrl0 / 2) (min (ε_K0 / 2) (ε_col0 / 2)))
  have hεpert_pos : 0 < ε_pert := lt_min hεu_pos (lt_min (half_pos hεctrl0_pos)
    (lt_min (half_pos hεK0_pos) (half_pos hεcol0_pos)))
  obtain ⟨g, hg_sm, hg_fix, hg_dist, hg_tr, hg_noDP, hg_noBdy⟩ :=
    exists_rel_transverse_smooth_pert_2_4 hr_ord.2.1 hVsm_open hV_r₂' hDsm_sm
      hsurf_sm hPdp_fin hKbdy_cpt hbdyCurve_sm hεpert_pos

  let D₂fun : ClosedD2 → M := fun x => if (x : Euc 2) ∈ Metric.ball (0 : Euc 2) r₂' then g x.1 else D₁ x
  have hD₂_cont : Continuous D₂fun := by
    let S1 : Set ClosedD2 := {x | ‖(x : Euc 2)‖ ≤ r₂}
    let S2 : Set ClosedD2 := {x | r₂' ≤ ‖(x : Euc 2)‖}
    have hS1 : IsClosed S1 := isClosed_le continuous_subtype_val.norm continuous_const
    have hS2 : IsClosed S2 := isClosed_le continuous_const continuous_subtype_val.norm
    have hcov : S1 ∪ S2 = Set.univ := by
      ext x; simp only [S1, S2, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h : ‖(x : Euc 2)‖ ≤ r₂
      · exact Or.inl h
      · exact Or.inr (by linarith [hr_ord.2.2.1])
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2
    · have hg_on_S1 : ContinuousOn (fun x : ClosedD2 => g x.1) S1 :=
        (hg_sm.continuousOn.comp continuous_subtype_val.continuousOn fun x _ =>
          hD2_Vsm x.2)
      refine hg_on_S1.congr fun x hx => ?_
      dsimp only [D₂fun]
      by_cases hlt : (x : Euc 2) ∈ Metric.ball (0 : Euc 2) r₂'
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt, hD₁_eq_sm x (by rw [mem_closedBall_zero_iff]; exact hx), hg_fix x.1 hlt]
    · refine D₁.continuous.continuousOn.congr fun x hx => ?_
      dsimp only [D₂fun]
      have hnot : (x : Euc 2) ∉ Metric.ball (0 : Euc 2) r₂' := by
        rw [mem_ball_zero_iff]; exact not_lt.mpr hx
      rw [ite_eq_right hnot]
  let D₂ : C(ClosedD2, M) := ⟨D₂fun, hD₂_cont⟩
  have hD₂_bdy : ∀ z : BoundaryS1, D₂ (boundaryS1ToD2 z) = (γ z).1 := fun z => by
    have hnot : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ∉ Metric.ball (0 : Euc 2) r₂' := by
      change (z : Euc 2) ∉ Metric.ball (0 : Euc 2) r₂'
      rw [mem_ball_zero_iff, norm_eq_one_of_boundaryS1 z]; linarith [hr_ord.2.2.1, hr_ord.2.2.2.1, hr_ord.2.2.2.2]
    change (if ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ∈ Metric.ball (0 : Euc 2) r₂' then _ else _) = _
    rw [ite_eq_right hnot, hD₁_bdy z]
  have hD₂_dist_D₀ : ∀ x : ClosedD2, dist (D₂ x) (D₀ x) < ε_gl + ε_pert := fun x => by
    dsimp only [D₂, ContinuousMap.coe_mk, D₂fun]
    by_cases hlt : (x : Euc 2) ∈ Metric.ball (0 : Euc 2) r₂'
    · rw [ite_eq_left hlt]
      have h1 : dist (g x.1) (D_sm x.1) < ε_pert := hg_dist x.1
      have hx_r₂ : (x : Euc 2) ∈ Metric.closedBall (0 : Euc 2) r₂ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_ord.2.2.1.le hlt)
      have h2 : dist (D_sm x.1) (D₀ x) < ε_gl := by rw [← hD₁_eq_sm x hx_r₂]; exact hD₁_close x
      linarith [dist_triangle (g x.1) (D_sm x.1) (D₀ x)]
    · rw [ite_eq_right hlt]; linarith [hD₁_close x, hεpert_pos]
  have hD₂_small : HasControlDiameter r δ₁ (Set.range D₂) := by
    have h1 := hεctrl0 D₂ fun x _ => lt_of_lt_of_le (hD₂_dist_D₀ x) (by
      have a : ε_gl ≤ ε_ctrl0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have b : ε_pert ≤ ε_ctrl0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith)
    simpa [Set.image_univ] using h1
  have hD₂_disjK : ∀ x : ClosedD2, D₂ x ∉ (K ∪ A) := fun x =>
    hεK0 x (mem_univ _) (by
      rw [Metric.mem_ball]
      exact lt_of_lt_of_le (hD₂_dist_D₀ x) (by
        have a : ε_gl ≤ ε_K0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have b : ε_pert ≤ ε_K0 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith))
  have hD₂_col_avoid : ∀ x ∈ A_col, D₂ x ∉ obstacleW := fun x hx =>
    hεcol0 x hx (by
      rw [Metric.mem_ball]
      exact lt_of_lt_of_le (hD₂_dist_D₀ x) (by
        have a : ε_gl ≤ ε_col0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have b : ε_pert ≤ ε_col0 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith))
  have hD₂_eq_g : ∀ x : ClosedD2, (x : Euc 2) ∈ Metric.closedBall (0 : Euc 2) r₁ → D₂ x = g x.1 :=
    fun x hx => ite_eq_left (Metric.closedBall_subset_ball hr_ord.2.1 hx)


  let X_cross : Set ClosedD2 := {x : ClosedD2 | D₂ x ∈ obstacleW}
  have hX_in_ball : ∀ x ∈ X_cross, (x : Euc 2) ∈ Metric.ball (0 : Euc 2) r₁ := fun x hx => by
    rw [mem_ball_zero_iff]
    by_contra hge
    exact hD₂_col_avoid x (not_lt.mp hge) hx
  have hX_fin : X_cross.Finite := by
    have hV_r₁ : Metric.closedBall (0 : Euc 2) r₁ ⊆ V_sm :=
      (Metric.closedBall_subset_closedBall hr_ord.2.1.le).trans hV_r₂'
    have hfin_a : ∀ a : Fin B_fin,
        {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) r₁ ∧
          p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ g p.1 = surf a p.2}.Finite := fun a =>
      finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
        (isCompact_closedBall (0 : Euc 2) r₁) hVsm_open hV_r₁ hg_sm
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _) (hsurf_sm a).contMDiffOn
        (hg_tr a)
    have hfin_img : (⋃ a : Fin B_fin, Prod.fst '' {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) r₁ ∧
        p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ g p.1 = surf a p.2}).Finite :=
      Set.finite_iUnion fun a => (hfin_a a).image Prod.fst
    refine (hfin_img.preimage Subtype.val_injective.injOn).subset fun x hx => ?_
    have hx_b1 : (x : Euc 2) ∈ Metric.ball (0 : Euc 2) r₁ := hX_in_ball x hx
    have hx_cb1 : (x : Euc 2) ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.ball_subset_closedBall hx_b1
    have hD₂x_g : D₂ x = g x.1 := hD₂_eq_g x hx_cb1
    rcases hx with hKx | hFx
    · exact False.elim (hD₂_disjK x hKx)
    · rcases mem_iUnion.mp hFx with ⟨i, y, hy⟩
      have hiS : i ∈ S_fin := by
        by_contra hnotS
        have hgx_U : g x.1 ∈ U_fin := hεu_sub x.1 hx_cb1 (by
          rw [Metric.mem_ball]; exact lt_of_lt_of_le (hg_dist x.1) (min_le_left _ _))
        exact Set.disjoint_left.mp (hUfin_disj i hnotS) hgx_U
          ((F' i).range_core_subset ⟨y, hy.trans hD₂x_g⟩)
      let a : Fin B_fin := eS.symm ⟨i, hiS⟩
      have hia : idxOf a = i := by
        change (eS (eS.symm ⟨i, hiS⟩)).1 = i; rw [Equiv.apply_symm_apply]
      refine mem_iUnion.mpr ⟨a, (x.1, y.1), ⟨hx_cb1, y.2, ?_⟩, rfl⟩
      have hcore_eq : surf a y.1 = (F' i).core y := by
        dsimp only [surf]; rw [hia]
        exact (F' i).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hcore_eq, ← hD₂x_g, hy]

  let X_fin := hX_fin.toFinset
  let m := X_fin.card
  let eX : Fin m ≃ X_fin := X_fin.equivFin.symm
  let uPt : Fin m → ClosedD2 := fun k => (eX k).1
  let u : Fin m → Euc 2 := fun k => (uPt k).1
  have hu_inj : Function.Injective u := fun k₁ k₂ h =>
    eX.injective (Subtype.ext (Subtype.ext h))
  have hu_cross : ∀ k : Fin m, uPt k ∈ X_cross := fun k => hX_fin.mem_toFinset.mp (eX k).2
  have hu_ball : ∀ k : Fin m, u k ∈ Metric.ball (0 : Euc 2) r₁ := fun k => hX_in_ball (uPt k) (hu_cross k)
  have hcross_data : ∀ k : Fin m,
      ∃ (j : ι) (y₀ : ClosedD2) (W_k : Set M),
        D₂ (uPt k) = (F' j).core y₀ ∧
        IsOpen W_k ∧ D₂ (uPt k) ∈ W_k ∧
        ∀ (γ_loc : C(BoundaryS1, M)),
          (∀ z : BoundaryS1, γ_loc z ∈ W_k) →
          (∀ z : BoundaryS1, γ_loc z ∉ obstacleW) →
          ∃ H : C(ClosedD2, M),
            (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
            Set.range H ⊆ Set.range (F' j).framing ∪ (GD.chart j).chart.imgBall ∪
              Set.range (GD.dual j).core ∧
            Disjoint (Set.range H) obstacleW := by
    intro k
    have hx_cb : u k ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.ball_subset_closedBall (hu_ball k)
    have hD₂u_g : D₂ (uPt k) = g (u k) := hD₂_eq_g (uPt k) hx_cb
    rcases hu_cross k with hKu | hFu
    · exact False.elim (hD₂_disjK (uPt k) hKu)
    · rcases mem_iUnion.mp hFu with ⟨j, y₀, hy₀⟩
      have hjS : j ∈ S_fin := by
        by_contra hnotS
        have hgu_U : g (u k) ∈ U_fin := hεu_sub (u k) hx_cb (by
          rw [Metric.mem_ball]; exact lt_of_lt_of_le (hg_dist (u k)) (min_le_left _ _))
        exact Set.disjoint_left.mp (hUfin_disj j hnotS) hgu_U
          ((F' j).range_core_subset ⟨y₀, hy₀.trans hD₂u_g⟩)
      let a : Fin B_fin := eS.symm ⟨j, hjS⟩
      have hja : idxOf a = j := by
        change (eS (eS.symm ⟨j, hjS⟩)).1 = j; rw [Equiv.apply_symm_apply]
      have hy₀_open : (y₀ : Euc 2) ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff]
        by_contra hge
        have hnorm1 : ‖(y₀ : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 y₀) (not_lt.mp hge)
        let zS : BoundaryS1 := ⟨y₀.1, by rw [mem_sphere_zero_iff_norm]; exact hnorm1⟩
        obtain ⟨θ, hθ_in, hcos, hsin⟩ := exists_angle_of_boundaryS1 zS
        let t1 : Euc 1 := WithLp.toLp 2 ![θ]
        have hvec : (WithLp.toLp 2 ![Real.cos (t1 0), Real.sin (t1 0)] : Euc 2) = y₀.1 := by
          ext i; fin_cases i
          · simpa [t1, zS] using hcos
          · simpa [t1, zS] using hsin
        have hbdy_eq : bdyCurve a t1 = (F' j).core y₀ := by
          dsimp only [bdyCurve]; rw [hja, hvec]
          exact (F' j).extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact hg_noBdy a (u k) hx_cb t1 hθ_in (hD₂u_g.symm.trans (hy₀.symm.trans hbdy_eq.symm))
      have hy₀_not_dp : y₀ ∉ {x : ClosedD2 | ∃ (l : ι) (z : ClosedD2), (l ≠ j ∨ x ≠ z) ∧
          (F' j).core x = (F' l).core z} := fun hdp => by
        apply hg_noDP (u k) hx_cb
        refine mem_iUnion.mpr ⟨a, y₀, ?_, ?_⟩
        · change ∃ (l : ι) (z : ClosedD2), (l ≠ idxOf a ∨ y₀ ≠ z) ∧ (F' (idxOf a)).core y₀ = (F' l).core z
          rw [hja]; exact hdp
        · rw [hja, hy₀, hD₂u_g]
      obtain ⟨W_k, hWk_open, hWk_mem, hWk_cap⟩ :=
        exists_relative_meridional_cap F' hF'_lf GD hA hChartA hDualA j y₀ hy₀_open
          (hF'_dp j) hy₀_not_dp (hF'_bij j y₀ hy₀_open)
      exact ⟨j, y₀, W_k, hy₀.symm, hWk_open, hy₀.symm ▸ hWk_mem, hWk_cap⟩
  choose hitIdx y_hit W_k hD₂_hit hWk_open hWk_mem hWk_cap using hcross_data

  have hrad_k : ∀ k : Fin m, ∃ ρ > 0,
      Metric.closedBall (u k) ρ ⊆ Metric.ball (0 : Euc 2) r₁ ∧
      (∀ k' : Fin m, k' ≠ k → dist (u k) (u k') > 2 * ρ) ∧
      ∀ x : ClosedD2, (x : Euc 2) ∈ Metric.closedBall (u k) ρ → D₂ x ∈ W_k k := by
    intro k
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (u k) (hu_ball k)
    obtain ⟨r_w, hrw_pos, hrw_sub⟩ := Metric.isOpen_iff.mp ((hWk_open k).preimage D₂.continuous)
      (uPt k) (hWk_mem k)
    let others := (Finset.univ : Finset (Fin m)).erase k
    have hsep_ex : ∃ r_sep > 0, ∀ k' ∈ others, 2 * r_sep < dist (u k) (u k') := by
      by_cases hne : others.Nonempty
      · let d_min := others.inf' hne fun k' => dist (u k) (u k')
        have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hne).mpr fun k' hk' =>
          dist_pos.mpr fun hEq => (Finset.mem_erase.mp hk').1 (hu_inj hEq.symm)
        refine ⟨d_min / 3, by positivity, fun k' hk' => ?_⟩
        have hle : d_min ≤ dist (u k) (u k') := Finset.inf'_le _ hk'
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun k' hk' => False.elim (by rw [hne] at hk'; exact Finset.notMem_empty _ hk')⟩
    obtain ⟨r_sep, hrsep_pos, hrsep⟩ := hsep_ex
    let ρ := min (min (r_b / 2) (r_w / 2)) r_sep
    have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hrb_pos) (half_pos hrw_pos)) hrsep_pos
    refine ⟨ρ, hρ_pos,
      (Metric.closedBall_subset_ball (by
        have h : ρ ≤ r_b / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith)).trans hrb_sub,
      fun k' hne => lt_of_le_of_lt (by linarith [min_le_right (min (r_b / 2) (r_w / 2)) r_sep])
        (hrsep k' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)),
      fun x hx => hrw_sub (by
        rw [Metric.mem_ball, Subtype.dist_eq]
        have h1 : dist (x : Euc 2) (u k) ≤ ρ := Metric.mem_closedBall.mp hx
        have h2 : ρ ≤ r_w / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith)⟩
  choose ρ hρ_pos hB_in_r₁ hB_sep hB_W using hrad_k
  have hB_in_open : ∀ k : Fin m, Metric.closedBall (u k) (ρ k) ⊆ OpenD2 := fun k =>
    (hB_in_r₁ k).trans (Metric.ball_subset_ball (by linarith [hr_ord.2.1, hr_ord.2.2.1, hr_ord.2.2.2.1, hr_ord.2.2.2.2]))
  have hB_pw : Pairwise (fun k₁ k₂ => Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 : dist z (u k₁) ≤ ρ k₁ := Metric.mem_closedBall.mp hz₁
    have h2 : dist z (u k₂) ≤ ρ k₂ := Metric.mem_closedBall.mp hz₂
    have hs1 : 2 * ρ k₁ < dist (u k₁) (u k₂) := hB_sep k₁ k₂ hne.symm
    have hs2 : 2 * ρ k₂ < dist (u k₂) (u k₁) := hB_sep k₂ k₁ hne
    rw [dist_comm (u k₂) (u k₁)] at hs2
    have htri : dist (u k₁) (u k₂) ≤ dist (u k₁) z + dist z (u k₂) := dist_triangle _ _ _
    rw [dist_comm (u k₁) z] at htri
    linarith

  have hcap_all : ∀ k : Fin m,
      ∃ H : C(ClosedD2, M),
        (∀ z : BoundaryS1, H (boundaryS1ToD2 z) =
          D₂ ⟨u k + ρ k • (z : Euc 2),
            Metric.ball_subset_closedBall (hB_in_open k (by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩) ∧
        Set.range H ⊆ Set.range (F' (hitIdx k)).framing ∪ (GD.chart (hitIdx k)).chart.imgBall ∪
          Set.range (GD.dual (hitIdx k)).core ∧
        Disjoint (Set.range H) obstacleW := by
    intro k
    let γk : C(BoundaryS1, M) :=
      ⟨fun z => D₂ ⟨u k + ρ k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩,
        D₂.continuous.comp ((continuous_const.add (continuous_subtype_val.const_smul (ρ k))).subtype_mk _)⟩
    refine hWk_cap k γk (fun z => hB_W k _ (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one])) (fun z hmem => ?_)
    let pt : ClosedD2 := ⟨u k + ρ k • (z : Euc 2),
      Metric.ball_subset_closedBall (hB_in_open k (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩
    have hpt_X : pt ∈ X_cross := hmem
    let k' : Fin m := eX.symm ⟨pt, hX_fin.mem_toFinset.mpr hpt_X⟩
    have hpt_eq : u k' = pt.1 := by
      have : uPt k' = pt := by
        change (eX (eX.symm ⟨pt, hX_fin.mem_toFinset.mpr hpt_X⟩)).1 = pt
        rw [Equiv.apply_symm_apply]
      exact congrArg Subtype.val this
    by_cases hkk' : k' = k
    · rw [hkk'] at hpt_eq
      have hdist0 : dist (pt : Euc 2) (u k) = 0 := by rw [← hpt_eq, dist_self]
      have hdistρ : dist (pt : Euc 2) (u k) = ρ k := by
        change dist (u k + ρ k • (z : Euc 2)) (u k) = ρ k
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]
      linarith [hρ_pos k]
    · have hsep := hB_sep k k' hkk'
      have hd : dist (u k) (u k') = ρ k := by
        rw [hpt_eq, dist_comm]
        change dist (u k + ρ k • (z : Euc 2)) (u k) = ρ k
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]
      linarith [hρ_pos k]
  choose H hH_bdy hH_ran hH_disj using hcap_all

  let A_k : Fin m → Set ClosedD2 := fun k => {x : ClosedD2 | (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k)}
  let A_out : Set ClosedD2 := (⋃ k : Fin m, {x : ClosedD2 | (x : Euc 2) ∈ Metric.ball (u k) (ρ k)})ᶜ
  have hA_k_cl : ∀ k, IsClosed (A_k k) := fun k => isClosed_closedBall.preimage continuous_subtype_val
  have hA_out_cl : IsClosed A_out :=
    (isOpen_iUnion fun k => Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl
  let rescalePt : ∀ k : Fin m, ClosedD2 → ClosedD2 := fun k x =>
    ⟨if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0, by
      by_cases h : x ∈ A_k k
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ_pos k)]
        have hx : ‖(x : Euc 2) - u k‖ ≤ ρ k := by simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using h
        rw [inv_mul_le_iff₀ (hρ_pos k), mul_one]; exact hx
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let g_k : Fin m → ClosedD2 → M := fun k x => H k (rescalePt k x)
  have hg_k_cont : ∀ k, ContinuousOn (g_k k) (A_k k) := fun k => by
    have hr_cont : ContinuousOn (rescalePt k) (A_k k) := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact ((continuous_subtype_val.sub continuous_const).const_smul (ρ k)⁻¹).continuousOn.congr
        fun x hx => by
          change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) =
            (ρ k)⁻¹ • ((x : Euc 2) - u k)
          rw [dite_eq_left hx]
    exact (H k).continuous.comp_continuousOn hr_cont
  let D'fun : ClosedD2 → M := fun x =>
    if h : ∃ k : Fin m, x ∈ A_k k then g_k h.choose x else D₂ x
  have hD'_on_Ak : ∀ (k : Fin m) (x : ClosedD2), x ∈ A_k k → D'fun x = g_k k x := by
    intro k x hx
    have hex : ∃ k' : Fin m, x ∈ A_k k' := ⟨k, hx⟩
    dsimp only [D'fun]; rw [dite_eq_left hex]
    have huniq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_pw hne) hex.choose_spec hx
    rw [huniq]
  have hD'_on_out : ∀ x ∈ A_out, D'fun x = D₂ x := by
    intro x hx
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hnot_ball : (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := fun hb =>
        hx (mem_iUnion.mpr ⟨k, hb⟩)
      have hdist_eq : ‖(x : Euc 2) - u k‖ = ρ k :=
        le_antisymm (by simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using hxk)
          (by simpa [Metric.mem_ball, dist_eq_norm] using not_lt.mp hnot_ball)
      let z : BoundaryS1 := ⟨(ρ k)⁻¹ • ((x : Euc 2) - u k), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ_pos k), hdist_eq, inv_mul_cancel₀ (hρ_pos k).ne']⟩
      have hr_eq : rescalePt k x = boundaryS1ToD2 z := by
        ext1; change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = _
        rw [dite_eq_left hxk]; rfl
      have hx_rec : (⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩ : ClosedD2) = x := by
        ext1; change u k + ρ k • ((ρ k)⁻¹ • ((x : Euc 2) - u k)) = (x : Euc 2)
        rw [smul_smul, mul_inv_cancel₀ (hρ_pos k).ne', one_smul, add_sub_cancel]
      dsimp only [g_k]; rw [hr_eq, hH_bdy k z, hx_rec]
    · dsimp only [D'fun]; rw [dite_eq_right hex]
  have hD'_cont : Continuous D'fun := by
    have hcov : A_out ∪ ⋃ k : Fin m, A_k k = Set.univ := by
      ext x; simp only [A_out, A_k, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h : ∃ k : Fin m, (x : Euc 2) ∈ Metric.ball (u k) (ρ k)
      · rcases h with ⟨k, hk⟩; exact Or.inr ⟨k, Metric.ball_subset_closedBall hk⟩
      · exact Or.inl h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed (D₂.continuous.continuousOn.congr hD'_on_out) ?_
      hA_out_cl (isClosed_iUnion_of_finite hA_k_cl)
    have hfin_cont : ∀ (s : Finset (Fin m)), ContinuousOn D'fun (⋃ k ∈ s, A_k k) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        have hEq : (⋃ k ∈ insert a s, A_k k) = A_k a ∪ ⋃ k ∈ s, A_k k := by ext x; simp
        rw [hEq]
        exact ContinuousOn.union_of_isClosed ((hg_k_cont a).congr (hD'_on_Ak a)) ih
          (hA_k_cl a) (Set.Finite.isClosed_biUnion s.finite_toSet fun k _ => hA_k_cl k)
    have hEqU : (⋃ k : Fin m, A_k k) = ⋃ k ∈ (Finset.univ : Finset (Fin m)), A_k k := by ext x; simp
    rw [hEqU]; exact hfin_cont Finset.univ
  have hD'_avoid : ∀ x : ClosedD2, D'fun x ∉ obstacleW := fun x => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      exact Set.disjoint_left.mp (hH_disj k) ⟨rescalePt k x, rfl⟩
    · have hx_out : x ∈ A_out := fun h => by
        rcases mem_iUnion.mp h with ⟨k, hk⟩
        exact hex ⟨k, Metric.ball_subset_closedBall hk⟩
      rw [hD'_on_out x hx_out]
      intro hxW
      let k : Fin m := eX.symm ⟨x, hX_fin.mem_toFinset.mpr hxW⟩
      have hx_eq : u k = x.1 := by
        have : uPt k = x := by
          change (eX (eX.symm ⟨x, hX_fin.mem_toFinset.mpr hxW⟩)).1 = x
          rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val this
      exact hex ⟨k, by change (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k); rw [hx_eq]; exact Metric.mem_closedBall_self (hρ_pos k).le⟩
  have hD'_bdy : ∀ z : BoundaryS1, D'fun (boundaryS1ToD2 z) = (γ z).1 := fun z => by
    have hz_out : boundaryS1ToD2 z ∈ A_out := fun h => by
      rcases mem_iUnion.mp h with ⟨k, hk⟩
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp (hB_in_open k (Metric.ball_subset_closedBall hk))
      rw [norm_eq_one_of_boundaryS1 z] at hlt; exact lt_irrefl 1 hlt
    rw [hD'_on_out _ hz_out, hD₂_bdy z]

  have h2hop : ∀ x : ClosedD2, ∃ b a : M, a ∈ Set.range D₂ ∧
      dist (r (D'fun x)) (r b) < δ₁ (r (D'fun x)) ∧ dist (r b) (r (D'fun x)) < δ₁ (r b) ∧
      dist (r b) (r a) < δ₁ (r b) ∧ dist (r a) (r b) < δ₁ (r a) := by
    intro x
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hmem := hH_ran k ⟨rescalePt k x, rfl⟩
      let j := hitIdx k
      let q_hit := D₂ (uPt k)
      have hq_D₂ : q_hit ∈ Set.range D₂ := ⟨uPt k, rfl⟩
      have hq_fr : q_hit ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset ⟨y_hit k, (hD₂_hit k).symm⟩
      have hp_fr : GD.hitPt j ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset (GD.hitPt_mem_disc j)
      have hp_chart : GD.hitPt j ∈ (GD.chart j).chart.imgBall := by
        have hm := (GD.chart j).chart.imgOpenBall_subset_imgBall (GD.chart j).chart.center_mem_imgOpenBall
        rwa [(GD.chart j).center_eq] at hm
      have hp_dual : GD.hitPt j ∈ Set.range (GD.dual j).framing :=
        (GD.dual j).range_core_subset ⟨GD.pole j, GD.hitPt_eq_dual j⟩
      rcases hmem with (hF | hC) | hG
      · exact ⟨q_hit, q_hit, hq_D₂,
          hF'_small j _ hF q_hit hq_fr, hF'_small j q_hit hq_fr _ hF,
          by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
      · exact ⟨GD.hitPt j, q_hit, hq_D₂,
          (GD.chart j).imgBall_small _ hC _ hp_chart, (GD.chart j).imgBall_small _ hp_chart _ hC,
          hF'_small j _ hp_fr q_hit hq_fr, hF'_small j q_hit hq_fr _ hp_fr⟩
      · have hGf : g_k k x ∈ Set.range (GD.dual j).framing := (GD.dual j).range_core_subset hG
        exact ⟨GD.hitPt j, q_hit, hq_D₂,
          GD.dual_small j _ hGf _ hp_dual, GD.dual_small j _ hp_dual _ hGf,
          hF'_small j _ hp_fr q_hit hq_fr, hF'_small j q_hit hq_fr _ hp_fr⟩
    · have hx_out : x ∈ A_out := fun h => by
        rcases mem_iUnion.mp h with ⟨k, hk⟩
        exact hex ⟨k, Metric.ball_subset_closedBall hk⟩
      rw [hD'_on_out x hx_out]
      exact ⟨D₂ x, D₂ x, ⟨x, rfl⟩,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
  have hD'_small : HasControlDiameter r η (Set.range D'fun) := by
    refine hasControlDiameter_of_chain (N := 5) (by omega) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hop x
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hop y
    refine ⟨![D'fun x, bx, ax, ay, by_, D'fun y], rfl, rfl, fun s => ?_⟩
    fin_cases s
    · exact hxbx
    · exact hbxax
    · exact hD₂_small ax hax ay hay
    · exact hayby
    · exact hbyy
  refine ⟨⟨fun x => ⟨D'fun x, hD'_avoid x⟩, hD'_cont.subtype_mk _⟩,
    fun z => Subtype.ext (hD'_bdy z), ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact hD'_small (D'fun x) ⟨x, rfl⟩ (D'fun y) ⟨y, rfl⟩

private abbrev ShellTubeDomain := BoundaryS1 × Outer.Q3Open (1 + 1 / 64)

private def shellTubeCore : Set ShellTubeDomain := {p | Outer.q3Gauge p.2.1 ≤ 1}

private def shellTubeNormal (y : Euc 3) : Euc 2 := WithLp.toLp 2 ![y 1, y 2]

private def shellTubeRadius (y : Euc 3) : ℝ := 3 / 4 + y 0 / 4

private lemma shellTubeGauge_eq (y : Euc 3) :
    Outer.q3Gauge y = max |y 0| ‖shellTubeNormal y‖ := by
  rw [Outer.q3Gauge, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [shellTubeNormal, Real.norm_eq_abs]

private def shellHalfPoint (p : ShellTubeDomain) (hp : p ∈ shellTubeCore) : outerCollarAnnulus := by
  have hg : max |p.2.1 0| ‖shellTubeNormal p.2.1‖ ≤ 1 := by
    simpa only [shellTubeCore, Set.mem_ofPred_eq, shellTubeGauge_eq] using hp
  have hrlo : (1 / 2 : ℝ) ≤ shellTubeRadius p.2.1 := by
    unfold shellTubeRadius
    linarith [(abs_le.mp ((le_max_left _ _).trans hg)).1]
  have hrhi : shellTubeRadius p.2.1 ≤ 1 := by
    unfold shellTubeRadius
    linarith [(abs_le.mp ((le_max_left _ _).trans hg)).2]
  have hr : ‖shellTubeRadius p.2.1 • p.1.1‖ = shellTubeRadius p.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  refine ⟨(⟨_, mem_closedBall_zero_iff.mpr (hr.trans_le hrhi)⟩,
      ⟨shellTubeNormal p.2.1, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hg)⟩), ?_⟩
  change (1 / 4 : ℝ) ≤ ‖shellTubeRadius p.2.1 • p.1.1‖
  rw [hr]
  exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hrlo

private lemma shellHalfPoint_surj (q : outerCollarAnnulus) (hq : q ∈ outerCollarClosedHalf) :
    ∃ (p : ShellTubeDomain) (hp : p ∈ shellTubeCore), shellHalfPoint p hp = q := by
  let u : Euc 2 := q.1.1.1
  let v : Euc 2 := q.1.2.1
  have hlo : (1 / 2 : ℝ) ≤ ‖u‖ := hq
  have hhi : ‖u‖ ≤ 1 := norm_le_one_of_closedD2 q.1.1
  have hu : 0 < ‖u‖ := by linarith
  let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne'])⟩
  let y : Euc 3 := WithLp.toLp 2 ![4 * (‖u‖ - 3 / 4), v 0, v 1]
  have hyv : shellTubeNormal y = v := by ext i; fin_cases i <;> rfl
  have hy : Outer.q3Gauge y ≤ 1 := by
    rw [shellTubeGauge_eq, hyv]
    refine max_le ?_ (norm_le_one_of_closedD2 q.1.2)
    change |4 * (‖u‖ - 3 / 4)| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  let p : ShellTubeDomain := (θ, ⟨y, lt_of_le_of_lt hy (by norm_num)⟩)
  refine ⟨p, hy, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext hyv))⟩
  change shellTubeRadius y • (‖u‖⁻¹ • u) = u
  have hyr : shellTubeRadius y = ‖u‖ := by
    change 3 / 4 + 4 * (‖u‖ - 3 / 4) / 4 = ‖u‖
    ring
  rw [hyr, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]

private lemma collarClosedHalf_subset_tube
    {M : Type} [MetricSpace M] {K A : Set M}
    {b : FramedDiskBoundary M A} {d : FramedDiskBoundary M K}
    {C : OuterWhitneyCollar4D b d} (T : C.ClosedHalfTube) :
    C.collarMap '' outerCollarClosedHalf ⊆ Set.range T.map := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, heq⟩ := shellHalfPoint_surj q hq
  refine ⟨p, (T.agrees p hp).trans ?_⟩
  exact congrArg C.collarMap heq

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

namespace Stage3CleanDualOutput

variable (S : Stage3CleanDualOutput P δ_3)

/-- The fixed model coordinates where the chart lands on the outer half of the collar. -/
def outerCollarTwistedChart (k : S.κ) (x : twistedWhitneyCollarDomain) : M :=
  (S.outerCollar k).collarMap ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1),
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans
      (twisted_outer_of_one_lt _ x.2.2).le⟩

/-- All framing incidences of the proposed Whitney charts are determined by the
fixed outer collars. -/
structure OuterCollarMatchesTwistedModel : Prop where
  moving_sheet : ∀ k, (S.F' (S.movingDisc k)).framing '' S.movingPatch k ⊆
    S.outerCollarTwistedChart k '' {x | x.1 ∈ thickModelSheetA'}
  moving_frontier : ∀ k (p : StandardHandle), p ∈ closure (S.movingPatch k) \ S.movingPatch k →
    (S.F' (S.movingDisc k)).framing p ∉ Set.range (S.outerCollarTwistedChart k)
  collisions_covered : ∀ i j (p q : StandardHandle), (i, p) ≠ (j, q) →
    (S.F' i).framing p = (S.F' j).framing q →
    (S.F' i).framing p ∈ ⋃ k, Set.range (S.outerCollarTwistedChart k)
  stationary_sheet : ∀ k i (p : StandardHandle),
    (S.F' i).framing p ∈ Set.range (S.outerCollarTwistedChart k) →
    ¬ (S.movingDisc k = i ∧ p ∈ S.movingPatch k) →
    (S.F' i).framing p ∈ S.outerCollarTwistedChart k '' {x | x.1 ∈ thickModelSheetB}
  stationary_injective : ∀ k i j (p q : StandardHandle),
    (S.F' i).framing p ∈ Set.range (S.outerCollarTwistedChart k) →
    ¬ (S.movingDisc k = i ∧ p ∈ S.movingPatch k) →
    ¬ (S.movingDisc k = j ∧ q ∈ S.movingPatch k) →
    (S.F' i).framing p = (S.F' j).framing q → i = j ∧ p = q

private def twistHandle : StandardHandle → StandardHandle :=
  Outer.euc4ToHandleInterior ∘ twistedWhitneyModel.symm ∘ handleCoordinateEmbedding

private lemma twistHandle_isEmbedding : IsEmbedding twistHandle :=
  Outer.isEmbedding_euc4ToHandleInterior.comp
    (twistedWhitneyModel.symm.isEmbedding.comp handleCoordinateEmbedding_isEmbedding)

private def twistedBoundary {b : FramedDiskBoundary M K} (W : FlatFramedDiskEmbedding b) :
    FramedDiskBoundary M K where
  map p := W.map (twistHandle p.1)
  isEmbedding := W.isEmbedding.comp (twistHandle_isEmbedding.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := W.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

private def twistedEmbedding {b : FramedDiskBoundary M K} (W : FlatFramedDiskEmbedding b) :
    FlatFramedDiskEmbedding (twistedBoundary W) where
  map := W.map ∘ twistHandle
  isEmbedding := W.isEmbedding.comp twistHandle_isEmbedding
  isOpen_interior := by
    have hopen : IsOpenEmbedding (Outer.flatChartOfEmbedding W ∘ twistedWhitneyModel.symm) :=
      (Outer.flat_embedding_to_whitney_chart W).1.comp twistedWhitneyModel.symm.isOpenEmbedding
    change IsOpen (((Outer.flatChartOfEmbedding W ∘ twistedWhitneyModel.symm) ∘
      handleCoordinateEmbedding) '' handleInterior)
    rw [Set.image_comp]
    exact hopen.isOpenMap _ handleCoordinateEmbedding_open
  agrees_boundary _ := rfl
  disjoint_obstacle := W.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma twistedEmbedding_range {b : FramedDiskBoundary M K} (W : FlatFramedDiskEmbedding b) :
    Set.range (twistedEmbedding W).map ⊆ Set.range W.map := by
  rintro _ ⟨p, rfl⟩
  exact ⟨twistHandle p, rfl⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma twistedEmbedding_eval {b : FramedDiskBoundary M K} (W : FlatFramedDiskEmbedding b)
    {x : Euc 4} (hx : x ∈ Metric.ball (0 : Euc 4) 4) :
    Outer.flatChartOfEmbedding (twistedEmbedding W) x =
      W.map (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)) := by
  change W.map (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm
    (handleCoordinateEmbedding (Outer.euc4ToHandleInterior x)))) = _
  rw [handleCoordinateEmbedding_radial x hx]

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma glue_outer_range
    {A : Set M} {b : FramedDiskBoundary M A} {d : FramedDiskBoundary M K}
    (W : FlatFramedDiskEmbedding b) (C : OuterWhitneyCollar4D b d)
    (ho : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W.map))
    (hi : C.collarMap '' outerCollarInnerOpen ⊆ W.map '' handleInterior) :
    Set.range (W.glueOuterCollar C ho hi).map ⊆
      Set.range W.map ∪ C.collarMap '' outerCollarOuterHalf := by
  rintro _ ⟨p, rfl⟩
  dsimp only [FlatFramedDiskEmbedding.glueOuterCollar]
  by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
  · rw [dite_eq_left hp]
    exact Or.inl ⟨_, rfl⟩
  · rw [dite_eq_right hp]
    have hlt : (1 / 2 : ℝ) < ‖(p.1 : Euc 2)‖ := lt_of_not_ge hp
    let q : outerCollarAnnulus := ⟨p, (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hlt.le⟩
    exact Or.inr ⟨q, hlt, rfl⟩

set_option maxHeartbeats 600000 in
private lemma twisted_chart_on_collar
    (k : S.κ) (W : FlatFramedDiskEmbedding (S.b_W k))
    (ho : Disjoint ((S.outerCollar k).collarMap '' outerCollarOuterHalf) (Set.range W.map))
    (hi : (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ W.map '' handleInterior)
    (x : twistedWhitneyCollarDomain) :
    Outer.flatChartOfEmbedding (twistedEmbedding (W.glueOuterCollar (S.outerCollar k) ho hi)) x.1 =
      S.outerCollarTwistedChart k x := by
  rw [twistedEmbedding_eval _ x.2.1]
  dsimp only [FlatFramedDiskEmbedding.glueOuterCollar, outerCollarTwistedChart]
  rw [dite_eq_right (not_le_of_gt (twisted_outer_of_one_lt _ x.2.2))]

set_option maxHeartbeats 600000 in
private lemma twisted_chart_framing_hit
    (k : S.κ) (W : FlatFramedDiskEmbedding (S.b_W k))
    (ho : Disjoint ((S.outerCollar k).collarMap '' outerCollarOuterHalf) (Set.range W.map))
    (hi : (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ W.map '' handleInterior)
    (i : ι) (p : StandardHandle)
    (havoid : Disjoint (Set.range W.map) (Set.range (S.F' i).framing))
    (hmem : (S.F' i).framing p ∈ Outer.flatChartOfEmbedding
      (twistedEmbedding (W.glueOuterCollar (S.outerCollar k) ho hi)) '' Metric.ball (0 : Euc 4) 4) :
    (S.F' i).framing p ∈ Set.range (S.outerCollarTwistedChart k) := by
  obtain ⟨x, hx, heq⟩ := hmem
  have hlt : 1 / 2 < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).1.1‖ := by
    by_contra! h
    rw [twistedEmbedding_eval _ hx] at heq
    dsimp only [FlatFramedDiskEmbedding.glueOuterCollar] at heq
    rw [dite_eq_left h] at heq
    exact Set.disjoint_left.mp havoid ⟨_, heq⟩ (Set.mem_range_self p)
  let y : twistedWhitneyCollarDomain := ⟨x, hx, twisted_one_lt_of_outer _ hlt⟩
  exact ⟨y, (S.twisted_chart_on_collar k W ho hi y).symm.trans heq⟩

private lemma twisted_matches
    (hmatch : S.OuterCollarMatchesTwistedModel)
    (W : ∀ k, FlatFramedDiskEmbedding (S.b_W k))
    (ho : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (W k).map))
    (hi : ∀ k, (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W k).map '' handleInterior)
    (havoid : ∀ k i, Disjoint (Set.range (W k).map) (Set.range (S.F' i).framing)) :
    S.MatchesWhitneyCharts (fun k => Outer.flatChartOfEmbedding
      (twistedEmbedding ((W k).glueOuterCollar (S.outerCollar k) (ho k k) (hi k)))) := by
  let φ (k : S.κ) := Outer.flatChartOfEmbedding
    (twistedEmbedding ((W k).glueOuterCollar (S.outerCollar k) (ho k k) (hi k)))
  have heval (k : S.κ) (x : twistedWhitneyCollarDomain) :
      φ k x.1 = S.outerCollarTwistedChart k x :=
    S.twisted_chart_on_collar k (W k) (ho k k) (hi k) x
  have hhit (k : S.κ) (i : ι) (p : StandardHandle)
      (hp : (S.F' i).framing p ∈ φ k '' Metric.ball (0 : Euc 4) 4) :
      (S.F' i).framing p ∈ Set.range (S.outerCollarTwistedChart k) :=
    S.twisted_chart_framing_hit k (W k) (ho k k) (hi k) i p (havoid k i) hp
  constructor
  · intro k y hy
    obtain ⟨x, hx, rfl⟩ := hmatch.moving_sheet k hy
    exact ⟨x.1, ⟨x.2.1, hx⟩, heval k x⟩
  · exact fun k p hp h => hmatch.moving_frontier k p hp (hhit k _ p h)
  · intro i j p q hne heq
    obtain ⟨k, ⟨x, hx⟩⟩ := Set.mem_iUnion.mp (hmatch.collisions_covered i j p q hne heq)
    exact Set.mem_iUnion.mpr ⟨k, x.1, x.2.1, (heval k x).trans hx⟩
  · intro k i p hp hne
    obtain ⟨x, hx, heq⟩ := hmatch.stationary_sheet k i p (hhit k i p hp) hne
    exact ⟨x.1, hx, (heval k x).trans heq⟩
  · exact fun k i j p q hp hi hj heq =>
      hmatch.stationary_injective k i j p q (hhit k i p hp) hi hj heq

/-- Closed sets kept pointwise fixed by the push of the Whitney interiors. -/
abbrev pushoutFixedSet : Set M :=
  stage3WhitneyObstacle P S.F' ∪ ⋃ k, Set.range (S.outerCollar k).collarMap

private def pushedInterior (ψ : M ≃ₜ M)
    (hfix : Set.EqOn ψ id S.pushoutFixedSet) (k : S.κ)
    (W : FlatFramedDiskEmbedding (S.b_W k)) : FlatFramedDiskEmbedding (S.b_W k) where
  map := ψ ∘ W.map
  isEmbedding := ψ.isEmbedding.comp W.isEmbedding
  isOpen_interior := by
    rw [Set.image_comp]
    exact ψ.isOpenMap _ W.isOpen_interior
  agrees_boundary p := by
    change ψ (W.map p.1) = _
    rw [W.agrees_boundary]
    apply hfix
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨_, (S.outerCollar k).seam_eq p⟩⟩)
  disjoint_obstacle := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    have heq : ψ (W.map p) = W.map p := ψ.injective (hfix (Or.inl hp))
    exact Set.disjoint_left.mp W.disjoint_obstacle (Set.mem_range_self p) (heq ▸ hp)

set_option maxHeartbeats 1000000 in
/-- Transfer fixed-collar matching to the reparametrized flat charts after a
controlled ambient push. The diameter estimate uses three hops at the input scale. -/
theorem collar_extension_of_flat_interior_of_controlled_push
    (hmatch : S.OuterCollarMatchesTwistedModel)
    (ε : ControlRadius)
    (hscale : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega) t)
    (W : ∀ k, FlatFramedDiskEmbedding (S.b_W k))
    (ho : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (W k).map))
    (hi : ∀ k, (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W k).map '' handleInterior)
    (hpw : Pairwise (fun k l => Disjoint (Set.range (W k).map) (Set.range (W l).map)))
    (hlf : LocallyFinite (fun k => Set.range (W k).map))
    (hsmall : ∀ k, HasControlDiameter r
      (chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega)) (Set.range (W k).map))
    (ψ : M ≃ₜ M) (hfix : Set.EqOn ψ id S.pushoutFixedSet)
    (hmove : ∀ x, ψ x = x ∨ ∃ A : Set M, x ∈ A ∧ ψ x ∈ A ∧ HasControlDiameter r δ_3 A)
    (havoid : ∀ k i, Disjoint (Set.range (ψ ∘ (W k).map)) (Set.range (S.F' i).framing)) :
    Nonempty (TwoScaleWhitneyCollarExtension r K P.boundary S.F' S.b_W W ε) := by
  let ε' := chainControlRadius ε 3 (by omega)
  let ε_int := chainControlRadius ε' 3 (by omega)
  let V (k : S.κ) := S.pushedInterior ψ hfix k (W k)
  have hVr (k : S.κ) : Set.range (V k).map = ψ '' Set.range (W k).map := by
    change Set.range (ψ ∘ (W k).map) = _
    exact Set.range_comp _ _
  have hcolfix (k : S.κ) (x : M) (hx : x ∈ Set.range (S.outerCollar k).collarMap) : ψ x = x :=
    hfix (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩))
  have hVo (k l : S.κ) :
      Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (V k).map) := by
    rw [hVr, Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    have heq : ψ y = y := ψ.injective (hcolfix l (ψ y) (Set.image_subset_range _ _ hx))
    exact Set.disjoint_left.mp (ho k l) (heq ▸ hx) hy
  have hVi (k : S.κ) :
      (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (V k).map '' handleInterior := by
    intro x hx
    obtain ⟨p, hp, heq⟩ := hi k hx
    refine ⟨p, hp, ?_⟩
    change ψ ((W k).map p) = x
    rw [heq, hcolfix k x (Set.image_subset_range _ _ hx)]
  let G (k : S.κ) := (V k).glueOuterCollar (S.outerCollar k) (hVo k k) (hVi k)
  let B (k : S.κ) := twistedEmbedding (G k)
  have hsub (k : S.κ) :
      Set.range (B k).map ⊆ Set.range (V k).map ∪ (S.outerCollar k).collarMap '' outerCollarOuterHalf :=
    (twistedEmbedding_range (G k)).trans (glue_outer_range _ _ _ _)
  have hsub' (k : S.κ) :
      Set.range (B k).map ⊆ Set.range (V k).map ∪ Set.range (S.outerCollar k).collarMap :=
    (hsub k).trans (Set.union_subset_union_right _ (Set.image_subset_range _ _))
  have hVpw : Pairwise (fun k l => Disjoint (Set.range (V k).map) (Set.range (V l).map)) := by
    intro k l hkl
    rw [hVr, hVr]
    exact Set.disjoint_image_of_injective ψ.injective (hpw hkl)
  have hVlf : LocallyFinite (fun k => Set.range (V k).map) := by
    intro x
    obtain ⟨U, hU, hf⟩ := hlf (ψ.symm x)
    refine ⟨ψ.symm ⁻¹' U, ψ.symm.continuous.continuousAt.preimage_mem_nhds hU,
      hf.subset ?_⟩
    rintro k ⟨z, hz, hzU⟩
    change z ∈ Set.range (V k).map at hz
    rw [hVr k] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, ha, by simpa using hzU⟩
  have hstep (x : M) :
      dist (r x) (r (ψ x)) < ε_int (r x) ∧ dist (r (ψ x)) (r x) < ε_int (r (ψ x)) := by
    rcases hmove x with heq | ⟨A, hx, hψ, hA⟩
    · simpa [heq] using ε_int.pos (r x)
    · exact ⟨(hA x hx _ hψ).trans_le (hscale _), (hA _ hψ x hx).trans_le (hscale _)⟩
  have hBsmall (k : S.κ) : HasControlDiameter r ε' (Set.range (B k).map) := by
    obtain ⟨z, hzW, hzC⟩ := FlatFramedDiskEmbedding.glueOuterCollar_seam_nonempty (W k) (S.outerCollar k)
    have hnear (x : M) (hx : x ∈ Set.range (B k).map) :
        ∃ a ∈ Set.range (W k).map,
          dist (r x) (r a) < ε_int (r x) ∧ dist (r a) (r x) < ε_int (r a) := by
      rcases hsub' k hx with hV | hC
      · rw [hVr] at hV
        obtain ⟨a, ha, rfl⟩ := hV
        exact ⟨a, ha, (hstep a).2, (hstep a).1⟩
      · exact ⟨z, hzW, (S.outerCollar_small k x hC z hzC).trans_le (hscale _),
          (S.outerCollar_small k z hzC x hC).trans_le (hscale _)⟩
    apply hasControlDiameter_of_chain (N := 3) (by omega)
    intro x hx y hy
    obtain ⟨a, ha, hxa, _⟩ := hnear x hx
    obtain ⟨b, hb, _, hby⟩ := hnear y hy
    refine ⟨![x, a, b, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact hxa
    · exact hsmall k a ha b hb
    · exact hby
  have hm := S.twisted_matches hmatch V hVo hVi havoid
  refine ⟨{
    b_W_K := fun k => twistedBoundary (G k)
    W_full := B
    W_full_pw := ?_
    W_full_lf := ?_
    W_full_small := hBsmall
    W_full_avoid_bdy := ?_
    movingDisc := S.movingDisc
    movingPatch := S.movingPatch
    movingPatch_open := S.movingPatch_open
    movingPatch_maps := fun k => (hm.moving_sheet k).trans (Set.image_mono inter_subset_left)
    movingPatch_fr := hm.moving_frontier
    outside_emb := ?_
    moving_inj := S.moving_inj
    moving_A' := fun k => (hm.moving_sheet k).trans (Set.image_mono inter_subset_right)
    stationary_B := hm.stationary_sheet
    stationary_inj := hm.stationary_injective }⟩
  · intro k l hkl
    exact (Disjoint.union_left (Disjoint.union_right (hVpw hkl) (hVo k l).symm)
      (Disjoint.union_right (hVo l k)
        ((S.outerCollar_pw hkl).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)))).mono
      (hsub k) (hsub l)
  · intro x
    obtain ⟨U, hU, hUfin⟩ := hVlf x
    obtain ⟨N, hN, hNfin⟩ := S.outerCollar_lf x
    refine ⟨U ∩ N, inter_mem hU hN, (hUfin.union hNfin).subset ?_⟩
    rintro k ⟨y, hy, hyU, hyN⟩
    rcases hsub' k hy with hv | hc
    · exact Or.inl ⟨y, hv, hyU⟩
    · exact Or.inr ⟨y, hc, hyN⟩
  · intro k i
    exact (Disjoint.union_left ((V k).disjoint_obstacle.mono_right
      ((Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i).trans
        (Set.subset_union_right.trans Set.subset_union_left))) (S.outerCollar_avoid_bdy k i)).mono_left
      (hsub' k)
  · intro i j p q hout heq
    exact Prod.mk.inj (Classical.byContradiction fun hne => hout (hm.collisions_covered i j p q hne heq))

/-- A product normal tube extending the disc framing over an open part of its base.
The fixed set meets the tube only along the zero section. -/
structure FramingPushoutTube (i : ι) where
  base : Set (Euc 2)
  base_open : IsOpen base
  base_subset : base ⊆ OpenD2
  radius : ℝ
  radius_gt_one : 1 < radius
  map : base × Metric.ball (0 : Euc 2) radius → M
  isOpenEmbedding : IsOpenEmbedding map
  extends_framing : ∀ (u : base) (v : ClosedD2),
    map (u, ⟨v.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 v).trans_lt radius_gt_one)⟩) =
      (S.F' i).framing (⟨u.1, ball_subset_closedBall (base_subset u.2)⟩, v)
  fixed_on_axis : ∀ p, map p ∈ S.pushoutFixedSet → p.2.1 = 0
  small : HasControlDiameter r δ_3 (Set.range map)

/-- Fixed Stage 3 data for pushing off the framed discs. Coverage is recorded at
each framing preimage so a whole extended normal fiber is available there. -/
structure Stage3FramingPushoutTubes where
  tube : ∀ i, S.FramingPushoutTube i
  pairwise_disjoint : Pairwise (Disjoint on fun i => Set.range (tube i).map)
  covers : ∀ i (p : StandardHandle), (S.F' i).framing p ∉ S.pushoutFixedSet →
    p.1.1 ∈ (tube i).base
  avoids_inner_half : ∀ i k, Disjoint (Set.range (S.F' i).framing)
    ((S.outerCollar k).collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2})

private lemma compactSpace_handle : CompactSpace StandardHandle := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

private lemma fixedSet_avoid_contacts (T : S.Stage3FramingPushoutTubes)
    (W : ∀ k, FlatFramedDiskEmbedding (S.b_W k))
    (ho : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (W k).map))
    (i : ι) (p : StandardHandle)
    (hp : (S.F' i).framing p ∈ ⋃ k, Set.range (W k).map) :
    (S.F' i).framing p ∉ S.pushoutFixedSet := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  rintro (hObs | hCol)
  · exact Set.disjoint_left.mp (W k).disjoint_obstacle hk hObs
  · obtain ⟨l, q, hq⟩ := Set.mem_iUnion.mp hCol
    rcases le_or_gt ‖q.1.1.1‖ (1 / 2 : ℝ) with hle | hlt
    · exact Set.disjoint_left.mp (T.avoids_inner_half i l) ⟨p, rfl⟩ ⟨q, hle, hq⟩
    · exact Set.disjoint_left.mp (ho k l) ⟨q, hlt, hq⟩ hk

private lemma tubes_locallyFinite (T : S.Stage3FramingPushoutTubes) :
    LocallyFinite (fun i => Set.range (T.tube i).map) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r
    (S.FG'_lf.subset fun i => Set.subset_union_left) ?_
  intro R
  let J : Set HalfLine := {t | t.1 ≤ R}
  have hJ : IsCompact J := by
    have heq : J = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by ext t; exact ⟨fun h => ⟨t.2, h⟩, And.right⟩
    rw [heq]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  obtain ⟨d, hd⟩ := (hJ.image δ_3.continuous_toFun).bddAbove
  refine ⟨R + d, ?_⟩
  rintro i _ ⟨p, rfl⟩ hr
  let v : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let y := (T.tube i).map (p.1, ⟨0, mem_ball_self (zero_lt_one.trans (T.tube i).radius_gt_one)⟩)
  have hy : y ∈ Set.range (S.F' i).framing :=
    ⟨_, ((T.tube i).extends_framing p.1 v).symm⟩
  have hδ : δ_3 (r ((T.tube i).map p)) ≤ d := hd ⟨_, hr, rfl⟩
  have hs := (T.tube i).small _ (Set.mem_range_self p) y (Set.mem_range_self _)
  change dist (r ((T.tube i).map p)).1 (r y).1 < _ at hs
  rw [Real.dist_eq, abs_lt] at hs
  exact ⟨y, hy, by linarith [hs.1]⟩

private lemma push_cutoff (T : S.Stage3FramingPushoutTubes)
    (A : Set M) (hA : IsClosed A)
    (havoid : ∀ i (p : StandardHandle), (S.F' i).framing p ∈ A →
      (S.F' i).framing p ∉ S.pushoutFixedSet) (i : ι) :
    ∃ (a : ℝ) (χ : C(Euc 2, ℝ)),
      0 < a ∧ a ≤ 1 ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ (T.tube i).base ∧
      (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      ∀ p : StandardHandle, (S.F' i).framing p ∈ A → χ p.1.1 = 1 ∧ a ≤ ‖p.2.1‖ := by
  let _ := compactSpace_handle
  let Q := (S.F' i).framing ⁻¹' A
  have hQ : IsCompact Q := (hA.preimage (S.F' i).framing.continuous).isCompact
  let f : StandardHandle → Euc 2 := fun p => p.1.1
  let g : StandardHandle → ℝ := fun p => ‖p.2.1‖
  have hf : Continuous f := continuous_subtype_val.comp continuous_fst
  have hg : Continuous g := (continuous_subtype_val.comp continuous_snd).norm
  obtain ⟨χ, hχ, hc, hχsub, hχrange⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (hQ.image hf) (T.tube i).base_open (by
      rintro _ ⟨p, hp, rfl⟩
      exact T.covers i p (havoid i p hp))
  by_cases hne : Q.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hQ.exists_isMinOn hne hg.continuousOn
    have hp0 : 0 < g p := by
      by_contra! h
      have hv : p.2.1 = 0 := norm_le_zero_iff.mp h
      have heq : p.2 = (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hv
      apply havoid i p hp
      have hpair : (p.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = p :=
        Prod.ext rfl heq.symm
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, p.1, congrArg (S.F' i).framing hpair⟩))
    exact ⟨g p, χ, hp0, norm_le_one_of_closedD2 p.2, hc, hχsub, hχrange,
      fun q hq => ⟨hχ ⟨q, hq, rfl⟩, hmin hq⟩⟩
  · exact ⟨1, χ, one_pos, le_rfl, hc, hχsub, hχrange, fun p hp => (hne ⟨p, hp⟩).elim⟩

set_option maxHeartbeats 1200000 in
/-- Push the full locally finite family of Whitney interiors off the disc framings
with one fiber move per point. -/
theorem exists_framing_pushout_homeomorph (T : S.Stage3FramingPushoutTubes)
    (W : ∀ k, FlatFramedDiskEmbedding (S.b_W k))
    (ho : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (W k).map))
    (hlf : LocallyFinite (fun k => Set.range (W k).map)) :
    ∃ ψ : M ≃ₜ M, Set.EqOn ψ id S.pushoutFixedSet ∧
      (∀ x, ψ x = x ∨ ∃ A : Set M, x ∈ A ∧ ψ x ∈ A ∧ HasControlDiameter r δ_3 A) ∧
      ∀ k i, Disjoint (Set.range (ψ ∘ (W k).map)) (Set.range (S.F' i).framing) := by
  classical
  let _ := compactSpace_handle
  let A := ⋃ k, Set.range (W k).map
  have hA : IsClosed A := hlf.isClosed_iUnion fun k => (isCompact_range (W k).isEmbedding.continuous).isClosed
  choose a χ ha ha1 hc hχsub hχrange hcontact using
    fun i => S.push_cutoff T A hA (S.fixedSet_avoid_contacts T W ho) i
  let R (i : ι) := (1 + (T.tube i).radius) / 2
  let d (i : ι) := (1 + R i) / 2
  have hR1 (i : ι) : 1 < R i := by dsimp [R]; linarith [(T.tube i).radius_gt_one]
  have hRt (i : ι) : R i < (T.tube i).radius := by dsimp [R]; linarith [(T.tube i).radius_gt_one]
  have hd1 (i : ι) : 1 < d i := by dsimp [d]; linarith [hR1 i]
  have hdR (i : ι) : d i < R i := by dsimp [d]; linarith [hR1 i]
  let b (i : ι) : C((T.tube i).base, ℝ) :=
    ⟨fun u => a i + χ i u.1 * (d i - a i), by
      exact continuous_const.add (((χ i).continuous.comp continuous_subtype_val).mul continuous_const)⟩
  have hab (i : ι) (u : (T.tube i).base) : a i ≤ b i u :=
    le_add_of_nonneg_right (mul_nonneg (hχrange i u.1).1 (by linarith [ha1 i, hd1 i]))
  have hb (i : ι) (u : (T.tube i).base) : 0 < b i u := (ha i).trans_le (hab i u)
  have hbR (i : ι) (u : (T.tube i).base) : b i u < R i := by
    change a i + χ i u.1 * (d i - a i) < R i
    have h := mul_le_mul_of_nonneg_right (hχrange i u.1).2
      (show 0 ≤ d i - a i by linarith [hd1 i, ha1 i])
    linarith [hdR i]
  let U (i : ι) := Set.range (T.tube i).map
  let e (i : ι) := (T.tube i).isOpenEmbedding.toHomeomorph
  let f (i : ι) := fiberPush (R i) (T.tube i).radius (a i) (b i) (ha i)
    ((ha1 i).trans_lt (hR1 i)) (hb i) (hbR i) (hRt i)
  let E (i : ι) : U i ≃ₜ U i := (e i).symm.trans ((f i).trans (e i))
  let C (i : ι) := (T.tube i).map ''
    {p | p.1.1 ∈ tsupport (χ i) ∧ ‖p.2.1‖ ≤ R i}
  have hCU (i : ι) : C i ⊆ U i := Set.image_subset_range _ _
  have hCclosed (i : ι) : IsClosed (C i) := by
    let sub (u : tsupport (χ i) × closedBall (0 : Euc 2) (R i)) :
        (T.tube i).base × ball (0 : Euc 2) (T.tube i).radius :=
      (⟨u.1.1, hχsub i u.1.2⟩, ⟨u.2.1, closedBall_subset_ball (hRt i) u.2.2⟩)
    have hs : Continuous sub := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have heq : C i = Set.range ((T.tube i).map ∘ sub) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(⟨p.1.1, hp.1⟩, ⟨p.2.1, mem_closedBall_zero_iff.mpr hp.2⟩), rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨sub p, ⟨p.1.2, mem_closedBall_zero_iff.mp p.2.2⟩, rfl⟩
    let _ : CompactSpace (tsupport (χ i)) := isCompact_iff_compactSpace.mp (hc i)
    let _ : CompactSpace (closedBall (0 : Euc 2) (R i)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    rw [heq]
    exact (isCompact_range ((T.tube i).isOpenEmbedding.continuous.comp hs)).isClosed
  have hCl : IsClosed (⋃ i, C i) := ((S.tubes_locallyFinite T).subset hCU).isClosed_iUnion hCclosed
  have hE (i : ι) (p : U i) (hp : p.1 ∉ C i) : E i p = p := by
    let q := (e i).symm p
    have hq : ¬ (q.1.1 ∈ tsupport (χ i) ∧ ‖q.2.1‖ ≤ R i) := by
      intro h
      exact hp ⟨q, h, congrArg Subtype.val ((e i).apply_symm_apply p)⟩
    have hv : radialPush (R i) (a i) (b i q.1) q.2.1 = q.2.1 := by
      by_cases hs : q.1.1 ∈ tsupport (χ i)
      · rw [radialPush, radialPushScale_large ((ha1 i).trans_lt (hR1 i))
          (le_of_not_ge (fun hn => hq ⟨hs, hn⟩)), one_smul]
      · have hzero : χ i q.1.1 = 0 := by
          by_contra hn
          exact hs (subset_closure hn)
        have hEq : b i q.1 = a i := by change a i + χ i q.1.1 * _ = _; rw [hzero, zero_mul, add_zero]
        rw [radialPush, hEq, radialPushScale, sub_self, zero_mul, zero_div, add_zero, one_smul]
    have hf : f i q = q := Prod.ext rfl (Subtype.ext hv)
    change e i (f i q) = p
    rw [hf, (e i).apply_symm_apply]
  let ψ := disjointTubeHomeomorph (fun i => (T.tube i).isOpenEmbedding.isOpen_range)
    T.pairwise_disjoint hCl hCU E hE
  have hψ (i : ι) (p : (T.tube i).base × ball (0 : Euc 2) (T.tube i).radius) :
      ψ ((T.tube i).map p) = (T.tube i).map (f i p) := by
    change disjointTubeMap U E (e i p).1 = _
    rw [disjointTubeMap_on T.pairwise_disjoint E i (e i p)]
    change (e i (f i ((e i).symm (e i p)))).1 = _
    rw [(e i).symm_apply_apply]
    rfl
  have hψoff (x : M) (h : ¬ ∃ i, x ∈ U i) : ψ x = x :=
    disjointTubeMap_off E h
  have hfix : Set.EqOn ψ id S.pushoutFixedSet := by
    intro x hx
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, p, rfl⟩ := h
      rw [hψ]
      have hzero := (T.tube i).fixed_on_axis p hx
      have hv : radialPush (R i) (a i) (b i p.1) p.2.1 = p.2.1 := by
        simp [hzero, radialPush]
      have hfp : f i p = p := Prod.ext rfl (Subtype.ext hv)
      exact congrArg (T.tube i).map hfp
    · exact hψoff x h
  refine ⟨ψ, hfix, ?_, ?_⟩
  · intro x
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i, p, rfl⟩ := h
      exact Or.inr ⟨U i, ⟨p, rfl⟩, ⟨f i p, (hψ i p).symm⟩, (T.tube i).small⟩
    · exact Or.inl (hψoff x h)
  · intro k i
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    change (S.F' i).framing q = ψ ((W k).map p) at hq
    have hpA : (W k).map p ∈ A := Set.mem_iUnion.mpr ⟨k, p, rfl⟩
    have hqfix : (S.F' i).framing q ∉ S.pushoutFixedSet := by
      intro h
      have hqp : (W k).map p = (S.F' i).framing q :=
        ψ.injective (hq.symm.trans (hfix h).symm)
      exact S.fixedSet_avoid_contacts T W ho i q (hqp ▸ hpA) h
    let u : (T.tube i).base := ⟨q.1.1, T.covers i q hqfix⟩
    let w : ball (0 : Euc 2) (T.tube i).radius :=
      ⟨q.2.1, mem_ball_zero_iff.mpr ((norm_le_one_of_closedD2 q.2).trans_lt (T.tube i).radius_gt_one)⟩
    have hw : (T.tube i).map (u, w) = (S.F' i).framing q := (T.tube i).extends_framing u q.2
    let z := (f i).symm (u, w)
    have hzf : f i z = (u, w) := (f i).apply_symm_apply _
    have hz : (T.tube i).map z = (W k).map p := by
      apply ψ.injective
      exact (hψ i z).trans ((congrArg (T.tube i).map hzf).trans (hw.trans hq))
    have hsec : (f i z).2 = w := congrArg Prod.snd hzf
    have hvec : radialPush (R i) (a i) (b i z.1) z.2.1 = q.2.1 := by
      change (f i z).2.1 = w.1
      exact congrArg Subtype.val hsec
    have hnorm : ‖radialPush (R i) (a i) (b i z.1) z.2.1‖ = ‖q.2.1‖ :=
      congrArg (fun v : Euc 2 => ‖v‖) hvec
    have haR := (ha1 i).trans_lt (hR1 i)
    have hscale : 1 ≤ radialPushScale (R i) (a i) (b i z.1) ‖z.2.1‖ := by
      unfold radialPushScale
      apply le_add_of_nonneg_right
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hab i z.1)) (le_max_left _ _))
        (mul_nonneg (sub_nonneg.mpr haR.le) ((ha i).le.trans (le_max_left _ _)))
    have hz1 : ‖z.2.1‖ ≤ 1 := by
      rw [norm_radialPush (ha i) haR (hb i z.1) (hbR i z.1)] at hnorm
      have hle := mul_le_mul_of_nonneg_right hscale (norm_nonneg z.2.1)
      rw [one_mul, hnorm] at hle
      exact hle.trans (norm_le_one_of_closedD2 q.2)
    let v : ClosedD2 := ⟨z.2.1, mem_closedBall_zero_iff.mpr hz1⟩
    let t : StandardHandle := (⟨z.1.1, ball_subset_closedBall ((T.tube i).base_subset z.1.2)⟩, v)
    have ht : (S.F' i).framing t ∈ A := by
      have heq : (T.tube i).map z = (S.F' i).framing t := (T.tube i).extends_framing z.1 v
      exact (hz.symm.trans heq) ▸ hpA
    obtain ⟨hχ1, hav⟩ := hcontact i t ht
    have hd : b i z.1 = d i := by
      change a i + χ i t.1.1 * (d i - a i) = d i
      rw [hχ1, one_mul]
      ring
    have hnorm' := radialPush_mid_norm (ha i) haR (hb i z.1) (hbR i z.1)
      z.2.1 (show a i ≤ ‖z.2.1‖ from hav) (hz1.trans (hR1 i).le)
    rw [hnorm, hd] at hnorm'
    have hh : 0 ≤ (R i - d i) * (‖z.2.1‖ - a i) / (R i - a i) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (hdR i).le) (sub_nonneg.mpr hav)) (sub_nonneg.mpr haR.le)
    linarith [norm_le_one_of_closedD2 q.2, hd1 i]

/-- Produce the Whitney collar extension from fixed collar matching and the
extended normal tubes. -/
theorem collar_extension_of_flat_interior_of_twisted_model
    (T : S.Stage3FramingPushoutTubes) (hmatch : S.OuterCollarMatchesTwistedModel)
    (ε : ControlRadius)
    (hscale : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega) t)
    (W : ∀ k, FlatFramedDiskEmbedding (S.b_W k))
    (ho : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf) (Set.range (W k).map))
    (hi : ∀ k, (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W k).map '' handleInterior)
    (hpw : Pairwise (fun k l => Disjoint (Set.range (W k).map) (Set.range (W l).map)))
    (hlf : LocallyFinite (fun k => Set.range (W k).map))
    (hsmall : ∀ k, HasControlDiameter r
      (chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega)) (Set.range (W k).map)) :
    Nonempty (TwoScaleWhitneyCollarExtension r K P.boundary S.F' S.b_W W ε) := by
  obtain ⟨ψ, hfix, hmove, havoid⟩ := S.exists_framing_pushout_homeomorph T W ho hlf
  exact S.collar_extension_of_flat_interior_of_controlled_push hmatch ε hscale W ho hi hpw hlf
    hsmall ψ hfix hmove havoid

private theorem relative_finite_double_preimages (i : ι) :
    {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
      (S.F' i).core x = (S.F' j).core y}.Finite := by
  let C := Set.range (S.F' i).core
  let A (j : ι) := Set.range (S.F' j).core
  have hC : IsCompact C := isCompact_range (S.F' i).core.continuous
  have hA : LocallyFinite A := S.FG'_lf.subset fun j =>
    (S.F' j).range_core_subset.trans Set.subset_union_left
  choose V hV hVfin using hA
  obtain ⟨s, _, hcover⟩ := hC.elim_nhds_subcover V fun x _ => hV x
  let J := {j : ι | (A j ∩ C).Nonempty}
  have hJ : J.Finite := by
    refine (s.finite_toSet.biUnion fun x _ => hVfin x).subset ?_
    rintro j ⟨z, hzA, hzC⟩
    obtain ⟨x, hxs, hzV⟩ := Set.mem_iUnion₂.mp (hcover hzC)
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, z, hzA, hzV⟩
  let D (j : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | (j ≠ i ∨ p.1 ≠ p.2) ∧ (S.F' i).core p.1 = (S.F' j).core p.2}
  have hD (j : ι) : (D j).Finite := by
    by_cases h : j = i
    · subst j
      simpa [D] using (S.FF_self_balanced i).1
    · exact (S.FF_ne_balanced i j (Ne.symm h)).1.subset fun _ hp => hp.2
  refine (hJ.biUnion fun j _ => (hD j).image Prod.fst).subset ?_
  rintro x ⟨j, y, hne, heq⟩
  exact Set.mem_iUnion₂.mpr ⟨j, ⟨(S.F' i).core x, ⟨y, heq.symm⟩, ⟨x, rfl⟩⟩,
    (x, y), ⟨hne, heq⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- Relative meridional piping starts with the filling theorem on the
complement of the prescribed attaching regions. -/
theorem one_connected_compl_cores_of_P
    (hscale : ∀ t, δ_3 t ≤ chainControlRadius η_fill 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius η_fill 5 (by omega)) 2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius η_fill 5 (by omega)) 2 (by omega) t) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ stage3WhitneyObstacle P S.F'} => r x.1)
      δ_out η_fill := by
  classical
  choose x u hhit using S.geom_dual_diag
  have hx (i : ι) : (x i : Euc 2) ∈ OpenD2 := by
    by_contra h
    have hnorm : ‖(x i : Euc 2)‖ = 1 :=
      le_antisymm (norm_le_one_of_closedD2 (x i)) (not_lt.mp (mt mem_ball_zero_iff.mpr h))
    let z : BoundaryS1 := ⟨(x i).1, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hz : boundaryS1ToD2 z = x i := Subtype.ext rfl
    have hb : (S.F' i).core (x i) ∈ Set.range (P.boundary i).map := by
      rw [← hz, (S.F' i).core_agrees_boundary z]
      exact ⟨_, rfl⟩
    exact Set.disjoint_left.mp (S.G'_disj_bdy i i)
      ((S.G' i).range_core_subset ⟨u i, rfl⟩) (hhit i ▸ hb)
  have h_unique (i : ι) (v : SphereS2) :
      (S.G' i).core v ∈ (⋃ j, Set.range (S.F' j).core) → v = u i := by
    rintro h
    obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp h
    by_cases hji : j = i
    · subst j
      exact (S.geom_dual_diag_unique i y (x i) v (u i) hy (hhit i)).2
    · exact (Set.disjoint_left.mp (S.geom_dual_off_diag j i hji)
        ⟨y, hy⟩ ⟨v, rfl⟩).elim
  have h_clean (i j : ι) (y : ClosedD2) :
      j ≠ i ∨ x i ≠ y → (S.F' i).core (x i) ≠ (S.F' j).core y := by
    intro hne heq
    have htag : (Sum.inl (i, x i) : SheetDom ι) ≠ Sum.inl (j, y) := by
      intro h
      obtain ⟨hij, hxy⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact hne.elim (fun hj => hj hij.symm) (fun hy => hy hxy)
    exact S.no_triple (Sum.inl (i, x i)) (Sum.inl (j, y)) (Sum.inr (i, u i))
      htag (by simp) (by simp) heq (hhit i)
  have hlf : LocallyFinite (fun i => Set.range (S.F' i).framing) :=
    S.FG'_lf.subset fun _ => Set.subset_union_left
  let A := ⋃ i, Set.range (P.boundary i).map
  have hGA (i : ι) : Disjoint (Set.range (S.G' i).core) A := by
    rw [Set.disjoint_left]
    intro y hy hA
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
    exact Set.disjoint_left.mp (S.G'_disj_bdy i j) ((S.G' i).range_core_subset hy) hj
  have hFA (i : ι) : Disjoint ((S.F' i).framing '' handleInterior) A := by
    rw [Set.disjoint_left]
    intro y hy hA
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
    by_cases hij : i = j
    · subst j
      exact Set.disjoint_left.mp (S.F'_int_disj_bdy i) hy hj
    · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne i j hij) (Set.image_subset_range _ _ hy) hj
  obtain ⟨GD, hGD, hChart⟩ := exists_geometricDualSystem_avoiding P.continuous_r (A := A)
    (chainControlRadius η_fill 5 (by omega)) P.isClosed_K_union_bdy S.F' hlf S.G' hGA
    (fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)) x hx u hhit h_unique h_clean
    (fun i => S.geom_dual_transverse i (x i) (u i) (hhit i))
  have hDual (i : ι) : Disjoint (Set.range (GD.dual i).core) A := by
    rw [hGD]
    exact hGA i
  refine isDeltaEtaOneConnected_compl_of_geometricDualSystem_relative P.continuous_r (A := A)
    δ_out η_fill P.isClosed_K_union_bdy S.F'
    (fun i => hasControlDiameter_mono_radius hscale (S.F'_small i))
    hlf (fun i y _ => ?_) S.relative_finite_double_preimages GD hFA hChart hDual
    (P.one_connected_compl_at hgeom hloop)
  let p : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have heq : (S.F' i).extMap (handleToEuc4 p) = (S.F' i).core y := (S.F' i).extMap_eq p
  simpa only [heq] using S.F'_bij i p

/-- The full-shell clearance condition fails at every collar containing a
paired core point. The core preimage of the closed half would be clopen and
contain the paired point, even though the attaching circle misses the collar. -/
theorem closedHalfTube_shell_intersects_obstacle
    (k : S.κ) (T : (S.outerCollar k).ClosedHalfTube) :
    ¬ Disjoint (Set.range T.map \ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
      (stage3WhitneyObstacle P S.F') := by
  intro hs
  let i := (S.whitneyPair k).firstDisc
  let f := (S.F' i).core
  let C := (S.outerCollar k).collarMap '' outerCollarClosedHalf
  have heq : f ⁻¹' Set.range T.map = f ⁻¹' C := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hn
      exact Set.disjoint_left.mp hs ⟨hz, hn⟩
        (Or.inr (Set.mem_iUnion.mpr ⟨i, z, rfl⟩))
    · exact Set.preimage_mono (collarClosedHalf_subset_tube T)
  have hclosed : IsClosed (f ⁻¹' C) :=
    (isCompact_outerCollarClosedHalf.image (S.outerCollar k).isEmbedding.continuous).isClosed.preimage
      f.continuous
  have hopen : IsOpen (f ⁻¹' C) := heq ▸ T.isOpenEmbedding.isOpen_range.preimage f.continuous
  have hne : (f ⁻¹' C).Nonempty := ⟨(S.whitneyPair k).firstPoint true, S.whitneyPair_in_collar k true⟩
  let _ : PreconnectedSpace ClosedD2 :=
    Subtype.preconnectedSpace (convex_closedBall (0 : Euc 2) 1).isPreconnected
  have hall : f ⁻¹' C = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hb : f (boundaryS1ToD2 basePointS1) ∈ C := by
    change boundaryS1ToD2 basePointS1 ∈ f ⁻¹' C
    rw [hall]
    exact Set.mem_univ _
  have hbound : f (boundaryS1ToD2 basePointS1) ∈ Set.range (P.boundary i).map :=
    ⟨_, ((S.F' i).core_agrees_boundary basePointS1).symm⟩
  exact Set.disjoint_left.mp (S.outerCollar_avoid_bdy k i) (Set.image_subset_range _ _ hb) hbound

/-- Two-scale filling after relative piping and excision of the closed outer collars. -/
theorem one_connected_compl_eta_of_P_of_shell_clearance
    (T : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (hTshell : ∀ k, Disjoint
      (Set.range (T k).map \ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
      (stage3WhitneyObstacle P S.F'))
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (T k).map))
    (hscale : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S.obstacleWExt} => r x.1) δ_out η_fill :=
  isDeltaEtaOneConnected_compl_outerWhitneyCollarClosedHalves S.outerCollar T hTpw hTlf hTshell
    hTsmall (S.one_connected_compl_cores_of_P hscale hgeom hloop)

/-- Two-scale filling with collar tubes whose outward radial moves preserve
the Whitney complement. -/
theorem one_connected_compl_eta_of_P
    (T : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (hCenter : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
      (T k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (T k).map p ∉ stage3WhitneyObstacle P S.F' →
      (T k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (T k).map))
    (hscale : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S.obstacleWExt} => r x.1) δ_out η_fill :=
  S.one_connected_compl_eta T hTpw hTlf hTsmall hCenter hRay
    (S.one_connected_compl_cores_of_P hscale hgeom hloop)

end Stage3CleanDualOutput

private def trivialCapSelfIntersection (f : C(ClosedD2, M)) (hinj : Function.Injective f)
    (A : Set M) : SignedDiscSelfIntersectionTrivial4D r η_fill A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := η_fill) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

set_option maxHeartbeats 1200000 in
/-- Assemble Proposition 16.1 from clean Stage 3 duals, fixed collar matching,
extended normal tubes, and clean points for the transverse capped surfaces. -/
theorem exists_twoScale_prop16_1_output_of_stage3
    (S : Stage3CleanDualOutput P δ_3)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t)
    (pushTubes : S.Stage3FramingPushoutTubes)
    (hcharts : S.OuterCollarMatchesTwistedModel)
    (collarTubes : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (collarTubes k).map))
    (hTlf : LocallyFinite (fun k => Set.range (collarTubes k).map))
    (hCenter : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
      (collarTubes k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (collarTubes k).map p ∉ stage3WhitneyObstacle P S.F' →
      (collarTubes k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (collarTubes k).map))
    (hpipe : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (q : S.κ → M)
    (hq : ∀ k, q k ∈ Set.range (S.whitney k).core)
    (hq_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core) :
    Nonempty (TwoScaleProp16_1Output P δ_out η_fill) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hq_avoid (k : S.κ) : q k ∉ stage3WhitneyObstacle P S.F' :=
    Set.disjoint_left.mp (S.whitney k).disjoint_K ((S.whitney k).range_core_subset (hq k))
  have hq_lf : LocallyFinite (fun k => ({q k} : Set M)) :=
    S.whitney_lf.subset fun k => Set.singleton_subset_iff.mpr ((S.whitney k).range_core_subset (hq k))
  have hq_pw : Pairwise (Disjoint on fun k => ({q k} : Set M)) := fun i j hij =>
    Set.disjoint_singleton.mpr fun eq => hq_clean i j hij (eq ▸ hq j)
  obtain ⟨N, _, hqN, _, hN_pw, hN_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds (r := r) (ε := δ_out)
      P.continuous_r P.proper_r S.isClosed_obstacleW
      (fun _ => isCompact_singleton) (fun k => Set.disjoint_singleton_left.mpr (hq_avoid k))
      hq_pw hq_lf
      (fun k x hx y hy => by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self]
        exact (chainControlRadius δ_out 3 (by omega)).pos (r (q k)))
  have hOther_closed (k : S.κ) :
      IsClosed (⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core) :=
    ((S.whitney_lf.comp_injective Subtype.val_injective).subset
      fun l => (S.whitney l.1).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (S.whitney l.1).core.continuous).isClosed
  let U (k : S.κ) := interior (N k) \ ⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core
  have hqU (k : S.κ) : q k ∈ U k := by
    refine ⟨hqN k (Set.mem_singleton _), ?_⟩
    rintro h
    obtain ⟨⟨l, hl⟩, hmem⟩ := Set.mem_iUnion.mp h
    exact hq_clean k l hl.symm hmem
  have hclifford (k : S.κ) :=
    exists_shifted_genus1_clifford_cappedSurface_at_point P.continuous_r δ_out
      S.isClosed_obstacleW (isOpen_interior.sdiff (hOther_closed k)) (hqU k) (hq_avoid k)
  choose bSigma T hgenus hhit hTU hsmall hinjA hinjB hdisjAB using hclifford
  have hTN (k : S.κ) : (T k).carrier ⊆ N k :=
    (hTU k).trans (Set.sdiff_subset.trans interior_subset)
  have hbody (k : S.κ) : (T k).body.thickening ⊆ (T k).carrier :=
    Set.subset_union_left.trans Set.subset_union_left
  have hcap (k : S.κ) (j : Fin (T k).body.genus ⊕ Fin (T k).body.genus) :
      Set.range ⇑(Sum.elim (fun a => ((T k).capA a).core)
        (fun a => ((T k).capB a).core) j) ⊆ N k := by
    refine Set.Subset.trans ?_ (hTN k)
    rcases j with j | j
    · exact ((T k).capA j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capA a).framing) j).trans
          (Set.subset_union_right.trans Set.subset_union_left))
    · exact ((T k).capB j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capB a).framing) j).trans
          Set.subset_union_right)
  refine ⟨{
    disc' := S.F'
    disc'_small := fun i => hasControlDiameter_mono_radius hscale (S.F'_small i)
    disc'_lf := S.FG'_lf.subset fun _ => Set.subset_union_left
    framing_open_on_interior := S.framing_open_on_interior
    dual' := S.G'
    dual'_small := fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)
    geom_dual_diag := S.geom_dual_diag
    geom_dual_diag_unique := S.geom_dual_diag_unique
    geom_dual_off_diag := S.geom_dual_off_diag
    κ := S.κ
    b_W := S.b_W
    b_W_pw := S.b_W_pw
    whitney := S.whitney
    whitney_small := fun k => hasControlDiameter_mono_radius hscale (S.whitney_small k)
    whitney_lf := S.whitney_lf
    whitney_bij_fderiv := S.whitney_bij_fderiv
    whitney_dp_open := S.whitney_dp_open
    whitney_finite_dp := S.whitney_finite_dp
    b_Sigma := bSigma
    transverseCapSurf := T
    transverse_pos_genus := fun k => (hgenus k).ge
    transverseCapSurf_small := hsmall
    transverseCapSurf_lf := hN_lf.subset hTN
    transverseBody_pw := fun i j hij => (hN_pw hij).mono
      ((hbody i).trans (hTN i)) ((hbody j).trans (hTN j))
    transverse_hit := fun k => ⟨q k, hhit k, hq k⟩
    transverse_off_diag := ?_
    caps_alg_trivial_distinct := ?_
    caps_self_trivial := ?_
    b_W_K := S.b_W_K
    outerCollar := S.outerCollar
    outerCollar_small := fun k => hasControlDiameter_mono_radius hscale (S.outerCollar_small k)
    outerCollar_lf := S.outerCollar_lf
    outerCollar_pw := S.outerCollar_pw
    outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
    one_connected_compl_eta :=
      S.one_connected_compl_eta_of_P collarTubes hTpw hTlf hCenter hRay hTsmall hpipe hgeom hloop
    collar_extension_of_flat_interior := fun ε hle W _ =>
      S.collar_extension_of_flat_interior_of_twisted_model pushTubes hcharts ε
        (fun t => (hscale t).trans (hle t)) W }⟩
  · intro k l hkl
    exact Set.disjoint_left.mpr fun x hx hy =>
      (hTU k (hbody k ((T k).body.coreSurface_subset hx))).2
        (Set.mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩)
  · intro k l j j' hne
    by_cases hkl : k = l
    · subst l
      have hj : j ≠ j' := fun eq => hne (congrArg (Sigma.mk k) eq)
      have hfin (a b : Fin (T k).body.genus) : a = b := by
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        have hg := hgenus k
        omega
      rcases j with a | a <;> rcases j' with b | b
      · exact (hj (congrArg Sum.inl (hfin a b))).elim
      · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k a b)⟩
      · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k b a).symm⟩
      · exact (hj (congrArg Sum.inr (hfin a b))).elim
    · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint
        ((hN_pw hkl).mono (hcap k j) (hcap l j'))⟩
  · intro k j
    rcases j with a | a
    · exact ⟨trivialCapSelfIntersection _ (hinjA k a) _⟩
    · exact ⟨trivialCapSelfIntersection _ (hinjB k a) _⟩

#print axioms twistedWhitneyModel_doublePoints
#print axioms exists_twistedWhitneyModel_thin_sheets
#print axioms handleCoordinateEmbedding_radial
#print axioms Stage3CleanDualOutput.collar_extension_of_flat_interior_of_controlled_push
#print axioms Stage3CleanDualOutput.exists_framing_pushout_homeomorph
#print axioms Stage3CleanDualOutput.collar_extension_of_flat_interior_of_twisted_model
#print axioms Stage3CleanDualOutput.one_connected_compl_cores_of_P
#print axioms Stage3CleanDualOutput.closedHalfTube_shell_intersects_obstacle
#print axioms Stage3CleanDualOutput.one_connected_compl_eta_of_P_of_shell_clearance
#print axioms Stage3CleanDualOutput.one_connected_compl_eta_of_P
#print axioms exists_twoScale_prop16_1_output_of_stage3

end Poincare4DModern.Core
