import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v6` Positive Repairs — Module 02B: 5-Face Cup Retraction & Model `Slab` Collar
(`BKKPR15_16Stage4_SwarmP1AV6Attack_02B_CupRetractModel4D`)

Pure Euclidean 3D/4D 5-face cup retraction and raw-`Euc4` polar characterization of the model B-cap
outer half-collar `w 1 = 0` slab (`modelSlabBSet`). Requires zero smoothness/Lipschitz regularity.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SlabCupRetraction

/-- Elementary 3D 5-face cup retraction of `[a, b] × [c₁, c₂] × [d₁, d₂] \ ({b} × ...)`
onto its 5 non-top faces via radial projection from `(b, (c₁+c₂)/2, (d₁+d₂)/2)`.
Requires ZERO smoothness/Lipschitz regularity on the incoming map. -/
private def cupScale (a b c₁ c₂ d₁ d₂ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  let cm := (c₁ + c₂) / 2
  let ch := (c₂ - c₁) / 2
  let dm := (d₁ + d₂) / 2
  let dh := (d₂ - d₁) / 2
  max ((b - q.1) / (b - a)) (max (|q.2.1 - cm| / ch) (|q.2.2 - dm| / dh))

private def cupRetract (a b c₁ c₂ d₁ d₂ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let cm := (c₁ + c₂) / 2
  let dm := (d₁ + d₂) / 2
  let s := cupScale a b c₁ c₂ d₁ d₂ q
  (b - (b - q.1) / s, cm + (q.2.1 - cm) / s, dm + (q.2.2 - dm) / s)

private lemma cupScale_pos {a b c₁ c₂ d₁ d₂ : ℝ} (hab : a < b)
    {q : ℝ × ℝ × ℝ} (hq : q.1 < b) : 0 < cupScale a b c₁ c₂ d₁ d₂ q :=
  lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (le_max_left _ _)

private lemma cupScale_le_one {a b c₁ c₂ d₁ d₂ : ℝ} (hab : a < b) (hc : c₁ < c₂) (hd : d₁ < d₂)
    {q : ℝ × ℝ × ℝ} (h1 : q.1 ∈ Icc a b) (h2 : q.2.1 ∈ Icc c₁ c₂) (h3 : q.2.2 ∈ Icc d₁ d₂) :
    cupScale a b c₁ c₂ d₁ d₂ q ≤ 1 := by
  unfold cupScale
  refine max_le ((div_le_one (by linarith)).mpr (by linarith [h1.1]))
    (max_le ((div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩))
      ((div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩)))

private lemma cupRetract_eq_self {a b c₁ c₂ d₁ d₂ : ℝ} (hab : a < b) (hc : c₁ < c₂) (hd : d₁ < d₂)
    {q : ℝ × ℝ × ℝ} (h1 : q.1 ∈ Icc a b) (h2 : q.2.1 ∈ Icc c₁ c₂) (h3 : q.2.2 ∈ Icc d₁ d₂)
    (hface : q.1 = a ∨ q.2.1 = c₁ ∨ q.2.1 = c₂ ∨ q.2.2 = d₁ ∨ q.2.2 = d₂) :
    cupRetract a b c₁ c₂ d₁ d₂ q = q := by
  have hs_le := cupScale_le_one hab hc hd h1 h2 h3
  have hs_ge : 1 ≤ cupScale a b c₁ c₂ d₁ d₂ q := by
    unfold cupScale
    rcases hface with hf | hf | hf | hf | hf
    · rw [hf]; exact le_trans (by rw [div_self (by linarith)]) (le_max_left _ _)
    · rw [hf]; refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have : |c₁ - (c₁ + c₂) / 2| = (c₂ - c₁) / 2 := by
        rw [show c₁ - (c₁ + c₂) / 2 = -((c₂ - c₁) / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [this, div_self (by linarith)]
    · rw [hf]; refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have : |c₂ - (c₁ + c₂) / 2| = (c₂ - c₁) / 2 := by
        rw [show c₂ - (c₁ + c₂) / 2 = (c₂ - c₁) / 2 by ring, abs_of_pos (by linarith)]
      rw [this, div_self (by linarith)]
    · rw [hf]; refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have : |d₁ - (d₁ + d₂) / 2| = (d₂ - d₁) / 2 := by
        rw [show d₁ - (d₁ + d₂) / 2 = -((d₂ - d₁) / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [this, div_self (by linarith)]
    · rw [hf]; refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have : |d₂ - (d₁ + d₂) / 2| = (d₂ - d₁) / 2 := by
        rw [show d₂ - (d₁ + d₂) / 2 = (d₂ - d₁) / 2 by ring, abs_of_pos (by linarith)]
      rw [this, div_self (by linarith)]
  have hs1 : cupScale a b c₁ c₂ d₁ d₂ q = 1 := le_antisymm hs_le hs_ge
  rcases q with ⟨x, y, z⟩
  simp only [cupRetract, hs1, div_one]; ext <;> ring

private lemma cupRetract_mem_cup {a b c₁ c₂ d₁ d₂ : ℝ} (hab : a < b) (hc : c₁ < c₂) (hd : d₁ < d₂)
    {q : ℝ × ℝ × ℝ} (h1 : q.1 < b) :
    let q' := cupRetract a b c₁ c₂ d₁ d₂ q
    q'.1 ∈ Ico a b ∧ q'.2.1 ∈ Icc c₁ c₂ ∧ q'.2.2 ∈ Icc d₁ d₂ ∧
    (q'.1 = a ∨ q'.2.1 = c₁ ∨ q'.2.1 = c₂ ∨ q'.2.2 = d₁ ∨ q'.2.2 = d₂) := by
  set s := cupScale a b c₁ c₂ d₁ d₂ q
  have hs : 0 < s := cupScale_pos hab h1
  have h1le : (b - q.1) / (b - a) ≤ s := le_max_left _ _
  have h2le : |q.2.1 - (c₁ + c₂) / 2| / ((c₂ - c₁) / 2) ≤ s :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3le : |q.2.2 - (d₁ + d₂) / 2| / ((d₂ - d₁) / 2) ≤ s :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hb1 : (b - q.1) / s ≤ b - a := by
    rw [div_le_iff₀ hs]; have := (div_le_iff₀ (by linarith : 0 < b - a)).mp h1le; linarith
  have hb2 : |q.2.1 - (c₁ + c₂) / 2| / s ≤ (c₂ - c₁) / 2 := by
    rw [div_le_iff₀ hs]; have := (div_le_iff₀ (by linarith : 0 < (c₂ - c₁) / 2)).mp h2le; linarith
  have hb3 : |q.2.2 - (d₁ + d₂) / 2| / s ≤ (d₂ - d₁) / 2 := by
    rw [div_le_iff₀ hs]; have := (div_le_iff₀ (by linarith : 0 < (d₂ - d₁) / 2)).mp h3le; linarith
  have habs2 : |(q.2.1 - (c₁ + c₂) / 2) / s| ≤ (c₂ - c₁) / 2 := by
    rwa [abs_div, abs_of_pos hs]
  have habs3 : |(q.2.2 - (d₁ + d₂) / 2) / s| ≤ (d₂ - d₁) / 2 := by
    rwa [abs_div, abs_of_pos hs]
  refine ⟨⟨by dsimp [cupRetract]; linarith, by dsimp [cupRetract]; linarith [div_pos (by linarith : 0 < b - q.1) hs]⟩,
    ⟨by dsimp [cupRetract]; linarith [(abs_le.mp habs2).1], by dsimp [cupRetract]; linarith [(abs_le.mp habs2).2]⟩,
    ⟨by dsimp [cupRetract]; linarith [(abs_le.mp habs3).1], by dsimp [cupRetract]; linarith [(abs_le.mp habs3).2]⟩, ?_⟩
  rcases eq_or_lt_of_le h1le with he1 | hl1
  · left; change b - (b - q.1) / s = a
    rw [← he1]; field_simp [(by linarith : b - a ≠ 0), (by linarith : b - q.1 ≠ 0)]; ring
  · rcases eq_or_lt_of_le h2le with he2 | hl2
    · right
      have hne : q.2.1 - (c₁ + c₂) / 2 ≠ 0 := by
        intro hz; rw [hz, abs_zero, zero_div] at he2; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · left; change (c₁ + c₂) / 2 + (q.2.1 - (c₁ + c₂) / 2) / s = c₁
        rw [← he2, abs_of_neg hneg, neg_div, div_neg, div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]; ring
      · right; left; change (c₁ + c₂) / 2 + (q.2.1 - (c₁ + c₂) / 2) / s = c₂
        rw [← he2, abs_of_pos hpos, div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]; ring
    · have he3 : |q.2.2 - (d₁ + d₂) / 2| / ((d₂ - d₁) / 2) = s := by
        have hdef : s = max ((b - q.1) / (b - a))
            (max (|q.2.1 - (c₁ + c₂) / 2| / ((c₂ - c₁) / 2)) (|q.2.2 - (d₁ + d₂) / 2| / ((d₂ - d₁) / 2))) := rfl
        rcases max_cases ((b - q.1) / (b - a))
            (max (|q.2.1 - (c₁ + c₂) / 2| / ((c₂ - c₁) / 2)) (|q.2.2 - (d₁ + d₂) / 2| / ((d₂ - d₁) / 2))) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · rcases max_cases (|q.2.1 - (c₁ + c₂) / 2| / ((c₂ - c₁) / 2))
              (|q.2.2 - (d₁ + d₂) / 2| / ((d₂ - d₁) / 2)) with ⟨h', _⟩ | ⟨h', _⟩
          · linarith
          · linarith
      have hne : q.2.2 - (d₁ + d₂) / 2 ≠ 0 := by
        intro hz; rw [hz, abs_zero, zero_div] at he3; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right; right; right; left; change (d₁ + d₂) / 2 + (q.2.2 - (d₁ + d₂) / 2) / s = d₁
        rw [← he3, abs_of_neg hneg, neg_div, div_neg, div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]; ring
      · right; right; right; right; change (d₁ + d₂) / 2 + (q.2.2 - (d₁ + d₂) / 2) / s = d₂
        rw [← he3, abs_of_pos hpos, div_div_eq_mul_div, mul_div_cancel_left₀ _ hne]; ring

private lemma continuousOn_cupRetract {a b c₁ c₂ d₁ d₂ : ℝ} (hab : a < b) :
    ContinuousOn (cupRetract a b c₁ c₂ d₁ d₂) {q : ℝ × ℝ × ℝ | q.1 < b} := by
  have hs_cont : Continuous (cupScale a b c₁ c₂ d₁ d₂) := by
    unfold cupScale
    exact ((continuous_const.sub continuous_fst).div_const _).max
      ((((continuous_fst.comp continuous_snd).sub continuous_const).abs.div_const _).max
        (((continuous_snd.comp continuous_snd).sub continuous_const).abs.div_const _))
  refine ContinuousOn.prodMk
    (continuousOn_const.sub ((continuousOn_const.sub continuousOn_fst).div hs_cont.continuousOn
      fun _ hq => (cupScale_pos hab hq).ne'))
    (ContinuousOn.prodMk
      (continuousOn_const.add (((continuous_fst.comp continuous_snd).continuousOn.sub continuousOn_const).div
        hs_cont.continuousOn fun _ hq => (cupScale_pos hab hq).ne'))
      (continuousOn_const.add (((continuous_snd.comp continuous_snd).continuousOn.sub continuousOn_const).div
        hs_cont.continuousOn fun _ hq => (cupScale_pos hab hq).ne')))

def slabYMinus : ℝ := Real.sin (swarmShiftAngle (-(1 / 8)))
def slabYPlus : ℝ := Real.sin (swarmShiftAngle (1 / 8))

lemma slabY_bounds :
    (1 / 64 : ℝ) < slabYMinus ∧ slabYMinus < slabYPlus ∧ slabYPlus < 1 / 8 := by
  have hlo := swarmShiftAngle_bounds_on_eighth (θ := -(1 / 8)) (by norm_num)
  have hhi := swarmShiftAngle_bounds_on_eighth (θ := (1 / 8)) (by norm_num)
  have hpi := Real.two_le_pi
  have hlt : swarmShiftAngle (-(1 / 8)) < swarmShiftAngle (1 / 8) :=
    strictMono_swarmShiftAngle (by norm_num)
  have hsin_lt : slabYMinus < slabYPlus :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  have hsin_lo : (1 / 64 : ℝ) < slabYMinus := by
    have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 32)
    have h2 : Real.sin (1 / 32) < slabYMinus :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo.1
    linarith
  have hsin_hi : slabYPlus < 1 / 8 := by
    have h1 : slabYPlus ≤ swarmShiftAngle (1 / 8) := Real.sin_le (by linarith)
    linarith
  exact ⟨hsin_lo, hsin_lt, hsin_hi⟩

/-- Exact raw-`Euc4` polar characterization of the model B-cap outer half-collar `w 1 = 0` slab. -/
def modelSlabBSet : Set Euc4 :=
  {z : Euc4 |
    ‖euc4FstCLM z‖ = 63 / 64 ∧
    0 ≤ euc4FstCLM z 0 ∧
    euc4FstCLM z 1 / ‖euc4FstCLM z‖ ∈ Icc slabYMinus slabYPlus ∧
    ‖euc4SndCLM z‖ ∈ Icc (63 / 128) (63 / 64)}

lemma v6attack_modelSlabB_eq :
    swarmModelMeridianB.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
    modelSlabBSet := by
  ext z; constructor
  · rintro ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩
    have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans
        (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hang := swarmShiftAngle_bounds_on_eighth hw0
    have hpi := Real.two_le_pi
    have hf : euc4FstCLM (swarmModelMeridianB.framing p) =
        (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p)) = _
      unfold swarmMeridianBExt
      simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hp_w1, zero_div, Real.cos_zero, Real.sin_zero]
      congr 1; norm_num
    have hs : euc4SndCLM (swarmModelMeridianB.framing p) =
        (63 / 64 : ℝ) • swarmDiskShift2D (-(p.1 : Euc 2)) := by
      change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p)) = _
      unfold swarmMeridianBExt
      simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hp_w1, zero_div, Real.cos_zero, Real.sin_zero]
      congr 1; norm_num
    have hrot1 : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hnf : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63 / 64 := by
      rw [hf, norm_smul, Real.norm_of_nonneg (by norm_num), hrot1, mul_one]
    have hns : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ = (63 / 64) * ‖(p.1 : Euc 2)‖ := by
      rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num), norm_swarmDiskShift2D, norm_neg]
    refine ⟨hnf, ?_, ?_, ?_⟩
    · rw [hf]; simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    · rw [hnf, hf]; simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      rw [mul_div_cancel_left₀ _ (by norm_num : (63 / 64 : ℝ) ≠ 0)]
      have hlo := swarmShiftAngle_bounds_on_eighth (θ := -(1 / 8)) (by norm_num)
      have hhi := swarmShiftAngle_bounds_on_eighth (θ := (1 / 8)) (by norm_num)
      exact ⟨Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).1),
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (strictMono_swarmShiftAngle.monotone (abs_le.mp hw0).2)⟩
    · rw [hns]; constructor <;> linarith [mem_closedBall_zero_iff.mp p.1.2]
  · rintro ⟨hnf, hf0, hy, hns⟩
    have hcont : Continuous (fun t : ℝ => Real.sin (swarmShiftAngle t)) :=
      Real.continuous_sin.comp contDiff_swarmShiftAngle.continuous
    obtain ⟨t, ht, hsin⟩ := intermediate_value_Icc (by norm_num : (-(1 / 8 : ℝ)) ≤ 1 / 8)
      hcont.continuousOn hy
    have hcos_pos : 0 < Real.cos (swarmShiftAngle t) := by
      have hang := swarmShiftAngle_bounds_on_eighth (abs_le.mpr ht)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    obtain ⟨v, hv⟩ := swarmDiskShift2D_bijective.2 ((64 / 63 : ℝ) • euc4SndCLM z)
    have hvn : ‖v‖ = (64 / 63 : ℝ) * ‖euc4SndCLM z‖ := by
      rw [← norm_swarmDiskShift2D v, hv, norm_smul, Real.norm_of_nonneg (by norm_num)]
    let u : ClosedD2 := ⟨-v, mem_closedBall_zero_iff.mpr (by rw [norm_neg, hvn]; linarith [hns.2])⟩
    let wv : Euc 2 := WithLp.toLp 2 ![8 * t, 0]
    let w : ClosedD2 := ⟨wv, mem_closedBall_zero_iff.mpr (by
      have hsq : ‖wv‖ ^ 2 = (8 * t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖(8 * t : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = (8 * t) ^ 2
        rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      have hle : (8 * t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [norm_nonneg wv, hsq, hle])⟩
    have hw0 : (w : Euc 2) 0 = 8 * t := rfl
    have hw1 : (w : Euc 2) 1 = 0 := rfl
    refine ⟨(u, w), ⟨by change (1 / 2 : ℝ) ≤ ‖-v‖; rw [norm_neg, hvn]; linarith [hns.1], hw1⟩, ?_⟩
    dsimp only at hsin
    have hf1_eq : euc4FstCLM z 1 = (63 / 64 : ℝ) * Real.sin (swarmShiftAngle t) := by
      rw [hsin, hnf, mul_div_cancel₀ _ (by norm_num : (63 / 64 : ℝ) ≠ 0)]
    have hf0_sq : (euc4FstCLM z 0) ^ 2 = ((63 / 64 : ℝ) * Real.cos (swarmShiftAngle t)) ^ 2 := by
      have hsq : (euc4FstCLM z 0) ^ 2 + (euc4FstCLM z 1) ^ 2 = (63 / 64 : ℝ) ^ 2 := by
        rw [← hnf, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      have hsc := Real.sin_sq_add_cos_sq (swarmShiftAngle t)
      rw [hf1_eq] at hsq; nlinarith
    have hf0_eq : euc4FstCLM z 0 = (63 / 64 : ℝ) * Real.cos (swarmShiftAngle t) := by
      nlinarith [hf0, hcos_pos]
    have hs_eq : (63 / 64 : ℝ) • swarmDiskShift2D (-u.1) = euc4SndCLM z := by
      change (63 / 64 : ℝ) • swarmDiskShift2D (- -v) = _; rw [neg_neg, hv, smul_smul]; norm_num
    change swarmMeridianBExt (handleToEuc4 (u, w)) = z
    have hfst_part : euc4FstCLM (swarmMeridianBExt (handleToEuc4 (u, w))) = euc4FstCLM z := by
      unfold swarmMeridianBExt
      simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw0, hw1, zero_div, Real.cos_zero, Real.sin_zero,
        show (8 * t / 8 : ℝ) = t by ring,
        show (1 - (1 + 0) / 64 : ℝ) = 63 / 64 by norm_num]
      ext i; fin_cases i
      · change (63 / 64 : ℝ) * (Real.cos (swarmShiftAngle t) * 1 - Real.sin (swarmShiftAngle t) * 0) =
          euc4FstCLM z 0
        rw [hf0_eq]; ring
      · change (63 / 64 : ℝ) * (Real.sin (swarmShiftAngle t) * 1 + Real.cos (swarmShiftAngle t) * 0) =
          euc4FstCLM z 1
        rw [hf1_eq]; ring
    have hsnd_part : euc4SndCLM (swarmMeridianBExt (handleToEuc4 (u, w))) = euc4SndCLM z := by
      unfold swarmMeridianBExt
      simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero,
        show (1 - (1 - 0) / 64 : ℝ) = 63 / 64 by norm_num]
      exact hs_eq
    ext i; fin_cases i
    · exact congrArg (fun x : Euc 2 => x 0) hfst_part
    · exact congrArg (fun x : Euc 2 => x 1) hfst_part
    · exact congrArg (fun x : Euc 2 => x 0) hsnd_part
    · exact congrArg (fun x : Euc 2 => x 1) hsnd_part

def slabCollar (b ε : ℝ) : Set Euc4 :=
  {z : Euc4 |
    0 ≤ euc4FstCLM z 0 ∧
    ‖euc4FstCLM z‖ ∈ Icc (63 / 64 - ε) (63 / 64 + ε) ∧
    euc4FstCLM z 1 / ‖euc4FstCLM z‖ ∈ Icc (slabYMinus - ε) (slabYPlus + ε) ∧
    ‖euc4SndCLM z‖ ∈ Icc (63 / 128 - ε) b}

def slabCollarOpen (b ε : ℝ) : Set Euc4 :=
  {z : Euc4 |
    0 < euc4FstCLM z 0 ∧
    ‖euc4FstCLM z‖ ∈ Ioo (63 / 64 - ε) (63 / 64 + ε) ∧
    euc4FstCLM z 1 / ‖euc4FstCLM z‖ ∈ Ioo (slabYMinus - ε) (slabYPlus + ε) ∧
    ‖euc4SndCLM z‖ ∈ Ioo (63 / 128 - ε) b}

lemma slabCollar_subset_ball3 {b ε : ℝ} (hb : b ≤ 63 / 64) (hε : ε ≤ 1 / 128) :
    slabCollar b ε ⊆ Metric.ball (0 : Euc4) 3 := by
  intro z hz; rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sq_abs]; ring
  nlinarith [hz.2.1.2, hz.2.2.2.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

lemma isCompact_slabCollar {b ε : ℝ} (hb : b ≤ 63 / 64) (hε0 : 0 < ε) (hε : ε ≤ 1 / 128) :
    IsCompact (slabCollar b ε) := by
  have hcl : IsClosed (slabCollar b ε) := by
    have hne_set : IsClosed {z : Euc4 | ‖euc4FstCLM z‖ ∈ Icc (63 / 64 - ε) (63 / 64 + ε)} :=
      isClosed_Icc.preimage euc4FstCLM.continuous.norm
    have hdiv_cont : ContinuousOn (fun z : Euc4 => euc4FstCLM z 1 / ‖euc4FstCLM z‖)
        {z : Euc4 | ‖euc4FstCLM z‖ ∈ Icc (63 / 64 - ε) (63 / 64 + ε)} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).continuousOn.div
        euc4FstCLM.continuous.norm.continuousOn fun _ hz => by linarith [hz.1]
    have hEq : slabCollar b ε =
        ({z : Euc4 | 0 ≤ euc4FstCLM z 0} ∩
          ({z : Euc4 | ‖euc4FstCLM z‖ ∈ Icc (63 / 64 - ε) (63 / 64 + ε)} ∩
            (fun z => euc4FstCLM z 1 / ‖euc4FstCLM z‖) ⁻¹' Icc (slabYMinus - ε) (slabYPlus + ε))) ∩
        {z : Euc4 | ‖euc4SndCLM z‖ ∈ Icc (63 / 128 - ε) b} := by
      ext z; simp [slabCollar, and_assoc]
    rw [hEq]
    exact ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        euc4FstCLM.continuous)).inter
      (hdiv_cont.preimage_isClosed_of_isClosed hne_set isClosed_Icc)).inter
      (isClosed_Icc.preimage euc4SndCLM.continuous.norm)
  exact (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl
    ((slabCollar_subset_ball3 hb hε).trans Metric.ball_subset_closedBall)

lemma isOpen_slabCollarOpen {b ε : ℝ} (hε : ε ≤ 1 / 128) :
    IsOpen (slabCollarOpen b ε) := by
  have h1 : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ ∈ Ioo (63 / 64 - ε) (63 / 64 + ε)} :=
    isOpen_Ioo.preimage euc4FstCLM.continuous.norm
  have hdiv : ContinuousOn (fun z : Euc4 => euc4FstCLM z 1 / ‖euc4FstCLM z‖)
      {z : Euc4 | ‖euc4FstCLM z‖ ∈ Ioo (63 / 64 - ε) (63 / 64 + ε)} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).continuousOn.div
      euc4FstCLM.continuous.norm.continuousOn fun _ hz => by linarith [hz.1]
  have hEq : slabCollarOpen b ε =
      ({z : Euc4 | 0 < euc4FstCLM z 0} ∩
        ({z : Euc4 | ‖euc4FstCLM z‖ ∈ Ioo (63 / 64 - ε) (63 / 64 + ε)} ∩
          (fun z => euc4FstCLM z 1 / ‖euc4FstCLM z‖) ⁻¹' Ioo (slabYMinus - ε) (slabYPlus + ε))) ∩
      {z : Euc4 | ‖euc4SndCLM z‖ ∈ Ioo (63 / 128 - ε) b} := by
    ext z; simp [slabCollarOpen, and_assoc]
  rw [hEq]
  exact ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      euc4FstCLM.continuous)).inter
    (hdiv.isOpen_inter_preimage h1 isOpen_Ioo)).inter
    (isOpen_Ioo.preimage euc4SndCLM.continuous.norm)

lemma slabCollar_fst0_pos {b ε : ℝ} (hε : ε ≤ 1 / 128) {z : Euc4} (hz : z ∈ slabCollar b ε) :
    0 < euc4FstCLM z 0 := by
  have hnf : 0 < ‖euc4FstCLM z‖ := by linarith [hz.2.1.1]
  have hy_lt : |euc4FstCLM z 1 / ‖euc4FstCLM z‖| < 1 / 2 := by
    have ⟨hlo, _, hhi⟩ := slabY_bounds
    exact abs_lt.mpr ⟨by linarith [hz.2.2.1.1], by linarith [hz.2.2.1.2]⟩
  have h1sq : (euc4FstCLM z 1) ^ 2 < ‖euc4FstCLM z‖ ^ 2 := by
    have hq : |euc4FstCLM z 1| < (1 / 2) * ‖euc4FstCLM z‖ := by
      rwa [abs_div, abs_of_pos hnf, div_lt_iff₀ hnf] at hy_lt
    nlinarith [sq_abs (euc4FstCLM z 1), abs_nonneg (euc4FstCLM z 1)]
  have hsq : (euc4FstCLM z 0) ^ 2 + (euc4FstCLM z 1) ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  nlinarith [hz.1]

def slabRetract4D (b ε : ℝ) (z : Euc4) : Euc4 :=
  let q' := cupRetract (63 / 128 - ε) b (63 / 64 - ε) (63 / 64 + ε)
    (slabYMinus - ε) (slabYPlus + ε)
    (‖euc4SndCLM z‖, ‖euc4FstCLM z‖, euc4FstCLM z 1 / ‖euc4FstCLM z‖)
  euc2ProdToEuc4
    (q'.2.1 • WithLp.toLp 2 ![Real.sqrt (1 - q'.2.2 ^ 2), q'.2.2],
     (q'.1 / ‖euc4SndCLM z‖) • euc4SndCLM z)

lemma slabRetract4D_props {b ε : ℝ} (hb_lo : 63 / 128 < b) (hε0 : 0 < ε) (hε : ε ≤ 1 / 128)
    {z : Euc4} (hz : z ∈ slabCollar b ε) (hnotTop : ‖euc4SndCLM z‖ < b) :
    slabRetract4D b ε z ∈ slabCollar b ε ∧
    slabRetract4D b ε z ∉ modelSlabBSet ∧
    (z ∉ slabCollarOpen b ε → slabRetract4D b ε z = z) := by
  have ⟨hylo, hylt, hyhi⟩ := slabY_bounds
  have hab : 63 / 128 - ε < b := by linarith
  have hc : 63 / 64 - ε < 63 / 64 + ε := by linarith
  have hd : slabYMinus - ε < slabYPlus + ε := by linarith
  set q := (‖euc4SndCLM z‖, ‖euc4FstCLM z‖, euc4FstCLM z 1 / ‖euc4FstCLM z‖)
  set q' := cupRetract (63 / 128 - ε) b (63 / 64 - ε) (63 / 64 + ε)
    (slabYMinus - ε) (slabYPlus + ε) q
  obtain ⟨hq1, hq2, hq3, hface⟩ := cupRetract_mem_cup hab hc hd (q := q) hnotTop
  have h1my : 0 ≤ 1 - q'.2.2 ^ 2 := by nlinarith [hq3.1, hq3.2]
  have hu_norm : ‖WithLp.toLp 2 ![Real.sqrt (1 - q'.2.2 ^ 2), q'.2.2]‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 ![Real.sqrt (1 - q'.2.2 ^ 2), q'.2.2]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.sq_sqrt h1my]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sqrt (1 - q'.2.2 ^ 2), q'.2.2])]
  have hq2_pos : 0 < q'.2.1 := by linarith [hq2.1]
  have hq1_pos : 0 < q'.1 := by linarith [hq1.1]
  have hns_pos : 0 < ‖euc4SndCLM z‖ := by linarith [hz.2.2.2.1]
  have hfst_sr : euc4FstCLM (slabRetract4D b ε z) =
      q'.2.1 • WithLp.toLp 2 ![Real.sqrt (1 - q'.2.2 ^ 2), q'.2.2] := by
    unfold slabRetract4D
    exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  have hsnd_sr : euc4SndCLM (slabRetract4D b ε z) =
      (q'.1 / ‖euc4SndCLM z‖) • euc4SndCLM z := by
    unfold slabRetract4D
    exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  have hnf' : ‖euc4FstCLM (slabRetract4D b ε z)‖ = q'.2.1 := by
    rw [hfst_sr, norm_smul, Real.norm_of_nonneg hq2_pos.le, hu_norm, mul_one]
  have hns' : ‖euc4SndCLM (slabRetract4D b ε z)‖ = q'.1 := by
    rw [hsnd_sr, norm_smul, Real.norm_of_nonneg (div_nonneg hq1_pos.le hns_pos.le),
      div_mul_cancel₀ _ hns_pos.ne']
  have hy' : euc4FstCLM (slabRetract4D b ε z) 1 / ‖euc4FstCLM (slabRetract4D b ε z)‖ = q'.2.2 := by
    rw [hnf', hfst_sr]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
    exact mul_div_cancel_left₀ _ hq2_pos.ne'
  have hf0_nn : 0 ≤ euc4FstCLM (slabRetract4D b ε z) 0 := by
    rw [hfst_sr]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    exact mul_nonneg hq2_pos.le (Real.sqrt_nonneg _)
  refine ⟨⟨hf0_nn, by rwa [hnf'], by rwa [hy'],
      by rw [hns']; exact ⟨hq1.1, hq1.2.le⟩⟩, ?_, ?_⟩
  · rintro ⟨hfn, _, hym, hsn⟩
    rw [hnf'] at hfn; rw [hy'] at hym; rw [hns'] at hsn
    rcases hface with h | h | h | h | h <;> linarith [hym.1, hym.2, hsn.1]
  · intro hnotOpen
    have hf0_pos := slabCollar_fst0_pos hε hz
    have hq_face : q.1 = 63 / 128 - ε ∨ q.2.1 = 63 / 64 - ε ∨ q.2.1 = 63 / 64 + ε ∨
        q.2.2 = slabYMinus - ε ∨ q.2.2 = slabYPlus + ε := by
      by_contra hnone; push Not at hnone
      apply hnotOpen
      refine ⟨hf0_pos,
        ⟨lt_of_le_of_ne hz.2.1.1 (Ne.symm hnone.2.1), lt_of_le_of_ne hz.2.1.2 hnone.2.2.1⟩,
        ⟨lt_of_le_of_ne hz.2.2.1.1 (Ne.symm hnone.2.2.2.1), lt_of_le_of_ne hz.2.2.1.2 hnone.2.2.2.2⟩,
        ⟨lt_of_le_of_ne hz.2.2.2.1 (Ne.symm hnone.1), hnotTop⟩⟩
    have hqq : q' = q := cupRetract_eq_self hab hc hd hz.2.2.2 hz.2.1 hz.2.2.1 hq_face
    have hnf_pos : 0 < ‖euc4FstCLM z‖ := by linarith [hz.2.1.1]
    have hsqrt : ‖euc4FstCLM z‖ * Real.sqrt (1 - (euc4FstCLM z 1 / ‖euc4FstCLM z‖) ^ 2) =
        euc4FstCLM z 0 := by
      have hsq : (euc4FstCLM z 0) ^ 2 + (euc4FstCLM z 1) ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      have hnn : 0 ≤ 1 - (euc4FstCLM z 1 / ‖euc4FstCLM z‖) ^ 2 := by
        rw [div_pow, sub_nonneg, div_le_one (sq_pos_of_pos hnf_pos)]; nlinarith
      have hLHS_sq : (‖euc4FstCLM z‖ * Real.sqrt (1 - (euc4FstCLM z 1 / ‖euc4FstCLM z‖) ^ 2)) ^ 2 =
          (euc4FstCLM z 0) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn, div_pow]
        field_simp [hnf_pos.ne']; linarith
      nlinarith [mul_nonneg hnf_pos.le (Real.sqrt_nonneg (1 - (euc4FstCLM z 1 / ‖euc4FstCLM z‖) ^ 2)),
        hf0_pos]
    have hfeq : euc4FstCLM (slabRetract4D b ε z) = euc4FstCLM z := by
      rw [hfst_sr, hqq]
      ext i; fin_cases i
      · simpa [q] using hsqrt
      · simpa [q] using mul_div_cancel₀ (euc4FstCLM z 1) hnf_pos.ne'
    have hseq : euc4SndCLM (slabRetract4D b ε z) = euc4SndCLM z := by
      rw [hsnd_sr, hqq]; dsimp only [q]; rw [div_self hns_pos.ne', one_smul]
    ext i; fin_cases i
    · exact congrArg (fun x : Euc 2 => x 0) hfeq
    · exact congrArg (fun x : Euc 2 => x 1) hfeq
    · exact congrArg (fun x : Euc 2 => x 0) hseq
    · exact congrArg (fun x : Euc 2 => x 1) hseq

lemma continuousOn_slabRetract4D {b ε : ℝ} (hb_lo : 63 / 128 < b) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 128) :
    ContinuousOn (slabRetract4D b ε) {z ∈ slabCollar b ε | ‖euc4SndCLM z‖ < b} := by
  let S := {z ∈ slabCollar b ε | ‖euc4SndCLM z‖ < b}
  let qMap : Euc4 → ℝ × ℝ × ℝ := fun z =>
    (‖euc4SndCLM z‖, ‖euc4FstCLM z‖, euc4FstCLM z 1 / ‖euc4FstCLM z‖)
  have hq_cont : ContinuousOn qMap S :=
    euc4SndCLM.continuous.norm.continuousOn.prodMk
      (euc4FstCLM.continuous.norm.continuousOn.prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).continuousOn.div
          euc4FstCLM.continuous.norm.continuousOn fun _ hz => by linarith [hz.1.2.1.1]))
  let cr := cupRetract (63 / 128 - ε) b (63 / 64 - ε) (63 / 64 + ε) (slabYMinus - ε) (slabYPlus + ε) ∘ qMap
  have hcr : ContinuousOn cr S :=
    (continuousOn_cupRetract (by linarith)).comp hq_cont fun _ hz => hz.2
  have hc1 : ContinuousOn (fun z => (cr z).1) S := continuous_fst.comp_continuousOn hcr
  have hc2 : ContinuousOn (fun z => (cr z).2.1) S :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hcr
  have hc3 : ContinuousOn (fun z => (cr z).2.2) S :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hcr
  have hdir : ContinuousOn (fun z => WithLp.toLp 2 ![Real.sqrt (1 - (cr z).2.2 ^ 2), (cr z).2.2]) S :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hc3.pow 2))
        · exact hc3
  have hf_cont : ContinuousOn (fun z => (cr z).2.1 •
      WithLp.toLp 2 ![Real.sqrt (1 - (cr z).2.2 ^ 2), (cr z).2.2]) S := hc2.smul hdir
  have hs_cont : ContinuousOn (fun z => ((cr z).1 / ‖euc4SndCLM z‖) • euc4SndCLM z) S :=
    (hc1.div euc4SndCLM.continuous.norm.continuousOn fun _ hz => by linarith [hz.1.2.2.2.1]).smul
      euc4SndCLM.continuous.continuousOn
  exact contDiff_euc2ProdToEuc4.continuous.comp_continuousOn (hf_cont.prodMk hs_cont)


end SlabCupRetraction

end Poincare4DModern.Core
