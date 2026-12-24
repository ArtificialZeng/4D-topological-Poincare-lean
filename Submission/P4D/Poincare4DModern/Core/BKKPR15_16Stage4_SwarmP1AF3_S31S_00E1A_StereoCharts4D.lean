import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmContractionModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00E1A: Stereographic Charts
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1A_StereoCharts4D`)

Self-contained Euclidean `z`-axis rotation `s31sRotZ`, stereographic projections from
`(+1, 0, 0)`, `(-1, 0, 0)`, and `(0, 0, -1)` (`s31sStereoPlus/Minus/South` and inverses),
reflection `s31sReflY`, and exact `C^∞` / immersion / inversion identities.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31SStereoCharts

/-- Continuous linear rotation of `Euc 3` around the `z`-axis by angle `θ`. -/
def s31sRotZ (θ : ℝ) : Euc 3 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
        Real.sin θ * p 0 + Real.cos θ * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

lemma s31sRotZ_apply (θ : ℝ) (p : Euc 3) :
    s31sRotZ θ p = WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
      Real.sin θ * p 0 + Real.cos θ * p 1, p 2] := rfl

lemma s31sRotZ_comp (θ₁ θ₂ : ℝ) (p : Euc 3) :
    s31sRotZ θ₁ (s31sRotZ θ₂ p) = s31sRotZ (θ₁ + θ₂) p := by
  ext i; fin_cases i
  · simp [s31sRotZ_apply, Real.cos_add, Real.sin_add]; ring
  · simp [s31sRotZ_apply, Real.cos_add, Real.sin_add]; ring
  · rfl

lemma s31sRotZ_zero (p : Euc 3) : s31sRotZ 0 p = p := by
  ext i; fin_cases i <;> simp [s31sRotZ_apply]

lemma s31sRotZ_inv_left (θ : ℝ) (p : Euc 3) : s31sRotZ (-θ) (s31sRotZ θ p) = p := by
  rw [s31sRotZ_comp, neg_add_cancel, s31sRotZ_zero]

lemma s31sRotZ_inv_right (θ : ℝ) (p : Euc 3) : s31sRotZ θ (s31sRotZ (-θ) p) = p := by
  rw [s31sRotZ_comp, add_neg_cancel, s31sRotZ_zero]

lemma s31sRotZ_injective (θ : ℝ) : Function.Injective (s31sRotZ θ) :=
  Function.LeftInverse.injective (s31sRotZ_inv_left θ)

lemma s31s_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

lemma s31s_euc3_norm_sq (p : Euc 3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

lemma s31sRotZ_norm (θ : ℝ) (p : Euc 3) : ‖s31sRotZ θ p‖ = ‖p‖ := by
  have hsq : ‖s31sRotZ θ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [s31s_euc3_norm_sq, s31s_euc3_norm_sq]
    simp only [s31sRotZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  nlinarith [norm_nonneg (s31sRotZ θ p), norm_nonneg p]

lemma s31sRotZ_hitPole :
    s31sRotZ (-swarmZeroAngle) swarmContractionHitPole.1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
  have hcs := Real.cos_sq_add_sin_sq swarmZeroAngle
  ext i; fin_cases i
  · simp [s31sRotZ_apply, swarmContractionHitPole, Real.cos_neg, Real.sin_neg]; linarith
  · simp [s31sRotZ_apply, swarmContractionHitPole, Real.cos_neg, Real.sin_neg]; ring
  · simp [s31sRotZ_apply, swarmContractionHitPole]

lemma s31s_contDiff_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun x => (WithLp.toLp 2 ![f₀ x, f₁ x] : Euc 2)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁

lemma s31s_contDiff_euc3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x => (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : Euc 3)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

lemma s31s_contDiffOn_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f₀ f₁ : E → ℝ} (h₀ : ContDiffOn ℝ ∞ f₀ s) (h₁ : ContDiffOn ℝ ∞ f₁ s) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 ![f₀ x, f₁ x] : Euc 2)) s := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁

lemma s31s_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using (contDiff_id : ContDiff ℝ ∞ (fun w : Euc 2 => w)).inner (𝕜 := ℝ) contDiff_id

/-- Stereographic projection from `(+1, 0, 0)` onto the `(y, z)`-plane. -/
def s31sStereoPlus (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 1 / (1 - p 0), p 2 / (1 - p 0)]

/-- Inverse stereographic projection from `(+1, 0, 0)` into `S² \ {(1, 0, 0)}`. -/
def s31sInvStereoPlus (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1), 2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1)]

/-- Stereographic projection from `(-1, 0, 0)` onto the `(y, z)`-plane (`(+1, 0, 0) ↦ 0`). -/
def s31sStereoMinus (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 1 / (1 + p 0), p 2 / (1 + p 0)]

/-- Inverse stereographic projection from `(-1, 0, 0)` into `S² \ {(-1, 0, 0)}` (`0 ↦ (+1, 0, 0)`). -/
def s31sInvStereoMinus (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![(1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1), 2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1)]

/-- Stereographic projection from the South pole `(0, 0, -1)` onto the `(x, y)`-plane. -/
def s31sStereoSouth (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]

/-- Inverse stereographic projection from the South pole `(0, 0, -1)`. -/
def s31sInvStereoSouth (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1), (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1)]

lemma contDiff_s31sInvStereoPlus : ContDiff ℝ ∞ s31sInvStereoPlus := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine s31s_contDiff_euc3
    ((s31s_contDiff_norm_sq_euc2.sub contDiff_const).div (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiff_s31sInvStereoMinus : ContDiff ℝ ∞ s31sInvStereoMinus := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine s31s_contDiff_euc3
    ((contDiff_const.sub s31s_contDiff_norm_sq_euc2).div (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiff_s31sInvStereoSouth : ContDiff ℝ ∞ s31sInvStereoSouth := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine s31s_contDiff_euc3
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.sub s31s_contDiff_norm_sq_euc2).div (s31s_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiffOn_s31sStereoPlus : ContDiffOn ℝ ∞ s31sStereoPlus {p : Euc 3 | p 0 < 1} := by
  have hden : ∀ p ∈ {p : Euc 3 | p 0 < 1}, 1 - p 0 ≠ 0 := fun p hp => by change p 0 < 1 at hp; linarith
  refine s31s_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)

lemma contDiffOn_s31sStereoMinus : ContDiffOn ℝ ∞ s31sStereoMinus {p : Euc 3 | -1 < p 0} := by
  have hden : ∀ p ∈ {p : Euc 3 | -1 < p 0}, 1 + p 0 ≠ 0 := fun p hp => by change -1 < p 0 at hp; linarith
  refine s31s_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)

lemma contDiffOn_s31sStereoSouth : ContDiffOn ℝ ∞ s31sStereoSouth {p : Euc 3 | -1 < p 2} := by
  have hden : ∀ p ∈ {p : Euc 3 | -1 < p 2}, 1 + p 2 ≠ 0 := fun p hp => by change -1 < p 2 at hp; linarith
  refine s31s_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contDiffOn) hden)

lemma s31sInvStereoPlus_norm (w : Euc 2) : ‖s31sInvStereoPlus w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := s31s_euc2_norm_sq w
  have hsq : ‖s31sInvStereoPlus w‖ ^ 2 = 1 := by
    rw [s31s_euc3_norm_sq]; simp only [s31sInvStereoPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (s31sInvStereoPlus w)]

lemma s31sInvStereoMinus_norm (w : Euc 2) : ‖s31sInvStereoMinus w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := s31s_euc2_norm_sq w
  have hsq : ‖s31sInvStereoMinus w‖ ^ 2 = 1 := by
    rw [s31s_euc3_norm_sq]; simp only [s31sInvStereoMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (s31sInvStereoMinus w)]

lemma s31sInvStereoSouth_norm (w : Euc 2) : ‖s31sInvStereoSouth w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := s31s_euc2_norm_sq w
  have hsq : ‖s31sInvStereoSouth w‖ ^ 2 = 1 := by
    rw [s31s_euc3_norm_sq]; simp only [s31sInvStereoSouth, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (s31sInvStereoSouth w)]

lemma s31sInvStereoPlus_fst_lt_one (w : Euc 2) : s31sInvStereoPlus w 0 < 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  change (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) < 1; rw [div_lt_one hden]; linarith

lemma s31sInvStereoMinus_fst_gt_neg_one (w : Euc 2) : -1 < s31sInvStereoMinus w 0 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  change -1 < (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1); rw [lt_div_iff₀ hden]; linarith

lemma s31sStereoPlus_inv (w : Euc 2) : s31sStereoPlus (s31sInvStereoPlus w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 - s31sInvStereoPlus w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 - (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change s31sInvStereoPlus w 1 / (1 - s31sInvStereoPlus w 0) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change s31sInvStereoPlus w 2 / (1 - s31sInvStereoPlus w 0) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma s31sInvStereoPlus_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp0 : p 0 < 1) :
    s31sInvStereoPlus (s31sStereoPlus p) = p := by
  have hd : 0 < 1 - p 0 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖s31sStereoPlus p‖ ^ 2 = (1 + p 0) / (1 - p 0) := by
    rw [s31s_euc2_norm_sq]; change (p 1 / (1 - p 0)) ^ 2 + (p 2 / (1 - p 0)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖s31sStereoPlus p‖ ^ 2 + 1 = 2 / (1 - p 0) := by rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change (‖s31sStereoPlus p‖ ^ 2 - 1) / (‖s31sStereoPlus p‖ ^ 2 + 1) = p 0
    rw [hden, hnsq]; field_simp [hd.ne']; ring
  · change 2 * (s31sStereoPlus p 0) / (‖s31sStereoPlus p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 - p 0)) / (2 / (1 - p 0)) = p 1; field_simp [hd.ne']
  · change 2 * (s31sStereoPlus p 1) / (‖s31sStereoPlus p‖ ^ 2 + 1) = p 2
    rw [hden]; change 2 * (p 2 / (1 - p 0)) / (2 / (1 - p 0)) = p 2; field_simp [hd.ne']

lemma s31sStereoMinus_inv (w : Euc 2) : s31sStereoMinus (s31sInvStereoMinus w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 + s31sInvStereoMinus w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 + (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change s31sInvStereoMinus w 1 / (1 + s31sInvStereoMinus w 0) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change s31sInvStereoMinus w 2 / (1 + s31sInvStereoMinus w 0) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma s31sInvStereoMinus_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp0 : -1 < p 0) :
    s31sInvStereoMinus (s31sStereoMinus p) = p := by
  have hd : 0 < 1 + p 0 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖s31sStereoMinus p‖ ^ 2 = (1 - p 0) / (1 + p 0) := by
    rw [s31s_euc2_norm_sq]; change (p 1 / (1 + p 0)) ^ 2 + (p 2 / (1 + p 0)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖s31sStereoMinus p‖ ^ 2 + 1 = 2 / (1 + p 0) := by rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change (1 - ‖s31sStereoMinus p‖ ^ 2) / (‖s31sStereoMinus p‖ ^ 2 + 1) = p 0
    rw [hden, hnsq]; field_simp [hd.ne']; ring
  · change 2 * (s31sStereoMinus p 0) / (‖s31sStereoMinus p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 + p 0)) / (2 / (1 + p 0)) = p 1; field_simp [hd.ne']
  · change 2 * (s31sStereoMinus p 1) / (‖s31sStereoMinus p‖ ^ 2 + 1) = p 2
    rw [hden]; change 2 * (p 2 / (1 + p 0)) / (2 / (1 + p 0)) = p 2; field_simp [hd.ne']

lemma s31sStereoSouth_inv (w : Euc 2) : s31sStereoSouth (s31sInvStereoSouth w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 + s31sInvStereoSouth w 2 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 + (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change s31sInvStereoSouth w 0 / (1 + s31sInvStereoSouth w 2) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change s31sInvStereoSouth w 1 / (1 + s31sInvStereoSouth w 2) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma s31sInvStereoSouth_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp2 : -1 < p 2) :
    s31sInvStereoSouth (s31sStereoSouth p) = p := by
  have hd : 0 < 1 + p 2 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖s31sStereoSouth p‖ ^ 2 = (1 - p 2) / (1 + p 2) := by
    rw [s31s_euc2_norm_sq]; change (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖s31sStereoSouth p‖ ^ 2 + 1 = 2 / (1 + p 2) := by rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change 2 * (s31sStereoSouth p 0) / (‖s31sStereoSouth p‖ ^ 2 + 1) = p 0
    rw [hden]; change 2 * (p 0 / (1 + p 2)) / (2 / (1 + p 2)) = p 0; field_simp [hd.ne']
  · change 2 * (s31sStereoSouth p 1) / (‖s31sStereoSouth p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 + p 2)) / (2 / (1 + p 2)) = p 1; field_simp [hd.ne']
  · change (1 - ‖s31sStereoSouth p‖ ^ 2) / (‖s31sStereoSouth p‖ ^ 2 + 1) = p 2
    rw [hden, hnsq]; field_simp [hd.ne']; ring

lemma s31sInvStereoPlus_injective : Function.Injective s31sInvStereoPlus :=
  Function.LeftInverse.injective s31sStereoPlus_inv

lemma s31sInvStereoMinus_injective : Function.Injective s31sInvStereoMinus :=
  Function.LeftInverse.injective s31sStereoMinus_inv

lemma s31sInvStereoSouth_injective : Function.Injective s31sInvStereoSouth :=
  Function.LeftInverse.injective s31sStereoSouth_inv

lemma s31sInvStereoPlus_fderiv_inj (w : Euc 2) : Function.Injective (fderiv ℝ s31sInvStereoPlus w) := by
  have hop : IsOpen {p : Euc 3 | p 0 < 1} := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
  have hd1 := (contDiffOn_s31sStereoPlus.contDiffAt (hop.mem_nhds (s31sInvStereoPlus_fst_lt_one w))).differentiableAt (by simp)
  have hd2 := contDiff_s31sInvStereoPlus.differentiable (by simp) w
  have hid : (s31sStereoPlus ∘ s31sInvStereoPlus) = id := funext s31sStereoPlus_inv
  have hcomp := fderiv_comp w hd1 hd2; rw [hid, fderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2; rw [h1, h2, hv]

lemma s31sInvStereoMinus_fderiv_inj (w : Euc 2) : Function.Injective (fderiv ℝ s31sInvStereoMinus w) := by
  have hop : IsOpen {p : Euc 3 | -1 < p 0} := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hd1 := (contDiffOn_s31sStereoMinus.contDiffAt (hop.mem_nhds (s31sInvStereoMinus_fst_gt_neg_one w))).differentiableAt (by simp)
  have hd2 := contDiff_s31sInvStereoMinus.differentiable (by simp) w
  have hid : (s31sStereoMinus ∘ s31sInvStereoMinus) = id := funext s31sStereoMinus_inv
  have hcomp := fderiv_comp w hd1 hd2; rw [hid, fderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2; rw [h1, h2, hv]

lemma s31sInvStereoPlus_eq_invStereoMinus {w : Euc 2} (hw : w ≠ 0) :
    s31sInvStereoPlus w = s31sInvStereoMinus ((‖w‖ ^ 2)⁻¹ • w) := by
  have hnsq : 0 < ‖w‖ ^ 2 := by positivity
  have hinv_norm : ‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 = (‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnsq.le), mul_pow]; field_simp [hnsq.ne']
  have hd1 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hd2 : 0 < (‖w‖ ^ 2)⁻¹ + 1 := by positivity
  ext i; fin_cases i
  · change (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = (1 - ‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring
  · change 2 * w 0 / (‖w‖ ^ 2 + 1) = 2 * ((‖w‖ ^ 2)⁻¹ * w 0) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring
  · change 2 * w 1 / (‖w‖ ^ 2 + 1) = 2 * ((‖w‖ ^ 2)⁻¹ * w 1) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring

/-- Optional `y`-reflection `Euc 2 →L[ℝ] Euc 2`. -/
def s31sReflY (flipY : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => if flipY then WithLp.toLp 2 ![z 0, -z 1] else z
      map_add' := fun a b => by cases flipY <;> (ext i; fin_cases i <;> simp; try ring)
      map_smul' := fun c a => by cases flipY <;> (ext i; fin_cases i <;> simp) }

lemma s31sReflY_invol (flipY : Bool) (z : Euc 2) : s31sReflY flipY (s31sReflY flipY z) = z := by
  cases flipY <;> ext i <;> fin_cases i <;> simp [s31sReflY]

lemma s31sReflY_injective (flipY : Bool) : Function.Injective (s31sReflY flipY) :=
  Function.LeftInverse.injective (s31sReflY_invol flipY)

lemma s31sReflY_norm (flipY : Bool) (z : Euc 2) : ‖s31sReflY flipY z‖ = ‖z‖ := by
  have hsq : ‖s31sReflY flipY z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [s31s_euc2_norm_sq, s31s_euc2_norm_sq]; cases flipY <;> simp [s31sReflY]
  nlinarith [norm_nonneg (s31sReflY flipY z), norm_nonneg z]

lemma s31sReflY_det (flipY : Bool) :
    LinearMap.det (s31sReflY flipY).toLinearMap = if flipY then (-1 : ℝ) else 1 := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  cases flipY <;> simp [b2, s31sReflY, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

end S31SStereoCharts

#print axioms s31sInvStereoPlus_eq_invStereoMinus
#print axioms s31sInvStereoPlus_fderiv_inj
#print axioms s31sInvStereoMinus_fderiv_inj
#print axioms s31sReflY_det

end Poincare4DModern.Core
