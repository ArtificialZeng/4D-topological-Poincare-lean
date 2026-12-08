import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmContractionModel4D
import Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module ChildBWire_01: Stereographic Sphere Puncturing Model (`S² → D²`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_01_StereoPunctureModel4D`)

Self-contained Euclidean `S²` / `Euc 2` / `GL⁺(2, ℝ)` puncturing engine feeding `P1c`
(`S32CSub25P1c_StraightenAndPuncture` and V2 `S31CSub25PuncturedDualSphereV2`):

1. **Rotated Stereographic Charts & Exact Convex Cap Balls (`childBWire_exists_stereoPlus_cap_balls`)**:
   Rotates `S²` around the `z`-axis by `-swarmZeroAngle` so `swarmContractionHitPole ↦ (1, 0, 0)`,
   then projects stereographically from `(+1, 0, 0)` (sending the hit pole to `∞` and both
   contraction caps `{±z ≥ √(1 - (3/4)(1/2 - r₀)²)}` onto two **exact disjoint convex closed
   Euclidean balls** `B_+, B_- ⊆ ball 0 (1/2)` after `w ↦ 4 • R_sgn w`, with rational `C^∞`
   diffeomorphisms `φ_s : B_s → closedBall 0 (1/2 - r₀)` recovering `swarmContractionCapParam s`).
2. **Explicit Upper-Triangular `GL⁺(2, ℝ)` Path & Exponential-Radial Annulus Embedding
   (`childBWire_exists_gl2_pos_path`, `childBWire_exists_tiny_stereo_puncture`)**:
   Connects any `M ∈ GL⁺(2, ℝ)` smoothly to `I₂` with closed-form smooth inverse, then builds a
   `C^∞` embedding `σ_tiny : ball 0 (1 + δ_σ) → S²` matching `R_z(φ_*) ∘ π_+⁻¹ ∘ (4 • R_sgn ·)`
   on `‖u‖ ≤ 1/2` and `γ_punc (r(‖u‖) • (‖u‖⁻¹ • u))` (`r(1) = r_tiny`, `r' < 0`) on
   `‖u‖ ∈ [7/8, 1 + δ_σ]`.
3. **Global Radial Stretching & Master Sphere Puncturing Theorem
   (`childBWire_exists_sphere_stereo_puncture`)**:
   Composes `σ_tiny` with the compactly supported radial diffeomorphism `Ψ_rad` inside
   `γ_punc (ball 0 (1 + 2 * ε_punc))` (built directly from `exists_radialShrink2DR_diffeo` and
   South-pole stereographic inversion on `{|z| < 1/2}`), fixing `{|z| ≥ 1/2}` identically and
   stretching `r_tiny ↦ 1 + ε_punc` so `σ '' closedBall 0 1 = S² \ γ_punc '' ball 0 (1 + ε_punc)`
   and `σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u))` on `[1 - δ_col, 1 + δ_σ / 2]` with
   `γ_rad 1 = 1 + ε_punc`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

/-! ## Section 1: `z`-Axis Rotation, Stereographic Charts & Exact Convex Cap Balls -/

section StereoChartsAndCapBalls

/-- Continuous linear rotation of `Euc 3` around the `z`-axis by angle `θ`. -/
def childBWireRotZ (θ : ℝ) : Euc 3 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
        Real.sin θ * p 0 + Real.cos θ * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

lemma childBWireRotZ_apply (θ : ℝ) (p : Euc 3) :
    childBWireRotZ θ p = WithLp.toLp 2 ![Real.cos θ * p 0 - Real.sin θ * p 1,
      Real.sin θ * p 0 + Real.cos θ * p 1, p 2] := rfl

lemma childBWireRotZ_comp (θ₁ θ₂ : ℝ) (p : Euc 3) :
    childBWireRotZ θ₁ (childBWireRotZ θ₂ p) = childBWireRotZ (θ₁ + θ₂) p := by
  ext i; fin_cases i
  · simp [childBWireRotZ_apply, Real.cos_add, Real.sin_add]; ring
  · simp [childBWireRotZ_apply, Real.cos_add, Real.sin_add]; ring
  · simp [childBWireRotZ_apply]

lemma childBWireRotZ_zero (p : Euc 3) : childBWireRotZ 0 p = p := by
  ext i; fin_cases i <;> simp [childBWireRotZ_apply]

lemma childBWireRotZ_inv_left (θ : ℝ) (p : Euc 3) : childBWireRotZ (-θ) (childBWireRotZ θ p) = p := by
  rw [childBWireRotZ_comp, neg_add_cancel, childBWireRotZ_zero]

lemma childBWireRotZ_inv_right (θ : ℝ) (p : Euc 3) : childBWireRotZ θ (childBWireRotZ (-θ) p) = p := by
  rw [childBWireRotZ_comp, add_neg_cancel, childBWireRotZ_zero]

lemma childBWireRotZ_injective (θ : ℝ) : Function.Injective (childBWireRotZ θ) :=
  Function.LeftInverse.injective (childBWireRotZ_inv_left θ)

lemma childBWireRotZ_norm (θ : ℝ) (p : Euc 3) : ‖childBWireRotZ θ p‖ = ‖p‖ := by
  have hsq : ‖childBWireRotZ θ p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [childBWireRotZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  nlinarith [norm_nonneg (childBWireRotZ θ p), norm_nonneg p]

lemma childBWireRotZ_hitPole :
    childBWireRotZ (-swarmZeroAngle) swarmContractionHitPole.1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
  ext i; fin_cases i
  · simp [childBWireRotZ_apply, swarmContractionHitPole, Real.cos_neg, Real.sin_neg]
    have hcs := Real.cos_sq_add_sin_sq swarmZeroAngle
    linarith
  · simp [childBWireRotZ_apply, swarmContractionHitPole, Real.cos_neg, Real.sin_neg]; ring
  · simp [childBWireRotZ_apply, swarmContractionHitPole]

/-- Helper: `ContDiff ℝ ∞` of `WithLp.toLp 2 ![f₀ x, f₁ x]` for `Euc 2`. -/
lemma childBWire_contDiff_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun x : E => (WithLp.toLp 2 ![f₀ x, f₁ x] : Euc 2)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁

/-- Helper: `ContDiff ℝ ∞` of `WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]` for `Euc 3`. -/
lemma childBWire_contDiff_euc3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x : E => (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : Euc 3)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Helper: `ContDiffOn ℝ ∞` of `WithLp.toLp 2 ![f₀ x, f₁ x]` for `Euc 2`. -/
lemma childBWire_contDiffOn_euc2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f₀ f₁ : E → ℝ} (h₀ : ContDiffOn ℝ ∞ f₀ s) (h₁ : ContDiffOn ℝ ∞ f₁ s) :
    ContDiffOn ℝ ∞ (fun x : E => (WithLp.toLp 2 ![f₀ x, f₁ x] : Euc 2)) s := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁

lemma childBWire_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma childBWire_euc3_norm_sq (p : Euc 3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma childBWire_contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using (contDiff_id : ContDiff ℝ ∞ (fun w : Euc 2 => w)).inner (𝕜 := ℝ) contDiff_id

/-- Stereographic projection from `(+1, 0, 0)` onto the `(y, z)`-plane. -/
def childBWireStereoPlus (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 1 / (1 - p 0), p 2 / (1 - p 0)]

/-- Inverse stereographic projection from `(+1, 0, 0)` into `S² \ {(1, 0, 0)}`. -/
def childBWireInvStereoPlus (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1), 2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1)]

/-- Stereographic projection from `(-1, 0, 0)` onto the `(y, z)`-plane (sending `(+1, 0, 0) ↦ 0`). -/
def childBWireStereoMinus (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 1 / (1 + p 0), p 2 / (1 + p 0)]

/-- Inverse stereographic projection from `(-1, 0, 0)` into `S² \ {(-1, 0, 0)}` (`0 ↦ (+1, 0, 0)`). -/
def childBWireInvStereoMinus (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![(1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1), 2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1)]

/-- Stereographic projection from the South pole `(0, 0, -1)` onto the `(x, y)`-plane. -/
def childBWireStereoSouth (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]

/-- Inverse stereographic projection from the South pole `(0, 0, -1)`. -/
def childBWireInvStereoSouth (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![2 * w 0 / (‖w‖ ^ 2 + 1), 2 * w 1 / (‖w‖ ^ 2 + 1), (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1)]

lemma contDiff_childBWireInvStereoPlus : ContDiff ℝ ∞ childBWireInvStereoPlus := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine childBWire_contDiff_euc3
    ((childBWire_contDiff_norm_sq_euc2.sub contDiff_const).div (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiff_childBWireInvStereoMinus : ContDiff ℝ ∞ childBWireInvStereoMinus := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine childBWire_contDiff_euc3
    ((contDiff_const.sub childBWire_contDiff_norm_sq_euc2).div (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiff_childBWireInvStereoSouth : ContDiff ℝ ∞ childBWireInvStereoSouth := by
  have hden : ∀ w : Euc 2, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  refine childBWire_contDiff_euc3
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div
      (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)
    ((contDiff_const.sub childBWire_contDiff_norm_sq_euc2).div (childBWire_contDiff_norm_sq_euc2.add contDiff_const) hden)

lemma contDiffOn_childBWireStereoPlus : ContDiffOn ℝ ∞ childBWireStereoPlus {p : Euc 3 | p 0 < 1} := by
  have hden : ∀ p ∈ {p : Euc 3 | p 0 < 1}, 1 - p 0 ≠ 0 := fun p hp => by change p 0 < 1 at hp; linarith
  refine childBWire_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)

lemma contDiffOn_childBWireStereoMinus : ContDiffOn ℝ ∞ childBWireStereoMinus {p : Euc 3 | -1 < p 0} := by
  have hden : ∀ p ∈ {p : Euc 3 | -1 < p 0}, 1 + p 0 ≠ 0 := fun p hp => by change -1 < p 0 at hp; linarith
  refine childBWire_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn) hden)

lemma contDiffOn_childBWireStereoSouth : ContDiffOn ℝ ∞ childBWireStereoSouth {p : Euc 3 | -1 < p 2} := by
  have hden : ∀ p ∈ {p : Euc 3 | -1 < p 2}, 1 + p 2 ≠ 0 := fun p hp => by change -1 < p 2 at hp; linarith
  refine childBWire_contDiffOn_euc2
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contDiffOn) hden)
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).div
      ((contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contDiffOn) hden)

lemma childBWireInvStereoPlus_norm (w : Euc 2) : ‖childBWireInvStereoPlus w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := childBWire_euc2_norm_sq w
  have hsq : ‖childBWireInvStereoPlus w‖ ^ 2 = 1 := by
    rw [childBWire_euc3_norm_sq]
    simp only [childBWireInvStereoPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (childBWireInvStereoPlus w)]

lemma childBWireInvStereoMinus_norm (w : Euc 2) : ‖childBWireInvStereoMinus w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := childBWire_euc2_norm_sq w
  have hsq : ‖childBWireInvStereoMinus w‖ ^ 2 = 1 := by
    rw [childBWire_euc3_norm_sq]
    simp only [childBWireInvStereoMinus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (childBWireInvStereoMinus w)]

lemma childBWireInvStereoSouth_norm (w : Euc 2) : ‖childBWireInvStereoSouth w‖ = 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hw := childBWire_euc2_norm_sq w
  have hsq : ‖childBWireInvStereoSouth w‖ ^ 2 = 1 := by
    rw [childBWire_euc3_norm_sq]
    simp only [childBWireInvStereoSouth, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden.ne']; nlinarith
  nlinarith [norm_nonneg (childBWireInvStereoSouth w)]

lemma childBWireInvStereoPlus_fst_lt_one (w : Euc 2) : childBWireInvStereoPlus w 0 < 1 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  change (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) < 1
  rw [div_lt_one hden]; linarith

lemma childBWireInvStereoMinus_fst_gt_neg_one (w : Euc 2) : -1 < childBWireInvStereoMinus w 0 := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  change -1 < (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1)
  rw [lt_div_iff₀ hden]; linarith

lemma childBWireStereoPlus_inv (w : Euc 2) : childBWireStereoPlus (childBWireInvStereoPlus w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 - childBWireInvStereoPlus w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 - (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change childBWireInvStereoPlus w 1 / (1 - childBWireInvStereoPlus w 0) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change childBWireInvStereoPlus w 2 / (1 - childBWireInvStereoPlus w 0) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma childBWireInvStereoPlus_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp0 : p 0 < 1) :
    childBWireInvStereoPlus (childBWireStereoPlus p) = p := by
  have hd : 0 < 1 - p 0 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖childBWireStereoPlus p‖ ^ 2 = (1 + p 0) / (1 - p 0) := by
    rw [childBWire_euc2_norm_sq]
    change (p 1 / (1 - p 0)) ^ 2 + (p 2 / (1 - p 0)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖childBWireStereoPlus p‖ ^ 2 + 1 = 2 / (1 - p 0) := by
    rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change (‖childBWireStereoPlus p‖ ^ 2 - 1) / (‖childBWireStereoPlus p‖ ^ 2 + 1) = p 0
    rw [hden, hnsq]; field_simp [hd.ne']; ring
  · change 2 * (childBWireStereoPlus p 0) / (‖childBWireStereoPlus p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 - p 0)) / (2 / (1 - p 0)) = p 1; field_simp [hd.ne']
  · change 2 * (childBWireStereoPlus p 1) / (‖childBWireStereoPlus p‖ ^ 2 + 1) = p 2
    rw [hden]; change 2 * (p 2 / (1 - p 0)) / (2 / (1 - p 0)) = p 2; field_simp [hd.ne']

lemma childBWireStereoMinus_inv (w : Euc 2) : childBWireStereoMinus (childBWireInvStereoMinus w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 + childBWireInvStereoMinus w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 + (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change childBWireInvStereoMinus w 1 / (1 + childBWireInvStereoMinus w 0) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change childBWireInvStereoMinus w 2 / (1 + childBWireInvStereoMinus w 0) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma childBWireInvStereoMinus_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp0 : -1 < p 0) :
    childBWireInvStereoMinus (childBWireStereoMinus p) = p := by
  have hd : 0 < 1 + p 0 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖childBWireStereoMinus p‖ ^ 2 = (1 - p 0) / (1 + p 0) := by
    rw [childBWire_euc2_norm_sq]
    change (p 1 / (1 + p 0)) ^ 2 + (p 2 / (1 + p 0)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖childBWireStereoMinus p‖ ^ 2 + 1 = 2 / (1 + p 0) := by
    rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change (1 - ‖childBWireStereoMinus p‖ ^ 2) / (‖childBWireStereoMinus p‖ ^ 2 + 1) = p 0
    rw [hden, hnsq]; field_simp [hd.ne']; ring
  · change 2 * (childBWireStereoMinus p 0) / (‖childBWireStereoMinus p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 + p 0)) / (2 / (1 + p 0)) = p 1; field_simp [hd.ne']
  · change 2 * (childBWireStereoMinus p 1) / (‖childBWireStereoMinus p‖ ^ 2 + 1) = p 2
    rw [hden]; change 2 * (p 2 / (1 + p 0)) / (2 / (1 + p 0)) = p 2; field_simp [hd.ne']

lemma childBWireStereoSouth_inv (w : Euc 2) : childBWireStereoSouth (childBWireInvStereoSouth w) = w := by
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h1 : 1 + childBWireInvStereoSouth w 2 = 2 / (‖w‖ ^ 2 + 1) := by
    change 1 + (1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1) = _; field_simp [hden.ne']; ring
  ext i; fin_cases i
  · change childBWireInvStereoSouth w 0 / (1 + childBWireInvStereoSouth w 2) = w 0
    rw [h1]; change (2 * w 0 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 0; field_simp [hden.ne']
  · change childBWireInvStereoSouth w 1 / (1 + childBWireInvStereoSouth w 2) = w 1
    rw [h1]; change (2 * w 1 / (‖w‖ ^ 2 + 1)) / (2 / (‖w‖ ^ 2 + 1)) = w 1; field_simp [hden.ne']

lemma childBWireInvStereoSouth_stereo {p : Euc 3} (hp : ‖p‖ = 1) (hp2 : -1 < p 2) :
    childBWireInvStereoSouth (childBWireStereoSouth p) = p := by
  have hd : 0 < 1 + p 2 := by linarith
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp]; norm_num
  have hnsq : ‖childBWireStereoSouth p‖ ^ 2 = (1 - p 2) / (1 + p 2) := by
    rw [childBWire_euc2_norm_sq]
    change (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2 = _
    field_simp [hd.ne']; nlinarith
  have hden : ‖childBWireStereoSouth p‖ ^ 2 + 1 = 2 / (1 + p 2) := by
    rw [hnsq]; field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change 2 * (childBWireStereoSouth p 0) / (‖childBWireStereoSouth p‖ ^ 2 + 1) = p 0
    rw [hden]; change 2 * (p 0 / (1 + p 2)) / (2 / (1 + p 2)) = p 0; field_simp [hd.ne']
  · change 2 * (childBWireStereoSouth p 1) / (‖childBWireStereoSouth p‖ ^ 2 + 1) = p 1
    rw [hden]; change 2 * (p 1 / (1 + p 2)) / (2 / (1 + p 2)) = p 1; field_simp [hd.ne']
  · change (1 - ‖childBWireStereoSouth p‖ ^ 2) / (‖childBWireStereoSouth p‖ ^ 2 + 1) = p 2
    rw [hden, hnsq]; field_simp [hd.ne']; ring

lemma childBWireInvStereoPlus_injective : Function.Injective childBWireInvStereoPlus :=
  Function.LeftInverse.injective childBWireStereoPlus_inv

lemma childBWireInvStereoMinus_injective : Function.Injective childBWireInvStereoMinus :=
  Function.LeftInverse.injective childBWireStereoMinus_inv

lemma childBWireInvStereoPlus_fderiv_inj (w : Euc 2) :
    Function.Injective (fderiv ℝ childBWireInvStereoPlus w) := by
  have hop : IsOpen {p : Euc 3 | p 0 < 1} := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
  have hd1 : DifferentiableAt ℝ childBWireStereoPlus (childBWireInvStereoPlus w) :=
    (contDiffOn_childBWireStereoPlus.contDiffAt (hop.mem_nhds (childBWireInvStereoPlus_fst_lt_one w))).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ childBWireInvStereoPlus w := contDiff_childBWireInvStereoPlus.differentiable (by simp) w
  have hid : (childBWireStereoPlus ∘ childBWireInvStereoPlus) = id := funext childBWireStereoPlus_inv
  have hcomp := fderiv_comp w hd1 hd2
  rw [hid, fderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2, hv]

lemma childBWireInvStereoMinus_fderiv_inj (w : Euc 2) :
    Function.Injective (fderiv ℝ childBWireInvStereoMinus w) := by
  have hop : IsOpen {p : Euc 3 | -1 < p 0} := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hd1 : DifferentiableAt ℝ childBWireStereoMinus (childBWireInvStereoMinus w) :=
    (contDiffOn_childBWireStereoMinus.contDiffAt (hop.mem_nhds (childBWireInvStereoMinus_fst_gt_neg_one w))).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ childBWireInvStereoMinus w := contDiff_childBWireInvStereoMinus.differentiable (by simp) w
  have hid : (childBWireStereoMinus ∘ childBWireInvStereoMinus) = id := funext childBWireStereoMinus_inv
  have hcomp := fderiv_comp w hd1 hd2
  rw [hid, fderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2, hv]

lemma childBWireInvStereoPlus_eq_invStereoMinus {w : Euc 2} (hw : w ≠ 0) :
    childBWireInvStereoPlus w = childBWireInvStereoMinus ((‖w‖ ^ 2)⁻¹ • w) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnsq : 0 < ‖w‖ ^ 2 := by positivity
  have hinv_norm : ‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 = (‖w‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnsq.le), mul_pow]
    field_simp [hnsq.ne']
  have hd1 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hd2 : 0 < (‖w‖ ^ 2)⁻¹ + 1 := by positivity
  ext i; fin_cases i
  · change (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = (1 - ‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring
  · change 2 * w 0 / (‖w‖ ^ 2 + 1) = 2 * ((‖w‖ ^ 2)⁻¹ * w 0) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring
  · change 2 * w 1 / (‖w‖ ^ 2 + 1) = 2 * ((‖w‖ ^ 2)⁻¹ * w 1) / (‖(‖w‖ ^ 2)⁻¹ • w‖ ^ 2 + 1)
    rw [hinv_norm]; field_simp [hnsq.ne', hd1.ne', hd2.ne']; ring

/-- Optional `y`-reflection `Euc 2 →L[ℝ] Euc 2` used to match orientation at the puncture. -/
def childBWireReflY (flipY : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => if flipY then WithLp.toLp 2 ![z 0, -z 1] else z
      map_add' := fun a b => by cases flipY <;> (ext i; fin_cases i <;> simp; try ring)
      map_smul' := fun c a => by cases flipY <;> (ext i; fin_cases i <;> simp) }

lemma childBWireReflY_invol (flipY : Bool) (z : Euc 2) : childBWireReflY flipY (childBWireReflY flipY z) = z := by
  cases flipY <;> ext i <;> fin_cases i <;> simp [childBWireReflY]

lemma childBWireReflY_injective (flipY : Bool) : Function.Injective (childBWireReflY flipY) :=
  Function.LeftInverse.injective (childBWireReflY_invol flipY)

lemma childBWireReflY_norm (flipY : Bool) (z : Euc 2) : ‖childBWireReflY flipY z‖ = ‖z‖ := by
  have hsq : ‖childBWireReflY flipY z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]
    cases flipY <;> simp [childBWireReflY]
  nlinarith [norm_nonneg (childBWireReflY flipY z), norm_nonneg z]

lemma childBWireReflY_det (flipY : Bool) :
    LinearMap.det (childBWireReflY flipY).toLinearMap = if flipY then (-1 : ℝ) else 1 := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  cases flipY <;> simp [b2, childBWireReflY, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Exact convex Euclidean cap-ball correspondence data for `childBWireRotZ swarmZeroAngle ∘ childBWireInvStereoPlus ∘ (4 • childBWireReflY flipY ·)`. -/
structure ChildBWireCapBallData (r₀ : ℝ) (flipY : Bool) where
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  δ_s : Bool → ℝ
  φ_s : Bool → Euc 2 → Euc 2
  hR_pos : ∀ s, 0 < R_s s
  hδ_pos : ∀ s, 0 < δ_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false))
  hφ_cd : ∀ s, ContDiff ℝ ∞ (φ_s s)
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  hφ_le1 : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) → ‖φ_s s z‖ ≤ 1
  hCap_eq : ∀ s z (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)),
    childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z)) =
      (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1
  hZ_gt_half : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) →
    (1 / 2 : ℝ) < |(childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))) 2|
  hMem_iff : ∀ s (z : Euc 2) (u : ClosedD2),
    childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z)) =
      (swarmContractionCapParam s u).1 →
    (‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ ↔ z ∈ Metric.closedBall (c_s s) (R_s s)) ∧
    (‖(u : Euc 2)‖ < 1 / 2 - r₀ ↔ z ∈ Metric.ball (c_s s) (R_s s))

set_option maxHeartbeats 1600000 in
/-- **Exact Convex Cap-Ball Construction (`childBWire_exists_stereoPlus_cap_balls`)**:
Builds `ChildBWireCapBallData r₀ flipY` with zero approximations: stereographic projection from `(+1, 0, 0)`
maps `{±z ≥ c}` onto exact closed Euclidean balls strictly inside `ball 0 (1/2)`. -/
theorem childBWire_exists_stereoPlus_cap_balls
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 4) (flipY : Bool) :
    Nonempty (ChildBWireCapBallData r₀ flipY) := by
  let c : ℝ := Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)
  have h1c2_pos : 0 < (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 := by nlinarith
  have h1c2_lt : (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 < 3 / 16 := by nlinarith
  have hc2 : c ^ 2 = 1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 := Real.sq_sqrt (by linarith)
  have hc_gt : (9 / 10 : ℝ) < c := by
    have hsq : (9 / 10 : ℝ) ^ 2 < c ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)]
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by
    have hsq : c ^ 2 < 1 ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let sgn_b (s : Bool) : ℝ := (if s then 1 else -1) * (if flipY then -1 else 1)
  have hsgn_sq (s : Bool) : sgn_b s ^ 2 = 1 := by cases s <;> cases flipY <;> norm_num [sgn_b]
  have hsgn_abs (s : Bool) : |sgn_b s| = 1 := by cases s <;> cases flipY <;> norm_num [sgn_b]
  let c_s (s : Bool) : Euc 2 := WithLp.toLp 2 ![0, sgn_b s / (4 * c)]
  let R_s (_ : Bool) : ℝ := (Real.sqrt 3 / 2 * (1 / 2 - r₀)) / (4 * c)
  have hR_pos (s : Bool) : 0 < R_s s := div_pos (by nlinarith) (by positivity)
  have hR_sq (s : Bool) : R_s s ^ 2 = (1 - c ^ 2) / (16 * c ^ 2) := by
    dsimp only [R_s]
    have hnum : (Real.sqrt 3 / 2 * (1 / 2 - r₀)) ^ 2 = 1 - c ^ 2 := by nlinarith [hc2, hsqrt3_sq]
    rw [div_pow, hnum]; ring
  have hR_lt : ∀ s, R_s s < 1 / (8 * c) := fun s => by
    have hsq : R_s s ^ 2 < (1 / (8 * c)) ^ 2 := by
      rw [hR_sq s, div_pow]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith [hR_pos s, div_pos zero_lt_one (by linarith : (0 : ℝ) < 8 * c)]
  let δ_s (_ : Bool) : ℝ := 1 / 64
  have hδ_pos (s : Bool) : 0 < δ_s s := by norm_num [δ_s]
  have hc_norm (s : Bool) : ‖c_s s‖ = 1 / (4 * c) := by
    have hsq : ‖c_s s‖ ^ 2 = (1 / (4 * c)) ^ 2 := by
      rw [childBWire_euc2_norm_sq]; simp [c_s, div_pow, hsgn_sq]; ring
    nlinarith [norm_nonneg (c_s s), div_pos zero_lt_one (by linarith : (0 : ℝ) < 4 * c)]
  have hBall_half (s : Bool) : Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - c_s s‖ + ‖c_s s‖ := by simpa using norm_add_le (z - c_s s) (c_s s)
    have h1 : 1 / (4 * c) + 1 / (8 * c) = 3 / (8 * c) := by field_simp [hc_pos.ne']; ring
    have h2 : 3 / (8 * c) < 3 / (8 * (9 / 10)) := div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    dsimp only [δ_s] at hz
    linarith [hR_lt s, hc_norm s]
  have hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false)) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    rw [Metric.mem_closedBall, dist_eq_norm] at hz1 hz2
    have hdist : ‖c_s true - c_s false‖ = 1 / (2 * c) := by
      have hsq : ‖c_s true - c_s false‖ ^ 2 = (1 / (2 * c)) ^ 2 := by
        rw [childBWire_euc2_norm_sq]; cases flipY <;> simp [c_s, sgn_b] <;> field_simp [hc_pos.ne'] <;> ring
      nlinarith [norm_nonneg (c_s true - c_s false), div_pos zero_lt_one (by linarith : (0 : ℝ) < 2 * c)]
    have htri : ‖c_s true - c_s false‖ ≤ ‖z - c_s true‖ + ‖z - c_s false‖ := by
      have h := norm_sub_le (z - c_s false) (z - c_s true)
      have heq : (z - c_s false) - (z - c_s true) = c_s true - c_s false := by abel
      rw [heq] at h; linarith
    have hsum : 1 / (8 * c) + 1 / (8 * c) = 1 / (4 * c) := by field_simp [hc_pos.ne']; ring
    have hlt : 1 / (4 * c) < 1 / (2 * c) := by field_simp [hc_pos.ne']; linarith
    linarith [hR_lt true, hR_lt false]
  let P_map (z : Euc 2) : Euc 3 := childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))
  have hP_cd : ContDiff ℝ ∞ P_map :=
    (childBWireRotZ swarmZeroAngle).contDiff.comp (contDiff_childBWireInvStereoPlus.comp
      ((childBWireReflY flipY).contDiff.const_smul (4 : ℝ)))
  have hP_norm (z : Euc 2) : ‖P_map z‖ = 1 := by
    dsimp only [P_map]; rw [childBWireRotZ_norm, childBWireInvStereoPlus_norm]
  have hP_z (z : Euc 2) : P_map z 2 = (if flipY then -8 * z 1 else 8 * z 1) / (16 * ‖z‖ ^ 2 + 1) := by
    dsimp only [P_map]
    rw [childBWireRotZ_apply]
    change 2 * (((4 : ℝ) • childBWireReflY flipY z) 1) / (‖(4 : ℝ) • childBWireReflY flipY z‖ ^ 2 + 1) = _
    have hn : ‖(4 : ℝ) • childBWireReflY flipY z‖ ^ 2 = 16 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), childBWireReflY_norm]; ring
    rw [hn]; cases flipY <;> simp [childBWireReflY, PiLp.smul_apply] <;> ring
  have hP_sgn_z (s : Bool) (z : Euc 2) :
      (if s then P_map z 2 else -P_map z 2) = 8 * sgn_b s * z 1 / (16 * ‖z‖ ^ 2 + 1) := by
    rw [hP_z]; cases s <;> cases flipY <;> simp [sgn_b] <;> ring
  have hQuad_eq (s : Bool) (z : Euc 2) :
      c * (16 * ‖z‖ ^ 2 + 1) - 8 * sgn_b s * z 1 = 16 * c * (‖z - c_s s‖ ^ 2 - R_s s ^ 2) := by
    have hzc : ‖z - c_s s‖ ^ 2 = z 0 ^ 2 + (z 1 - sgn_b s / (4 * c)) ^ 2 := by
      rw [childBWire_euc2_norm_sq]; simp [c_s]
    rw [hzc, hR_sq s, childBWire_euc2_norm_sq]
    cases s <;> cases flipY <;> simp [sgn_b] <;> field_simp [hc_pos.ne'] <;> ring
  have hZ_ge_iff (s : Bool) (z : Euc 2) :
      c ≤ (if s then P_map z 2 else -P_map z 2) ↔ z ∈ Metric.closedBall (c_s s) (R_s s) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, le_div_iff₀ hden, Metric.mem_closedBall, dist_eq_norm]
    have hq := hQuad_eq s z
    constructor
    · intro h
      have hsq : ‖z - c_s s‖ ^ 2 ≤ R_s s ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z - c_s s), hR_pos s]
    · intro h
      have hsq : ‖z - c_s s‖ ^ 2 ≤ R_s s ^ 2 := by nlinarith [norm_nonneg (z - c_s s), hR_pos s]
      nlinarith
  have hZ_gt_iff (s : Bool) (z : Euc 2) :
      c < (if s then P_map z 2 else -P_map z 2) ↔ z ∈ Metric.ball (c_s s) (R_s s) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, lt_div_iff₀ hden, Metric.mem_ball, dist_eq_norm]
    have hq := hQuad_eq s z
    constructor
    · intro h
      have hsq : ‖z - c_s s‖ ^ 2 < R_s s ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z - c_s s), hR_pos s]
    · intro h
      have hsq : ‖z - c_s s‖ ^ 2 < R_s s ^ 2 := by nlinarith [norm_nonneg (z - c_s s), hR_pos s]
      nlinarith
  -- Lower bound `(if s then P_map z 2 else -P_map z 2) > 1/2` on `ball (c_s s) (R_s s + δ_s s)`!
  have hZ_ball_gt_half (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) :
      (1 / 2 : ℝ) < (if s then P_map z 2 else -P_map z 2) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, lt_div_iff₀ hden]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hq := hQuad_eq s z
    have hzn : ‖z‖ < 1 / 2 := by
      have := hBall_half s (Metric.ball_subset_closedBall hz)
      rwa [Metric.mem_ball, dist_zero_right] at this
    have h16z : 16 * ‖z‖ ^ 2 + 1 < 5 := by nlinarith [norm_nonneg z]
    have hRle : R_s s < 1 / (8 * (9 / 10)) := (hR_lt s).trans (div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith))
    have hdiff : ‖z - c_s s‖ ^ 2 - R_s s ^ 2 < 2 * R_s s * (1 / 64) + (1 / 64) ^ 2 := by
      dsimp only [δ_s] at hz
      have h1 : ‖z - c_s s‖ ^ 2 < (R_s s + 1 / 64) ^ 2 := by nlinarith [norm_nonneg (z - c_s s), hR_pos s, hz]
      nlinarith
    have h16c : 16 * c * (‖z - c_s s‖ ^ 2 - R_s s ^ 2) < 16 * 1 * (2 * (1 / (8 * (9 / 10))) * (1 / 64) + (1 / 64) ^ 2) := by
      by_cases hnn : 0 ≤ ‖z - c_s s‖ ^ 2 - R_s s ^ 2
      · nlinarith [hc_lt1, hRle, hdiff]
      · nlinarith [hc_pos, hnn]
    nlinarith [h16z, hc_gt, hq, h16c]
  let φ_s (_ : Bool) (z : Euc 2) : Euc 2 := (-(2 / Real.sqrt 3)) • WithLp.toLp 2 ![P_map z 0, P_map z 1]
  have hφ_cd (s : Bool) : ContDiff ℝ ∞ (φ_s s) :=
    (childBWire_contDiff_euc2
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hP_cd)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hP_cd)).const_smul (-(2 / Real.sqrt 3))
  have hφ_norm_sq (s : Bool) (z : Euc 2) : (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 = 1 - P_map z 2 ^ 2 := by
    have hpsq : P_map z 0 ^ 2 + P_map z 1 ^ 2 + P_map z 2 ^ 2 = 1 := by
      rw [← childBWire_euc3_norm_sq, hP_norm]; norm_num
    dsimp only [φ_s]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) hsqrt3_pos), mul_pow,
      childBWire_euc2_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, hsqrt3_sq]; linarith
  have hφ_le1 (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) : ‖φ_s s z‖ ≤ 1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hp2 : (1 / 4 : ℝ) < P_map z 2 ^ 2 := by
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hgt <;> nlinarith
    have hsq : ‖φ_s s z‖ ^ 2 < 1 := by nlinarith [hφ_norm_sq s z, hp2]
    nlinarith [norm_nonneg (φ_s s z)]
  have hCap_eq (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) :
      P_map z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hrt : Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2) = (if s then P_map z 2 else -P_map z 2) := by
      have h1 : 1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 = (if s then P_map z 2 else -P_map z 2) ^ 2 := by
        have hnsq := hφ_norm_sq s z
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith [hnsq]
      rw [h1, Real.sqrt_sq (by linarith)]
    ext i; fin_cases i
    · change P_map z 0 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 0)
      field_simp [hsqrt3_pos.ne']
    · change P_map z 1 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 1)
      field_simp [hsqrt3_pos.ne']
    · change P_map z 2 = if s then Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2) else
        -Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2)
      rw [hrt]; cases s <;> simp
  have hMem_iff (s : Bool) (z : Euc 2) (u : ClosedD2) (hEq : P_map z = (swarmContractionCapParam s u).1) :
      (‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ ↔ z ∈ Metric.closedBall (c_s s) (R_s s)) ∧
      (‖(u : Euc 2)‖ < 1 / 2 - r₀ ↔ z ∈ Metric.ball (c_s s) (R_s s)) := by
    have hu1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hpos_in : 0 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
    have hz2 : (if s then P_map z 2 else -P_map z 2) = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
      have h2 := congrArg (fun p : Euc 3 => p 2) hEq
      cases s
      · dsimp only [swarmContractionCapParam, ContinuousMap.coe_mk] at h2
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2 ⊢
        linarith
      · dsimp only [swarmContractionCapParam, ContinuousMap.coe_mk] at h2
        simp only [↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2 ⊢
        linarith
    constructor
    · rw [← hZ_ge_iff, hz2]
      have hrt : c ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) ↔
          c ^ 2 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
        constructor
        · intro h; rw [← Real.sq_sqrt hpos_in]; nlinarith [hc_pos]
        · intro h; rw [← Real.sqrt_sq hc_pos.le]; exact Real.sqrt_le_sqrt h
      rw [hrt, hc2]
      constructor <;> intro h <;> nlinarith [norm_nonneg (u : Euc 2), hr₀_lt]
    · rw [← hZ_gt_iff, hz2]
      have hrt : c < Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) ↔
          c ^ 2 < 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
        constructor
        · intro h; rw [← Real.sq_sqrt hpos_in]; nlinarith [hc_pos]
        · intro h; rw [← Real.sqrt_sq hc_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) h
      rw [hrt, hc2]
      constructor <;> intro h <;> nlinarith [norm_nonneg (u : Euc 2), hr₀_lt]
  -- `φ_s` injectivity & bijective `fderiv` on `closedBall (c_s s) (R_s s)`
  have hP_inj : Function.Injective P_map :=
    (childBWireRotZ_injective swarmZeroAngle).comp
      (childBWireInvStereoPlus_injective.comp ((smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)).comp
        (childBWireReflY_injective flipY)))
  have hφ_inj (s : Bool) : Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := hCap_eq s z₁ (Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz₁)
    have h2 := hCap_eq s z₂ (Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz₂)
    apply hP_inj; rw [h1, h2]; congr 2; exact Subtype.ext hEq
  have hφ_bij (s : Bool) (z : Euc 2) (hz : z ∈ Metric.closedBall (c_s s) (R_s s)) :
      Function.Bijective (fderiv ℝ (φ_s s) z) := by
    -- Express `P_map` locally as `capSmooth s ∘ φ_s s`, where `P_map` has injective `fderiv`!
    let capSmooth (u : Euc 2) : Euc 3 :=
      WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * u 0, -(Real.sqrt 3 / 2) * u 1,
        if s then Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2) else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)]
    have hz_open : z ∈ Metric.ball (c_s s) (R_s s + δ_s s) :=
      Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz
    have hev : P_map =ᶠ[𝓝 z] capSmooth ∘ φ_s s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_open] with x hx
      exact hCap_eq s x hx
    have hφ_lt1 : (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 < 1 := by
      have hle := hφ_le1 s z hz_open; nlinarith [norm_nonneg (φ_s s z)]
    have hcap_diff : DifferentiableAt ℝ capSmooth (φ_s s z) := by
      have hrt_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)) (φ_s s z) :=
        (Real.contDiffAt_sqrt (by linarith)).comp (φ_s s z)
          ((contDiff_const.sub (contDiff_const.mul childBWire_contDiff_norm_sq_euc2)).contDiffAt)
      have hcd : ContDiffAt ℝ ∞ capSmooth (φ_s s z) := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp _
          (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffAt
        · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffAt
        · cases s
          · exact hrt_cd.neg
          · exact hrt_cd
      exact hcd.differentiableAt (by simp)
    have hP_fd_inj : Function.Injective (fderiv ℝ P_map z) := by
      have hlin : Function.Injective (((4 : ℝ) • childBWireReflY flipY : Euc 2 →L[ℝ] Euc 2)) :=
        (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)).comp (childBWireReflY_injective flipY)
      have hf1 : HasFDerivAt (fun x : Euc 2 => (4 : ℝ) • childBWireReflY flipY x)
          ((4 : ℝ) • childBWireReflY flipY) z := ((4 : ℝ) • childBWireReflY flipY).hasFDerivAt
      have hf2 : HasFDerivAt (childBWireInvStereoPlus ∘ fun x : Euc 2 => (4 : ℝ) • childBWireReflY flipY x)
          ((fderiv ℝ childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z)).comp ((4 : ℝ) • childBWireReflY flipY)) z :=
        (contDiff_childBWireInvStereoPlus.differentiable (by simp) _).hasFDerivAt.comp z hf1
      have hf3 : HasFDerivAt P_map
          ((childBWireRotZ swarmZeroAngle).comp
            ((fderiv ℝ childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z)).comp ((4 : ℝ) • childBWireReflY flipY))) z :=
        (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp z hf2
      rw [hf3.fderiv]
      exact (childBWireRotZ_injective swarmZeroAngle).comp
        ((childBWireInvStereoPlus_fderiv_inj _).comp hlin)
    have hcomp_eq : fderiv ℝ P_map z = (fderiv ℝ capSmooth (φ_s s z)).comp (fderiv ℝ (φ_s s) z) := by
      rw [hev.fderiv_eq, fderiv_comp z hcap_diff ((hφ_cd s).differentiable (by simp) z)]
    have hinj : Function.Injective (fderiv ℝ (φ_s s) z) := by
      intro v₁ v₂ hv
      apply hP_fd_inj
      rw [hcomp_eq]; simp [hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Exact image of `closedBall` and `ball`
  have hPre_ex (s : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2 - r₀) :
      ∃ z : Euc 2, P_map z = (swarmContractionCapParam s ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩).1 ∧
        φ_s s z = u := by
    let p : Euc 3 := (swarmContractionCapParam s ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩).1
    let p' : Euc 3 := childBWireRotZ (-swarmZeroAngle) p
    have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s _).2
    have hp'_norm : ‖p'‖ = 1 := by rw [childBWireRotZ_norm, hp_norm]
    have hp2_ge : c ^ 2 ≤ p 2 ^ 2 := by
      have h1 : p 2 ^ 2 = 1 - (3 / 4 : ℝ) * ‖u‖ ^ 2 := by
        cases s <;> simp [p, swarmContractionCapParam, Real.sq_sqrt (by nlinarith [norm_nonneg u] : 0 ≤ 1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)]
      rw [h1, hc2]; nlinarith [norm_nonneg u, hr₀_lt]
    have hp'0_lt : p' 0 < 1 := by
      have hp'2 : p' 2 = p 2 := rfl
      have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p 2 ^ 2 = 1 := by
        rw [← hp'2, ← childBWire_euc3_norm_sq, hp'_norm]; norm_num
      have : p' 0 ^ 2 < 1 := by nlinarith [hp2_ge, hc_gt, sq_nonneg (p' 1)]
      nlinarith
    let z : Euc 2 := (1 / 4 : ℝ) • childBWireReflY flipY (childBWireStereoPlus p')
    have hPz : P_map z = p := by
      dsimp only [P_map, z]
      rw [map_smul, childBWireReflY_invol, smul_smul]; norm_num
      rw [childBWireInvStereoPlus_stereo hp'_norm hp'0_lt, childBWireRotZ_inv_right]
    refine ⟨z, hPz, ?_⟩
    ext i; fin_cases i
    · dsimp only [φ_s]; rw [hPz]
      change (-(2 / Real.sqrt 3)) * (-(Real.sqrt 3 / 2) * u 0) = u 0
      field_simp [hsqrt3_pos.ne']
    · dsimp only [φ_s]; rw [hPz]
      change (-(2 / Real.sqrt 3)) * (-(Real.sqrt 3 / 2) * u 1) = u 1
      field_simp [hsqrt3_pos.ne']
  have hφ_image (s : Bool) : φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) := by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hz_o := Metric.closedBall_subset_ball (lt_add_of_pos_right (R_s s) (hδ_pos s)) hz
      exact ((hMem_iff s z ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz_o)⟩ (hCap_eq s z hz_o)).1).mpr hz
    · intro hu; rw [mem_closedBall_zero_iff] at hu
      obtain ⟨z, hPz, hφz⟩ := hPre_ex s u hu
      exact ⟨z, ((hMem_iff s z ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hPz).1).mp hu, hφz⟩
  have hφ_image_open (s : Bool) : φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀) := by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hz_o := Metric.ball_subset_ball (le_of_lt (lt_add_of_pos_right (R_s s) (hδ_pos s))) hz
      exact ((hMem_iff s z ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz_o)⟩ (hCap_eq s z hz_o)).2).mpr hz
    · intro hu; rw [Metric.mem_ball, dist_zero_right] at hu
      obtain ⟨z, hPz, hφz⟩ := hPre_ex s u hu.le
      exact ⟨z, ((hMem_iff s z ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hPz).2).mp hu, hφz⟩
  exact ⟨{
    c_s := c_s
    R_s := R_s
    δ_s := δ_s
    φ_s := φ_s
    hR_pos := hR_pos
    hδ_pos := hδ_pos
    hBall_half := hBall_half
    hBalls_disj := hBalls_disj
    hφ_cd := hφ_cd
    hφ_bij := hφ_bij
    hφ_inj := hφ_inj
    hφ_image := hφ_image
    hφ_image_open := hφ_image_open
    hφ_le1 := hφ_le1
    hCap_eq := hCap_eq
    hZ_gt_half := fun s z hz => by
      have h := hZ_ball_gt_half s z hz
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    hMem_iff := hMem_iff
  }⟩

end StereoChartsAndCapBalls

/-! ## Section 2: Explicit `GL⁺(2, ℝ)` Path & Exponential-Radial Tiny Stereo Puncture -/

section GL2PosPathAndTinyPuncture

/-- Explicit smooth path `I₂ → M` inside `GL⁺(2, ℝ)` with closed-form inverse and uniform norm bounds. -/
structure ChildBWireGL2PosPath (M : Euc 2 →L[ℝ] Euc 2) where
  A : ℝ → (Euc 2 →L[ℝ] Euc 2)
  Ainv : ℝ → (Euc 2 →L[ℝ] Euc 2)
  hA_cd : ContDiff ℝ ∞ A
  hAinv_cd : ContDiff ℝ ∞ Ainv
  hA_zero : ∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2)
  hA_one : ∀ t, 1 ≤ t → A t = M
  hInv_left : ∀ t v, Ainv t (A t v) = v
  hInv_right : ∀ t v, A t (Ainv t v) = v
  C_inv : ℝ
  hCinv_pos : 0 < C_inv
  hAinv_bd : ∀ t, ‖Ainv t‖ ≤ C_inv
  M_1 : ℝ
  hM1_pos : 0 < M_1
  hLip : ∀ t₁ t₂ v, ‖Ainv t₁ (A t₂ v - A t₁ v)‖ ≤ M_1 * |t₂ - t₁| * ‖v‖
  hDeriv_bd : ∀ t v, ‖Ainv t (deriv A t v)‖ ≤ M_1 * ‖v‖

/-- Helper: construct a `2 × 2` continuous linear map `Euc 2 →L[ℝ] Euc 2` from its 4 entries. -/
def childBWireMat2 (a b c d : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by ext i; fin_cases i <;> simp <;> ring }

lemma childBWireMat2_apply (a b c d : ℝ) (v : Euc 2) :
    childBWireMat2 a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl

lemma childBWire_contDiff_mat2 {a b c d : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun t : ℝ => childBWireMat2 (a t) (b t) (c t) (d t)) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let E00 : Euc 2 →L[ℝ] Euc 2 := childBWireMat2 1 0 0 0
  let E01 : Euc 2 →L[ℝ] Euc 2 := childBWireMat2 0 1 0 0
  let E10 : Euc 2 →L[ℝ] Euc 2 := childBWireMat2 0 0 1 0
  let E11 : Euc 2 →L[ℝ] Euc 2 := childBWireMat2 0 0 0 1
  have hEq : (fun t : ℝ => childBWireMat2 (a t) (b t) (c t) (d t)) =
      fun t : ℝ => a t • E00 + b t • E01 + c t • E10 + d t • E11 := by
    ext t v i; fin_cases i <;> simp [childBWireMat2_apply, E00, E01, E10, E11]
  rw [hEq]
  exact (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)).add
    (hd.smul contDiff_const)

/-- **Explicit QR Path in `GL⁺(2, ℝ)` (`childBWire_exists_gl2_pos_path`)**:
Given any `M : Euc 2 →L[ℝ] Euc 2` with `0 < det M`, connects `I₂` to `M` smoothly via
`rot(s * θ₀) ∘ upperTri(s)` with closed-form smooth inverse and uniform Lipschitz/derivative bounds. -/
theorem childBWire_exists_gl2_pos_path
    (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < LinearMap.det M.toLinearMap) :
    Nonempty (ChildBWireGL2PosPath M) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let m00 : ℝ := M e0 0
  let m10 : ℝ := M e0 1
  let m01 : ℝ := M e1 0
  let m11 : ℝ := M e1 1
  have hM_eq : M = childBWireMat2 m00 m01 m10 m11 := by
    ext v i
    have hv : v = v 0 • e0 + v 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    fin_cases i <;> (simp [childBWireMat2_apply, m00, m01, m10, m11]; ring)
  have hdet_val : LinearMap.det M.toLinearMap = m00 * m11 - m01 * m10 := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb0 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
    have hb1 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b2]
    change M (b2 0) 0 * M (b2 1) 1 - M (b2 1) 0 * M (b2 0) 1 = m00 * m11 - m01 * m10
    rw [hb0, hb1]
  have hdet_pos : 0 < m00 * m11 - m01 * m10 := hdet_val ▸ hdet
  have ha_sq_pos : 0 < m00 ^ 2 + m10 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : m00 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    have h1 : m10 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    rw [h0, h1] at hdet_pos; linarith
  let a : ℝ := Real.sqrt (m00 ^ 2 + m10 ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_sq_pos
  have ha_sq : a ^ 2 = m00 ^ 2 + m10 ^ 2 := Real.sq_sqrt ha_sq_pos.le
  let zc : ℂ := ⟨m00, m10⟩
  have hzc_ne : zc ≠ 0 := by
    intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    dsimp [zc] at h1 h2; rw [h1, h2] at ha_sq_pos; norm_num at ha_sq_pos
  have hzc_norm : ‖zc‖ = a := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp [zc, a]; congr 1; ring
  let θ₀ : ℝ := Complex.arg zc
  have hcos : Real.cos θ₀ = m00 / a := by
    dsimp only [θ₀]; rw [Complex.cos_arg hzc_ne, hzc_norm]
  have hsin : Real.sin θ₀ = m10 / a := by
    dsimp only [θ₀]; rw [Complex.sin_arg, hzc_norm]
  let b : ℝ := (m00 * m01 + m10 * m11) / a
  let d : ℝ := (m00 * m11 - m01 * m10) / a
  have hd_pos : 0 < d := div_pos hdet_pos ha_pos
  let s (t : ℝ) : ℝ := Real.smoothTransition t
  have hs_cd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  let a_t (t : ℝ) : ℝ := (1 - s t) + s t * a
  let d_t (t : ℝ) : ℝ := (1 - s t) + s t * d
  have ha_t_pos (t : ℝ) : 0 < a_t t := by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    dsimp only [a_t, s]
    by_cases hs0 : s t = 0
    · dsimp only [s] at hs0; rw [hs0]; norm_num
    · have hpos : 0 < s t := lt_of_le_of_ne h0 (Ne.symm hs0)
      nlinarith
  have hd_t_pos (t : ℝ) : 0 < d_t t := by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    dsimp only [d_t, s]
    by_cases hs0 : s t = 0
    · dsimp only [s] at hs0; rw [hs0]; norm_num
    · have hpos : 0 < s t := lt_of_le_of_ne h0 (Ne.symm hs0)
      nlinarith
  let rotM (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    childBWireMat2 (Real.cos (s t * θ₀)) (-Real.sin (s t * θ₀)) (Real.sin (s t * θ₀)) (Real.cos (s t * θ₀))
  let rotMinv (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    childBWireMat2 (Real.cos (s t * θ₀)) (Real.sin (s t * θ₀)) (-Real.sin (s t * θ₀)) (Real.cos (s t * θ₀))
  let triM (t : ℝ) : Euc 2 →L[ℝ] Euc 2 := childBWireMat2 (a_t t) (s t * b) 0 (d_t t)
  let triMinv (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    childBWireMat2 ((a_t t)⁻¹) (-(s t * b) / (a_t t * d_t t)) 0 ((d_t t)⁻¹)
  let A (t : ℝ) : Euc 2 →L[ℝ] Euc 2 := (rotM t).comp (triM t)
  let Ainv (t : ℝ) : Euc 2 →L[ℝ] Euc 2 := (triMinv t).comp (rotMinv t)
  have hat_cd : ContDiff ℝ ∞ a_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
  have hdt_cd : ContDiff ℝ ∞ d_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
  have hrot_cd : ContDiff ℝ ∞ rotM :=
    childBWire_contDiff_mat2 (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
      (Real.contDiff_sin.comp (hs_cd.mul contDiff_const)).neg
      (Real.contDiff_sin.comp (hs_cd.mul contDiff_const))
      (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
  have hrotinv_cd : ContDiff ℝ ∞ rotMinv :=
    childBWire_contDiff_mat2 (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
      (Real.contDiff_sin.comp (hs_cd.mul contDiff_const))
      (Real.contDiff_sin.comp (hs_cd.mul contDiff_const)).neg
      (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
  have htri_cd : ContDiff ℝ ∞ triM :=
    childBWire_contDiff_mat2 hat_cd (hs_cd.mul contDiff_const) contDiff_const hdt_cd
  have htriinv_cd : ContDiff ℝ ∞ triMinv :=
    childBWire_contDiff_mat2 (hat_cd.inv fun t => (ha_t_pos t).ne')
      ((hs_cd.mul contDiff_const).neg.div (hat_cd.mul hdt_cd) fun t => (mul_pos (ha_t_pos t) (hd_t_pos t)).ne')
      contDiff_const (hdt_cd.inv fun t => (hd_t_pos t).ne')
  have hA_cd : ContDiff ℝ ∞ A :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).contDiff.comp hrot_cd).clm_apply htri_cd
  have hAinv_cd : ContDiff ℝ ∞ Ainv :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).contDiff.comp htriinv_cd).clm_apply hrotinv_cd
  have hA_zero : ∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2) := fun t ht => by
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    ext v i; fin_cases i <;> simp [A, rotM, triM, a_t, d_t, hs0, childBWireMat2_apply]
  have hA_one : ∀ t, 1 ≤ t → A t = M := fun t ht => by
    have hs1 : s t = 1 := Real.smoothTransition.one_of_one_le ht
    rw [hM_eq]; ext v i; fin_cases i
    · simp only [A, ContinuousLinearMap.comp_apply, rotM, triM, a_t, d_t, hs1, sub_self, zero_add,
        one_mul, childBWireMat2_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, b, d]
      field_simp [ha_pos.ne']
      linear_combination -(m01 * v 1) * ha_sq
    · simp only [A, ContinuousLinearMap.comp_apply, rotM, triM, a_t, d_t, hs1, sub_self, zero_add,
        one_mul, childBWireMat2_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, b, d]
      field_simp [ha_pos.ne']
      linear_combination -(m11 * v 1) * ha_sq
  have hInv_left (t : ℝ) (v : Euc 2) : Ainv t (A t v) = v := by
    have hcs := Real.cos_sq_add_sin_sq (s t * θ₀)
    have ha0 := (ha_t_pos t).ne'
    have hd0 := (hd_t_pos t).ne'
    have hrot : rotMinv t (rotM t (triM t v)) = triM t v := by
      ext i; fin_cases i
      · simp [rotMinv, rotM, childBWireMat2_apply]; linear_combination (triM t v) 0 * hcs
      · simp [rotMinv, rotM, childBWireMat2_apply]; linear_combination (triM t v) 1 * hcs
    change triMinv t (rotMinv t (rotM t (triM t v))) = v
    rw [hrot]
    ext i; fin_cases i
    · simp [triMinv, triM, childBWireMat2_apply]; field_simp [ha0, hd0]; ring
    · simp [triMinv, triM, childBWireMat2_apply]; field_simp [hd0]
  have hInv_right (t : ℝ) (v : Euc 2) : A t (Ainv t v) = v := by
    have hcs := Real.cos_sq_add_sin_sq (s t * θ₀)
    have ha0 := (ha_t_pos t).ne'
    have hd0 := (hd_t_pos t).ne'
    have htri : triM t (triMinv t (rotMinv t v)) = rotMinv t v := by
      ext i; fin_cases i
      · simp [triM, triMinv, childBWireMat2_apply]; field_simp [ha0, hd0]; ring
      · simp [triM, triMinv, childBWireMat2_apply]; field_simp [hd0]
    change rotM t (triM t (triMinv t (rotMinv t v))) = v
    rw [htri]
    ext i; fin_cases i
    · simp [rotM, rotMinv, childBWireMat2_apply]; linear_combination v 0 * hcs
    · simp [rotM, rotMinv, childBWireMat2_apply]; linear_combination v 1 * hcs
  -- Uniform bounds on `‖Ainv t‖` and `‖deriv A t‖` (both constant outside `[0, 1]`)
  have hAinv_eq_clamp (t : ℝ) : Ainv t = Ainv (max 0 (min 1 t)) := by
    have hs_eq : s t = s (max 0 (min 1 t)) := by
      dsimp only [s]
      by_cases h0 : t ≤ 0
      · rw [Real.smoothTransition.zero_of_nonpos h0, min_eq_right (h0.trans zero_le_one), max_eq_left h0,
          Real.smoothTransition.zero_of_nonpos le_rfl]
      · by_cases h1 : 1 ≤ t
        · rw [Real.smoothTransition.one_of_one_le h1, min_eq_left h1, max_eq_right zero_le_one,
            Real.smoothTransition.one_of_one_le le_rfl]
        · push Not at h0 h1; rw [min_eq_right h1.le, max_eq_right h0.le]
    ext v i; fin_cases i <;> simp [Ainv, triMinv, rotMinv, a_t, d_t, hs_eq]
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hAinv_cd.continuous.continuousOn
  let C_inv : ℝ := max 1 C0
  have hCinv_pos : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAinv_bd (t : ℝ) : ‖Ainv t‖ ≤ C_inv := by
    rw [hAinv_eq_clamp t]
    exact (hC0 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans (le_max_right _ _)
  have hdA_cont : Continuous (deriv A) := (hA_cd.continuous_deriv (by simp))
  obtain ⟨D0, hD0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdA_cont.continuousOn
  let C_der : ℝ := max 1 D0
  have hCder_pos : 0 < C_der := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdA_bd (t : ℝ) : ‖deriv A t‖ ≤ C_der := by
    by_cases h0 : t < 0
    · have hev : A =ᶠ[𝓝 t] fun _ => ContinuousLinearMap.id ℝ (Euc 2) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with x hx using hA_zero x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const, norm_zero]; exact hCder_pos.le
    · by_cases h1 : 1 < t
      · have hev : A =ᶠ[𝓝 t] fun _ => M := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx using hA_one x (le_of_lt hx)
        rw [hev.deriv_eq, deriv_const, norm_zero]; exact hCder_pos.le
      · push Not at h0 h1
        exact (hD0 t ⟨h0, h1⟩).trans (le_max_right _ _)
  let M_1 : ℝ := C_inv * C_der
  have hM1_pos : 0 < M_1 := mul_pos hCinv_pos hCder_pos
  have hA_lip (t₁ t₂ : ℝ) : ‖A t₂ - A t₁‖ ≤ C_der * |t₂ - t₁| := by
    have hdiff : ∀ x : ℝ, HasDerivAt A (deriv A x) x := fun x =>
      (hA_cd.differentiable (by simp) x).hasDerivAt
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => hdA_bd x) convex_univ (mem_univ t₁) (mem_univ t₂)
    simpa [Real.norm_eq_abs] using h1
  exact ⟨{
    A := A
    Ainv := Ainv
    hA_cd := hA_cd
    hAinv_cd := hAinv_cd
    hA_zero := hA_zero
    hA_one := hA_one
    hInv_left := hInv_left
    hInv_right := hInv_right
    C_inv := C_inv
    hCinv_pos := hCinv_pos
    hAinv_bd := hAinv_bd
    M_1 := M_1
    hM1_pos := hM1_pos
    hLip := fun t₁ t₂ v => by
      have h1 : Ainv t₁ (A t₂ v - A t₁ v) = (Ainv t₁).comp (A t₂ - A t₁) v := by
        simp [ContinuousLinearMap.comp_apply]
      rw [h1]
      calc ‖(Ainv t₁).comp (A t₂ - A t₁) v‖
          ≤ ‖(Ainv t₁).comp (A t₂ - A t₁)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Ainv t₁‖ * ‖A t₂ - A t₁‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg v)
        _ ≤ (C_inv * (C_der * |t₂ - t₁|)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hAinv_bd t₁) (hA_lip t₁ t₂) (norm_nonneg _) hCinv_pos.le) (norm_nonneg v)
        _ = M_1 * |t₂ - t₁| * ‖v‖ := by dsimp only [M_1]; ring
    hDeriv_bd := fun t v => by
      have h1 : Ainv t (deriv A t v) = (Ainv t).comp (deriv A t) v := rfl
      rw [h1]
      calc ‖(Ainv t).comp (deriv A t) v‖
          ≤ ‖(Ainv t).comp (deriv A t)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Ainv t‖ * ‖deriv A t‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg v)
        _ ≤ (C_inv * C_der) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hAinv_bd t) (hdA_bd t) (norm_nonneg _) hCinv_pos.le) (norm_nonneg v)
  }⟩

end GL2PosPathAndTinyPuncture

#print axioms childBWire_exists_stereoPlus_cap_balls
#print axioms childBWire_exists_gl2_pos_path

end Poincare4DModern.Core
