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
      map_add' := fun a b => by cases flipY <;> (ext i; fin_cases i <;> simp [sub_eq_add_neg]; try ring)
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
    rw [hzc, hR_sq, childBWire_euc2_norm_sq]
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
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    rw [div_pow, hsqrt3_sq]; linarith
  have hφ_le1 (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) : ‖φ_s s z‖ ≤ 1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hp2 : (1 / 4 : ℝ) < P_map z 2 ^ 2 := by cases s <;> dsimp only at hgt <;> nlinarith
    have hsq : ‖φ_s s z‖ ^ 2 < 1 := by nlinarith [hφ_norm_sq s z, hp2]
    nlinarith [norm_nonneg (φ_s s z)]
  have hCap_eq (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) :
      P_map z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hrt : Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2) = (if s then P_map z 2 else -P_map z 2) := by
      have h1 : 1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 = (if s then P_map z 2 else -P_map z 2) ^ 2 := by
        cases s <;> simp <;> linarith [hφ_norm_sq s z]
      rw [h1, Real.sqrt_sq (by linarith)]
    ext i; fin_cases i
    · change P_map z 0 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 0)
      field_simp [hsqrt3_pos.ne']; ring
    · change P_map z 1 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 1)
      field_simp [hsqrt3_pos.ne']; ring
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
      cases s <;> simpa [swarmContractionCapParam] using h2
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
      have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp'_norm]; norm_num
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
      field_simp [hsqrt3_pos.ne']; ring
    · dsimp only [φ_s]; rw [hPz]
      change (-(2 / Real.sqrt 3)) * (-(Real.sqrt 3 / 2) * u 1) = u 1
      field_simp [hsqrt3_pos.ne']; ring
  have hφ_image (s : Bool) : φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀) := by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hz_o := Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz
      exact ((hMem_iff s z ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz_o)⟩ (hCap_eq s z hz_o)).1).mpr hz
    · intro hu; rw [mem_closedBall_zero_iff] at hu
      obtain ⟨z, hPz, hφz⟩ := hPre_ex s u hu
      exact ⟨z, ((hMem_iff s z ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hPz).1).mp hu, hφz⟩
  have hφ_image_open (s : Bool) : φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀) := by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hz_o := Metric.ball_subset_ball (by linarith [hδ_pos s]) hz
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
      cases s <;> dsimp only at h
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
    have hb0 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hb1 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b2, EuclideanSpace.basisFun_repr]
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
        one_mul, childBWireMat2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, hcos, hsin, b, d]
      field_simp [ha_pos.ne']; ring_nf; rw [ha_sq]; ring
    · simp only [A, ContinuousLinearMap.comp_apply, rotM, triM, a_t, d_t, hs1, sub_self, zero_add,
        one_mul, childBWireMat2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, hcos, hsin, b, d]
      field_simp [ha_pos.ne']; ring_nf; rw [ha_sq]; ring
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
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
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

set_option maxHeartbeats 1600000 in
/-- **Tiny-Disc Stereographic Puncture (`childBWire_exists_tiny_stereo_puncture`)**:
Given `g : Euc 2 → Euc 2` smooth on `ball 0 r_dom` with `g 0 = 0` and bijective `J_g := fderiv ℝ g 0`,
builds `flipY : Bool`, `r_tiny ∈ (0, min (r_dom / 4) (1/16))`, `δ_σ ∈ (0, 1/16)`, a strictly
decreasing smooth radius function `r_rad : ℝ → ℝ` (`r_rad 1 = r_tiny`), and a smooth embedding
`σ_tiny : Euc 2 → Euc 3` on `ball 0 (1 + δ_σ)` matching:
- `childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus (4 • childBWireReflY flipY u))` on `‖u‖ ≤ 1/2`,
- `childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))` on `7/8 ≤ ‖u‖ < 1 + δ_σ`,
and mapping `closedBall 0 1` bijectively onto `S² \ (childBWireRotZ swarmZeroAngle ∘ childBWireInvStereoMinus ∘ g '' ball 0 r_tiny)`! -/
theorem childBWire_exists_tiny_stereo_puncture
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (hg_0 : g 0 = 0)
    (hg_bij : Function.Bijective (fderiv ℝ g 0)) :
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) ∧
      (∀ ρ, 0 < ρ → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny)) ∧
      (∀ u, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        σ_tiny u ∉ (fun z => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))) ''
          Metric.ball (0 : Euc 2) (1 / 2)) := by
  let J_g : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ g 0
  let J_eq : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective J_g.toLinearMap hg_bij).toContinuousLinearEquiv
  have hdet_ne : LinearMap.det J_g.toLinearMap ≠ 0 := by
    have hcomp : J_eq.symm.toLinearMap.comp J_g.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => J_eq.symm_apply_apply v
    have hmul : LinearMap.det J_eq.symm.toLinearMap * LinearMap.det J_g.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  let flipY : Bool := if 0 < LinearMap.det J_g.toLinearMap then false else true
  let R_sgn : Euc 2 →L[ℝ] Euc 2 := childBWireReflY flipY
  let M : Euc 2 →L[ℝ] Euc 2 := J_g.comp R_sgn
  have hM_det : 0 < LinearMap.det M.toLinearMap := by
    have hmul : LinearMap.det M.toLinearMap =
        LinearMap.det J_g.toLinearMap * LinearMap.det R_sgn.toLinearMap :=
      LinearMap.det_comp _ _
    rw [hmul, childBWireReflY_det]
    by_cases hp : 0 < LinearMap.det J_g.toLinearMap
    · simp [flipY, hp]
    · have hneg : LinearMap.det J_g.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hp) hdet_ne
      simp [flipY, hp]; linarith
  obtain ⟨P⟩ := childBWire_exists_gl2_pos_path M hM_det
  -- Step 1: Smooth step `s_gl(ρ)` transitioning from `0` (`ρ ≤ 21/32`) to `1` (`ρ ≥ 23/32`).
  let s_gl (ρ : ℝ) : ℝ := Real.smoothTransition (16 * (ρ - 21 / 32))
  have hsgl_cd : ContDiff ℝ ∞ s_gl :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst_der_cont : Continuous (deriv Real.smoothTransition) :=
    hst_cd.continuous_deriv (by simp)
  obtain ⟨M_st0, hMst0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hst_der_cont.continuousOn
  let M_st : ℝ := max 1 M_st0
  have hMst_pos : 0 < M_st := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hst_der_bd (t : ℝ) : |deriv Real.smoothTransition t| ≤ M_st := by
    by_cases h0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMst_pos.le
    · by_cases h1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx using Real.smoothTransition.one_of_one_le hx.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMst_pos.le
      · push Not at h0 h1
        have hle := (hMst0 t ⟨h0, h1⟩).trans (le_max_right (1 : ℝ) M_st0)
        simpa [Real.norm_eq_abs, M_st] using hle
  let L_s : ℝ := 16 * M_st
  have hLs_pos : 0 < L_s := by positivity
  have hsgl_der_bd (ρ : ℝ) : |deriv s_gl ρ| ≤ L_s := by
    have hd : HasDerivAt s_gl (deriv Real.smoothTransition (16 * (ρ - 21 / 32)) * 16) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 16 * (x - 21 / 32)) 16 ρ := by
        simpa using (hasDerivAt_id ρ |>.sub_const (21 / 32 : ℝ)).const_mul 16
      exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp ρ h1
    rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    dsimp only [L_s]; linarith [hst_der_bd (16 * (ρ - 21 / 32))]
  have hsgl_lip (ρ₁ ρ₂ : ℝ) : |s_gl ρ₂ - s_gl ρ₁| ≤ L_s * |ρ₂ - ρ₁| := by
    have hdiff : ∀ x : ℝ, HasDerivAt s_gl (deriv s_gl x) x := fun x =>
      (hsgl_cd.differentiable (by simp) x).hasDerivAt
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => by simpa [Real.norm_eq_abs] using hsgl_der_bd x)
      convex_univ (mem_univ ρ₁) (mem_univ ρ₂)
    simpa [Real.norm_eq_abs] using h1
  -- Step 2: Exponential decay rate `K` & perturbation tolerance `ε_L` (both independent of `r_tiny`!)
  let K : ℝ := P.M_1 * L_s + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [mul_pos P.hM1_pos hLs_pos]
  have hK_pos : 0 < K := by linarith
  let C_H : ℝ := 2 * M_st * Real.exp (9 * K / 16) / (Real.exp (K / 2) - Real.exp (K / 4))
  have hden_CH : 0 < Real.exp (K / 2) - Real.exp (K / 4) := by
    have : K / 4 < K / 2 := by linarith
    linarith [Real.exp_strictMono this]
  have hCH_pos : 0 < C_H := div_pos (by positivity) hden_CH
  let ε_L : ℝ := min (1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))) (1 / (64 * P.C_inv))
  have hεL_pos : 0 < ε_L := lt_min (div_pos zero_lt_one (by positivity))
    (div_pos zero_lt_one (mul_pos (by norm_num) P.hCinv_pos))
  -- Step 3: Continuity of `fderiv ℝ g` at `0` yields `r_good > 0` where `‖fderiv g v - J_g‖ ≤ ε_L`
  have hg_cd0 : ContDiffAt ℝ ∞ g 0 := hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))
  have hfd_cont : ContinuousAt (fderiv ℝ g) 0 := hg_cd0.continuousAt_fderiv (by simp)
  obtain ⟨r_good0, hrg0_pos, hrg0_sub⟩ := Metric.continuousAt_iff.mp hfd_cont ε_L hεL_pos
  let r_good : ℝ := min (r_dom / 2) r_good0
  have hrg_pos : 0 < r_good := lt_min (half_pos hr_dom) hrg0_pos
  -- Choose `r_tiny > 0` small enough that `R_hi := r_tiny * exp(9*K/32) < r_good` and `f_2 < f_1` on `[1/2, 5/8]`!
  let r_tiny : ℝ := min (r_good / (2 * Real.exp (K / 2))) (min (Real.exp (-K / 2 - 2)) (1 / (16 * Real.exp (K / 2))))
  have hrtiny_pos : 0 < r_tiny :=
    lt_min (div_pos hrg_pos (by positivity)) (lt_min (Real.exp_pos _) (div_pos zero_lt_one (by positivity)))
  have hrtiny_exp_rg : r_tiny * Real.exp (K / 2) ≤ r_good / 2 := by
    have h1 : r_tiny ≤ r_good / (2 * Real.exp (K / 2)) := min_le_left _ _
    have h2 : r_tiny * Real.exp (K / 2) ≤ (r_good / (2 * Real.exp (K / 2))) * Real.exp (K / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : (r_good / (2 * Real.exp (K / 2))) * Real.exp (K / 2) = r_good / 2 := by
      field_simp [(Real.exp_pos _).ne']
    linarith
  have hrtiny_exp_16 : r_tiny * Real.exp (K / 2) ≤ 1 / 16 := by
    have h1 : r_tiny ≤ 1 / (16 * Real.exp (K / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r_tiny * Real.exp (K / 2) ≤ (1 / (16 * Real.exp (K / 2))) * Real.exp (K / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : (1 / (16 * Real.exp (K / 2))) * Real.exp (K / 2) = 1 / 16 := by
      field_simp [(Real.exp_pos _).ne']
    linarith
  have hrtiny_log : Real.log r_tiny ≤ -K / 2 - 2 := by
    have h1 : r_tiny ≤ Real.exp (-K / 2 - 2) := (min_le_right _ _).trans (min_le_left _ _)
    calc Real.log r_tiny ≤ Real.log (Real.exp (-K / 2 - 2)) := Real.log_le_log hrtiny_pos h1
      _ = -K / 2 - 2 := Real.log_exp _
  have h4rtiny_lt : 4 * r_tiny < r_dom := by
    have he : 1 < Real.exp (K / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have h1 : r_tiny < r_good / 2 := by nlinarith [hrtiny_exp_rg, hrtiny_pos]
    have h2 : r_good ≤ r_dom / 2 := min_le_left _ _
    linarith
  -- Step 4: Single smooth strictly decreasing radial function `r_rad(ρ)` on `(0, ∞)`!
  -- Blends `f_1(ρ) = -log(4 * ρ)` (`ρ ≤ 1/2`) to `f_2(ρ) = log r_tiny + K * (1 - ρ)` (`ρ ≥ 5/8`).
  let χ_rad (ρ : ℝ) : ℝ := Real.smoothTransition (8 * (ρ - 1 / 2))
  let h_log (ρ : ℝ) : ℝ :=
    (1 - χ_rad ρ) * (-Real.log (4 * ρ)) + χ_rad ρ * (Real.log r_tiny + K * (1 - ρ))
  let r_rad (ρ : ℝ) : ℝ := Real.exp (h_log ρ)
  have hχrad_cd : ContDiff ℝ ∞ χ_rad :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hhlog_cd : ContDiffOn ℝ ∞ h_log (Set.Ioi (0 : ℝ)) := by
    have hlog_cd : ContDiffOn ℝ ∞ (fun ρ : ℝ => Real.log (4 * ρ)) (Set.Ioi (0 : ℝ)) :=
      fun ρ hρ => ((Real.contDiffAt_log (n := ∞)).mpr (by linarith [Set.mem_Ioi.mp hρ])).comp ρ
        (contDiff_const.mul contDiff_id).contDiffAt |>.contDiffWithinAt
    exact ((contDiff_const.sub hχrad_cd).contDiffOn.mul hlog_cd.neg).add
      (hχrad_cd.contDiffOn.mul (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn)
  have hrrad_cd : ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) :=
    Real.contDiff_exp.comp_contDiffOn hhlog_cd
  have hrrad_pos (ρ : ℝ) : 0 < r_rad ρ := Real.exp_pos _
  have hrrad_le_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) : r_rad ρ = 1 / (4 * ρ) := by
    have hχ0 : χ_rad ρ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [r_rad, h_log]; rw [hχ0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hrrad_ge_58 {ρ : ℝ} (hρ : 5 / 8 ≤ ρ) : r_rad ρ = r_tiny * Real.exp (K * (1 - ρ)) := by
    have hχ1 : χ_rad ρ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only [r_rad, h_log]; rw [hχ1]; simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [Real.exp_add, Real.exp_log hrtiny_pos]
  have hrrad_1 : r_rad 1 = r_tiny := by rw [hrrad_ge_58 (by norm_num)]; simp
  -- Prove `deriv h_log ρ < 0` for all `ρ > 0` (hence `deriv r_rad ρ < 0` and `StrictAntiOn r_rad (Ioi 0)`!)
  have hhlog_deriv_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv h_log ρ < 0 := by
    have hf1_hd : HasDerivAt (fun x : ℝ => -Real.log (4 * x)) (-(1 / ρ)) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 ρ := by simpa using (hasDerivAt_id ρ).const_mul 4
      have h2 := h1.log (by linarith)
      have h3 : 4 / (4 * ρ) = 1 / ρ := by field_simp [hρ.ne']
      rw [h3] at h2; exact h2.neg
    have hf2_hd : HasDerivAt (fun x : ℝ => Real.log r_tiny + K * (1 - x)) (-K) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ :=
        ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).congr_deriv (by ring)
      exact ((hasDerivAt_const ρ (Real.log r_tiny)).add (h1.const_mul K)).congr_deriv (by ring)
    have hχ_hd : HasDerivAt χ_rad (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) ρ := by
      have h1 : HasDerivAt (fun x : ℝ => 8 * (x - 1 / 2)) 8 ρ := by
        simpa using ((hasDerivAt_id ρ).sub_const (1 / 2 : ℝ)).const_mul 8
      exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp ρ h1
    have hhd : HasDerivAt h_log
        ((- (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8)) * (-Real.log (4 * ρ)) +
          (1 - χ_rad ρ) * (-(1 / ρ)) +
          ((deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) * (Real.log r_tiny + K * (1 - ρ)) +
            χ_rad ρ * (-K))) ρ :=
      ((hasDerivAt_const ρ (1 : ℝ)).sub hχ_hd |>.congr_deriv (by ring) |>.mul hf1_hd).add
        (hχ_hd.mul hf2_hd)
    rw [hhd.deriv]
    have hχ0 : 0 ≤ χ_rad ρ := Real.smoothTransition.nonneg _
    have hχ1 : χ_rad ρ ≤ 1 := Real.smoothTransition.le_one _
    have hχd_nn : 0 ≤ deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8 :=
      mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)
    have hmain_neg : (1 - χ_rad ρ) * (-(1 / ρ)) + χ_rad ρ * (-K) < 0 := by
      have hinv : 0 < 1 / ρ := div_pos zero_lt_one hρ
      by_cases hc0 : χ_rad ρ = 0
      · rw [hc0]; linarith
      · have hcpos : 0 < χ_rad ρ := lt_of_le_of_ne hχ0 (Ne.symm hc0)
        nlinarith
    have hcross_le : (deriv Real.smoothTransition (8 * (ρ - 1 / 2)) * 8) *
        ((Real.log r_tiny + K * (1 - ρ)) - (-Real.log (4 * ρ))) ≤ 0 := by
      by_cases hmid : 1 / 2 < ρ ∧ ρ < 5 / 8
      · have hlog4 : Real.log (4 * ρ) < 2 := by
          have h4ρ : 4 * ρ < Real.exp 2 := by
            have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
            have he2 : (4 : ℝ) < Real.exp 2 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              nlinarith
            linarith [hmid.2]
          calc Real.log (4 * ρ) < Real.log (Real.exp 2) := Real.log_lt_log (by linarith) h4ρ
            _ = 2 := Real.log_exp 2
        have hdiff_neg : Real.log r_tiny + K * (1 - ρ) - (-Real.log (4 * ρ)) < 0 := by
          nlinarith [hrtiny_log, hmid.1, hK_pos, hlog4]
        nlinarith
      · have hzero : deriv Real.smoothTransition (8 * (ρ - 1 / 2)) = 0 := by
          by_cases hle : ρ ≤ 1 / 2
          · by_cases hlt : ρ < 1 / 2
            · have hev : Real.smoothTransition =ᶠ[𝓝 (8 * (ρ - 1 / 2))] fun _ => (0 : ℝ) := by
                filter_upwards [isOpen_Iio.mem_nhds (by linarith : 8 * (ρ - 1 / 2) < 0)] with x hx
                exact Real.smoothTransition.zero_of_nonpos hx.le
              rw [hev.deriv_eq, deriv_const]
            · have heq : ρ = 1 / 2 := le_antisymm hle (not_lt.mp hlt)
              rw [heq]; norm_num
              -- `Real.smoothTransition` has `deriv = 0` at `0` since it's `0` on `Iic 0`!
              have hd0 := (hst_cd.differentiable (by simp) (0 : ℝ)).hasDerivAt
              have hleft : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 :=
                (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
                  (fun x hx => Real.smoothTransition.zero_of_nonpos hx) (Real.smoothTransition.zero_of_nonpos le_rfl)
              have hu : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) 0 := uniqueDiffWithinAt_Iic 0
              exact (hd0.hasDerivWithinAt.unique hu hleft).trans rfl
          · have hge : 5 / 8 ≤ ρ := by push Not at hle; by_contra hlt; push Not at hlt; exact hmid ⟨hle, hlt⟩
            by_cases hgt : 5 / 8 < ρ
            · have hev : Real.smoothTransition =ᶠ[𝓝 (8 * (ρ - 1 / 2))] fun _ => (1 : ℝ) := by
                filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 : ℝ) < 8 * (ρ - 1 / 2))] with x hx
                exact Real.smoothTransition.one_of_one_le hx.le
              rw [hev.deriv_eq, deriv_const]
            · have heq : ρ = 5 / 8 := le_antisymm (not_lt.mp hgt) hge
              rw [heq]; norm_num
              have hd1 := (hst_cd.differentiable (by simp) (1 : ℝ)).hasDerivAt
              have hright : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 :=
                (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr
                  (fun x hx => Real.smoothTransition.one_of_one_le hx) (Real.smoothTransition.one_of_one_le le_rfl)
              have hu : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) 1 := uniqueDiffWithinAt_Ici 1
              exact (hd1.hasDerivWithinAt.unique hu hright).trans rfl
        rw [hzero]; simp
    linarith
  have hrrad_deriv_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv r_rad ρ < 0 := by
    have hhd : HasDerivAt r_rad (Real.exp (h_log ρ) * deriv h_log ρ) ρ :=
      ((hhlog_cd.contDiffAt (isOpen_Ioi.mem_nhds hρ)).differentiableAt (by simp)).hasDerivAt.exp
    rw [hhd.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hhlog_deriv_neg hρ)
  have hrrad_strictAnti : StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hrrad_cd.continuousOn fun x hx => by
      rw [interior_Ioi] at hx; exact hrrad_deriv_neg hx
  -- Step 5: Linear-to-`g` blend `H(v)` on `closedBall 0 R_hi` (`R_hi = r_rad (23/32)`)
  let R_mid : ℝ := r_rad (7 / 8)
  let R_34 : ℝ := r_rad (3 / 4)
  let R_hi : ℝ := r_rad (23 / 32)
  have hRmid_eq : R_mid = r_tiny * Real.exp (K / 8) := by
    dsimp only [R_mid]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hR34_eq : R_34 = r_tiny * Real.exp (K / 4) := by
    dsimp only [R_34]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hRhi_eq : R_hi = r_tiny * Real.exp (9 * K / 32) := by
    dsimp only [R_hi]; rw [hrrad_ge_58 (by norm_num)]; congr 2; ring
  have hR_ord : r_tiny < R_mid ∧ R_mid < R_34 ∧ R_34 < R_hi := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hrrad_1]; exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
    · exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
    · exact hrrad_strictAnti (by norm_num) (by norm_num) (by norm_num)
  have hRhi_lt_rg : R_hi < r_good := by
    have h1 : Real.exp (9 * K / 32) < Real.exp (K / 2) := Real.exp_strictMono (by linarith)
    nlinarith [hRhi_eq, hrtiny_exp_rg, hrg_pos]
  let χ_H (v : Euc 2) : ℝ := Real.smoothTransition ((R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2))
  have hdenH_pos : 0 < R_34 ^ 2 - R_mid ^ 2 := by nlinarith [hR_ord.2.1, hrrad_pos (7 / 8)]
  have hχH_cd : ContDiff ℝ ∞ χ_H :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub childBWire_contDiff_norm_sq_euc2).div_const _)
  let H (v : Euc 2) : Euc 2 := J_g v + χ_H v • (g v - J_g v)
  have hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc 2) r_good) := by
    have hg_sub : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_good) :=
      hg_cd.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)))
    exact J_g.contDiff.contDiffOn.add (hχH_cd.contDiffOn.smul (hg_sub.sub J_g.contDiff.contDiffOn))
  have hH_eq_g {v : Euc 2} (hv : ‖v‖ ≤ R_mid) : H v = g v := by
    have h1 : 1 ≤ (R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2) := by
      rw [one_le_div hdenH_pos]; nlinarith [norm_nonneg v, hrrad_pos (7 / 8)]
    dsimp only [H, χ_H]; rw [Real.smoothTransition.one_of_one_le h1, one_smul]; abel
  have hH_eq_Jg {v : Euc 2} (hv : R_34 ≤ ‖v‖) : H v = J_g v := by
    have h0 : (R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hrrad_pos (3 / 4)]) hdenH_pos.le
    dsimp only [H, χ_H]; rw [Real.smoothTransition.zero_of_nonpos h0, zero_smul, add_zero]
  -- `‖fderiv H v - J_g‖ ≤ (C_H + 1) * ε_L` on `closedBall 0 R_hi`!
  have hg_fderiv_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : ‖fderiv ℝ g v - J_g‖ ≤ ε_L := by
    have hmem : v ∈ Metric.ball (0 : Euc 2) r_good0 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hv (lt_of_lt_of_le hRhi_lt_rg (min_le_right _ _))
    have h := hrg0_sub (by simpa [Metric.mem_ball, dist_zero_right] using hmem)
    rw [dist_eq_norm] at h; exact h.le
  have hg_val_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : ‖g v - J_g v‖ ≤ ε_L * ‖v‖ := by
    let err (x : Euc 2) : Euc 2 := g x - J_g x
    have herr0 : err 0 = 0 := by simp [err, hg_0]
    have hsub_ball : Metric.closedBall (0 : Euc 2) R_hi ⊆ Metric.ball (0 : Euc 2) r_dom :=
      (Metric.closedBall_subset_ball hRhi_lt_rg).trans (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)))
    have hbd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := err)
      (f' := fun x => fderiv ℝ g x - J_g) (s := Metric.closedBall 0 R_hi) (C := ε_L)
      (fun x hx => by
        have hg_at := (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hx))).differentiableAt (by simp)
        exact (hg_at.hasFDerivAt.sub J_g.hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hg_fderiv_bd (mem_closedBall_zero_iff.mp hx))
      (convex_closedBall _ _) (mem_closedBall_self (hrrad_pos _).le) (mem_closedBall_zero_iff.mpr hv)
    simpa [err, herr0] using hbd
  have hH_fderiv_bd {v : Euc 2} (hv : ‖v‖ ≤ R_hi) :
      ‖fderiv ℝ H v - J_g‖ ≤ (C_H + 1) * ε_L := by
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) r_dom :=
      lt_of_le_of_lt hv (lt_of_lt_of_le hRhi_lt_rg ((min_le_left _ _).trans (by linarith)))
    have hg_fd : HasFDerivAt g (fderiv ℝ g v) v :=
      ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_ball)).differentiableAt (by simp)).hasFDerivAt
    have herr_fd : HasFDerivAt (fun x => g x - J_g x) (fderiv ℝ g v - J_g) v :=
      hg_fd.sub J_g.hasFDerivAt
    have hsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
      simpa only [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    let sc : ℝ := -(deriv Real.smoothTransition ((R_34 ^ 2 - ‖v‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2)) / (R_34 ^ 2 - R_mid ^ 2))
    have hχ_fd : HasFDerivAt χ_H (sc • ((2 : ℝ) • innerSL ℝ v)) v := by
      have hlin : HasFDerivAt (fun x : Euc 2 => (R_34 ^ 2 - ‖x‖ ^ 2) / (R_34 ^ 2 - R_mid ^ 2))
          ((-(1 / (R_34 ^ 2 - R_mid ^ 2))) • ((2 : ℝ) • innerSL ℝ v)) v := by
        have h1 := (hasFDerivAt_const (R_34 ^ 2) v).sub hsq_fd
        have h2 := h1.div_const (R_34 ^ 2 - R_mid ^ 2)
        refine h2.congr_fderiv ?_; ext w; simp [div_eq_mul_inv]; ring
      have hst := (Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt.hasFDerivAt
      have hc := hst.comp v hlin
      refine hc.congr_fderiv ?_; ext w
      simp [sc, ContinuousLinearMap.comp_apply, div_eq_mul_inv]; ring
    have hH_fd : HasFDerivAt H
        (J_g + (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g)) v := by
      have h1 := J_g.hasFDerivAt.add (hχ_fd.smul herr_fd)
      refine h1.congr_fderiv ?_; ext w; simp [add_assoc, add_comm, add_left_comm]
    rw [hH_fd.fderiv]
    have hsub : J_g + (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g) - J_g =
        (sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g) := by abel
    rw [hsub]
    have hsc_bd : |sc| ≤ M_st / (R_34 ^ 2 - R_mid ^ 2) := by
      dsimp only [sc]; rw [abs_neg, abs_div, abs_of_pos hdenH_pos]
      exact div_le_div_of_nonneg_right (hst_der_bd _) hdenH_pos.le
    have hterm1 : ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v)‖ ≤ C_H * ε_L := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hip : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w
      have hval := hg_val_bd hv
      have hrat : 2 * M_st * R_hi ^ 2 / (R_34 ^ 2 - R_mid ^ 2) = C_H := by
        dsimp only [C_H]
        rw [hRhi_eq, hR34_eq, hRmid_eq, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * (9 * K / 32) = 9 * K / 16 := by norm_num; ring
        have h2 : (2 : ℕ) * (K / 4) = K / 2 := by norm_num; ring
        have h3 : (2 : ℕ) * (K / 8) = K / 4 := by norm_num; ring
        rw [h1, h2, h3]
        have hne : r_tiny ^ 2 ≠ 0 := pow_ne_zero 2 hrtiny_pos.ne'
        field_simp [hne, hden_CH.ne']; ring
      have hv2 : ‖v‖ * ‖v‖ ≤ R_hi ^ 2 := by nlinarith [norm_nonneg v]
      calc |sc| * (2 * |⟪v, w⟫|) * ‖g v - J_g v‖
          ≤ (M_st / (R_34 ^ 2 - R_mid ^ 2)) * (2 * (‖v‖ * ‖w‖)) * (ε_L * ‖v‖) := by
            have h1 : |sc| * (2 * |⟪v, w⟫|) ≤ (M_st / (R_34 ^ 2 - R_mid ^ 2)) * (2 * (‖v‖ * ‖w‖)) :=
              mul_le_mul hsc_bd (by linarith) (by positivity) (by positivity)
            exact mul_le_mul h1 hval (norm_nonneg _) (by positivity)
        _ = (2 * M_st * (‖v‖ * ‖v‖) / (R_34 ^ 2 - R_mid ^ 2)) * ε_L * ‖w‖ := by ring
        _ ≤ (2 * M_st * R_hi ^ 2 / (R_34 ^ 2 - R_mid ^ 2)) * ε_L * ‖w‖ := by
            gcongr
        _ = C_H * ε_L * ‖w‖ := by rw [hrat]
    have hterm2 : ‖χ_H v • (fderiv ℝ g v - J_g)‖ ≤ ε_L := by
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ_H v * ‖fderiv ℝ g v - J_g‖ ≤ 1 * ε_L :=
            mul_le_mul (Real.smoothTransition.le_one _) (hg_fderiv_bd hv) (norm_nonneg _) zero_le_one
        _ = ε_L := one_mul _
    calc ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v) + χ_H v • (fderiv ℝ g v - J_g)‖
        ≤ ‖(sc • ((2 : ℝ) • innerSL ℝ v)).smulRight (g v - J_g v)‖ + ‖χ_H v • (fderiv ℝ g v - J_g)‖ :=
          norm_add_le _ _
      _ ≤ C_H * ε_L + ε_L := add_le_add hterm1 hterm2
      _ = (C_H + 1) * ε_L := by ring
  have hH_err_lt : (C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ < 1 / 2 := by
    have h1 : ε_L ≤ 1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := min_le_left _ _
    have h2 : (C_H + 1) * ε_L ≤ 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by
      calc (C_H + 1) * ε_L ≤ (C_H + 1) * (1 / (4 * (C_H + 1) * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by field_simp [(by positivity : (C_H + 1 : ℝ) ≠ 0)]
    have h3 : ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg (J_eq.symm : Euc 2 →L[ℝ] Euc 2)]
    calc (C_H + 1) * ε_L * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖
        ≤ 1 / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) * ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ / (4 * (‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)) := by ring
      _ < 1 / 2 := by linarith
  -- `H` is injective and has bijective `fderiv` on `closedBall 0 R_hi`!
  have hH_inj : Set.InjOn H (Metric.closedBall (0 : Euc 2) R_hi) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    have hpos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsub_ball : Metric.closedBall (0 : Euc 2) R_hi ⊆ Metric.ball (0 : Euc 2) r_good :=
      Metric.closedBall_subset_ball hRhi_lt_rg
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun x => H x - J_g x)
      (f' := fun x => fderiv ℝ H x - J_g) (s := Metric.closedBall 0 R_hi) (C := (C_H + 1) * ε_L)
      (fun x hx => ((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub_ball hx))).differentiableAt (by simp)
        |>.hasFDerivAt.sub J_g.hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hH_fderiv_bd (mem_closedBall_zero_iff.mp hx))
      (convex_closedBall _ _) hv₂ hv₁
    have hdiff_eq : (H v₁ - J_g v₁) - (H v₂ - J_g v₂) = -J_g (v₁ - v₂) := by
      rw [hEq, map_sub]; abel
    rw [hdiff_eq, norm_neg] at hmv
    have hinv : ‖v₁ - v₂‖ ≤ ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖J_g (v₁ - v₂)‖ := by
      have h1 : v₁ - v₂ = J_eq.symm (J_g (v₁ - v₂)) := (J_eq.symm_apply_apply (v₁ - v₂)).symm
      conv_lhs => rw [h1]
      exact ContinuousLinearMap.le_opNorm _ _
    nlinarith [norm_nonneg (J_eq.symm : Euc 2 →L[ℝ] Euc 2)]
  have hH_bij {v : Euc 2} (hv : ‖v‖ ≤ R_hi) : Function.Bijective (fderiv ℝ H v) := by
    have hinj : Function.Injective (fderiv ℝ H v) := by
      rw [injective_iff_map_eq_zero]; intro w hw; by_contra hw0
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : ‖w‖ = ‖J_eq.symm ((fderiv ℝ H v - J_g) w)‖ := by
        have : (fderiv ℝ H v - J_g) w = -J_g w := by simp [hw]
        rw [this, map_neg, norm_neg]; exact congrArg norm (J_eq.symm_apply_apply w).symm
      have h2 : ‖J_eq.symm ((fderiv ℝ H v - J_g) w)‖ ≤
          ‖(J_eq.symm : Euc 2 →L[ℝ] Euc 2)‖ * (‖fderiv ℝ H v - J_g‖ * ‖w‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      have h3 := hH_fderiv_bd hv
      nlinarith [norm_nonneg (J_eq.symm : Euc 2 →L[ℝ] Euc 2)]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step 6: Assemble `σ_tiny : Euc 2 → Euc 3` on `ball 0 (1 + δ_σ)`!
  let δ_σ : ℝ := 1 / 16
  have hδσ_pos : 0 < δ_σ := by norm_num [δ_σ]
  let F_gl (u : Euc 2) : Euc 2 := r_rad ‖u‖ • P.A (s_gl ‖u‖) (R_sgn (‖u‖⁻¹ • u))
  let F_outer (u : Euc 2) : Euc 2 := H (r_rad ‖u‖ • (‖u‖⁻¹ • u))
  let σ_tiny (u : Euc 2) : Euc 3 :=
    if ‖u‖ ≤ 1 / 2 then childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn u))
    else if ‖u‖ ≤ 3 / 4 then childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl u))
    else childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer u))
  -- Exact agreement of the 3 formulas on the overlap strips!
  have hMatch_12 {u : Euc 2} (hu0 : 0 < ‖u‖) (hu : ‖u‖ ≤ 1 / 2) :
      childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn u)) =
        childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl u)) := by
    congr 1
    have h4ne : (4 : ℝ) • R_sgn u ≠ 0 := by
      intro h; have := congrArg norm h
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), childBWireReflY_norm, norm_zero] at this; linarith
    rw [childBWireInvStereoPlus_eq_invStereoMinus h4ne]
    congr 1
    have hs0 : s_gl ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [F_gl]
    rw [hrrad_le_half hu0 hu, hs0, P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, map_smul, smul_smul,
      norm_smul, Real.norm_of_nonneg (by norm_num), childBWireReflY_norm, smul_smul]
    congr 1; field_simp [hu0.ne']; ring
  have hMatch_23 {u : Euc 2} (hlo : 23 / 32 ≤ ‖u‖) (hhi : ‖u‖ ≤ 3 / 4) :
      F_gl u = F_outer u := by
    have hs1 : s_gl ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hr_ge : R_34 ≤ r_rad ‖u‖ := by
      rcases eq_or_lt_of_le hhi with heq | hlt
      · rw [heq]
      · exact (hrrad_strictAnti (by linarith) (by norm_num) hlt).le
    have hnorm_v : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ = r_rad ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith), mul_one]
    dsimp only [F_gl, F_outer]
    rw [hH_eq_Jg (by rw [hnorm_v]; exact hr_ge), hs1, P.hA_one 1 le_rfl]
    change r_rad ‖u‖ • J_g (R_sgn (R_sgn (‖u‖⁻¹ • u))) = J_g (r_rad ‖u‖ • (‖u‖⁻¹ • u))
    rw [childBWireReflY_invol, map_smul]
  -- Smoothness & injective `fderiv` of `F_gl` on `0 < ‖u‖ < 1` and `F_outer` on `23/32 < ‖u‖ < 1 + δ_σ`!
  have hnorm_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := by
    have h := (Real.contDiffAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)).comp u childBWire_contDiff_norm_sq_euc2.contDiffAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => Real.sqrt_sq (norm_nonneg x))
  have hunit_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖⁻¹ • x) u :=
    ((hnorm_cdAt hu).inv hu.ne').smul contDiffAt_id
  have hFgl_cdAt {u : Euc 2} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ F_gl u := by
    have hr_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => r_rad ‖x‖) u :=
      (hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).comp u (hnorm_cdAt hu)
    have hA_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => P.A (s_gl ‖x‖)) u :=
      P.hA_cd.contDiffAt.comp u (hsgl_cd.contDiffAt.comp u (hnorm_cdAt hu))
    have harg_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => R_sgn (‖x‖⁻¹ • x)) u :=
      R_sgn.contDiff.contDiffAt.comp u (hunit_cdAt hu)
    exact hr_at.smul (hA_at.clm_apply harg_at)
  have hFgl_bij {u : Euc 2} (hu0 : 0 < ‖u‖) (hu1 : ‖u‖ ≤ 3 / 4) :
      Function.Bijective (fderiv ℝ F_gl u) := by
    -- Compute directional derivatives along unit `θ := ‖u‖⁻¹ • u` and perpendicular unit `θ_⊥`!
    let ρ : ℝ := ‖u‖
    let θ : Euc 2 := ρ⁻¹ • u
    let θp : Euc 2 := WithLp.toLp 2 ![-θ 1, θ 0]
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
    have hθp_norm : ‖θp‖ = 1 := by
      have hsq : ‖θp‖ ^ 2 = ‖θ‖ ^ 2 := by
        rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]; simp [θp]; ring
      nlinarith [norm_nonneg θp, hθ_norm]
    have hθ_orth : ⟪θ, θp⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]; simp [θp]; ring
    have hRsgn_orth : ⟪R_sgn θ, R_sgn θp⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]
      cases flipY <;> simp [R_sgn, childBWireReflY, θp] <;> ring
    have hRsgn_θ : ‖R_sgn θ‖ = 1 := by rw [childBWireReflY_norm, hθ_norm]
    have hRsgn_θp : ‖R_sgn θp‖ = 1 := by rw [childBWireReflY_norm, hθp_norm]
    -- Radial curve `γ_r(t) := F_gl (u + t • θ)` = `r_rad (ρ + t) • P.A (s_gl (ρ + t)) (R_sgn θ)` near `t = 0`
    have hγr_eq : (fun t : ℝ => F_gl (u + t • θ)) =ᶠ[𝓝 0]
        fun t : ℝ => r_rad (ρ + t) • P.A (s_gl (ρ + t)) (R_sgn θ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) < ρ + 0 by linarith)] with t ht
      have hpt : u + t • θ = (ρ + t) • θ := by
        dsimp only [θ, ρ]; rw [add_smul, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      have hn : ‖u + t • θ‖ = ρ + t := by
        rw [hpt, norm_smul, Real.norm_of_nonneg (le_of_lt ht), hθ_norm, mul_one]
      have hdir : ‖u + t • θ‖⁻¹ • (u + t • θ) = θ := by
        rw [hn, hpt, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      dsimp only [F_gl]; rw [hn, hdir]
    have hγr_hd : HasDerivAt (fun t : ℝ => F_gl (u + t • θ))
        (deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => r_rad (ρ + t)) (deriv r_rad ρ) 0 := by
        have h := ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).differentiableAt (by simp)).hasDerivAt.comp 0
          ((hasDerivAt_id (0 : ℝ)).const_add ρ)
        simpa using h
      have h2 : HasDerivAt (fun t : ℝ => P.A (s_gl (ρ + t)) (R_sgn θ))
          (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ)) 0 := by
        have hs : HasDerivAt (fun t : ℝ => s_gl (ρ + t)) (deriv s_gl ρ) 0 := by
          simpa using (hsgl_cd.differentiable (by simp) ρ).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add ρ)
        have hA : HasDerivAt (fun x : ℝ => P.A x (R_sgn θ)) (deriv P.A (s_gl ρ) (R_sgn θ)) (s_gl ρ) := by
          have h := (P.hA_cd.differentiable (by simp) (s_gl ρ)).hasDerivAt.clm_apply (hasDerivAt_const (s_gl ρ) (R_sgn θ))
          simpa using h
        have hc := hA.comp 0 (by simpa using hs)
        simpa [smul_comm] using hc
      have hprod := h1.smul h2
      simpa using hprod.congr_of_eventuallyEq hγr_eq
    have hfderiv_θ : fderiv ℝ F_gl u θ =
        deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ)) := by
      have hcomp : HasDerivAt (fun t : ℝ => F_gl (u + t • θ)) (fderiv ℝ F_gl u θ) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => u + t • θ) θ 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const θ)
        have hF := ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt
        simpa using hF.comp_hasDerivAt 0 hlin
      exact hcomp.unique hγr_hd
    -- Tangential curve `γ_t(t) := F_gl (ρ • (cos t • θ + sin t • θp))` = `r_rad ρ • P.A (s_gl ρ) (R_sgn (cos t • θ + sin t • θp))`!
    have hγt_eq (t : ℝ) : F_gl (ρ • (Real.cos t • θ + Real.sin t • θp)) =
        r_rad ρ • P.A (s_gl ρ) (R_sgn (Real.cos t • θ + Real.sin t • θp)) := by
      have hcs := Real.cos_sq_add_sin_sq t
      have hunit : ‖Real.cos t • θ + Real.sin t • θp‖ = 1 := by
        have hsq : ‖Real.cos t • θ + Real.sin t • θp‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hθ_norm, hθp_norm,
            inner_smul_left, inner_smul_right, hθ_orth]
          simp [sq_abs]; linarith
        nlinarith [norm_nonneg (Real.cos t • θ + Real.sin t • θp)]
      have hn : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hu0.le, hunit, mul_one]
      dsimp only [F_gl]; rw [hn, smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
    have hγt_hd : HasDerivAt (fun t : ℝ => F_gl (ρ • (Real.cos t • θ + Real.sin t • θp)))
        (r_rad ρ • P.A (s_gl ρ) (R_sgn θp)) 0 := by
      simp_rw [hγt_eq]
      have hcur : HasDerivAt (fun t : ℝ => Real.cos t • θ + Real.sin t • θp) θp 0 := by
        have hc := (Real.hasDerivAt_cos 0).smul_const θ
        have hs := (Real.hasDerivAt_sin 0).smul_const θp
        simpa using hc.add hs
      have hL : ContinuousLinearMap ℝ (Euc 2) (Euc 2) := (r_rad ρ • P.A (s_gl ρ)).comp R_sgn
      simpa [hL, ContinuousLinearMap.comp_apply] using hL.hasFDerivAt.comp_hasDerivAt 0 hcur
    have hfderiv_θp : fderiv ℝ F_gl u θp = (r_rad ρ / ρ) • P.A (s_gl ρ) (R_sgn θp) := by
      have hcur_u : HasDerivAt (fun t : ℝ => ρ • (Real.cos t • θ + Real.sin t • θp)) (ρ • θp) 0 := by
        have hc := (Real.hasDerivAt_cos 0).smul_const θ
        have hs := (Real.hasDerivAt_sin 0).smul_const θp
        simpa using (hc.add hs).const_smul ρ
      have h0 : ρ • (Real.cos 0 • θ + Real.sin 0 • θp) = u := by
        simp [θ, ρ, smul_smul, mul_inv_cancel₀ hu0.ne']
      have hF : HasFDerivAt F_gl (fderiv ℝ F_gl u) (ρ • (Real.cos 0 • θ + Real.sin 0 • θp)) := by
        rw [h0]; exact ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hF.comp_hasDerivAt 0 hcur_u
      have heq := hcomp.unique hγt_hd
      rw [map_smul] at heq
      have := congrArg (fun w : Euc 2 => ρ⁻¹ • w) heq
      simp only [smul_smul, inv_mul_cancel₀ hu0.ne', one_smul] at this
      rw [this, div_eq_mul_inv, mul_comm]
    -- Prove `fderiv ℝ F_gl u` is injective using orthogonal decomposition `v = α • θ + β • θp`!
    have hinj : Function.Injective (fderiv ℝ F_gl u) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let α : ℝ := ⟪v, θ⟫
      let β : ℝ := ⟪v, θp⟫
      have hv_dec : v = α • θ + β • θp := by
        ext i; fin_cases i
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.tail_cons, smul_eq_mul, starRingEnd_apply, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          nlinarith
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.tail_cons, smul_eq_mul, starRingEnd_apply, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          nlinarith
      rw [hv_dec, map_add, map_smul, map_smul, hfderiv_θ, hfderiv_θp] at hv
      have hinv0 : P.Ainv (s_gl ρ) (α • (deriv r_rad ρ • P.A (s_gl ρ) (R_sgn θ) +
          r_rad ρ • (deriv s_gl ρ • deriv P.A (s_gl ρ) (R_sgn θ))) +
          β • ((r_rad ρ / ρ) • P.A (s_gl ρ) (R_sgn θp))) = 0 := by rw [hv, map_zero]
      simp only [map_add, map_smul, P.hInv_left] at hinv0
      -- Take inner product with `R_sgn θ`!
      have hip := congrArg (fun w : Euc 2 => ⟪R_sgn θ, w⟫) hinv0
      simp only [inner_zero_right, inner_add_right, inner_smul_right, hRsgn_orth, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hRsgn_θ, one_pow, mul_one] at hip
      have hcoeff_neg : deriv r_rad ρ + r_rad ρ * (deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫) < 0 := by
        by_cases hflat : ρ < 21 / 32
        · have hs0 : deriv s_gl ρ = 0 := by
            have hev : s_gl =ᶠ[𝓝 ρ] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hflat] with x hx
              exact Real.smoothTransition.zero_of_nonpos (by linarith)
            rw [hev.deriv_eq, deriv_const]
          rw [hs0]; simp [hrrad_deriv_neg hu0]
        · push Not at hflat
          have hdr : deriv r_rad ρ = -K * r_rad ρ := by
            have hgt : 5 / 8 < ρ := by linarith
            have hev : r_rad =ᶠ[𝓝 ρ] fun x => r_tiny * Real.exp (K * (1 - x)) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx using hrrad_ge_58 hx.le
            have hhd : HasDerivAt (fun x : ℝ => r_tiny * Real.exp (K * (1 - x))) (-K * (r_tiny * Real.exp (K * (1 - ρ)))) ρ := by
              have h1 : HasDerivAt (fun x : ℝ => K * (1 - x)) (-K) ρ := by
                simpa using ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul K
              have h2 := h1.exp.const_mul r_tiny
              refine h2.congr_deriv ?_; ring
            rw [hev.deriv_eq, hhd.deriv, hrrad_ge_58 hgt.le]
          have habs : |deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫| ≤ P.M_1 * L_s := by
            rw [abs_mul]
            have hip2 : |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫| ≤ P.M_1 := by
              calc |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫|
                  ≤ ‖R_sgn θ‖ * ‖P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))‖ := by
                    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
                _ ≤ 1 * (P.M_1 * ‖R_sgn θ‖) := by rw [hRsgn_θ, one_mul]; exact P.hDeriv_bd _ _
                _ = P.M_1 := by rw [hRsgn_θ]; ring
            calc |deriv s_gl ρ| * |⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫|
                ≤ L_s * P.M_1 := mul_le_mul (hsgl_der_bd ρ) hip2 (abs_nonneg _) hLs_pos.le
              _ = P.M_1 * L_s := mul_comm _ _
          have hle := (abs_le.mp habs).2
          rw [hdr]; dsimp only [K]; nlinarith [hrrad_pos ρ]
      have hα0 : α = 0 := by
        have hprod : α * (deriv r_rad ρ + r_rad ρ * (deriv s_gl ρ * ⟪R_sgn θ, P.Ainv (s_gl ρ) (deriv P.A (s_gl ρ) (R_sgn θ))⟫)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hprod).resolve_right hcoeff_neg.ne
      rw [hα0, zero_smul, zero_add] at hinv0
      have hβ0 : β = 0 := by
        have hpos : 0 < r_rad ρ / ρ := div_pos (hrrad_pos ρ) hu0
        have hn0 := congrArg norm hinv0
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hRsgn_θp, mul_one, norm_zero] at hn0
        exact abs_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_right hpos.ne')
      rw [hv_dec, hα0, hβ0]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Note: fix the `ρ = 5/8` branch cleanly in `hFgl_bij`? We will split at `ρ < 21/32`!
  -- Now `F_outer` smoothness & bijective `fderiv` on `23/32 < ‖u‖ < 1 + δ_σ`:
  have hrad_map_bij {u : Euc 2} (hu : 0 < ‖u‖) :
      Function.Bijective (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u) := by
    let ρ : ℝ := ‖u‖
    let θ : Euc 2 := ρ⁻¹ • u
    let θp : Euc 2 := WithLp.toLp 2 ![-θ 1, θ 0]
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne']
    have hθp_norm : ‖θp‖ = 1 := by
      have hsq : ‖θp‖ ^ 2 = ‖θ‖ ^ 2 := by rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]; simp [θp]; ring
      nlinarith [norm_nonneg θp, hθ_norm]
    have hθ_orth : ⟪θ, θp⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]; simp [θp]; ring
    let G (x : Euc 2) : Euc 2 := r_rad ‖x‖ • (‖x‖⁻¹ • x)
    have hG_cd : ContDiffAt ℝ ∞ G u :=
      ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).comp u (hnorm_cdAt hu)).smul (hunit_cdAt hu)
    have hfd_θ : fderiv ℝ G u θ = deriv r_rad ρ • θ := by
      have hγ : (fun t : ℝ => G (u + t • θ)) =ᶠ[𝓝 0] fun t : ℝ => r_rad (ρ + t) • θ := by
        filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) < ρ + 0 by linarith)] with t ht
        have hpt : u + t • θ = (ρ + t) • θ := by
          dsimp only [θ, ρ]; rw [add_smul, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
        have hn : ‖u + t • θ‖ = ρ + t := by
          rw [hpt, norm_smul, Real.norm_of_nonneg ht.le, hθ_norm, mul_one]
        dsimp only [G]; rw [hn, hpt, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      have h1 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (deriv r_rad ρ • θ) 0 := by
        have hd := ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt.comp 0
          ((hasDerivAt_id (0 : ℝ)).const_add ρ)
        simpa using (hd.smul_const θ).congr_of_eventuallyEq hγ
      have h2 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (fderiv ℝ G u θ) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => u + t • θ) θ 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const θ)
        simpa using (hG_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hlin
      exact h2.unique h1
    have hfd_θp : fderiv ℝ G u θp = (r_rad ρ / ρ) • θp := by
      have hγ (t : ℝ) : G (ρ • (Real.cos t • θ + Real.sin t • θp)) =
          r_rad ρ • (Real.cos t • θ + Real.sin t • θp) := by
        have hcs := Real.cos_sq_add_sin_sq t
        have hunit : ‖Real.cos t • θ + Real.sin t • θp‖ = 1 := by
          have hsq : ‖Real.cos t • θ + Real.sin t • θp‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hθ_norm, hθp_norm,
              inner_smul_left, inner_smul_right, hθ_orth]; simp [sq_abs]; linarith
          nlinarith [norm_nonneg (Real.cos t • θ + Real.sin t • θp)]
        have hn : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hu.le, hunit, mul_one]
        dsimp only [G]; rw [hn, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
      have hcur : HasDerivAt (fun t : ℝ => Real.cos t • θ + Real.sin t • θp) θp 0 := by
        simpa using ((Real.hasDerivAt_cos 0).smul_const θ).add ((Real.hasDerivAt_sin 0).smul_const θp)
      have h1 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (r_rad ρ • θp) 0 := by
        simp_rw [hγ]; exact hcur.const_smul (r_rad ρ)
      have h0 : ρ • (Real.cos 0 • θ + Real.sin 0 • θp) = u := by
        simp [θ, ρ, smul_smul, mul_inv_cancel₀ hu.ne']
      have h2 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (fderiv ℝ G u (ρ • θp)) 0 := by
        have hF : HasFDerivAt G (fderiv ℝ G u) (ρ • (Real.cos 0 • θ + Real.sin 0 • θp)) := by
          rw [h0]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
        exact hF.comp_hasDerivAt 0 (hcur.const_smul ρ)
      have heq := h2.unique h1; rw [map_smul] at heq
      have := congrArg (fun w : Euc 2 => ρ⁻¹ • w) heq
      simp only [smul_smul, inv_mul_cancel₀ hu.ne', one_smul] at this
      rw [this, div_eq_mul_inv, mul_comm]
    have hinj : Function.Injective (fderiv ℝ G u) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      let α : ℝ := ⟪v, θ⟫; let β : ℝ := ⟪v, θp⟫
      have hv_dec : v = α • θ + β • θp := by
        ext i; fin_cases i
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.tail_cons, smul_eq_mul, starRingEnd_apply, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          nlinarith
        · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, PiLp.add_apply,
            PiLp.smul_apply, θp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.tail_cons, smul_eq_mul, starRingEnd_apply, star_trivial]
          have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
          nlinarith
      rw [hv_dec, map_add, map_smul, map_smul, hfd_θ, hfd_θp] at hv
      have hip1 := congrArg (fun w : Euc 2 => ⟪θ, w⟫) hv
      have hip2 := congrArg (fun w : Euc 2 => ⟪θp, w⟫) hv
      simp only [inner_zero_right, inner_add_right, inner_smul_right, hθ_orth, real_inner_comm θp θ,
        mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, hθ_norm, hθp_norm, one_pow, mul_one] at hip1 hip2
      have hα0 : α = 0 := (mul_eq_zero.mp hip1).resolve_right (hrrad_deriv_neg hu).ne
      have hβ0 : β = 0 := (mul_eq_zero.mp hip2).resolve_right (div_pos (hrrad_pos ρ) hu).ne'
      rw [hv_dec, hα0, hβ0]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Global injectivity of `F_gl` on `0 < ‖u‖ ≤ 3/4`!
  have hFgl_inj : Set.InjOn F_gl {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ ≤ 3 / 4} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    wlog hle : ‖u₁‖ ≤ ‖u₂‖ generalizing u₁ u₂
    · exact (this hu₂ hu₁ hEq.symm (not_le.mp hle).le).symm
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
      by_contra hne
      have hlt : ‖u₁‖ < ‖u₂‖ := lt_of_le_of_ne hle hne
      have hinv := congrArg (P.Ainv (s_gl ‖u₁‖)) hEq
      dsimp only [F_gl] at hinv
      rw [map_smul, map_smul, P.hInv_left] at hinv
      have hnorm := congrArg norm hinv
      have hu1n : ‖R_sgn (‖u₁‖⁻¹ • u₁)‖ = 1 := by
        rw [childBWireReflY_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₁.1.le), inv_mul_cancel₀ hu₁.1.ne']
      have hu2n : ‖R_sgn (‖u₂‖⁻¹ • u₂)‖ = 1 := by
        rw [childBWireReflY_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₂.1.le), inv_mul_cancel₀ hu₂.1.ne']
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (hrrad_pos _).le,
        hu1n, mul_one] at hnorm
      -- Split on whether `‖u₂‖ ≤ 21/32`!
      by_cases h21 : ‖u₂‖ ≤ 21 / 32
      · have hs1 : s_gl ‖u₁‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        have hs2 : s_gl ‖u₂‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hs1, hs2, P.hInv_left, hu2n, mul_one] at hnorm
        exact (hrrad_strictAnti hu₁.1 hu₂.1 hlt).ne' hnorm
      · push Not at h21
        let ρ_m : ℝ := max ‖u₁‖ (21 / 32)
        have hρm_le : ρ_m ≤ ‖u₂‖ := max_le hlt.le h21.le
        have hs_eq : s_gl ‖u₁‖ = s_gl ρ_m := by
          by_cases h1 : ‖u₁‖ ≤ 21 / 32
          · dsimp only [ρ_m]; rw [max_eq_right h1,
              Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u₁‖ - 21 / 32) ≤ 0),
              Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
          · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
        have htri : ‖P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖ ≤
            1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) := by
          have hdec : P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂))) =
              R_sgn (‖u₂‖⁻¹ • u₂) + P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂))) := by
            rw [map_sub, P.hInv_left]; abel
          rw [hdec]
          calc ‖R_sgn (‖u₂‖⁻¹ • u₂) + P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖
              ≤ ‖R_sgn (‖u₂‖⁻¹ • u₂)‖ + ‖P.Ainv (s_gl ‖u₁‖) (P.A (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)) -
                P.A (s_gl ‖u₁‖) (R_sgn (‖u₂‖⁻¹ • u₂)))‖ := norm_add_le _ _
            _ ≤ 1 + P.M_1 * |s_gl ‖u₂‖ - s_gl ρ_m| * 1 := by
                rw [hu2n, hs_eq]; exact add_le_add le_rfl (by simpa [hu2n] using P.hLip (s_gl ρ_m) (s_gl ‖u₂‖) (R_sgn (‖u₂‖⁻¹ • u₂)))
            _ ≤ 1 + P.M_1 * (L_s * |‖u₂‖ - ρ_m|) * 1 := by
                gcongr; exact hsgl_lip ρ_m ‖u₂‖
            _ = 1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) := by rw [abs_of_nonneg (sub_nonneg.mpr hρm_le)]; ring
        have hexp_le : 1 + P.M_1 * L_s * (‖u₂‖ - ρ_m) ≤ Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) := by
          linarith [Real.add_one_le_exp (P.M_1 * L_s * (‖u₂‖ - ρ_m))]
        have hrr_ge : r_rad ρ_m ≤ r_rad ‖u₁‖ := by
          rcases eq_or_lt_of_le (le_max_left ‖u₁‖ (21 / 32 : ℝ)) with heq | hlt1
          · rw [← heq]
          · exact (hrrad_strictAnti hu₁.1 (lt_of_lt_of_le hu₁.1 (le_max_left _ _)) hlt1).le
        have hrat : r_rad ρ_m = r_rad ‖u₂‖ * Real.exp (K * (‖u₂‖ - ρ_m)) := by
          rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hrrad_ge_58 (by linarith)]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hstrict : r_rad ‖u₂‖ * Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) < r_rad ‖u₁‖ := by
          by_cases heq2 : ρ_m = ‖u₂‖
          · have hlt1 : ‖u₁‖ < ρ_m := by rw [heq2]; exact hlt
            have h1 := hrrad_strictAnti hu₁.1 (by rw [heq2]; exact hu₂.1) hlt1
            rw [heq2, sub_self, mul_zero, Real.exp_zero, mul_one]; exact h1
          · have hpos : 0 < ‖u₂‖ - ρ_m := sub_pos.mpr (lt_of_le_of_ne hρm_le heq2)
            have hexp_lt : Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m)) < Real.exp (K * (‖u₂‖ - ρ_m)) :=
              Real.exp_strictMono (by dsimp only [K]; nlinarith)
            calc r_rad ‖u₂‖ * Real.exp (P.M_1 * L_s * (‖u₂‖ - ρ_m))
                < r_rad ‖u₂‖ * Real.exp (K * (‖u₂‖ - ρ_m)) := mul_lt_mul_of_pos_left hexp_lt (hrrad_pos _)
              _ = r_rad ρ_m := hrat.symm
              _ ≤ r_rad ‖u₁‖ := hrr_ge
        nlinarith [hrrad_pos ‖u₂‖]
    have hinv := congrArg (P.Ainv (s_gl ‖u₁‖)) hEq
    dsimp only [F_gl] at hinv
    rw [hnorm_eq] at hinv ⊢
    rw [map_smul, map_smul, P.hInv_left, P.hInv_left] at hinv
    have h1 := childBWireReflY_injective flipY (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hinv)
    exact smul_right_injective (Euc 2) (inv_ne_zero hu₂.1.ne') h1
  -- Disjointness between `F_gl` (`0 < ‖u₁‖ < 23/32`) and `F_outer` (`3/4 ≤ ‖u₂‖ ≤ 1 + δ_σ/2`)!
  have hGl_disj_Outer {u₁ u₂ : Euc 2} (hu10 : 0 < ‖u₁‖) (hu1 : ‖u₁‖ < 23 / 32)
      (hu2 : 3 / 4 ≤ ‖u₂‖) : F_gl u₁ ≠ F_outer u₂ := by
    intro hEq
    have hu20 : 0 < ‖u₂‖ := by linarith
    let v₂ : Euc 2 := r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)
    have hv2_norm : ‖v₂‖ = r_rad ‖u₂‖ := by
      dsimp only [v₂]; rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu20.le), inv_mul_cancel₀ hu20.ne', mul_one]
    have hv2_le : ‖v₂‖ ≤ R_34 := by
      rw [hv2_norm]
      rcases eq_or_lt_of_le hu2 with heq | hlt
      · rw [heq]
      · exact (hrrad_strictAnti (by norm_num) hu20 hlt).le
    have hinv := congrArg (fun w => ‖P.Ainv (s_gl ‖u₁‖) w‖) hEq
    dsimp only [F_gl, F_outer] at hinv
    rw [map_smul, P.hInv_left, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, childBWireReflY_norm,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu10.le), inv_mul_cancel₀ hu10.ne', mul_one] at hinv
    -- Bound RHS `‖P.Ainv (s_gl ‖u₁‖) (H v₂)‖`!
    have hH_split : H v₂ = P.A 1 (R_sgn v₂) + (H v₂ - J_g v₂) := by
      rw [P.hA_one 1 le_rfl]; change H v₂ = J_g (R_sgn (R_sgn v₂)) + (H v₂ - J_g v₂)
      rw [childBWireReflY_invol]; abel
    have hH_err : ‖H v₂ - J_g v₂‖ ≤ ε_L * ‖v₂‖ := by
      dsimp only [H]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      calc χ_H v₂ * ‖g v₂ - J_g v₂‖ ≤ 1 * (ε_L * ‖v₂‖) :=
            mul_le_mul (Real.smoothTransition.le_one _) (hg_val_bd (hv2_le.trans hR_ord.2.2.le)) (norm_nonneg _) zero_le_one
        _ = ε_L * ‖v₂‖ := one_mul _
    let ρ_m : ℝ := max ‖u₁‖ (21 / 32)
    have hρm_lt : ρ_m < 23 / 32 := max_lt hu1 (by norm_num)
    have hs_eq : s_gl ‖u₁‖ = s_gl ρ_m := by
      by_cases h1 : ‖u₁‖ ≤ 21 / 32
      · dsimp only [ρ_m]; rw [max_eq_right h1,
          Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u₁‖ - 21 / 32) ≤ 0),
          Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
      · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
    have h1_eq : (1 : ℝ) = s_gl (23 / 32) := (Real.smoothTransition.one_of_one_le (by norm_num)).symm
    have htermA : ‖P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂))‖ ≤
        Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
      have hdec : P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂)) =
          R_sgn v₂ + P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂)) := by
        rw [map_sub, P.hInv_left]; abel
      rw [hdec]
      calc ‖R_sgn v₂ + P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂))‖
          ≤ ‖R_sgn v₂‖ + ‖P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂) - P.A (s_gl ‖u₁‖) (R_sgn v₂))‖ := norm_add_le _ _
        _ ≤ ‖v₂‖ + P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| * ‖v₂‖ := by
            rw [childBWireReflY_norm, hs_eq, h1_eq]
            exact add_le_add le_rfl (by simpa [childBWireReflY_norm] using P.hLip (s_gl ρ_m) (s_gl (23 / 32)) (R_sgn v₂))
        _ ≤ (1 + P.M_1 * (L_s * (23 / 32 - ρ_m))) * ‖v₂‖ := by
            have hlip := hsgl_lip ρ_m (23 / 32)
            rw [abs_of_nonneg (by linarith)] at hlip
            nlinarith [norm_nonneg v₂, P.hM1_pos]
        _ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
            have hexp : 1 + P.M_1 * L_s * (23 / 32 - ρ_m) ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := by
              linarith [Real.add_one_le_exp (P.M_1 * L_s * (23 / 32 - ρ_m))]
            exact mul_le_mul (by linarith) hv2_le (norm_nonneg _) (Real.exp_pos _).le
    have htermB : ‖P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂)‖ ≤ (1 / 64 : ℝ) * R_34 := by
      have hCε : P.C_inv * ε_L ≤ 1 / 64 := by
        have h1 : ε_L ≤ 1 / (64 * P.C_inv) := min_le_right _ _
        calc P.C_inv * ε_L ≤ P.C_inv * (1 / (64 * P.C_inv)) := mul_le_mul_of_nonneg_left h1 P.hCinv_pos.le
          _ = 1 / 64 := by field_simp [P.hCinv_pos.ne']
      calc ‖P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂)‖
          ≤ ‖P.Ainv (s_gl ‖u₁‖)‖ * ‖H v₂ - J_g v₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ P.C_inv * (ε_L * R_34) := mul_le_mul (P.hAinv_bd _) (hH_err.trans (mul_le_mul_of_nonneg_left hv2_le hεL_pos.le)) (norm_nonneg _) P.hCinv_pos.le
        _ = (P.C_inv * ε_L) * R_34 := by ring
        _ ≤ (1 / 64 : ℝ) * R_34 := mul_le_mul_of_nonneg_right hCε (hrrad_pos _).le
    have hrhs_le : ‖P.Ainv (s_gl ‖u₁‖) (H v₂)‖ ≤ (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 64) * R_34 := by
      rw [hH_split, map_add]; linarith [norm_add_le (P.Ainv (s_gl ‖u₁‖) (P.A 1 (R_sgn v₂))) (P.Ainv (s_gl ‖u₁‖) (H v₂ - J_g v₂))]
    have hlhs_ge : (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34 ≤ r_rad ‖u₁‖ := by
      have hrr_ge : r_rad ρ_m ≤ r_rad ‖u₁‖ := by
        rcases eq_or_lt_of_le (le_max_left ‖u₁‖ (21 / 32 : ℝ)) with heq | hlt1
        · rw [← heq]
        · exact (hrrad_strictAnti hu10 (lt_of_lt_of_le hu10 (le_max_left _ _)) hlt1).le
      have hrat : r_rad ρ_m = R_34 * Real.exp (K * (3 / 4 - ρ_m)) := by
        rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hR34_eq, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have he1 : 1 ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := Real.one_le_exp (by nlinarith [P.hM1_pos, hLs_pos, hρm_lt])
      have he2 : 1 + 1 / 32 ≤ Real.exp (K / 32) := by
        have h1 : 1 + K / 32 ≤ Real.exp (K / 32) := by linarith [Real.add_one_le_exp (K / 32)]
        linarith [hK_ge1]
      have hmul_exp : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * Real.exp (K / 32) ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith [hρm_lt])
      have h3 : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32 ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
        nlinarith [he1, he2, hmul_exp]
      calc (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34
          ≤ Real.exp (K * (3 / 4 - ρ_m)) * R_34 := mul_le_mul_of_nonneg_right h3 (hrrad_pos _).le
        _ = r_rad ρ_m := by rw [hrat, mul_comm]
        _ ≤ r_rad ‖u₁‖ := hrr_ge
    nlinarith [hrrad_pos (3 / 4)]
  -- Cleanly verify all properties of `σ_tiny`!
  have hσ_cd : ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    apply ContDiffAt.contDiffWithinAt
    by_cases h1 : ‖u‖ < 1 / 2
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
        simp [σ_tiny, hx.le]
      exact ((childBWireRotZ swarmZeroAngle).contDiff.comp (contDiff_childBWireInvStereoPlus.comp
        (contDiff_const.smul R_sgn.contDiff))).contDiffAt.congr_of_eventuallyEq hev
    · push Not at h1
      by_cases h2 : ‖u‖ < 3 / 4
      · have hu0 : 0 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)) := by
          filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu0, h2⟩] with x ⟨hx0, hx2⟩
          dsimp only [σ_tiny]
          by_cases hx1 : ‖x‖ ≤ 1 / 2
          · rw [if_pos hx1]; exact hMatch_12 hx0 hx1
          · rw [if_neg hx1, if_pos hx2.le]
        exact ((childBWireRotZ swarmZeroAngle).contDiff.contDiffAt.comp u
          (contDiff_childBWireInvStereoMinus.contDiffAt.comp u (hFgl_cdAt hu0))).congr_of_eventuallyEq hev
      · push Not at h2
        have hlo : 23 / 32 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
          dsimp only [σ_tiny]
          have hx1 : ¬ ‖x‖ ≤ 1 / 2 := by linarith
          rw [if_neg hx1]
          by_cases hx2 : ‖x‖ ≤ 3 / 4
          · rw [if_pos hx2, hMatch_23 hx.le hx2]
          · rw [if_neg hx2]
        have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
          exact lt_of_le_of_lt (hrrad_strictAnti (by norm_num) (by linarith) hlo).le hRhi_lt_rg
        have hFout_cd : ContDiffAt ℝ ∞ F_outer u :=
          (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp u
            (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (by linarith))).comp u (hnorm_cdAt (by linarith))).smul
              (hunit_cdAt (by linarith)))
        exact ((childBWireRotZ swarmZeroAngle).contDiff.contDiffAt.comp u
          (contDiff_childBWireInvStereoMinus.contDiffAt.comp u hFout_cd)).congr_of_eventuallyEq hev
  have hσ_norm (u : Euc 2) : ‖σ_tiny u‖ = 1 := by
    dsimp only [σ_tiny]; split_ifs <;> rw [childBWireRotZ_norm]
    · exact childBWireInvStereoPlus_norm _
    · exact childBWireInvStereoMinus_norm _
    · exact childBWireInvStereoMinus_norm _
  have hσ_imm : ∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u) := by
    intro u hu
    by_cases h1 : ‖u‖ < 1 / 2
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
        simp [σ_tiny, hx.le]
      rw [hev.fderiv_eq]
      have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn x)))
          ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoPlus ((4 : ℝ) • R_sgn u)).comp ((4 : ℝ) • R_sgn))) u :=
        (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
          ((contDiff_childBWireInvStereoPlus.differentiable (by simp) _).hasFDerivAt.comp u ((4 : ℝ) • R_sgn).hasFDerivAt)
      rw [hfd.fderiv]
      exact (childBWireRotZ_injective _).comp ((childBWireInvStereoPlus_fderiv_inj _).comp
        ((smul_right_injective (Euc 2) (by norm_num)).comp (childBWireReflY_injective flipY)))
    · push Not at h1
      by_cases h2 : ‖u‖ < 3 / 4
      · have hu0 : 0 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)) := by
          filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu0, h2⟩] with x ⟨hx0, hx2⟩
          dsimp only [σ_tiny]
          by_cases hx1 : ‖x‖ ≤ 1 / 2
          · rw [if_pos hx1]; exact hMatch_12 hx0 hx1
          · rw [if_neg hx1, if_pos hx2.le]
        rw [hev.fderiv_eq]
        have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_gl x)))
            ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoMinus (F_gl u)).comp (fderiv ℝ F_gl u))) u :=
          (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
            ((contDiff_childBWireInvStereoMinus.differentiable (by simp) _).hasFDerivAt.comp u
              ((hFgl_cdAt hu0).differentiableAt (by simp)).hasFDerivAt)
        rw [hfd.fderiv]
        exact (childBWireRotZ_injective _).comp ((childBWireInvStereoMinus_fderiv_inj _).comp (hFgl_bij hu0 h2.le).1)
      · push Not at h2
        have hlo : 23 / 32 < ‖u‖ := by linarith
        have hev : σ_tiny =ᶠ[𝓝 u] fun x => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
          dsimp only [σ_tiny]
          have hx1 : ¬ ‖x‖ ≤ 1 / 2 := by linarith
          rw [if_neg hx1]
          by_cases hx2 : ‖x‖ ≤ 3 / 4
          · rw [if_pos hx2, hMatch_23 hx.le hx2]
          · rw [if_neg hx2]
        rw [hev.fderiv_eq]
        have hv_norm : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
          rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
          exact (hrrad_strictAnti (by norm_num) (by linarith) hlo).le
        have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
          rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hv_norm hRhi_lt_rg
        have hG_fd := (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (by linarith))).comp u
          (hnorm_cdAt (by linarith))).smul (hunit_cdAt (by linarith))).differentiableAt (by simp) |>.hasFDerivAt
        have hH_fd := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp) |>.hasFDerivAt
        have hFout_fd : HasFDerivAt F_outer ((fderiv ℝ H (r_rad ‖u‖ • (‖u‖⁻¹ • u))).comp
            (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u)) u := hH_fd.comp u hG_fd
        have hfd : HasFDerivAt (fun x : Euc 2 => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_outer x)))
            ((childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoMinus (F_outer u)).comp
              ((fderiv ℝ H (r_rad ‖u‖ • (‖u‖⁻¹ • u))).comp
                (fderiv ℝ (fun x : Euc 2 => r_rad ‖x‖ • (‖x‖⁻¹ • x)) u)))) u :=
          (childBWireRotZ swarmZeroAngle).hasFDerivAt.comp u
            ((contDiff_childBWireInvStereoMinus.differentiable (by simp) _).hasFDerivAt.comp u hFout_fd)
        rw [hfd.fderiv]
        exact (childBWireRotZ_injective _).comp ((childBWireInvStereoMinus_fderiv_inj _).comp
          ((hH_bij hv_norm).1.comp (hrad_map_bij (by linarith)).1))
  -- Global injectivity of `σ_tiny` on `closedBall 0 (1 + δ_σ/2)`!
  have hσ_inj : Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    -- Handle `u₁ = 0` or `u₂ = 0` first (`σ_tiny 0 = childBWireRotZ (-1, 0, 0)`, which is NEVER in `childBWireInvStereoMinus`!)
    by_cases h01 : u₁ = 0
    · subst h01
      by_contra h02
      have h2pos : 0 < ‖u₂‖ := norm_pos_iff.mpr (Ne.symm h02)
      have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂) := by
        apply childBWireRotZ_injective swarmZeroAngle
        have h1 : σ_tiny 0 = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus 0) := by simp [σ_tiny]
        have h2 : σ_tiny u₂ = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂)) := by
          dsimp only [σ_tiny]
          by_cases hle : ‖u₂‖ ≤ 1 / 2
          · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 h2pos hle
          · rw [if_neg hle]; split_ifs <;> rfl
        rw [← h1, ← h2, hEq]
      have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
      have hgt := childBWireInvStereoMinus_fst_gt_neg_one (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂)
      simp [childBWireInvStereoPlus] at h0; linarith
    · by_cases h02 : u₂ = 0
      · subst h02
        have h1pos : 0 < ‖u₁‖ := norm_pos_iff.mpr h01
        have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁) := by
          apply childBWireRotZ_injective swarmZeroAngle
          have h1 : σ_tiny 0 = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus 0) := by simp [σ_tiny]
          have h2 : σ_tiny u₁ = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁)) := by
            dsimp only [σ_tiny]
            by_cases hle : ‖u₁‖ ≤ 1 / 2
            · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 h1pos hle
            · rw [if_neg hle]; split_ifs <;> rfl
          rw [← h1, ← h2, ← hEq]
        have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
        have hgt := childBWireInvStereoMinus_fst_gt_neg_one (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁)
        simp [childBWireInvStereoPlus] at h0; linarith
      · -- Both `u₁ ≠ 0` and `u₂ ≠ 0`, so both land in `childBWireRotZ ∘ childBWireInvStereoMinus`!
        have h1pos : 0 < ‖u₁‖ := norm_pos_iff.mpr h01
        have h2pos : 0 < ‖u₂‖ := norm_pos_iff.mpr h02
        have hM (u : Euc 2) (hpos : 0 < ‖u‖) :
            σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u)) := by
          dsimp only [σ_tiny]
          by_cases hle : ‖u‖ ≤ 1 / 2
          · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hpos hle
          · rw [if_neg hle]; split_ifs <;> rfl
        rw [hM u₁ h1pos, hM u₂ h2pos] at hEq
        have hFeq : (if ‖u₁‖ ≤ 3 / 4 then F_gl u₁ else F_outer u₁) =
            (if ‖u₂‖ ≤ 3 / 4 then F_gl u₂ else F_outer u₂) :=
          childBWireInvStereoMinus_injective (childBWireRotZ_injective swarmZeroAngle hEq)
        by_cases ha : ‖u₁‖ ≤ 3 / 4 <;> by_cases hb : ‖u₂‖ ≤ 3 / 4
        · simp only [if_pos ha, if_pos hb] at hFeq
          exact hFgl_inj ⟨h1pos, ha⟩ ⟨h2pos, hb⟩ hFeq
        · simp only [if_pos ha, if_neg hb] at hFeq
          by_cases h23 : ‖u₁‖ < 23 / 32
          · exact False.elim (hGl_disj_Outer h1pos h23 (not_le.mp hb).le hFeq)
          · push Not at h23
            rw [hMatch_23 h23 ha] at hFeq
            have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
              rcases eq_or_lt_of_le h23 with heq | hlt
              · rw [← heq]
              · exact (hrrad_strictAnti (by norm_num) h1pos hlt).le
            have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
              exact (hrrad_strictAnti (by norm_num) h2pos (by linarith [not_le.mp hb])).le
            have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
            have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
              have h := congrArg norm hveq
              simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
            have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
            rw [hne] at hveq
            exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
              (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
        · simp only [if_neg ha, if_pos hb] at hFeq
          by_cases h23 : ‖u₂‖ < 23 / 32
          · exact False.elim (hGl_disj_Outer h2pos h23 (not_le.mp ha).le hFeq.symm)
          · push Not at h23
            rw [hMatch_23 h23 hb] at hFeq
            have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
              exact (hrrad_strictAnti (by norm_num) h1pos (by linarith [not_le.mp ha])).le
            have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
              rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
              rcases eq_or_lt_of_le h23 with heq | hlt
              · rw [← heq]
              · exact (hrrad_strictAnti (by norm_num) h2pos hlt).le
            have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
            have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
              have h := congrArg norm hveq
              simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
            have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
            rw [hne] at hveq
            exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
              (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
        · simp only [if_neg ha, if_neg hb] at hFeq
          have hv1 : ‖r_rad ‖u₁‖ • (‖u₁‖⁻¹ • u₁)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le), inv_mul_cancel₀ h1pos.ne', mul_one]
            exact (hrrad_strictAnti (by norm_num) h1pos (by linarith [not_le.mp ha])).le
          have hv2 : ‖r_rad ‖u₂‖ • (‖u₂‖⁻¹ • u₂)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h2pos.ne', mul_one]
            exact (hrrad_strictAnti (by norm_num) h2pos (by linarith [not_le.mp hb])).le
          have hveq := hH_inj (mem_closedBall_zero_iff.mpr hv1) (mem_closedBall_zero_iff.mpr hv2) hFeq
          have hnr : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by
            have h := congrArg norm hveq
            simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr h1pos.le),
              Real.norm_of_nonneg (inv_nonneg.mpr h2pos.le), inv_mul_cancel₀ h1pos.ne', inv_mul_cancel₀ h2pos.ne'] using h
          have hne := hrrad_strictAnti.injOn h1pos h2pos hnr
          rw [hne] at hveq
          exact smul_right_injective (Euc 2) (inv_ne_zero h2pos.ne')
            (smul_right_injective (Euc 2) (hrrad_pos ‖u₂‖).ne' hveq)
  -- Exact range `σ_tiny '' closedBall 0 1 = S² \ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)` via connectedness of `Euc 2`!
  -- Define `Φ_plane : Euc 2 → Euc 2` = `childBWireStereoMinus (childBWireRotZ (-φ_*) (σ_tiny u))` on `u ≠ 0` and on `ball 0 r_tiny` = `g`!
  -- Wait: even simpler! In `π_-`-plane, the union `A := (σ_tiny '' closedBall 0 1) ∪ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)`
  -- is BOTH closed AND open in `SphereS2` (since `σ_tiny '' ball 0 (1 + δ_σ/2)` and `R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny` are open in `S²` and match seamlessly along `‖u‖ = 1`!) — AND `SphereS2` is connected!
  have hRange_iff : ∀ p : Euc 3, ‖p‖ = 1 →
      (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
        p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
          Metric.ball (0 : Euc 2) r_tiny) := by
    -- First show `σ_tiny '' closedBall 0 1` and `R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny` are DISJOINT!
    have hDisj : Disjoint (σ_tiny '' Metric.closedBall (0 : Euc 2) 1)
        ((fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
      rw [mem_closedBall_zero_iff] at hu; rw [Metric.mem_ball, dist_zero_right] at hv
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        have hEq' : childBWireInvStereoPlus (0 : Euc 2) = childBWireInvStereoMinus (g v) := by
          apply childBWireRotZ_injective swarmZeroAngle; simpa [σ_tiny] using hEq.symm
        have h0' := congrArg (fun p : Euc 3 => p 0) hEq'
        have hgt := childBWireInvStereoMinus_fst_gt_neg_one (g v)
        simp [childBWireInvStereoPlus] at h0'; linarith
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u)) := by
        dsimp only [σ_tiny]
        by_cases hle : ‖u‖ ≤ 1 / 2
        · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hupos hle
        · rw [if_neg hle]; split_ifs <;> rfl
      rw [hM] at hEq
      have hFeq : g v = (if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u) :=
        childBWireInvStereoMinus_injective (childBWireRotZ_injective swarmZeroAngle hEq)
      have hv_lt_Rmid : ‖v‖ ≤ R_mid := hv.le.trans hR_ord.1.le
      have hgv_H : g v = H v := (hH_eq_g hv_lt_Rmid).symm
      by_cases ha : ‖u‖ ≤ 3 / 4
      · rw [if_pos ha] at hFeq
        by_cases h23 : ‖u‖ < 23 / 32
        · -- `‖v‖ < r_tiny = r_rad 1`: express `v` via `u₂` or bound `‖Ainv (s_gl ‖u‖) (H v)‖`!
          -- Wait: pick `ρ₂ := 1`, `‖v‖ < r_tiny < R_34`, exact same bound as `hGl_disj_Outer`!
          have hinv := congrArg (fun w => ‖P.Ainv (s_gl ‖u‖) w‖) hFeq.symm
          dsimp only [F_gl] at hinv
          rw [map_smul, P.hInv_left, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, childBWireReflY_norm,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one,
            hgv_H] at hinv
          have hv_le34 : ‖v‖ ≤ R_34 := hv_lt_Rmid.trans hR_ord.2.1.le
          have hH_split : H v = P.A 1 (R_sgn v) + (H v - J_g v) := by
            rw [P.hA_one 1 le_rfl]; change H v = J_g (R_sgn (R_sgn v)) + (H v - J_g v)
            rw [childBWireReflY_invol]; abel
          have hH_err : ‖H v - J_g v‖ ≤ ε_L * ‖v‖ := by
            rw [← hgv_H]; exact hg_val_bd (hv_le34.trans hR_ord.2.2.le)
          let ρ_m : ℝ := max ‖u‖ (21 / 32)
          have hρm_lt : ρ_m < 23 / 32 := max_lt h23 (by norm_num)
          have hs_eq : s_gl ‖u‖ = s_gl ρ_m := by
            by_cases h1 : ‖u‖ ≤ 21 / 32
            · dsimp only [ρ_m]; rw [max_eq_right h1,
                Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                Real.smoothTransition.zero_of_nonpos (by norm_num : 16 * ((21 / 32 : ℝ) - 21 / 32) ≤ 0)]
            · dsimp only [ρ_m]; rw [max_eq_left (not_le.mp h1).le]
          have h1_eq : (1 : ℝ) = s_gl (23 / 32) := (Real.smoothTransition.one_of_one_le (by norm_num)).symm
          have htermA : ‖P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v))‖ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
            have hdec : P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v)) =
                R_sgn v + P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v)) := by
              rw [map_sub, P.hInv_left]; abel
            rw [hdec]
            calc ‖R_sgn v + P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v))‖
                ≤ ‖R_sgn v‖ + ‖P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v) - P.A (s_gl ‖u‖) (R_sgn v))‖ := norm_add_le _ _
              _ ≤ ‖v‖ + P.M_1 * |s_gl (23 / 32) - s_gl ρ_m| * ‖v‖ := by
                  rw [childBWireReflY_norm, hs_eq, h1_eq]
                  exact add_le_add le_rfl (by simpa [childBWireReflY_norm] using P.hLip (s_gl ρ_m) (s_gl (23 / 32)) (R_sgn v))
              _ ≤ (1 + P.M_1 * (L_s * (23 / 32 - ρ_m))) * ‖v‖ := by
                  have hlip := hsgl_lip ρ_m (23 / 32); rw [abs_of_nonneg (by linarith)] at hlip
                  nlinarith [norm_nonneg v, P.hM1_pos]
              _ ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * R_34 := by
                  have hexp : 1 + P.M_1 * L_s * (23 / 32 - ρ_m) ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := by
                    linarith [Real.add_one_le_exp (P.M_1 * L_s * (23 / 32 - ρ_m))]
                  exact mul_le_mul (by linarith) hv_le34 (norm_nonneg _) (Real.exp_pos _).le
          have htermB : ‖P.Ainv (s_gl ‖u‖) (H v - J_g v)‖ ≤ (1 / 64 : ℝ) * R_34 := by
            have hCε : P.C_inv * ε_L ≤ 1 / 64 := by
              have h1 : ε_L ≤ 1 / (64 * P.C_inv) := min_le_right _ _
              calc P.C_inv * ε_L ≤ P.C_inv * (1 / (64 * P.C_inv)) := mul_le_mul_of_nonneg_left h1 P.hCinv_pos.le
                _ = 1 / 64 := by field_simp [P.hCinv_pos.ne']
            calc ‖P.Ainv (s_gl ‖u‖) (H v - J_g v)‖
                ≤ ‖P.Ainv (s_gl ‖u‖)‖ * ‖H v - J_g v‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ P.C_inv * (ε_L * R_34) := mul_le_mul (P.hAinv_bd _) (hH_err.trans (mul_le_mul_of_nonneg_left hv_le34 hεL_pos.le)) (norm_nonneg _) P.hCinv_pos.le
              _ = (P.C_inv * ε_L) * R_34 := by ring
              _ ≤ (1 / 64 : ℝ) * R_34 := mul_le_mul_of_nonneg_right hCε (hrrad_pos _).le
          have hrhs_le : ‖P.Ainv (s_gl ‖u‖) (H v)‖ ≤ (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 64) * R_34 := by
            rw [hH_split, map_add]; linarith [norm_add_le (P.Ainv (s_gl ‖u‖) (P.A 1 (R_sgn v))) (P.Ainv (s_gl ‖u‖) (H v - J_g v))]
          have hlhs_ge : (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34 ≤ r_rad ‖u‖ := by
            have hrr_ge : r_rad ρ_m ≤ r_rad ‖u‖ := by
              rcases eq_or_lt_of_le (le_max_left ‖u‖ (21 / 32 : ℝ)) with heq | hlt1
              · rw [← heq]
              · exact (hrrad_strictAnti hupos (lt_of_lt_of_le hupos (le_max_left _ _)) hlt1).le
            have hrat : r_rad ρ_m = R_34 * Real.exp (K * (3 / 4 - ρ_m)) := by
              rw [hrrad_ge_58 (le_trans (by norm_num) (le_max_right _ _)), hR34_eq, mul_assoc, ← Real.exp_add]
              congr 2; ring
            have he1 : 1 ≤ Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) := Real.one_le_exp (by nlinarith [P.hM1_pos, hLs_pos, hρm_lt])
            have he2 : 1 + 1 / 32 ≤ Real.exp (K / 32) := by
              have h1 : 1 + K / 32 ≤ Real.exp (K / 32) := by linarith [Real.add_one_le_exp (K / 32)]
              linarith [hK_ge1]
            have hmul_exp : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) * Real.exp (K / 32) ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [K]; nlinarith [hρm_lt])
            have h3 : Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32 ≤ Real.exp (K * (3 / 4 - ρ_m)) := by
              nlinarith [he1, he2, hmul_exp]
            calc (Real.exp (P.M_1 * L_s * (23 / 32 - ρ_m)) + 1 / 32) * R_34
                ≤ Real.exp (K * (3 / 4 - ρ_m)) * R_34 := mul_le_mul_of_nonneg_right h3 (hrrad_pos _).le
              _ = r_rad ρ_m := by rw [hrat, mul_comm]
              _ ≤ r_rad ‖u‖ := hrr_ge
          nlinarith [hrrad_pos (3 / 4)]
        · push Not at h23
          rw [hMatch_23 h23 ha, hgv_H] at hFeq
          have hv1 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
            rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one]
            rcases eq_or_lt_of_le h23 with heq | hlt
            · rw [← heq]
            · exact (hrrad_strictAnti (by norm_num) hupos hlt).le
          have hveq := hH_inj (mem_closedBall_zero_iff.mpr (hv_lt_Rmid.trans (hR_ord.2.1.le.trans hR_ord.2.2.le)))
            (mem_closedBall_zero_iff.mpr hv1) hFeq
          have hnr : ‖v‖ = r_rad ‖u‖ := by
            have h := congrArg norm hveq
            simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
              inv_mul_cancel₀ hupos.ne'] using h
          have hge : r_tiny ≤ r_rad ‖u‖ := by
            rw [← hrrad_1]; rcases eq_or_lt_of_le hu with heq | hlt
            · rw [heq]
            · exact (hrrad_strictAnti hupos zero_lt_one hlt).le
          linarith
      · rw [if_neg ha, hgv_H] at hFeq
        have hv1 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
          rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne', mul_one]
          exact (hrrad_strictAnti (by norm_num) hupos (by linarith [not_le.mp ha])).le
        have hveq := hH_inj (mem_closedBall_zero_iff.mpr (hv_lt_Rmid.trans (hR_ord.2.1.le.trans hR_ord.2.2.le)))
          (mem_closedBall_zero_iff.mpr hv1) hFeq
        have hnr : ‖v‖ = r_rad ‖u‖ := by
          have h := congrArg norm hveq
          simpa [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
            inv_mul_cancel₀ hupos.ne'] using h
        have hge : r_tiny ≤ r_rad ‖u‖ := by
          rw [← hrrad_1]; rcases eq_or_lt_of_le hu with heq | hlt
          · rw [heq]
          · exact (hrrad_strictAnti hupos zero_lt_one hlt).le
        linarith
    -- Second, show EVERY `p ∈ S²` lies in the union `U_tot := (σ_tiny '' closedBall 0 1) ∪ (R_z ∘ π_-⁻¹ ∘ g '' ball 0 r_tiny)`
    -- via `IsPreconnected` on `Euc 2` in `π_-`-coordinates!
    have hCover : ∀ p : Euc 3, ‖p‖ = 1 →
        p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ∨
          p ∈ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny := by
      intro p hp
      let p' : Euc 3 := childBWireRotZ (-swarmZeroAngle) p
      have hp'_norm : ‖p'‖ = 1 := by rw [childBWireRotZ_norm, hp]
      by_cases hp0 : p' 0 = -1
      · left
        have hp'eq : p' = childBWireInvStereoPlus (0 : Euc 2) := by
          have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp'_norm]; norm_num
          have h1 : p' 1 = 0 := by nlinarith [sq_nonneg (p' 1), sq_nonneg (p' 2)]
          have h2 : p' 2 = 0 := by nlinarith [sq_nonneg (p' 1), sq_nonneg (p' 2)]
          ext i; fin_cases i <;> simp [childBWireInvStereoPlus, hp0, h1, h2]
        refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
        simp [σ_tiny, ← hp'eq, p', childBWireRotZ_inv_right]
      · have hp0_gt : -1 < p' 0 := by
          have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← childBWire_euc3_norm_sq, hp'_norm]; norm_num
          have hle : -1 ≤ p' 0 := by nlinarith [sq_nonneg (p' 1), sq_nonneg (p' 2)]
          exact lt_of_le_of_ne hle (Ne.symm hp0)
        -- Map `p' ↦ w := childBWireStereoMinus p' ∈ Euc 2` and show `S_plane := (π_- ∘ R_z⁻¹ '' σ_tiny(D² \ {0})) ∪ (g '' ball 0 r_tiny) = univ`!
        let w_tgt : Euc 2 := childBWireStereoMinus p'
        have hp_from_w : p = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus w_tgt) := by
          dsimp only [w_tgt]; rw [childBWireInvStereoMinus_stereo hp'_norm hp0_gt, childBWireRotZ_inv_right]
        let F_plane (u : Euc 2) : Euc 2 := if ‖u‖ ≤ 3 / 4 then F_gl u else F_outer u
        let S_cov : Set (Euc 2) := (F_plane '' {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ ≤ 1}) ∪ (g '' Metric.ball (0 : Euc 2) r_tiny)
        -- Show `S_cov` is BOTH open and closed in `Euc 2`, and `0 ∈ S_cov`, hence `S_cov = univ`!
        have hScov_eq_open : S_cov =
            (F_plane '' {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + δ_σ / 2}) ∪ (g '' Metric.ball (0 : Euc 2) R_mid) := by
          ext w; constructor
          · rintro (⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · exact Or.inl ⟨u, ⟨hu0, by linarith [hδσ_pos]⟩, rfl⟩
            · exact Or.inr ⟨v, Metric.ball_subset_ball hR_ord.1.le hv, rfl⟩
          · rintro (⟨u, ⟨hu0, hult⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · by_cases hu1 : ‖u‖ ≤ 1
              · exact Or.inl ⟨u, ⟨hu0, hu1⟩, rfl⟩
              · push Not at hu1
                right
                have hgt : 3 / 4 < ‖u‖ := by linarith
                have hv_lt : r_rad ‖u‖ < r_tiny := by
                  rw [← hrrad_1]; exact hrrad_strictAnti zero_lt_one hu0 hu1
                have hF : F_plane u = g (r_rad ‖u‖ • (‖u‖⁻¹ • u)) := by
                  dsimp only [F_plane, F_outer]; rw [if_neg (not_le.mpr hgt)]
                  apply hH_eq_g
                  rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact hv_lt.le.trans hR_ord.1.le
                rw [hF]
                exact ⟨r_rad ‖u‖ • (‖u‖⁻¹ • u), by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]; exact hv_lt, rfl⟩
            · rw [Metric.mem_ball, dist_zero_right] at hv
              by_cases hlt : ‖v‖ < r_tiny
              · exact Or.inr ⟨v, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
              · push Not at hlt
                left
                have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hrtiny_pos hlt
                -- Solve `r_rad ρ = ‖v‖` on `[7/8, 1]` by IVT!
                have h78 : ‖v‖ ≤ r_rad (7 / 8) := hv.le
                have h1 : r_rad 1 ≤ ‖v‖ := by rwa [hrrad_1]
                have hcont : ContinuousOn r_rad (Set.Icc (7 / 8 : ℝ) 1) :=
                  hrrad_cd.continuousOn.mono fun x hx => by linarith [hx.1]
                obtain ⟨ρ, ⟨hρlo, hρhi⟩, hρeq⟩ := intermediate_value_Icc' (by norm_num : (7 / 8 : ℝ) ≤ 1) hcont ⟨h1, h78⟩
                let u : Euc 2 := (ρ / ‖v‖) • v
                have hun : ‖u‖ = ρ := by
                  dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv0.le),
                    div_mul_cancel₀ _ hv0.ne']
                have hu_dir : r_rad ‖u‖ • (‖u‖⁻¹ • u) = v := by
                  rw [hun, hρeq]; dsimp only [u]
                  rw [smul_smul, smul_smul]; field_simp [hv0.ne', (by linarith : ρ ≠ 0)]; simp
                refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
                dsimp only [F_plane, F_outer]
                rw [if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4), hu_dir, hH_eq_g hv.le]
        have hScov_open : IsOpen S_cov := by
          rw [hScov_eq_open]
          apply IsOpen.union
          · -- `F_plane` is an immersion on the open annulus `{0 < ‖u‖ < 1 + δ_σ/2}` → open image by IFT!
            rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, ⟨hu0, hult⟩, rfl⟩
            have hF_cdAt : ContDiffAt ℝ ∞ F_plane u := by
              by_cases h2 : ‖u‖ < 3 / 4
              · have hev : F_plane =ᶠ[𝓝 u] F_gl := by
                  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with x hx
                  simp [F_plane, hx.le]
                exact (hFgl_cdAt hu0).congr_of_eventuallyEq hev
              · push Not at h2
                have hlo : 23 / 32 < ‖u‖ := by linarith
                have hev : F_plane =ᶠ[𝓝 u] F_outer := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
                  dsimp only [F_plane]
                  by_cases hx2 : ‖x‖ ≤ 3 / 4
                  · rw [if_pos hx2, hMatch_23 hx.le hx2]
                  · rw [if_neg hx2]
                have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
                  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact lt_of_le_of_lt (hrrad_strictAnti (by norm_num) hu0 hlo).le hRhi_lt_rg
                have hFout_cd : ContDiffAt ℝ ∞ F_outer u :=
                  (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).comp u
                    (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).comp u (hnorm_cdAt hu0)).smul (hunit_cdAt hu0))
                exact hFout_cd.congr_of_eventuallyEq hev
            have hF_bij : Function.Bijective (fderiv ℝ F_plane u) := by
              by_cases h2 : ‖u‖ < 3 / 4
              · have hev : F_plane =ᶠ[𝓝 u] F_gl := by
                  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with x hx
                  simp [F_plane, hx.le]
                rw [hev.fderiv_eq]; exact hFgl_bij hu0 h2.le
              · push Not at h2
                have hlo : 23 / 32 < ‖u‖ := by linarith
                have hev : F_plane =ᶠ[𝓝 u] F_outer := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlo] with x hx
                  dsimp only [F_plane]
                  by_cases hx2 : ‖x‖ ≤ 3 / 4
                  · rw [if_pos hx2, hMatch_23 hx.le hx2]
                  · rw [if_neg hx2]
                rw [hev.fderiv_eq]
                have hv_norm : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_hi := by
                  rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                  exact (hrrad_strictAnti (by norm_num) hu0 hlo).le
                have hv_mem : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_good := by
                  rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hv_norm hRhi_lt_rg
                have hG_fd := (((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).comp u
                  (hnorm_cdAt hu0)).smul (hunit_cdAt hu0)).differentiableAt (by simp) |>.hasFDerivAt
                have hH_fd := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_mem)).differentiableAt (by simp) |>.hasFDerivAt
                rw [(hH_fd.comp u hG_fd).fderiv]
                exact (hH_bij hv_norm).comp (hrad_map_bij hu0)
            let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ F_plane u).toLinearMap hF_bij).toContinuousLinearEquiv
            have hfd : HasFDerivAt F_plane (L : Euc 2 →L[ℝ] Euc 2) u := by
              have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ F_plane u := ContinuousLinearMap.ext fun _ => rfl
              rw [this]; exact (hF_cdAt.differentiableAt (by simp)).hasFDerivAt
            let ph := hF_cdAt.toOpenPartialHomeomorph F_plane hfd (by simp)
            have hop_ann : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2} :=
              (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
            have hnhds : ph.source ∩ {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2} ∈ 𝓝 u :=
              (ph.open_source.inter hop_ann).mem_nhds ⟨hF_cdAt.mem_toOpenPartialHomeomorph_source hfd (by simp), hu0, hult⟩
            have himg_open : IsOpen (ph '' (ph.source ∩ {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + δ_σ / 2})) :=
              ph.isOpen_image_of_subset_source (ph.open_source.inter hop_ann) inter_subset_left
            refine mem_of_superset (himg_open.mem_nhds ⟨u, ⟨hF_cdAt.mem_toOpenPartialHomeomorph_source hfd (by simp), hu0, hult⟩, rfl⟩) ?_
            rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · -- `g` is an immersion on `ball 0 R_mid` → open image by IFT!
            rw [isOpen_iff_mem_nhds]; rintro _ ⟨v, hv, rfl⟩
            have hv_hi : ‖v‖ ≤ R_hi := (Metric.mem_ball.mp hv |> fun h => by rw [dist_zero_right] at h; exact h.le).trans
              (hR_ord.2.1.le.trans hR_ord.2.2.le)
            have hgv_cd : ContDiffAt ℝ ∞ g v := hg_cd.contDiffAt
              (Metric.isOpen_ball.mem_nhds (lt_of_le_of_lt hv_hi (lt_of_lt_of_le hRhi_lt_rg ((min_le_left _ _).trans (by linarith)))))
            have hev_gH : g =ᶠ[𝓝 v] H := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hv] with x hx
              exact (hH_eq_g (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le)).symm
            have hgv_bij : Function.Bijective (fderiv ℝ g v) := by
              rw [hev_gH.fderiv_eq]; exact hH_bij hv_hi
            let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ g v).toLinearMap hgv_bij).toContinuousLinearEquiv
            have hfd : HasFDerivAt g (L : Euc 2 →L[ℝ] Euc 2) v := by
              have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ g v := ContinuousLinearMap.ext fun _ => rfl
              rw [this]; exact (hgv_cd.differentiableAt (by simp)).hasFDerivAt
            let ph := hgv_cd.toOpenPartialHomeomorph g hfd (by simp)
            have himg_open : IsOpen (ph '' (ph.source ∩ Metric.ball (0 : Euc 2) R_mid)) :=
              ph.isOpen_image_of_subset_source (ph.open_source.inter Metric.isOpen_ball) inter_subset_left
            refine mem_of_superset (himg_open.mem_nhds ⟨v, ⟨hgv_cd.mem_toOpenPartialHomeomorph_source hfd (by simp), hv⟩, rfl⟩) ?_
            rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        -- Show `S_cov` is CLOSED in `Euc 2`!
        -- Notice `F_plane '' {0 < ‖u‖ ≤ 1/2} = {w : Euc 2 | 1/2 ≤ ‖w‖}` (exact!) and the rest is compact!
        have hScov_eq_closed : S_cov =
            {w : Euc 2 | 1 / 2 ≤ ‖w‖} ∪
            (F_plane '' {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) ∪
            (g '' Metric.closedBall (0 : Euc 2) r_tiny) := by
          ext w; constructor
          · rintro (⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨v, hv, rfl⟩)
            · by_cases hhalf : ‖u‖ ≤ 1 / 2
              · left; left
                dsimp only [F_plane, F_gl]
                rw [if_pos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                  P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, hrrad_le_half hu0 hhalf, norm_smul,
                  Real.norm_of_nonneg (by positivity), childBWireReflY_norm, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
                rw [one_div, le_inv_comm₀ (by norm_num) (by positivity)]; linarith
              · left; right; exact ⟨u, ⟨(not_le.mp hhalf).le, hu1⟩, rfl⟩
            · right; exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩
          · rintro ((hw | ⟨u, ⟨hu1, hu2⟩, rfl⟩) | ⟨v, hv, rfl⟩)
            · left
              have hwn : 0 < ‖w‖ := by linarith
              let u : Euc 2 := (1 / (4 * ‖w‖ ^ 2)) • R_sgn w
              have hun : ‖u‖ = 1 / (4 * ‖w‖) := by
                dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), childBWireReflY_norm]
                field_simp [hwn.ne']; ring
              have hu0 : 0 < ‖u‖ := by rw [hun]; positivity
              have hu_le : ‖u‖ ≤ 1 / 2 := by
                rw [hun, div_le_iff₀ (by positivity)]; linarith
              refine ⟨u, ⟨hu0, by linarith⟩, ?_⟩
              dsimp only [F_plane, F_gl]
              rw [if_pos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (‖u‖ - 21 / 32) ≤ 0),
                P.hA_zero 0 le_rfl, ContinuousLinearMap.id_apply, hrrad_le_half hu0 hu_le, map_smul, map_smul,
                childBWireReflY_invol, smul_smul, smul_smul, hun]
              have hcoef : 1 / (4 * (1 / (4 * ‖w‖))) * ((1 / (4 * ‖w‖))⁻¹ * (1 / (4 * ‖w‖ ^ 2))) = 1 := by
                field_simp [hwn.ne']
              rw [hcoef, one_smul]
            · left; exact ⟨u, ⟨by linarith, hu2⟩, rfl⟩
            · rw [mem_closedBall_zero_iff] at hv
              rcases lt_or_eq_of_le hv with hlt | heq
              · exact Or.inr ⟨v, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
              · left
                let u : Euc 2 := r_tiny⁻¹ • v
                have hun : ‖u‖ = 1 := by
                  dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrtiny_pos.le), heq,
                    inv_mul_cancel₀ hrtiny_pos.ne']
                refine ⟨u, ⟨by linarith, hun.le⟩, ?_⟩
                dsimp only [F_plane, F_outer]
                rw [if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4), hun, hrrad_1, inv_one, one_smul]
                have hru : r_tiny • u = v := by
                  dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrtiny_pos.ne', one_smul]
                rw [hru, hH_eq_g (heq.le.trans hR_ord.1.le)]
        have hScov_closed : IsClosed S_cov := by
          rw [hScov_eq_closed]
          refine ((isClosed_le continuous_const continuous_norm).union ?_).union ?_
          · have hcpt : IsCompact {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
              (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
                ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
                fun _ h => mem_closedBall_zero_iff.mpr h.2
            have hF_cont : ContinuousOn F_plane {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
              intro u hu
              have hEq : F_plane =ᶠ[𝓝 u] (childBWireStereoMinus ∘ childBWireRotZ (-swarmZeroAngle) ∘ σ_tiny) := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (0 : ℝ) < ‖u‖ by linarith [hu.1])] with x hx
                change F_plane x = childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (σ_tiny x))
                have hM : σ_tiny x = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane x)) := by
                  dsimp only [σ_tiny, F_plane]
                  by_cases hle : ‖x‖ ≤ 1 / 2
                  · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hx hle
                  · rw [if_neg hle]; split_ifs <;> rfl
                rw [hM, childBWireRotZ_inv_left, childBWireStereoMinus_inv]
              have hσ_at : ContinuousAt σ_tiny u :=
                (hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith [hu.2, hδσ_pos]))).continuousAt
              have hst_at : ContinuousAt childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (σ_tiny u)) := by
                have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane u)) := by
                  dsimp only [σ_tiny, F_plane]
                  by_cases hle : ‖u‖ ≤ 1 / 2
                  · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 (by linarith [hu.1]) hle
                  · rw [if_neg hle]; split_ifs <;> rfl
                have hgt : -1 < (childBWireRotZ (-swarmZeroAngle) (σ_tiny u)) 0 := by
                  rw [hM, childBWireRotZ_inv_left]; exact childBWireInvStereoMinus_fst_gt_neg_one _
                exact (contDiffOn_childBWireStereoMinus.contDiffAt
                  ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hgt)).continuousAt
              exact ((hst_at.comp ((childBWireRotZ (-swarmZeroAngle)).continuous.continuousAt.comp hσ_at)).congr hEq.symm).continuousWithinAt
            exact (hcpt.image_of_continuousOn hF_cont).isClosed
          · have hsub : Metric.closedBall (0 : Euc 2) r_tiny ⊆ Metric.ball (0 : Euc 2) r_dom :=
              Metric.closedBall_subset_ball (by linarith)
            exact ((isCompact_closedBall (0 : Euc 2) r_tiny).image_of_continuousOn (hg_cd.continuousOn.mono hsub)).isClosed
        have hScov_ne : S_cov.Nonempty := ⟨0, Or.inr ⟨0, Metric.mem_ball_self hrtiny_pos, hg_0⟩⟩
        have hScov_univ : S_cov = Set.univ := isClopen_iff.mp ⟨hScov_closed, hScov_open⟩ |>.resolve_left hScov_ne.ne_empty
        have hw_mem : w_tgt ∈ S_cov := by rw [hScov_univ]; trivial
        rcases hw_mem with ⟨u, ⟨hu0, hu1⟩, huEq⟩ | ⟨v, hv, hvEq⟩
        · left
          refine ⟨u, mem_closedBall_zero_iff.mpr hu1, ?_⟩
          have hM : σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (F_plane u)) := by
            dsimp only [σ_tiny, F_plane]
            by_cases hle : ‖u‖ ≤ 1 / 2
            · rw [if_pos hle, if_pos (by linarith)]; exact hMatch_12 hu0 hle
            · rw [if_neg hle]; split_ifs <;> rfl
          rw [hM, huEq, ← hp_from_w]
        · right; exact ⟨v, hv, by rw [hvEq, ← hp_from_w]⟩
    intro p hp
    constructor
    · exact fun h => Set.disjoint_left.mp hDisj h
    · exact fun h => (hCover p hp).resolve_right h
  -- Package all outputs cleanly!
  refine ⟨flipY, r_tiny, δ_σ, r_rad, σ_tiny, hrtiny_pos, h4rtiny_lt, hδσ_pos, le_rfl,
    hrrad_cd, hrrad_strictAnti, fun ρ _ => hrrad_pos ρ, hrrad_1, ?_, ?_, hσ_cd, fun u _ => hσ_norm u,
    hσ_imm, hσ_inj, ?_, ?_, hRange_iff, ?_⟩
  · intro ρ hlo _
    have hle : r_rad ρ ≤ R_mid := by
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact le_rfl
      · exact (hrrad_strictAnti (by norm_num) (by linarith) hlt).le
    have hRmid_lt : R_mid < r_dom / 2 :=
      lt_of_lt_of_le (hR_ord.2.1.trans (hR_ord.2.2.trans hRhi_lt_rg)) (min_le_left _ _)
    linarith
  · intro ρ hlo _; exact hrrad_deriv_neg (by linarith)
  · intro u hu; simp [σ_tiny, hu]
  · intro u hlo _
    dsimp only [σ_tiny, F_outer]
    rw [if_neg (by linarith : ¬ ‖u‖ ≤ 1 / 2), if_neg (by linarith : ¬ ‖u‖ ≤ 3 / 4)]
    have hle : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ ≤ R_mid := by
      rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
      rcases eq_or_lt_of_le hlo with heq | hlt
      · rw [← heq]
      · exact (hrrad_strictAnti (by norm_num) (by linarith) hlt).le
    rw [hH_eq_g hle]
  · -- `σ_tiny u` for `1/2 ≤ ‖u‖ ≤ 1` avoids the inner half-ball `childBWireRotZ ∘ childBWireInvStereoPlus (4 • R_sgn '' ball 0 (1/2))`!
    rintro u hu1 hu2 ⟨z, hz, hEq⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : σ_tiny z = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • R_sgn z)) := by
      simp [σ_tiny, hz.le]
    rw [← h1] at hEq
    have hzu := hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [hδσ_pos]))
      (mem_closedBall_zero_iff.mpr (by linarith [hδσ_pos])) hEq
    rw [hzu] at hz; linarith

end GL2PosPathAndTinyPuncture

/-! ## Section 3: Global Radial Stretching & Master Sphere Puncturing Theorem -/

section MasterSphereStereoPuncture

/-- Complete smooth stereographic sphere-puncturing package for an embedded equatorial puncture
disc `γ_punc : ball 0 (1 + (5/2) * ε_punc) → S²` (`γ_punc 0 = swarmContractionHitPole`). -/
structure ChildBWireStereoPunctureData
    (ε_punc r₀ : ℝ) (γ_punc : Euc 2 → Euc 3) where
  σ : Euc 2 → Euc 3
  δ_σ : ℝ
  δ_col : ℝ
  γ_rad : ℝ → ℝ
  hδσ_pos : 0 < δ_σ
  hδσ_le : δ_σ ≤ 1 / 16
  hδcol_pos : 0 < δ_col
  hδcol_lt : δ_col ≤ 1 / 8
  hγrad_cd : ContDiffOn ℝ ∞ γ_rad (Set.Ioo (1 - 2 * δ_col) (1 + δ_σ))
  hγrad_1 : γ_rad 1 = 1 + ε_punc
  hγrad_deriv_neg : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → deriv γ_rad ρ < 0
  hγrad_strictAnti : StrictAntiOn γ_rad (Set.Icc (1 - δ_col) (1 + δ_σ / 2))
  hγrad_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 →
    1 + ε_punc ≤ γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hγrad_ext_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 →
    0 < γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hσ_cd : ContDiffOn ℝ ∞ σ (Metric.ball (0 : Euc 2) (1 + δ_σ))
  hσ_sphere : ∀ u, ‖u‖ < 1 + δ_σ → ‖σ u‖ = 1
  hσ_imm : ∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ u)
  hσ_inj : Set.InjOn σ (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2))
  hσ_collar : ∀ u, 1 - δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_σ / 2 →
    σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u))
  hσ_range : ∀ p : Euc 3, ‖p‖ = 1 →
    (p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p ∉ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc))
  -- Exact two-ball cap agreement strictly inside `ball 0 (1/2)`:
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
    σ z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1
  hCap_mem_iff : ∀ (s : Bool) (u : ClosedD2) (v : ClosedD2),
    σ u.1 = (swarmContractionCapParam s v).1 →
    (‖(v : Euc 2)‖ < 1 / 2 - r₀ ↔ u.1 ∈ Metric.ball (c_s s) (R_s s))

set_option maxHeartbeats 1600000 in
/-- **Master Euclidean Stereographic Sphere-Puncturing Theorem (`childBWire_exists_sphere_stereo_puncture`)**:
Given ANY smooth embedded puncture disc `γ_punc : ball 0 (1 + (5/2) * ε_punc) → S²` lying in the
equatorial belt `{|z| < 1/2}` with `γ_punc 0 = swarmContractionHitPole`, builds the full smooth
stereographic puncturing diffeomorphism `σ : ClosedD2 → S² \ γ_punc(ball 0 (1 + ε_punc))`! -/
theorem childBWire_exists_sphere_stereo_puncture
    {ε_punc r₀ : ℝ} (hε_pos : 0 < ε_punc) (hε_lt : ε_punc < 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 4)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1)
    (hγ_0 : γ_punc 0 = swarmContractionHitPole.1)
    (hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2)
    (hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)))
    (hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)) :
    Nonempty (ChildBWireStereoPunctureData ε_punc r₀ γ_punc) := by
  -- Step 1: Local `π_-` coordinate `g(v) := childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (γ_punc v))` around `v = 0`!
  have hγ_cont0 : ContinuousAt (fun v => (childBWireRotZ (-swarmZeroAngle) (γ_punc v)) 0) 0 := by
    have h1 := (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).continuousAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      ((childBWireRotZ (-swarmZeroAngle)).continuous.continuousAt.comp h1)
  have hval0 : (childBWireRotZ (-swarmZeroAngle) (γ_punc 0)) 0 = 1 := by
    rw [hγ_0, childBWireRotZ_hitPole]; rfl
  obtain ⟨r_dom0, hrd0_pos, hrd0_gt⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    (childBWireRotZ (-swarmZeroAngle) (γ_punc 0))
    (by change (0 : ℝ) < (childBWireRotZ (-swarmZeroAngle) (γ_punc 0)) 0; rw [hval0]; norm_num)
  obtain ⟨r_dom1, hrd1_pos, hrd1_sub⟩ := Metric.continuousAt_iff.mp
    ((childBWireRotZ (-swarmZeroAngle)).continuous.continuousAt.comp
      (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).continuousAt) r_dom0 hrd0_pos
  let r_dom : ℝ := min (1 / 2) r_dom1
  have hrd_pos : 0 < r_dom := lt_min (by norm_num) hrd1_pos
  have hrot_pos : ∀ v ∈ Metric.ball (0 : Euc 2) r_dom, 0 < (childBWireRotZ (-swarmZeroAngle) (γ_punc v)) 0 := by
    intro v hv
    have h1 : v ∈ Metric.ball (0 : Euc 2) r_dom1 := Metric.ball_subset_ball (min_le_right _ _) hv
    exact hrd0_gt (hrd1_sub h1)
  let g (v : Euc 2) : Euc 2 := childBWireStereoMinus (childBWireRotZ (-swarmZeroAngle) (γ_punc v))
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom) := by
    have hsub : Metric.ball (0 : Euc 2) r_dom ⊆ Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc) :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
    refine contDiffOn_childBWireStereoMinus.comp ((childBWireRotZ (-swarmZeroAngle)).contDiff.comp_contDiffOn (hγ_cd.mono hsub)) ?_
    intro v hv; change -1 < (childBWireRotZ (-swarmZeroAngle) (γ_punc v)) 0; linarith [hrot_pos v hv]
  have hg_0 : g 0 = 0 := by
    dsimp only [g]; rw [hγ_0, childBWireRotZ_hitPole]; ext i; fin_cases i <;> simp [childBWireStereoMinus]
  have hg_inv (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) r_dom) :
      childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v)) = γ_punc v := by
    have hv_lt : ‖v‖ < 1 + (5 / 2) * ε_punc := by
      have h1 := Metric.mem_ball.mp hv; rw [dist_zero_right] at h1
      linarith [min_le_left (1 / 2 : ℝ) r_dom1]
    have hnorm : ‖childBWireRotZ (-swarmZeroAngle) (γ_punc v)‖ = 1 := by
      rw [childBWireRotZ_norm, hγ_sphere v hv_lt]
    dsimp only [g]
    rw [childBWireInvStereoMinus_stereo hnorm (by linarith [hrot_pos v hv]), childBWireRotZ_inv_right]
  have hg_bij : Function.Bijective (fderiv ℝ g 0) := by
    have hev : γ_punc =ᶠ[𝓝 0] fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrd_pos)] with v hv
      exact (hg_inv v hv).symm
    have hg_d : DifferentiableAt ℝ g 0 :=
      (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrd_pos))).differentiableAt (by simp)
    have hcomp := ((childBWireRotZ swarmZeroAngle).hasFDerivAt.comp 0
      ((contDiff_childBWireInvStereoMinus.differentiable (by simp) (g 0)).hasFDerivAt.comp 0 hg_d.hasFDerivAt)).fderiv
    have hfd_eq : fderiv ℝ γ_punc 0 = (childBWireRotZ swarmZeroAngle).comp ((fderiv ℝ childBWireInvStereoMinus (g 0)).comp (fderiv ℝ g 0)) := by
      rw [hev.fderiv_eq]; exact hcomp
    have hinj : Function.Injective (fderiv ℝ g 0) := by
      intro w₁ w₂ hw
      apply hγ_imm 0 (by rw [norm_zero]; linarith)
      rw [hfd_eq]; simp [hw]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step 2: Apply `childBWire_exists_tiny_stereo_puncture` + `childBWire_exists_stereoPlus_cap_balls`!
  obtain ⟨flipY, r_tiny, δ_σ, r_rad, σ_tiny, hrtiny_pos, h4rtiny_lt, hδσ_pos, hδσ_le,
    hrrad_cd, hrrad_strictAnti, hrrad_pos, hrrad_1, hrrad_small, hrrad_deriv_neg,
    hσtiny_cd, hσtiny_norm, hσtiny_imm, hσtiny_inj, hσtiny_in, hσtiny_out, hσtiny_range, hσtiny_avoid_half⟩ :=
    childBWire_exists_tiny_stereo_puncture hrd_pos hg_cd hg_0 hg_bij
  obtain ⟨Cap⟩ := childBWire_exists_stereoPlus_cap_balls hr₀_pos hr₀_lt flipY
  -- Step 3: Global radial stretching diffeomorphism `Ψ_scale : Euc 2 ≃ₜ Euc 2` (`closedBall 0 r_tiny ↦ closedBall 0 (1 + ε_punc)`, `id` on `‖v‖ ≥ 1 + (7/4)*ε_punc`)!
  let R_buf : ℝ := (1 + (7 / 4) * ε_punc) / (1 + ε_punc)
  have hRbuf_gt1 : 1 < R_buf := by dsimp only [R_buf]; rw [one_lt_div (by linarith)]; linarith
  let ε_sh : ℝ := r_tiny / (1 + ε_punc)
  have hεsh_pos : 0 < ε_sh := div_pos hrtiny_pos (by linarith)
  have hεsh_lt1 : ε_sh < 1 := by
    dsimp only [ε_sh]; rw [div_lt_one (by linarith)]
    have : r_tiny < r_dom / 4 := by linarith
    have : r_dom ≤ 1 / 2 := min_le_left _ _
    linarith
  obtain ⟨Φ_sh, hΦsh_eq, hΦsh_cd, hΦsh_symm_cd, hΦsh_out, _⟩ := exists_radialShrink2DR_diffeo hRbuf_gt1 hεsh_pos hεsh_lt1
  -- Conjugate `Φ_sh.symm` by `(1 + ε_punc)`:
  -- `Ψ_v (v) := (1 + ε_punc) • Φ_sh.symm ((1 + ε_punc)⁻¹ • v)` maps `r_tiny • u ↦ (1 + ε_punc) • u` and fixes `‖v‖ ≥ 1 + (7/4)*ε_punc`!
  let Ψ_v (v : Euc 2) : Euc 2 := (1 + ε_punc) • Φ_sh.symm ((1 + ε_punc)⁻¹ • v)
  let Ψ_v_inv (w : Euc 2) : Euc 2 := (1 + ε_punc) • Φ_sh ((1 + ε_punc)⁻¹ • w)
  have hΨv_cd : ContDiff ℝ ∞ Ψ_v :=
    (hΦsh_symm_cd.comp (contDiff_id.const_smul ((1 + ε_punc)⁻¹))).const_smul (1 + ε_punc)
  have hΨvinv_cd : ContDiff ℝ ∞ Ψ_v_inv :=
    (hΦsh_cd.comp (contDiff_id.const_smul ((1 + ε_punc)⁻¹))).const_smul (1 + ε_punc)
  have hΨv_left (v : Euc 2) : Ψ_v_inv (Ψ_v v) = v := by
    dsimp only [Ψ_v, Ψ_v_inv]
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, Φ_sh.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (by linarith), one_smul]
  have hΨv_right (w : Euc 2) : Ψ_v (Ψ_v_inv w) = w := by
    dsimp only [Ψ_v, Ψ_v_inv]
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, Φ_sh.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (by linarith), one_smul]
  have hΨv_bij_fderiv (v : Euc 2) : Function.Bijective (fderiv ℝ Ψ_v v) := by
    have hcomp := fderiv_comp v (hΨvinv_cd.differentiable (by simp) (Ψ_v v)) (hΨv_cd.differentiable (by simp) v)
    have hid : (Ψ_v_inv ∘ Ψ_v) = id := funext hΨv_left
    rw [hid, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ Ψ_v v) := by
      intro x₁ x₂ hx
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x₁) hcomp
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x₂) hcomp
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
      rw [h1, h2, hx]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΨv_out {v : Euc 2} (hv : 1 + (7 / 4) * ε_punc ≤ ‖v‖) : Ψ_v v = v ∧ Ψ_v_inv v = v := by
    have h1 : R_buf ≤ ‖(1 + ε_punc)⁻¹ • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      dsimp only [R_buf]; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hv (by positivity)
    obtain ⟨hfa, hfb⟩ := hΦsh_out _ h1
    constructor
    · dsimp only [Ψ_v]; rw [hfb, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    · dsimp only [Ψ_v_inv]; rw [hfa, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have hΨvinv_on_inner {w : Euc 2} (hw : ‖w‖ ≤ 1 + ε_punc) :
      Ψ_v_inv w = (r_tiny / (1 + ε_punc)) • w := by
    dsimp only [Ψ_v_inv]; rw [hΦsh_eq]
    have h1 : ‖(1 + ε_punc)⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_le_iff₀ (by linarith), mul_one]; exact hw
    rw [radialShrink2DR_on_unit hRbuf_gt1 h1, smul_smul, smul_smul]
    congr 1; dsimp only [ε_sh]; field_simp [(by linarith : 1 + ε_punc ≠ 0)]
  have hΨv_on_tiny {v : Euc 2} (hv : ‖v‖ ≤ r_tiny) : Ψ_v v = ((1 + ε_punc) / r_tiny) • v := by
    let w : Euc 2 := ((1 + ε_punc) / r_tiny) • v
    have hw : ‖w‖ ≤ 1 + ε_punc := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hrtiny_pos.le)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hrtiny_pos]; nlinarith
    have hinv : Ψ_v_inv w = v := by
      rw [hΨvinv_on_inner hw]; dsimp only [w]; rw [smul_smul]
      have hc : r_tiny / (1 + ε_punc) * ((1 + ε_punc) / r_tiny) = 1 := by
        field_simp [hrtiny_pos.ne', (by linarith : 1 + ε_punc ≠ 0)]
      rw [hc, one_smul]
    rw [← hinv, hΨv_right]
  -- `Ψ_v` preserves rays (`Ψ_v (t • θ) = β(t) • θ` with `β(t) > 0` strictly increasing for `t > 0`)!
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [childBWire_euc2_norm_sq]; simp [e0]
    nlinarith [norm_nonneg e0]
  have hΨvinv_ray (t : ℝ) (ht : 0 ≤ t) (θ : Euc 2) (hθ : ‖θ‖ = 1) :
      Ψ_v_inv (t • θ) = (t * radialShrink2DScaleR R_buf ε_sh ((t / (1 + ε_punc)) ^ 2)) • θ := by
    dsimp only [Ψ_v_inv]; rw [hΦsh_eq]; unfold radialShrink2DR
    have hn : ‖(1 + ε_punc)⁻¹ • (t • θ)‖ = t / (1 + ε_punc) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        Real.norm_of_nonneg ht, hθ, mul_one, inv_mul_eq_div]
    rw [hn, smul_smul, smul_smul, smul_smul]; congr 1
    field_simp [(by linarith : 1 + ε_punc ≠ 0)]
  let β_rad (r : ℝ) : ℝ := ‖Ψ_v (r • e0)‖
  have hΨv_ray {r : ℝ} (hr : 0 < r) {θ : Euc 2} (hθ : ‖θ‖ = 1) :
      Ψ_v (r • θ) = β_rad r • θ := by
    set w : Euc 2 := Ψ_v (r • θ) with hw_def
    have hw_ne : w ≠ 0 := by
      intro h0; have := hΨv_left (r • θ); rw [show Ψ_v (r • θ) = 0 from h0] at this
      have hz : Ψ_v_inv 0 = 0 := by rw [hΨvinv_on_inner (by simp; linarith), smul_zero]
      rw [hz] at this
      have := congrArg norm this; rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one] at this; linarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hinv_w : Ψ_v_inv w = r • θ := hΨv_left (r • θ)
    have hdir : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hinv_ray := hΨvinv_ray ‖w‖ hwn.le (‖w‖⁻¹ • w) hunit
    rw [← hdir, hinv_w] at hinv_ray
    have hsc_pos : 0 < ‖w‖ * radialShrink2DScaleR R_buf ε_sh ((‖w‖ / (1 + ε_punc)) ^ 2) := by
      have hsc_ge : ε_sh ≤ radialShrink2DScaleR R_buf ε_sh ((‖w‖ / (1 + ε_punc)) ^ 2) := by
        unfold radialShrink2DScaleR
        have hnn := Real.smoothTransition.nonneg (((‖w‖ / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))
        nlinarith [hεsh_lt1]
      exact mul_pos hwn (lt_of_lt_of_le hεsh_pos hsc_ge)
    have hnorm_eq : r = ‖w‖ * radialShrink2DScaleR R_buf ε_sh ((‖w‖ / (1 + ε_punc)) ^ 2) := by
      have h := congrArg norm hinv_ray
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one, Real.norm_of_nonneg hsc_pos.le,
        hunit, mul_one] at h
      exact h
    rw [← hnorm_eq] at hinv_ray
    have hθ_eq : ‖w‖⁻¹ • w = θ := (smul_right_injective (Euc 2) hr.ne' hinv_ray).symm
    -- Also show `‖w‖ = β_rad r` because `Ψ_v_inv (‖w‖ • e0) = r • e0`!
    have he0_inv : Ψ_v_inv (‖w‖ • e0) = r • e0 := by
      rw [hΨvinv_ray ‖w‖ hwn.le e0 he0_norm, ← hnorm_eq]
    have hβ_eq : β_rad r = ‖w‖ := by
      dsimp only [β_rad]; rw [← he0_inv, hΨv_right, norm_smul, Real.norm_of_nonneg hwn.le, he0_norm, mul_one]
    rw [hβ_eq, ← hθ_eq, ← hdir]
  have hβ_pos {r : ℝ} (hr : 0 < r) : 0 < β_rad r := by
    have h := hΨv_ray hr he0_norm
    by_contra hle; push Not at hle
    have h0 : β_rad r = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_smul] at h
    have := hΨv_left (r • e0); rw [h, hΨvinv_on_inner (by simp; linarith), smul_zero] at this
    have hn := congrArg norm this; rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, he0_norm, mul_one] at hn; linarith
  have hβ_cd : ContDiffOn ℝ ∞ β_rad (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hne : Ψ_v (r • e0) ≠ 0 := by
      intro h0; have := hβ_pos (Set.mem_Ioi.mp hr); dsimp only [β_rad] at this; rw [h0, norm_zero] at this; linarith
    have hsq : ContDiffAt ℝ ∞ (fun t : ℝ => ‖Ψ_v (t • e0)‖ ^ 2) r :=
      childBWire_contDiff_norm_sq_euc2.contDiffAt.comp r (hΨv_cd.contDiffAt.comp r (contDiff_id.smul contDiff_const).contDiffAt)
    have hrt := (Real.contDiffAt_sqrt (by positivity : ‖Ψ_v (r • e0)‖ ^ 2 ≠ 0)).comp r hsq
    exact (hrt.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (Real.sqrt_sq (norm_nonneg (Ψ_v (t • e0)))).symm)).contDiffWithinAt
  have hβ_inv_eq {r : ℝ} (hr : 0 < r) :
      β_rad r * radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) = r := by
    have h1 := hΨv_left (r • e0)
    rw [hΨv_ray hr he0_norm, hΨvinv_ray (β_rad r) (hβ_pos hr).le e0 he0_norm] at h1
    have h2 := congrArg (fun v : Euc 2 => v 0) h1
    simpa [e0] using h2
  have hβ_deriv_pos {r : ℝ} (hr : 0 < r) : 0 < deriv β_rad r := by
    let g_inv (s : ℝ) : ℝ := s * radialShrink2DScaleR R_buf ε_sh ((s / (1 + ε_punc)) ^ 2)
    have hgi_cd : ContDiff ℝ ∞ g_inv :=
      contDiff_id.mul (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((((contDiff_id.div_const _).pow 2).sub contDiff_const).div_const _))))
    have hgi_der_pos : 0 < deriv g_inv (β_rad r) := by
      have hsc_pos : ε_sh ≤ radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) := by
        unfold radialShrink2DScaleR; nlinarith [hεsh_lt1, Real.smoothTransition.nonneg (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))]
      have hden_pos : 0 < R_buf ^ 2 - 1 := by nlinarith [hRbuf_gt1]
      have h1 : HasDerivAt (fun s : ℝ => ((s / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))
          (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)) (β_rad r) := by
        have ha : HasDerivAt (fun s : ℝ => s / (1 + ε_punc)) (1 / (1 + ε_punc)) (β_rad r) :=
          (hasDerivAt_id (β_rad r)).div_const (1 + ε_punc)
        have hb := (ha.pow 2).sub_const 1 |>.div_const (R_buf ^ 2 - 1)
        refine hb.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun s : ℝ => radialShrink2DScaleR R_buf ε_sh ((s / (1 + ε_punc)) ^ 2))
          ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
            (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)))) (β_rad r) := by
        unfold radialShrink2DScaleR
        have hst_cd2 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
        exact ((hasDerivAt_const (β_rad r) ε_sh).add (((hst_cd2.differentiable (by simp) _).hasDerivAt.comp (β_rad r) h1).const_mul (1 - ε_sh))).congr_deriv (by ring)
      have h3 : HasDerivAt g_inv (1 * radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) +
          β_rad r * ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
            (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1))))) (β_rad r) :=
        (hasDerivAt_id (β_rad r)).mul h2
      rw [h3.deriv]
      have hnn : 0 ≤ deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) :=
        deriv_smoothTransition_nonneg _
      have hterm2 : 0 ≤ β_rad r * ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
          (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)))) := by
        have hpos1 : 0 < β_rad r := hβ_pos hr
        have hpos2 : 0 < 1 - ε_sh := by linarith
        have hpos3 : 0 < 2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1) := by positivity
        positivity
      linarith [hεsh_pos]
    have hcomp : (fun t : ℝ => g_inv (β_rad t)) =ᶠ[𝓝 r] id := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using hβ_inv_eq ht
    have hhd : HasDerivAt (fun t : ℝ => g_inv (β_rad t)) (deriv g_inv (β_rad r) * deriv β_rad r) r :=
      (hgi_cd.differentiable (by simp) (β_rad r)).hasDerivAt.comp r
        ((hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have h1 : deriv g_inv (β_rad r) * deriv β_rad r = 1 := by
      have h2 := (hhd.congr_of_eventuallyEq hcomp.symm).unique (hasDerivAt_id r)
      exact h2
    nlinarith
  have hβ_strictMono : StrictMonoOn β_rad (Set.Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hβ_cd.continuousOn fun x hx => by
      rw [interior_Ioi] at hx; exact hβ_deriv_pos hx
  have hβ_rtiny : β_rad r_tiny = 1 + ε_punc := by
    dsimp only [β_rad]
    rw [hΨv_on_tiny (by rw [norm_smul, Real.norm_of_nonneg hrtiny_pos.le, he0_norm, mul_one]),
      smul_smul, div_mul_cancel₀ _ hrtiny_pos.ne', norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, mul_one]
  -- `Ψ_v` maps `ball 0 r_tiny` bijectively onto `ball 0 (1 + ε_punc)` and `closedBall 0 (1 + (7/4)*ε_punc)` onto itself!
  have hΨv_ball_tiny (v : Euc 2) : ‖Ψ_v v‖ < 1 + ε_punc ↔ ‖v‖ < r_tiny := by
    by_cases hv : v = 0
    · subst hv; have h0 : Ψ_v 0 = 0 := by rw [hΨv_on_tiny (by simp [hrtiny_pos.le]), smul_zero]
      simp [h0, hrtiny_pos, show (0 : ℝ) < 1 + ε_punc by linarith]
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hray := hΨv_ray hv0 (θ := ‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne'])
      rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul] at hray
      have hn : ‖Ψ_v v‖ = β_rad ‖v‖ := by
        rw [hray, norm_smul, Real.norm_of_nonneg (hβ_pos hv0).le, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne', mul_one]
      rw [hn, ← hβ_rtiny]
      exact hβ_strictMono.lt_iff_lt hv0 hrtiny_pos
  have hΨv_ball_buf (v : Euc 2) : ‖Ψ_v v‖ < 1 + (7 / 4) * ε_punc ↔ ‖v‖ < 1 + (7 / 4) * ε_punc := by
    by_cases hge : 1 + (7 / 4) * ε_punc ≤ ‖v‖
    · rw [(hΨv_out hge).1]
    · push Not at hge
      constructor
      · intro _; exact hge
      · intro _; by_contra hge2; push Not at hge2
        have h1 := hΨv_left v; rw [(hΨv_out hge2).2] at h1; rw [h1] at hge2; linarith
  -- Step 4: Global `C^∞` sphere diffeomorphism `Ψ_rad : S² → S²` via South-pole chart `childBWireStereoSouth` on `γ_punc`!
  let q_S (v : Euc 2) : Euc 2 := childBWireStereoSouth (γ_punc v)
  have hqS_cd : ContDiffOn ℝ ∞ q_S (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)) :=
    contDiffOn_childBWireStereoSouth.comp hγ_cd fun v hv => by
      have hlt := hγ_neck v (by rwa [Metric.mem_ball, dist_zero_right] at hv)
      change -1 < (γ_punc v) 2; linarith [(abs_lt.mp hlt).1]
  have hqS_inv (v : Euc 2) (hv : ‖v‖ < 1 + (5 / 2) * ε_punc) : childBWireInvStereoSouth (q_S v) = γ_punc v :=
    childBWireInvStereoSouth_stereo (hγ_sphere v hv) (by linarith [(abs_lt.mp (hγ_neck v hv)).1])
  have hqS_inj : Set.InjOn q_S (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    apply hγ_inj hv₁ hv₂
    rw [← hqS_inv v₁ (by rw [mem_closedBall_zero_iff] at hv₁; linarith),
        ← hqS_inv v₂ (by rw [mem_closedBall_zero_iff] at hv₂; linarith), hEq]
  have hqS_bij (v : Euc 2) (hv : ‖v‖ < 1 + (5 / 2) * ε_punc) : Function.Bijective (fderiv ℝ q_S v) := by
    have hev : γ_punc =ᶠ[𝓝 v] childBWireInvStereoSouth ∘ q_S := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])] with x hx
      exact (hqS_inv x (by rwa [Metric.mem_ball, dist_zero_right] at hx)).symm
    have hq_d : DifferentiableAt ℝ q_S v :=
      (hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ γ_punc v = (fderiv ℝ childBWireInvStereoSouth (q_S v)).comp (fderiv ℝ q_S v) := by
      rw [hev.fderiv_eq, fderiv_comp v (contDiff_childBWireInvStereoSouth.differentiable (by simp) _) hq_d]
    have hinj : Function.Injective (fderiv ℝ q_S v) := by
      intro x₁ x₂ hx; apply hγ_imm v hv; rw [hfd_eq]; simp [hx]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Open image `W_2 := q_S '' ball 0 (1 + 2 * ε_punc)` and `ContDiffOn ℝ ∞` global inverse `q_S_inv`!
  let W_2 : Set (Euc 2) := q_S '' Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)
  let q_S_inv (w : Euc 2) : Euc 2 :=
    if h : ∃ v ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc), q_S v = w then Classical.choose h else 0
  have hqSinv_spec {v : Euc 2} (hv : v ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)) :
      q_S_inv (q_S v) = v := by
    have hex : ∃ v' ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc), q_S v' = q_S v := ⟨v, hv, rfl⟩
    have hch := Classical.choose_spec hex
    dsimp only [q_S_inv]; rw [dif_pos hex]
    exact hqS_inj (Metric.ball_subset_closedBall hch.1) (Metric.ball_subset_closedBall hv) hch.2
  have hW2_open_and_cd : IsOpen W_2 ∧ ContDiffOn ℝ ∞ q_S_inv W_2 := by
    have hpt : ∀ w ∈ W_2, ∃ U : Set (Euc 2), IsOpen U ∧ w ∈ U ∧ U ⊆ W_2 ∧ ContDiffOn ℝ ∞ q_S_inv U := by
      rintro _ ⟨v, hv, rfl⟩
      have hv_lt : ‖v‖ < 1 + (5 / 2) * ε_punc := by rw [Metric.mem_ball, dist_zero_right] at hv; linarith
      have hq_cdAt : ContDiffAt ℝ ∞ q_S v :=
        hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
      let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ q_S v).toLinearMap (hqS_bij v hv_lt)).toContinuousLinearEquiv
      have hfd : HasFDerivAt q_S (L : Euc 2 →L[ℝ] Euc 2) v := by
        have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ q_S v := ContinuousLinearMap.ext fun _ => rfl
        rw [this]; exact (hq_cdAt.differentiableAt (by simp)).hasFDerivAt
      let ph := hq_cdAt.toOpenPartialHomeomorph q_S hfd (by simp)
      let V : Set (Euc 2) := ph.source ∩ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)
      have hV_open : IsOpen V := ph.open_source.inter Metric.isOpen_ball
      have hv_V : v ∈ V := ⟨hq_cdAt.mem_toOpenPartialHomeomorph_source hfd (by simp), hv⟩
      let U : Set (Euc 2) := ph '' V
      have hU_open : IsOpen U := ph.isOpen_image_of_subset_source hV_open inter_subset_left
      have hU_sub : U ⊆ W_2 := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.2, rfl⟩
      have hU_eq : ∀ w ∈ U, q_S_inv w = ph.symm w := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_src : x ∈ ph.source := hx.1
        change q_S_inv (q_S x) = ph.symm (ph x)
        rw [hqSinv_spec hx.2, ph.left_inv hx_src]
      have hU_cd : ContDiffOn ℝ ∞ q_S_inv U := by
        intro w hw
        rcases hw with ⟨x, hx, rfl⟩
        have hph_symm : ContDiffAt ℝ ∞ ph.symm (ph x) := by
          -- `ph.symm` is `ContDiffAt` at every `ph x` since `q_S` has bijective `fderiv` at `x`!
          have hx_lt : ‖x‖ < 1 + (5 / 2) * ε_punc := by have h := Metric.mem_ball.mp hx.2; rw [dist_zero_right] at h; linarith
          have hqx_cdAt : ContDiffAt ℝ ∞ q_S x :=
            hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
          let Lx : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ q_S x).toLinearMap (hqS_bij x hx_lt)).toContinuousLinearEquiv
          have hfdx : HasFDerivAt q_S (Lx : Euc 2 →L[ℝ] Euc 2) x := by
            have : (Lx : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ q_S x := ContinuousLinearMap.ext fun _ => rfl
            rw [this]; exact (hqx_cdAt.differentiableAt (by simp)).hasFDerivAt
          let phx := hqx_cdAt.toOpenPartialHomeomorph q_S hfdx (by simp)
          have hcd_loc : ContDiffAt ℝ ∞ phx.symm (q_S x) := hqx_cdAt.to_localInverse hfdx (by simp)
          have hev_loc : ph.symm =ᶠ[𝓝 (q_S x)] phx.symm := by
            have hopen_good : IsOpen (ph.target ∩ (phx.target ∩ phx.symm ⁻¹' ph.source)) :=
              ph.open_target.inter (phx.continuousOn_invFun.isOpen_inter_preimage phx.open_target ph.open_source)
            have hmem_good : q_S x ∈ ph.target ∩ (phx.target ∩ phx.symm ⁻¹' ph.source) :=
              ⟨ph.map_source hx.1, hqx_cdAt.image_mem_toOpenPartialHomeomorph_target hfdx (by simp), by
                change phx.symm (phx x) ∈ ph.source
                rw [phx.left_inv (hqx_cdAt.mem_toOpenPartialHomeomorph_source hfdx (by simp))]; exact hx.1⟩
            filter_upwards [hopen_good.mem_nhds hmem_good] with y ⟨hy_ph, hy_phx, hy_src⟩
            have h1 : ph (phx.symm y) = y := phx.right_inv hy_phx
            change ph.symm y = phx.symm y
            conv_lhs => rw [← h1]
            exact ph.left_inv hy_src
          exact hcd_loc.congr_of_eventuallyEq hev_loc
        have hev : q_S_inv =ᶠ[𝓝 (ph x)] ph.symm := by
          filter_upwards [hU_open.mem_nhds ⟨x, hx, rfl⟩] with y hy using hU_eq y hy
        exact (hph_symm.congr_of_eventuallyEq hev).contDiffWithinAt
      exact ⟨U, hU_open, ⟨v, hv_V, rfl⟩, hU_sub, hU_cd⟩
    constructor
    · rw [isOpen_iff_mem_nhds]; intro w hw
      obtain ⟨U, hU_open, hwU, hU_sub, _⟩ := hpt w hw
      exact mem_of_superset (hU_open.mem_nhds hwU) hU_sub
    · intro w hw
      obtain ⟨U, hU_open, hwU, _, hU_cd⟩ := hpt w hw
      exact (hU_cd.contDiffAt (hU_open.mem_nhds hwU)).contDiffWithinAt
  -- Define global `Ψ_rad : Euc 3 → Euc 3` (equal to `γ_punc ∘ Ψ_v ∘ q_S_inv ∘ childBWireStereoSouth` on `|y 2| < 1/2 ∧ π_S y ∈ W_2`, and `y` elsewhere)!
  let Ψ_rad (y : Euc 3) : Euc 3 :=
    if |y 2| < 1 / 2 ∧ childBWireStereoSouth y ∈ W_2 then γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth y))) else y
  have hΨrad_on_γ {v : Euc 2} (hv : ‖v‖ < 1 + 2 * ε_punc) : Ψ_rad (γ_punc v) = γ_punc (Ψ_v v) := by
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc) := by rwa [Metric.mem_ball, dist_zero_right]
    have hcond : |(γ_punc v) 2| < 1 / 2 ∧ childBWireStereoSouth (γ_punc v) ∈ W_2 :=
      ⟨hγ_neck v (by linarith), ⟨v, hv_ball, rfl⟩⟩
    dsimp only [Ψ_rad]; rw [if_pos hcond]; change γ_punc (Ψ_v (q_S_inv (q_S v))) = _; rw [hqSinv_spec hv_ball]
  have hΨrad_fix_out {y : Euc 3} (hy_norm : ‖y‖ = 1) (hy_out : y ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)) :
      Ψ_rad y = y := by
    dsimp only [Ψ_rad]
    split_ifs with h
    · rcases h.2 with ⟨v, hv, hvEq⟩
      have hvinv : q_S_inv (childBWireStereoSouth y) = v := by rw [← hvEq]; exact hqSinv_spec hv
      rw [hvinv]
      have hy_eq : y = γ_punc v := by
        have hlt : ‖v‖ < 1 + (5 / 2) * ε_punc := by rw [Metric.mem_ball, dist_zero_right] at hv; linarith
        have h1 := childBWireInvStereoSouth_stereo hy_norm (by linarith [(abs_lt.mp h.1).1])
        rw [← h1, ← hvEq, hqS_inv v hlt]
      have hv_ge : 1 + (7 / 4) * ε_punc ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hy_out ⟨v, mem_closedBall_zero_iff.mpr hlt.le, hy_eq.symm⟩
      rw [(hΨv_out hv_ge).1, ← hy_eq]
    · rfl
  have hΨrad_norm {y : Euc 3} (hy : ‖y‖ = 1) : ‖Ψ_rad y‖ = 1 := by
    by_cases hin : y ∈ γ_punc '' Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)
    · rcases hin with ⟨v, hv, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hv
      rw [hΨrad_on_γ hv]
      have hlt : ‖Ψ_v v‖ < 1 + (5 / 2) * ε_punc := by
        by_cases hge : 1 + (7 / 4) * ε_punc ≤ ‖v‖
        · rw [(hΨv_out hge).1]; linarith
        · push Not at hge; linarith [(hΨv_ball_buf v).mpr hge]
      exact hγ_sphere (Ψ_v v) hlt
    · rw [hΨrad_fix_out hy fun h => hin (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) h)]; exact hy
  have hΨrad_inj : Set.InjOn Ψ_rad {y : Euc 3 | ‖y‖ = 1} := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_cases h1 : y₁ ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) <;>
    by_cases h2 : y₂ ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
    · rcases h1 with ⟨v₁, hv₁, rfl⟩; rcases h2 with ⟨v₂, hv₂, rfl⟩
      rw [mem_closedBall_zero_iff] at hv₁ hv₂
      rw [hΨrad_on_γ (by linarith), hΨrad_on_γ (by linarith)] at hEq
      have hle1 : ‖Ψ_v v₁‖ ≤ 1 + 2 * ε_punc := by
        rcases lt_or_eq_of_le hv₁ with hlt | heq
        · linarith [(hΨv_ball_buf v₁).mpr hlt]
        · rw [(hΨv_out heq.ge).1]; linarith
      have hle2 : ‖Ψ_v v₂‖ ≤ 1 + 2 * ε_punc := by
        rcases lt_or_eq_of_le hv₂ with hlt | heq
        · linarith [(hΨv_ball_buf v₂).mpr hlt]
        · rw [(hΨv_out heq.ge).1]; linarith
      have hvEq := hγ_inj (mem_closedBall_zero_iff.mpr hle1) (mem_closedBall_zero_iff.mpr hle2) hEq
      have := congrArg Ψ_v_inv hvEq; rw [hΨv_left, hΨv_left] at this; rw [this]
    · rcases h1 with ⟨v₁, hv₁, rfl⟩; rw [mem_closedBall_zero_iff] at hv₁
      rw [hΨrad_on_γ (by linarith), hΨrad_fix_out hy₂ h2] at hEq
      have hle1 : ‖Ψ_v v₁‖ ≤ 1 + (7 / 4) * ε_punc := by
        rcases lt_or_eq_of_le hv₁ with hlt | heq
        · exact ((hΨv_ball_buf v₁).mpr hlt).le
        · rw [(hΨv_out heq.ge).1]; exact heq.le
      exact False.elim (h2 ⟨Ψ_v v₁, mem_closedBall_zero_iff.mpr hle1, hEq⟩)
    · rcases h2 with ⟨v₂, hv₂, rfl⟩; rw [mem_closedBall_zero_iff] at hv₂
      rw [hΨrad_fix_out hy₁ h1, hΨrad_on_γ (by linarith)] at hEq
      have hle2 : ‖Ψ_v v₂‖ ≤ 1 + (7 / 4) * ε_punc := by
        rcases lt_or_eq_of_le hv₂ with hlt | heq
        · exact ((hΨv_ball_buf v₂).mpr hlt).le
        · rw [(hΨv_out heq.ge).1]; exact heq.le
      exact False.elim (h1 ⟨Ψ_v v₂, mem_closedBall_zero_iff.mpr hle2, hEq.symm⟩)
    · rw [hΨrad_fix_out hy₁ h1, hΨrad_fix_out hy₂ h2] at hEq; exact hEq
  -- Step 5: Compose `σ := Ψ_rad ∘ σ_tiny` and verify smoothness, immersion, collar, range, and two-ball agreement!
  let σ (u : Euc 2) : Euc 3 := Ψ_rad (σ_tiny u)
  -- Local smoothness and injective `fderiv` of `σ` at every `u ∈ ball 0 (1 + δ_σ)`:
  have hK_buf_cl : IsClosed (γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)) :=
    ((isCompact_closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)).image_of_continuousOn
      (hγ_cd.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))).isClosed
  have hσ_cd_and_imm : ∀ u, ‖u‖ < 1 + δ_σ → ContDiffAt ℝ ∞ σ u ∧ Function.Injective (fderiv ℝ σ u) := by
    intro u hu
    have hσt_at : ContDiffAt ℝ ∞ σ_tiny u :=
      hσtiny_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
    by_cases hin : σ_tiny u ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
    · -- Inside the open chart `U_2 = {y | |y 2| < 1/2 ∧ childBWireStereoSouth y ∈ W_2}`, `σ = γ_punc ∘ Ψ_v ∘ q_S_inv ∘ childBWireStereoSouth ∘ σ_tiny`!
      rcases hin with ⟨v, hv, hvEq⟩
      rw [mem_closedBall_zero_iff] at hv
      have hopen_U2 : IsOpen {y : Euc 3 | |y 2| < 1 / 2 ∧ childBWireStereoSouth y ∈ W_2} := by
        have h1 : IsOpen {y : Euc 3 | |y 2| < 1 / 2} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const
        have hcont : ContinuousOn childBWireStereoSouth {y : Euc 3 | |y 2| < 1 / 2} :=
          contDiffOn_childBWireStereoSouth.continuousOn.mono fun y hy => by
            have hy' : |y 2| < 1 / 2 := hy
            change -1 < y 2; linarith [(abs_lt.mp hy').1]
        exact hcont.isOpen_inter_preimage h1 hW2_open_and_cd.1
      have hmem_U2 : σ_tiny u ∈ {y : Euc 3 | |y 2| < 1 / 2 ∧ childBWireStereoSouth y ∈ W_2} := by
        rw [← hvEq]; exact ⟨hγ_neck v (by linarith), ⟨v, by rw [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩⟩
      have hev : σ =ᶠ[𝓝 u] fun x => γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny x)))) := by
        filter_upwards [(hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2))] with x hx
        have hx' : |(σ_tiny x) 2| < 1 / 2 ∧ childBWireStereoSouth (σ_tiny x) ∈ W_2 := hx
        simp only [σ, Ψ_rad, hx', ↓reduceIte]
      have hst_cdAt : ContDiffAt ℝ ∞ childBWireStereoSouth (σ_tiny u) :=
        contDiffOn_childBWireStereoSouth.contDiffAt ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
          (by change -1 < (σ_tiny u) 2; linarith [(abs_lt.mp hmem_U2.1).1]))
      have hqinv_cdAt : ContDiffAt ℝ ∞ q_S_inv (childBWireStereoSouth (σ_tiny u)) :=
        hW2_open_and_cd.2.contDiffAt (hW2_open_and_cd.1.mem_nhds hmem_U2.2)
      have hqinv_val : q_S_inv (childBWireStereoSouth (σ_tiny u)) = v := by
        rw [← hvEq]; exact hqSinv_spec (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      have hΨv_lt : ‖Ψ_v v‖ < 1 + (5 / 2) * ε_punc := by
        rcases lt_or_eq_of_le hv with hlt | heq
        · linarith [(hΨv_ball_buf v).mpr hlt]
        · rw [(hΨv_out heq.ge).1]; linarith
      have hγ_cdAt : ContDiffAt ℝ ∞ γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny u)))) := by
        rw [hqinv_val]; exact hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
      have hstσ_cd : ContDiffAt ℝ ∞ (fun x => childBWireStereoSouth (σ_tiny x)) u := hst_cdAt.comp u hσt_at
      have hmid_cd : ContDiffAt ℝ ∞ (fun x => q_S_inv (childBWireStereoSouth (σ_tiny x))) u :=
        hqinv_cdAt.comp u hstσ_cd
      have hψmid_cd : ContDiffAt ℝ ∞ (fun x => Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny x)))) u :=
        hΨv_cd.contDiffAt.comp u hmid_cd
      have hcomp_cd : ContDiffAt ℝ ∞ (fun x => γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny x))))) u :=
        hγ_cdAt.comp u hψmid_cd
      refine ⟨hcomp_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      -- Chain rule: `fderiv (q_S_inv ∘ childBWireStereoSouth ∘ σ_tiny) u` is injective because `q_S ∘ q_S_inv = id` and `childBWireInvStereoSouth ∘ childBWireStereoSouth = id` on `S²`!
      have hleft_eq : (fun x => q_S (q_S_inv (childBWireStereoSouth (σ_tiny x)))) =ᶠ[𝓝 u] fun x => childBWireStereoSouth (σ_tiny x) := by
        filter_upwards [hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2)] with x hx
        rcases hx.2 with ⟨vx, hvx, hvxEq⟩
        rw [← hvxEq, hqSinv_spec hvx]
      have hright_eq : (fun x => childBWireInvStereoSouth (childBWireStereoSouth (σ_tiny x))) =ᶠ[𝓝 u] σ_tiny := by
        filter_upwards [Filter.inter_mem (hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2))
          (Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : Euc 2) (1 + δ_σ) by rwa [Metric.mem_ball, dist_zero_right]))] with x ⟨hxU, hxB⟩
        exact childBWireInvStereoSouth_stereo (hσtiny_norm x (by rwa [Metric.mem_ball, dist_zero_right] at hxB))
          (by linarith [(abs_lt.mp hxU.1).1])
      have hmid_inj : Function.Injective (fderiv ℝ (fun x => q_S_inv (childBWireStereoSouth (σ_tiny x))) u) := by
        have hq_cdAt_v : ContDiffAt ℝ ∞ q_S (q_S_inv (childBWireStereoSouth (σ_tiny u))) := by
          rw [hqinv_val]; exact hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
        have h1 : fderiv ℝ (fun x => childBWireStereoSouth (σ_tiny x)) u =
            (fderiv ℝ q_S (q_S_inv (childBWireStereoSouth (σ_tiny u)))).comp
              (fderiv ℝ (fun x => q_S_inv (childBWireStereoSouth (σ_tiny x))) u) := by
          rw [← hleft_eq.fderiv_eq]
          exact ((hq_cdAt_v.differentiableAt (by simp)).hasFDerivAt.comp u (hmid_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        have h2 : fderiv ℝ σ_tiny u =
            (fderiv ℝ childBWireInvStereoSouth (childBWireStereoSouth (σ_tiny u))).comp
              (fderiv ℝ (fun x => childBWireStereoSouth (σ_tiny x)) u) := by
          rw [← hright_eq.fderiv_eq]
          exact ((contDiff_childBWireInvStereoSouth.differentiable (by simp) _).hasFDerivAt.comp u
            (hstσ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        intro w₁ w₂ hw
        apply hσtiny_imm u hu
        rw [h2, h1]; simp [hw]
      have hfd_tot : HasFDerivAt (fun x => γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny x)))))
          ((fderiv ℝ γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny u))))).comp
            ((fderiv ℝ Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny u)))).comp
              (fderiv ℝ (fun x => q_S_inv (childBWireStereoSouth (σ_tiny x))) u))) u :=
        (hγ_cdAt.differentiableAt (by simp)).hasFDerivAt.comp u
          ((hΨv_cd.differentiable (by simp) _).hasFDerivAt.comp u (hmid_cd.differentiableAt (by simp)).hasFDerivAt)
      rw [hfd_tot.fderiv]
      have hγi : Function.Injective (fderiv ℝ γ_punc (Ψ_v (q_S_inv (childBWireStereoSouth (σ_tiny u))))) := by
        rw [hqinv_val]; exact hγ_imm (Ψ_v v) hΨv_lt
      exact hγi.comp ((hΨv_bij_fderiv _).1.comp hmid_inj)
    · -- Outside the compact `γ_punc(closedBall 0 (1 + (7/4)*ε_punc))`, `σ = σ_tiny` identically on a neighborhood!
      have hev : σ =ᶠ[𝓝 u] σ_tiny := by
        filter_upwards [Filter.inter_mem (hσt_at.continuousAt.preimage_mem_nhds (hK_buf_cl.isOpen_compl.mem_nhds hin))
          (Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : Euc 2) (1 + δ_σ) by rwa [Metric.mem_ball, dist_zero_right]))] with x ⟨hxOut, hxB⟩
        exact hΨrad_fix_out (hσtiny_norm x (by rwa [Metric.mem_ball, dist_zero_right] at hxB)) hxOut
      exact ⟨hσt_at.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq]; exact hσtiny_imm u hu⟩
  -- Step 6: Pick `δ_col ∈ (0, 1/8]` small enough that `γ_rad(ρ) := β_rad (r_rad ρ) < 1 + (7/4)*ε_punc` on `[1 - δ_col, 1 + δ_σ/2]`!
  let γ_rad (ρ : ℝ) : ℝ := β_rad (r_rad ρ)
  have hγrad_1 : γ_rad 1 = 1 + ε_punc := by dsimp only [γ_rad]; rw [hrrad_1, hβ_rtiny]
  have hγrad_cont1 : ContinuousAt γ_rad 1 :=
    (hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds (show r_rad 1 ∈ Set.Ioi (0 : ℝ) from hrrad_pos 1 zero_lt_one))).continuousAt.comp
      (hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one))).continuousAt
  obtain ⟨δ_col0, hδc0_pos, hδc0_lt⟩ := Metric.continuousAt_iff.mp hγrad_cont1 ((3 / 4) * ε_punc) (by positivity)
  let δ_col : ℝ := min (1 / 8) (δ_col0 / 2)
  have hδcol_pos : 0 < δ_col := lt_min (by norm_num) (half_pos hδc0_pos)
  have hδcol_le : δ_col ≤ 1 / 8 := min_le_left _ _
  have hγrad_cd : ContDiffOn ℝ ∞ γ_rad (Set.Ioo (1 - 2 * δ_col) (1 + δ_σ)) :=
    hβ_cd.comp (hrrad_cd.mono fun ρ hρ => by change 0 < ρ; linarith [hρ.1, hδcol_le])
      fun ρ hρ => hrrad_pos ρ (by linarith [hρ.1, hδcol_le])
  have hγrad_deriv_neg : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → deriv γ_rad ρ < 0 := by
    intro ρ hlo _
    have hρ0 : 0 < ρ := by linarith
    have hhd : HasDerivAt γ_rad (deriv β_rad (r_rad ρ) * deriv r_rad ρ) ρ :=
      ((hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds (hrrad_pos ρ hρ0))).differentiableAt (by simp)).hasDerivAt.comp ρ
        ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hρ0)).differentiableAt (by simp)).hasDerivAt
    rw [hhd.deriv]
    exact mul_neg_of_pos_of_neg (hβ_deriv_pos (hrrad_pos ρ hρ0)) (hrrad_deriv_neg ρ (by linarith) (by linarith))
  have hγrad_strictAnti : StrictAntiOn γ_rad (Set.Icc (1 - δ_col) (1 + δ_σ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hγrad_cd.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      fun x hx => by rw [interior_Icc] at hx; exact hγrad_deriv_neg x hx.1.le hx.2.le
  have hγrad_lt_buf : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → γ_rad ρ < 1 + (7 / 4) * ε_punc := by
    intro ρ hlo hhi
    by_cases h1 : ρ ≤ 1
    · have hd : dist ρ 1 < δ_col0 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right (1 / 8 : ℝ) (δ_col0 / 2)]
      have h := hδc0_lt hd; rw [Real.dist_eq, hγrad_1, abs_lt] at h; linarith
    · push Not at h1
      have hlt := hγrad_strictAnti ⟨by linarith, by linarith⟩ ⟨hlo, hhi⟩ h1
      rw [hγrad_1] at hlt; linarith
  have hσ_collar : ∀ u, 1 - δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_σ / 2 →
      σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u)) := by
    intro u hlo hhi
    have hu0 : 0 < ‖u‖ := by linarith
    have hout := hσtiny_out u (by linarith) (by linarith)
    have hrm : r_rad ‖u‖ < r_dom / 2 := hrrad_small ‖u‖ (by linarith) (by linarith)
    have hv_dom : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_dom := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hrrad_pos _ hu0).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]; linarith
    have hv_lt2 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ < 1 + 2 * ε_punc := by
      rw [norm_smul, Real.norm_of_nonneg (hrrad_pos _ hu0).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
      have : r_dom ≤ 1 / 2 := min_le_left _ _
      linarith
    dsimp only [σ]
    rw [hout, hg_inv _ hv_dom, hΨrad_on_γ hv_lt2,
      hΨv_ray (hrrad_pos _ hu0) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne'])]
  -- Exact range of `σ` on `closedBall 0 1`:
  have hσ_range : ∀ p : Euc 3, ‖p‖ = 1 →
      (p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p ∉ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc)) := by
    intro p hp
    -- `Ψ_rad` is a bijection on `S²` mapping `γ_punc '' ball 0 r_tiny` onto `γ_punc '' ball 0 (1 + ε_punc)`!
    have hΨ_surj : ∀ y : Euc 3, ‖y‖ = 1 → ∃ x : Euc 3, ‖x‖ = 1 ∧ Ψ_rad x = y := by
      intro y hy
      by_cases hin : y ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
      · rcases hin with ⟨w, hw, rfl⟩; rw [mem_closedBall_zero_iff] at hw
        have hlt : ‖Ψ_v_inv w‖ < 1 + 2 * ε_punc := by
          rcases lt_or_eq_of_le hw with hlt' | heq
          · have : ‖Ψ_v (Ψ_v_inv w)‖ < 1 + (7 / 4) * ε_punc := by rwa [hΨv_right]
            linarith [(hΨv_ball_buf (Ψ_v_inv w)).mp this]
          · rw [(hΨv_out heq.ge).2]; linarith
        refine ⟨γ_punc (Ψ_v_inv w), hγ_sphere _ (by linarith), ?_⟩
        rw [hΨrad_on_γ hlt, hΨv_right]
      · exact ⟨y, hy, hΨrad_fix_out hy hin⟩
    obtain ⟨p0, hp0_norm, hp0_eq⟩ := hΨ_surj p hp
    have htiny_eq : (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny =
        γ_punc '' Metric.ball (0 : Euc 2) r_tiny := by
      ext y; constructor <;> rintro ⟨v, hv, rfl⟩
      · exact ⟨v, hv, (hg_inv v (Metric.ball_subset_ball (by linarith) hv)).symm⟩
      · exact ⟨v, hv, hg_inv v (Metric.ball_subset_ball (by linarith) hv)⟩
    have hmem_iff_p0 : p ∈ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc) ↔ p0 ∈ γ_punc '' Metric.ball (0 : Euc 2) r_tiny := by
      constructor
      · rintro ⟨w, hw, hwEq⟩
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hv_lt : ‖Ψ_v_inv w‖ < r_tiny := (hΨv_ball_tiny (Ψ_v_inv w)).mp (by rwa [hΨv_right])
        have h1 : Ψ_rad (γ_punc (Ψ_v_inv w)) = p := by
          rw [hΨrad_on_γ (by have : r_dom ≤ 1 / 2 := min_le_left _ _; linarith), hΨv_right, hwEq]
        have hp0_is : p0 = γ_punc (Ψ_v_inv w) :=
          hΨrad_inj hp0_norm (hγ_sphere _ (by have : r_dom ≤ 1 / 2 := min_le_left _ _; linarith)) (hp0_eq.trans h1.symm)
        exact ⟨Ψ_v_inv w, by rwa [Metric.mem_ball, dist_zero_right], hp0_is.symm⟩
      · rintro ⟨v, hv, hvEq⟩
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hw_lt : ‖Ψ_v v‖ < 1 + ε_punc := (hΨv_ball_tiny v).mpr hv
        refine ⟨Ψ_v v, by rwa [Metric.mem_ball, dist_zero_right], ?_⟩
        rw [← hp0_eq, ← hvEq, hΨrad_on_γ (by have : r_dom ≤ 1 / 2 := min_le_left _ _; linarith)]
    have hmem_σ : p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p0 ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 := by
      constructor
      · rintro ⟨u, hu, huEq⟩
        have h1 : σ_tiny u = p0 :=
          hΨrad_inj (hσtiny_norm u (by rw [mem_closedBall_zero_iff] at hu; linarith)) hp0_norm (huEq.trans hp0_eq.symm)
        exact ⟨u, hu, h1⟩
      · rintro ⟨u, hu, huEq⟩
        exact ⟨u, hu, by change Ψ_rad (σ_tiny u) = p; rw [huEq, hp0_eq]⟩
    rw [hmem_σ, hmem_iff_p0, ← htiny_eq]
    exact hσtiny_range p0 hp0_norm
  -- Exact cap agreement on `ball (c_s s) (R_s s + δ_s s)` (`σ = σ_tiny` there since `|z| > 1/2`!)
  have hCap_eq : ∀ s z (hz : z ∈ Metric.ball (Cap.c_s s) (Cap.R_s s + Cap.δ_s s)),
      σ z = (swarmContractionCapParam s ⟨Cap.φ_s s z, mem_closedBall_zero_iff.mpr (Cap.hφ_le1 s z hz)⟩).1 := by
    intro s z hz
    have hz_half : ‖z‖ < 1 / 2 := by
      have h := Cap.hBall_half s (Metric.ball_subset_closedBall hz)
      rwa [Metric.mem_ball, dist_zero_right] at h
    have hσt : σ_tiny z = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z)) :=
      hσtiny_in z hz_half.le
    have hnot : σ_tiny z ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) := by
      rintro ⟨v, hv, hvEq⟩
      rw [mem_closedBall_zero_iff] at hv
      have hlt := hγ_neck v (by linarith)
      have hgt := Cap.hZ_gt_half s z hz
      rw [← hσt, ← hvEq] at hgt; linarith
    dsimp only [σ]
    rw [hΨrad_fix_out (hσtiny_norm z (by linarith)) hnot, hσt]
    exact Cap.hCap_eq s z hz
  have hCap_mem_iff : ∀ (s : Bool) (u : ClosedD2) (v : ClosedD2),
      σ u.1 = (swarmContractionCapParam s v).1 →
      (‖(v : Euc 2)‖ < 1 / 2 - r₀ ↔ u.1 ∈ Metric.ball (Cap.c_s s) (Cap.R_s s)) := by
    intro s u v hEq
    -- Since `|(swarmContractionCapParam s v).1 2| ≥ 1/2`, `σ u.1` is outside `γ_punc`, so `σ u.1 = σ_tiny u.1`!
    have hv_z : (1 / 2 : ℝ) ≤ |(swarmContractionCapParam s v).1 2| := by
      have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hsq : 1 / 4 ≤ 1 - (3 / 4 : ℝ) * ‖(v : Euc 2)‖ ^ 2 := by nlinarith [norm_nonneg (v : Euc 2)]
      have hrt : 1 / 2 ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(v : Euc 2)‖ ^ 2) := by
        have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
        rw [this]; exact Real.sqrt_le_sqrt hsq
      cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)] <;> linarith
    have hσt_eq : σ_tiny u.1 = (swarmContractionCapParam s v).1 := by
      have hnot : (swarmContractionCapParam s v).1 ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) := by
        rintro ⟨w, hw, hwEq⟩
        rw [mem_closedBall_zero_iff] at hw
        have hlt := hγ_neck w (by linarith)
        rw [hwEq] at hlt; linarith
      have hfix : Ψ_rad (swarmContractionCapParam s v).1 = (swarmContractionCapParam s v).1 :=
        hΨrad_fix_out (mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s v).2) hnot
      exact hΨrad_inj (hσtiny_norm u.1 (by have := mem_closedBall_zero_iff.mp u.2; linarith))
        (mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s v).2) (hEq.trans hfix.symm)
    constructor
    · intro hv_lt
      -- `v ∈ ball 0 (1/2 - r₀) = φ_s s '' ball (c_s s) (R_s s)` → pick `z ∈ ball (c_s s) (R_s s)` with `σ z = (swarmContractionCapParam s v).1`!
      have hv_mem : v.1 ∈ Cap.φ_s s '' Metric.ball (Cap.c_s s) (Cap.R_s s) := by
        rw [Cap.hφ_image_open]; rwa [Metric.mem_ball, dist_zero_right]
      rcases hv_mem with ⟨z, hz, hzEq⟩
      have hz_o := Metric.ball_subset_ball (by linarith [Cap.hδ_pos s]) hz
      have hσz := hCap_eq s z hz_o
      have hsub_eq : (⟨Cap.φ_s s z, mem_closedBall_zero_iff.mpr (Cap.hφ_le1 s z hz_o)⟩ : ClosedD2) = v :=
        Subtype.ext hzEq
      rw [hsub_eq] at hσz
      have hz_lt1 : ‖z‖ ≤ 1 + δ_σ / 2 := by
        have h := Cap.hBall_half s (Metric.ball_subset_closedBall hz_o)
        rw [Metric.mem_ball, dist_zero_right] at h; linarith
      have hu_lt1 : ‖u.1‖ ≤ 1 + δ_σ / 2 := by have := mem_closedBall_zero_iff.mp u.2; linarith
      have huz : u.1 = z := by
        have h1 : σ_tiny z = σ_tiny u.1 := by
          have hz_half : ‖z‖ < 1 / 2 := by
            have h := Cap.hBall_half s (Metric.ball_subset_closedBall hz_o)
            rwa [Metric.mem_ball, dist_zero_right] at h
          rw [hσt_eq, ← Cap.hCap_eq s z hz_o, ← hsub_eq]; exact hσtiny_in z hz_half.le
        exact (hσtiny_inj (mem_closedBall_zero_iff.mpr hz_lt1) (mem_closedBall_zero_iff.mpr hu_lt1) h1).symm
      rwa [huz]
    · intro hu_ball
      have hu_half : ‖u.1‖ < 1 / 2 := by
        have h := Cap.hBall_half s (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [Cap.hδ_pos s]) hu_ball))
        rwa [Metric.mem_ball, dist_zero_right] at h
      rw [hσtiny_in u.1 hu_half.le] at hσt_eq
      exact (Cap.hMem_iff s u.1 v hσt_eq).2.mpr hu_ball
  exact ⟨{
    σ := σ
    δ_σ := δ_σ
    δ_col := δ_col
    γ_rad := γ_rad
    hδσ_pos := hδσ_pos
    hδσ_le := hδσ_le
    hδcol_pos := hδcol_pos
    hδcol_lt := hδcol_le
    hγrad_cd := hγrad_cd
    hγrad_1 := hγrad_1
    hγrad_deriv_neg := hγrad_deriv_neg
    hγrad_strictAnti := hγrad_strictAnti
    hγrad_bounds := fun ρ hlo hhi =>
      ⟨by rcases eq_or_lt_of_le hhi with rfl | hlt
          · rw [hγrad_1]
          · rw [← hγrad_1]; exact (hγrad_strictAnti ⟨hlo, by linarith⟩ ⟨by linarith, by linarith⟩ hlt).le,
       hγrad_lt_buf ρ hlo (by linarith)⟩
    hγrad_ext_bounds := fun ρ hlo hhi =>
      ⟨hβ_pos (hrrad_pos ρ (by linarith)), hγrad_lt_buf ρ hlo hhi⟩
    hσ_cd := fun u hu => (hσ_cd_and_imm u (by rwa [Metric.mem_ball, dist_zero_right] at hu)).1.contDiffWithinAt
    hσ_sphere := fun u hu => hΨrad_norm (hσtiny_norm u hu)
    hσ_imm := fun u hu => (hσ_cd_and_imm u hu).2
    hσ_inj := fun u₁ hu₁ u₂ hu₂ hEq =>
      hσtiny_inj hu₁ hu₂ (hΨrad_inj (hσtiny_norm u₁ (by rw [mem_closedBall_zero_iff] at hu₁; linarith))
        (hσtiny_norm u₂ (by rw [mem_closedBall_zero_iff] at hu₂; linarith)) hEq)
    hσ_collar := hσ_collar
    hσ_range := hσ_range
    c_s := Cap.c_s
    R_s := Cap.R_s
    δ_s := Cap.δ_s
    φ_s := Cap.φ_s
    hR_pos := Cap.hR_pos
    hδ_pos := Cap.hδ_pos
    hBall_half := Cap.hBall_half
    hBalls_disj := Cap.hBalls_disj
    hφ_cd := Cap.hφ_cd
    hφ_bij := Cap.hφ_bij
    hφ_inj := Cap.hφ_inj
    hφ_image := Cap.hφ_image
    hφ_image_open := Cap.hφ_image_open
    hφ_le1 := Cap.hφ_le1
    hCap_eq := hCap_eq
    hCap_mem_iff := hCap_mem_iff
  }⟩

end MasterSphereStereoPuncture

#print axioms childBWire_exists_stereoPlus_cap_balls
#print axioms childBWire_exists_gl2_pos_path
#print axioms childBWire_exists_tiny_stereo_puncture
#print axioms childBWire_exists_sphere_stereo_puncture

end Poincare4DModern.Core
