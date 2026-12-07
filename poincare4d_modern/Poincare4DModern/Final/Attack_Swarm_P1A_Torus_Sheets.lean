import Poincare4DModern.Final.Attack_Swarm_P1A_Torus_Core

/-!
# Copy 0 Framed Discs, Outer Collar, Pushout Tubes & Twisted-Model Match

Constructs the Copy 0 smooth framed discs `sheet0Disc`, `sheet1Disc` and outer Whitney collar
`outerCollar0` inside `Metric.ball (0 : Euc4) 15` for the unconditional refutation of
`Poincare4DModern.Core.P1AStage4TorusAttachments_piece`:

1. **Smooth primitives** (`squash2D`, `vClamp2D`, `hSm`, `cap044`, `w2Sm`, `sheetADelta`, `sheetAEps`):
   globally `C^∞`, globally injective, everywhere-regular, and uniformly approximating
   `twistedHeightThin` and `fingerAmplitude` on `Metric.ball 0 4`.
2. **Copy 0 framed discs `sheet0ExtFun` (Sheet A') and `sheet1ExtFun` (Sheet B)**:
   - Both are global `C^∞` diffeomorphisms `Euc4 → Euc4` (`z₁ = squash2D (w₁(u, v))`, `z₂ = 2 • u`),
     with `1/2 < ‖z₁‖ < 1` everywhere (strictly avoiding the inner collar `{‖z₁‖ ≤ 1/2}`),
     mapping `StandardHandle` into `Metric.ball 0 3 ⊆ Metric.ball 0 15`.
   - Their cores intersect transversely at EXACTLY two opposite-sign points
     `uPos0 = (+uStar, 0)` (sign `+1`) and `uNeg0 = (-uStar, 0)` (sign `-1`), both strictly inside
     `Set.range outerCollarTwistedChart0`.
   - For `2/5 ≤ ‖u‖`, the full extended framings `(u, v)` and `(u', v')` are completely disjoint.
3. **Copy 0 certificates**:
   - `outerCollar0`, `b_W0`, `b_WK0`, `collarDomain0`, `collarExt0`.
   - Twisted-model sheet match (`movingPatch0`, `moving_sheet`, `moving_frontier`,
     `collisions_covered`, `stationary_sheet`, `stationary_injective`).
   - Framing pushout tubes on `base = {u | 1/2 < ‖u‖ ∧ ‖u‖ < 1}`, `radius = 5/4`.
   - Arbitrarily thin disjoint `S¹ × Q3Open (1 + 1/64)` boundary tubes around `b_F0`, `b_F1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Smooth Scalar & 2D Primitives -/

section SheetPrimitives

/-- Coordinate projections of `mkEuc2`. -/
@[simp] lemma mkEuc2_zero (a b : ℝ) : (mkEuc2 a b) 0 = a := rfl
@[simp] lemma mkEuc2_one (a b : ℝ) : (mkEuc2 a b) 1 = b := rfl

/-- Helper: `‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2` on `Euc 2`. -/
lemma norm_sq_euc2_swarm (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma hasFDerivAt_norm_sq_euc2_swarm (v : Euc 2) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2)
      ((2 * v 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v := by
  have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
    funext x; exact norm_sq_euc2_swarm x
  rw [hEq]
  have h0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
      ((2 * v 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v := by
    have hr := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).pow 2
    exact hr.congr_fderiv (by ext w; simp)
  have h1 : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
      ((2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v := by
    have hr := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).pow 2
    exact hr.congr_fderiv (by ext w; simp)
  exact h0.add h1

lemma contDiff_norm_sq_euc2_swarm : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
  have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
    funext x; exact norm_sq_euc2_swarm x
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

lemma contDiff_mkEuc2_swarm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : X → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => mkEuc2 (a x) (b x)) := by
  have hEq : (fun x => mkEuc2 (a x) (b x)) =
      fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => ![a x, b x] i) := by
    funext x; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb

lemma contDiff_euc2ProdToEuc4_swarm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → Euc 2} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => euc2ProdToEuc4 (f x, g x)) := by
  have hEq : (fun x => euc2ProdToEuc4 (f x, g x)) =
      fun x => (EuclideanSpace.equiv (Fin 4) ℝ).symm
        (fun i => ![f x 0, f x 1, g x 0, g x 1] i) := by
    funext x; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hf
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hf
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hg

lemma det_euc2_eq_matrix_swarm (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      ((L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0) *
        ((L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1) -
      ((L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0) *
        ((L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h1 : LinearMap.det L.toLinearMap = Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
    rw [LinearMap.det_toMatrix]
  rw [h1, Matrix.det_fin_two]
  rfl

lemma det_euc4_eq_matrix_swarm (L : Euc4 →L[ℝ] Euc4) :
    LinearMap.det L.toLinearMap =
      Matrix.det (Matrix.of fun i j : Fin 4 => ((L (EuclideanSpace.single j (1 : ℝ))) i : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h1 : LinearMap.det L.toLinearMap = Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
    rw [LinearMap.det_toMatrix]
  rw [h1]
  congr 1

lemma bijective_of_det_ne_zero_euc2 (L : Euc 2 →L[ℝ] Euc 2)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective L := fun a b hab => by
    have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ (Euc 2)) v) hab
    change ((↑u⁻¹ : Module.End ℝ (Euc 2)) * L.toLinearMap) a =
      ((↑u⁻¹ : Module.End ℝ (Euc 2)) * L.toLinearMap) b at h1
    have hinv : (↑u⁻¹ : Module.End ℝ (Euc 2)) * L.toLinearMap = 1 := by
      rw [← hu]; exact Units.inv_mul u
    simpa [hinv] using h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma bijective_of_det_ne_zero_euc4 (L : Euc4 →L[ℝ] Euc4)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective L := fun a b hab => by
    have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
    change ((↑u⁻¹ : Module.End ℝ Euc4) * L.toLinearMap) a =
      ((↑u⁻¹ : Module.End ℝ Euc4) * L.toLinearMap) b at h1
    have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * L.toLinearMap = 1 := by
      rw [← hu]; exact Units.inv_mul u
    simpa [hinv] using h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ### 1.1 Radial Squash `squash2D` (`Outer.euc2HomeoOpenD2`) -/

/-- Radial squash `w ↦ (1 + ‖w‖)⁻¹ • w`, matching `(Outer.euc2HomeoOpenD2 w).1` verbatim. -/
def squash2D (w : Euc 2) : Euc 2 :=
  (1 + ‖w‖)⁻¹ • w

lemma squash2D_eq_euc2HomeoOpenD2 (w : Euc 2) :
    (Outer.euc2HomeoOpenD2 w).1 = squash2D w := rfl

lemma norm_squash2D (w : Euc 2) : ‖squash2D w‖ = ‖w‖ / (1 + ‖w‖) := by
  have hpos : 0 < 1 + ‖w‖ := by positivity
  rw [squash2D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, div_eq_inv_mul]

lemma norm_squash2D_lt_one (w : Euc 2) : ‖squash2D w‖ < 1 := by
  rw [norm_squash2D, div_lt_one (by positivity : (0 : ℝ) < 1 + ‖w‖)]
  linarith

lemma norm_squash2D_gt_half_of_gt_one {w : Euc 2} (hw : 1 < ‖w‖) :
    (1 / 2 : ℝ) < ‖squash2D w‖ := by
  rw [norm_squash2D, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖w‖)]
  linarith

lemma squash2D_injective : Function.Injective squash2D := fun _ _ hab =>
  Outer.euc2HomeoOpenD2.injective (Subtype.ext hab)

lemma contDiffAt_squash2D {w : Euc 2} (hw : w ≠ 0) : ContDiffAt ℝ ∞ squash2D w := by
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) w :=
    contDiffAt_id.norm ℝ hw
  have hden : (1 : ℝ) + ‖w‖ ≠ 0 := by positivity
  exact ((contDiffAt_const.add hnorm).inv hden).smul contDiffAt_id

lemma hasFDerivAt_squash2D {w : Euc 2} (hw : w ≠ 0) :
    HasFDerivAt squash2D
      (((1 + ‖w‖)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) -
        (((1 + ‖w‖) ^ 2 * ‖w‖)⁻¹ : ℝ) •
          ((w 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            w 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight w)) w := by
  let L_w : Euc 2 →L[ℝ] ℝ :=
    w 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      w 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hden : 0 < 1 + ‖w‖ := by positivity
  have hnorm_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖w‖⁻¹ • L_w) w := by
    have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • L_w) w :=
      (hasFDerivAt_norm_sq_euc2_swarm w).congr_fderiv (by ext v; simp [L_w]; ring)
    have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (‖w‖ ^ 2))⁻¹ (‖w‖ ^ 2) :=
      (Real.hasDerivAt_sqrt (by positivity)).congr_deriv (by rw [one_div])
    have hcomp := hsqrt.comp_hasFDerivAt w hsq
    have hEq : (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := by
      funext x; exact Real.sqrt_sq (norm_nonneg x)
    have hcomp' : HasFDerivAt (fun x : Euc 2 => ‖x‖)
        ((2 * Real.sqrt (‖w‖ ^ 2))⁻¹ • ((2 : ℝ) • L_w)) w := by
      simpa only [Function.comp_def, hEq] using hcomp
    rw [Real.sqrt_sq hpos.le] at hcomp'
    exact hcomp'.congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hpos.ne'])
  have hinv_fd : HasFDerivAt (fun x : Euc 2 => (1 + ‖x‖)⁻¹)
      (-((1 + ‖w‖) ^ 2 * ‖w‖)⁻¹ • L_w) w := by
    have h1 : HasFDerivAt (fun x : Euc 2 => (1 : ℝ) + ‖x‖) (‖w‖⁻¹ • L_w) w :=
      ((hasFDerivAt_const (1 : ℝ) w).add hnorm_fd).congr_fderiv (by ext v; simp)
    have h2 := (hasDerivAt_inv hden.ne').comp_hasFDerivAt w h1
    exact h2.congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hpos.ne', hden.ne'])
  have hsm := hinv_fd.smul (hasFDerivAt_id w)
  exact hsm.congr_fderiv (by
    ext v i
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, id_eq,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, L_w]
    ring)

lemma det_fderiv_squash2D {w : Euc 2} (hw : w ≠ 0) :
    LinearMap.det (fderiv ℝ squash2D w).toLinearMap = (1 + ‖w‖)⁻¹ ^ 3 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hden : 0 < 1 + ‖w‖ := by positivity
  rw [(hasFDerivAt_squash2D hw).fderiv, det_euc2_eq_matrix_swarm]
  have hsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (norm_sq_euc2_swarm w).symm
  have hs00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
  have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [EuclideanSpace.single]
  have hs10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [EuclideanSpace.single]
  have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp [EuclideanSpace.single]
  have hp0 : ∀ x : Euc 2, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x = x 0 := fun _ => rfl
  have hp1 : ∀ x : Euc 2, EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x = x 1 := fun _ => rfl
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, hp0, hp1,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hs00, hs01, hs10, hs11,
    mul_one, mul_zero, add_zero, zero_add]
  field_simp [hpos.ne', hden.ne']
  nlinarith [hsq]

lemma det_fderiv_squash2D_pos {w : Euc 2} (hw : w ≠ 0) :
    0 < LinearMap.det (fderiv ℝ squash2D w).toLinearMap := by
  rw [det_fderiv_squash2D hw]; positivity

lemma bijective_fderiv_squash2D {w : Euc 2} (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ squash2D w) :=
  bijective_of_det_ne_zero_euc2 _ (det_fderiv_squash2D_pos hw).ne'

/-! ### 1.2 Global Smooth Normal Clamp `vClamp2D` -/

/-- Global `C^∞` diffeomorphism `v ↦ (√(1 + ‖v‖² / 16))⁻¹ • v` from `Euc 2` onto `Metric.ball 0 4`. -/
def vClamp2D (v : Euc 2) : Euc 2 :=
  (Real.sqrt (1 + ‖v‖ ^ 2 / 16))⁻¹ • v

lemma norm_vClamp2D (v : Euc 2) : ‖vClamp2D v‖ = ‖v‖ / Real.sqrt (1 + ‖v‖ ^ 2 / 16) := by
  have hpos : 0 < Real.sqrt (1 + ‖v‖ ^ 2 / 16) := Real.sqrt_pos.mpr (by positivity)
  rw [vClamp2D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div]

lemma norm_vClamp2D_lt_four (v : Euc 2) : ‖vClamp2D v‖ < 4 := by
  rw [norm_vClamp2D]
  have hpos : 0 < Real.sqrt (1 + ‖v‖ ^ 2 / 16) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ hpos]
  have hsq : ‖v‖ ^ 2 < (4 * Real.sqrt (1 + ‖v‖ ^ 2 / 16)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 / 16)]
    linarith
  nlinarith [norm_nonneg v, hpos]

lemma vClamp2D_zero : vClamp2D 0 = 0 := by
  simp [vClamp2D]

lemma vClamp2D_injective : Function.Injective vClamp2D := by
  intro a b hab
  have hnorm_eq : ‖vClamp2D a‖ ^ 2 = ‖vClamp2D b‖ ^ 2 := by rw [hab]
  rw [norm_vClamp2D, norm_vClamp2D, div_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hnorm_eq
  have ha_pos : 0 < 1 + ‖a‖ ^ 2 / 16 := by positivity
  have hb_pos : 0 < 1 + ‖b‖ ^ 2 / 16 := by positivity
  rw [div_eq_div_iff ha_pos.ne' hb_pos.ne'] at hnorm_eq
  have hnsq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
  have hden : Real.sqrt (1 + ‖a‖ ^ 2 / 16) = Real.sqrt (1 + ‖b‖ ^ 2 / 16) := by rw [hnsq]
  have hpos : 0 < Real.sqrt (1 + ‖a‖ ^ 2 / 16) := Real.sqrt_pos.mpr ha_pos
  unfold vClamp2D at hab
  rw [hden] at hab
  exact smul_right_injective (Euc 2) (inv_ne_zero (hden ▸ hpos.ne')) hab

lemma contDiff_vClamp2D : ContDiff ℝ ∞ vClamp2D := by
  unfold vClamp2D
  have h1 : ContDiff ℝ ∞ (fun v : Euc 2 => 1 + ‖v‖ ^ 2 / 16) :=
    contDiff_const.add (contDiff_norm_sq_euc2_swarm.div_const 16)
  have h2 : ContDiff ℝ ∞ (fun v : Euc 2 => Real.sqrt (1 + ‖v‖ ^ 2 / 16)) :=
    h1.sqrt fun v => by positivity
  exact (h2.inv fun v => (Real.sqrt_pos.mpr (by positivity)).ne').smul contDiff_id

lemma hasFDerivAt_vClamp2D (v : Euc 2) :
    HasFDerivAt vClamp2D
      ((Real.sqrt (1 + ‖v‖ ^ 2 / 16))⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) -
        ((16 * (1 + ‖v‖ ^ 2 / 16) * Real.sqrt (1 + ‖v‖ ^ 2 / 16))⁻¹ : ℝ) •
          ((v 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            v 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v)) v := by
  let L_v : Euc 2 →L[ℝ] ℝ :=
    v 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      v 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let s : ℝ := 1 + ‖v‖ ^ 2 / 16
  have hs : 0 < s := by positivity
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hf : HasFDerivAt (fun x : Euc 2 => 1 + ‖x‖ ^ 2 / 16) ((1 / 8 : ℝ) • L_v) v := by
    have hdiv : (fun x : Euc 2 => 1 + ‖x‖ ^ 2 / 16) = fun x => (1 : ℝ) + (1 / 16 : ℝ) * ‖x‖ ^ 2 := by
      funext x; ring
    rw [hdiv]
    have h0 := (hasFDerivAt_norm_sq_euc2_swarm v).const_mul (1 / 16 : ℝ)
    have h1 := (hasFDerivAt_const (1 : ℝ) v).add h0
    exact h1.congr_fderiv (by ext w; simp [L_v]; ring)
  have hsqrt : HasFDerivAt (fun x : Euc 2 => Real.sqrt (1 + ‖x‖ ^ 2 / 16))
      (((16 * Real.sqrt s)⁻¹ : ℝ) • L_v) v := by
    have h1 := (Real.hasDerivAt_sqrt hs.ne').comp_hasFDerivAt v hf
    exact h1.congr_fderiv (by ext w; simp only [smul_apply, smul_eq_mul]; field_simp [hsq.ne']; ring)
  have hinv : HasFDerivAt (fun x : Euc 2 => (Real.sqrt (1 + ‖x‖ ^ 2 / 16))⁻¹)
      (-((16 * s * Real.sqrt s)⁻¹ : ℝ) • L_v) v := by
    have h1 := (hasDerivAt_inv hsq.ne').comp_hasFDerivAt v hsqrt
    exact h1.congr_fderiv (by
      ext w; simp only [smul_apply, smul_eq_mul]
      have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      field_simp [hs.ne', hsq.ne']; rw [hsq2]; ring)
  have hsm := hinv.smul (hasFDerivAt_id v)
  exact hsm.congr_fderiv (by
    ext w i
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, id_eq,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, L_v, s]
    ring)

lemma det_fderiv_vClamp2D_pos (v : Euc 2) :
    0 < LinearMap.det (fderiv ℝ vClamp2D v).toLinearMap := by
  let s : ℝ := 1 + ‖v‖ ^ 2 / 16
  have hs : 0 < s := by positivity
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [(hasFDerivAt_vClamp2D v).fderiv, det_euc2_eq_matrix_swarm]
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (norm_sq_euc2_swarm v).symm
  have hs00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
  have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [EuclideanSpace.single]
  have hs10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [EuclideanSpace.single]
  have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp [EuclideanSpace.single]
  have hp0 : ∀ x : Euc 2, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x = x 0 := fun _ => rfl
  have hp1 : ∀ x : Euc 2, EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x = x 1 := fun _ => rfl
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, hp0, hp1,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hs00, hs01, hs10, hs11,
    mul_one, mul_zero, add_zero, zero_add]
  have hval :
      ((Real.sqrt s)⁻¹ - (16 * s * Real.sqrt s)⁻¹ * (v 0 * v 0)) *
        ((Real.sqrt s)⁻¹ - (16 * s * Real.sqrt s)⁻¹ * (v 1 * v 1)) -
      (-((16 * s * Real.sqrt s)⁻¹ * (v 1 * v 0))) *
        (-((16 * s * Real.sqrt s)⁻¹ * (v 0 * v 1))) = (s ^ 2)⁻¹ := by
    have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp [hs.ne', hsq.ne']
    have hsdef : 16 * s = 16 + (v 0 ^ 2 + v 1 ^ 2) := by
      dsimp [s]; linarith [hvsq]
    nlinarith [hsq2, hsdef]
  have hfin : (s ^ 2)⁻¹ > 0 := by positivity
  linarith [hval]

lemma bijective_fderiv_vClamp2D (v : Euc 2) : Function.Bijective (fderiv ℝ vClamp2D v) :=
  bijective_of_det_ne_zero_euc2 _ (det_fderiv_vClamp2D_pos v).ne'

/-! ### 1.3 Uniform Continuity Margin for `thickModelSheetA'` & Smooth Twisted-Height `hSm` -/

/-- Existence of a positive margin `ε₀` around the finger-pushed graph on `‖(y₀, y₁, y₃)‖ ≤ 5`
inside `thickModelSheetA'`, together with a matching uniform-continuity step `δ` and normal
scale `ε`. -/
lemma exists_sheetA_margins :
    ∃ (ε₀ δ ε : ℝ), 0 < ε₀ ∧ 0 < δ ∧ δ ≤ 1 / 10000 ∧ δ ≤ ε₀ / 16000 ∧
      0 < ε ∧ ε ≤ 1 / 128 ∧ ε < ε₀ / 16 ∧
      (∀ (y₀ y₁ y₂ y₃ : ℝ), y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 ≤ 25 →
        |y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)| < ε₀ →
        DiffTop.mkEuc4 y₀ y₁ y₂ y₃ ∈ thickModelSheetA') ∧
      (∀ (y₀ y₁ y₃ y₀' y₁' y₃' : ℝ),
        y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 ≤ 25 →
        y₀' ^ 2 + y₁' ^ 2 + y₃' ^ 2 ≤ 25 →
        |y₀ - y₀'| ≤ 50 * δ → |y₁ - y₁'| ≤ ε → |y₃ - y₃'| ≤ 50 * δ →
        |fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃) - fingerAmplitude (DiffTop.mkEuc4 y₀' y₁' 0 y₃')| < ε₀ / 4) := by
  let S3 : Set (Euc 3) := Metric.closedBall 0 5
  have hS3_cpt : IsCompact S3 := isCompact_closedBall 0 5
  let gA : Euc 3 → Euc 4 := fun q =>
    DiffTop.mkEuc4 (q 0) (q 1) (fingerAmplitude (DiffTop.mkEuc4 (q 0) (q 1) 0 (q 2))) (q 2)
  have hamp_cont : Continuous (fun q : Euc 3 => fingerAmplitude (DiffTop.mkEuc4 (q 0) (q 1) 0 (q 2))) := by
    have h0 : Continuous (fun q : Euc 3 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have h1 : Continuous (fun q : Euc 3 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have h2 : Continuous (fun q : Euc 3 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    unfold fingerAmplitude
    simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three]
    exact (continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_const.sub ((h0.pow 2).add (h1.pow 2))))).mul (fingerBump3.continuous.comp h2)
  have hgA_cont : Continuous gA := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    · exact hamp_cont
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hKA_cpt : IsCompact (gA '' S3) := hS3_cpt.image hgA_cont
  have hthick_open : IsOpen thickModelSheetA' := by
    unfold thickModelSheetA'
    have hA_open : IsOpen thickModelSheetA :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const
    exact (fingerIsotopy.homeo 1).isOpenMap _ hA_open
  have hKA_sub : gA '' S3 ⊆ thickModelSheetA' := by
    rintro _ ⟨q, _, rfl⟩
    refine ⟨DiffTop.mkEuc4 (q 0) (q 1) 0 (q 2), ?_, ?_⟩
    · show |(DiffTop.mkEuc4 (q 0) (q 1) 0 (q 2)) 2| < 1 / 4
      simp
    · exact (fingerIsotopy_apply_of_two_eq_zero (by simp) ⟨zero_le_one, le_rfl⟩).trans (by
        simp [gA])
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hKA_cpt.exists_thickening_subset_open hthick_open hKA_sub
  have hUC : UniformContinuousOn
      (fun q : Euc 3 => fingerAmplitude (DiffTop.mkEuc4 (q 0) (q 1) 0 (q 2))) S3 :=
    hS3_cpt.uniformContinuousOn_of_continuous hamp_cont.continuousOn
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε₀ / 4) (by positivity)
  let δ : ℝ := min (1 / 10000) (min (η / 200) (ε₀ / 16000))
  let ε : ℝ := min (1 / 128) (min (ε₀ / 32) (η / 4))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_le : δ ≤ 1 / 10000 := min_le_left _ _
  have hδ_eps0 : δ ≤ ε₀ / 16000 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_le : ε ≤ 1 / 128 := min_le_left _ _
  have hε_lt : ε < ε₀ / 16 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  refine ⟨ε₀, δ, ε, hε₀_pos, hδ_pos, hδ_le, hδ_eps0, hε_pos, hε_le, hε_lt, ?_, ?_⟩
  · intro y₀ y₁ y₂ y₃ hsq hclose
    let q : Euc 3 := WithLp.toLp 2 ![y₀, y₁, y₃]
    have hq_mem : q ∈ S3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hqsq : ‖q‖ ^ 2 = y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [q, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg q]
    refine hε₀_sub (Metric.mem_thickening_iff.mpr ⟨gA q, ⟨q, hq_mem, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hdiff : DiffTop.mkEuc4 y₀ y₁ y₂ y₃ - gA q =
        DiffTop.mkEuc4 0 0 (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)) 0 := by
      apply euc4_ext <;> simp [gA, q]
    rw [hdiff]
    have hnsq : ‖DiffTop.mkEuc4 0 0 (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)) 0‖ ^ 2 =
        (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)) ^ 2 := by
      rw [norm_sq_euc4]; simp
    have hlt_sq : (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)) ^ 2 < ε₀ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃))]
    nlinarith [norm_nonneg (DiffTop.mkEuc4 0 0 (y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)) 0)]
  · intro y₀ y₁ y₃ y₀' y₁' y₃' hsq hsq' h0 h1 h3
    let q : Euc 3 := WithLp.toLp 2 ![y₀, y₁, y₃]
    let q' : Euc 3 := WithLp.toLp 2 ![y₀', y₁', y₃']
    have hq : q ∈ S3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖q‖ ^ 2 = y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [q, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg q]
    have hq' : q' ∈ S3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖q'‖ ^ 2 = y₀' ^ 2 + y₁' ^ 2 + y₃' ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [q', Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg q']
    have hdist : dist q q' < η := by
      rw [dist_eq_norm]
      have hdsq : ‖q - q'‖ ^ 2 = (y₀ - y₀') ^ 2 + (y₁ - y₁') ^ 2 + (y₃ - y₃') ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [q, q', Real.norm_eq_abs, sq_abs]
      have h50 : 50 * δ ≤ η / 4 := by
        have := (min_le_right (1 / 10000 : ℝ) (min (η / 200) (ε₀ / 16000))).trans (min_le_left _ _)
        change δ ≤ η / 200 at this
        linarith
      have hεη : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have h0s : (y₀ - y₀') ^ 2 ≤ (η / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y₀ - y₀')]
      have h1s : (y₁ - y₁') ^ 2 ≤ (η / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y₁ - y₁')]
      have h3s : (y₃ - y₃') ^ 2 ≤ (η / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y₃ - y₃')]
      nlinarith [norm_nonneg (q - q')]
    have hres := hη_uc q hq q' hq' hdist
    simpa [Real.dist_eq, q, q'] using hres

def sheetAEps0 : ℝ := Classical.choose exists_sheetA_margins
def sheetADelta : ℝ := Classical.choose (Classical.choose_spec exists_sheetA_margins)
def sheetAEps : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec exists_sheetA_margins))

lemma sheetA_margins_spec :
    0 < sheetAEps0 ∧ 0 < sheetADelta ∧ sheetADelta ≤ 1 / 10000 ∧ sheetADelta ≤ sheetAEps0 / 16000 ∧
      0 < sheetAEps ∧ sheetAEps ≤ 1 / 128 ∧ sheetAEps < sheetAEps0 / 16 ∧
      (∀ (y₀ y₁ y₂ y₃ : ℝ), y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 ≤ 25 →
        |y₂ - fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃)| < sheetAEps0 →
        DiffTop.mkEuc4 y₀ y₁ y₂ y₃ ∈ thickModelSheetA') ∧
      (∀ (y₀ y₁ y₃ y₀' y₁' y₃' : ℝ),
        y₀ ^ 2 + y₁ ^ 2 + y₃ ^ 2 ≤ 25 →
        y₀' ^ 2 + y₁' ^ 2 + y₃' ^ 2 ≤ 25 →
        |y₀ - y₀'| ≤ 50 * sheetADelta → |y₁ - y₁'| ≤ sheetAEps → |y₃ - y₃'| ≤ 50 * sheetADelta →
        |fingerAmplitude (DiffTop.mkEuc4 y₀ y₁ 0 y₃) - fingerAmplitude (DiffTop.mkEuc4 y₀' y₁' 0 y₃')| < sheetAEps0 / 4) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_sheetA_margins))

lemma sheetAEps0_pos : 0 < sheetAEps0 := sheetA_margins_spec.1
lemma sheetADelta_pos : 0 < sheetADelta := sheetA_margins_spec.2.1
lemma sheetADelta_le : sheetADelta ≤ 1 / 10000 := sheetA_margins_spec.2.2.1
lemma sheetADelta_le_eps0 : sheetADelta ≤ sheetAEps0 / 16000 := sheetA_margins_spec.2.2.2.1
lemma sheetAEps_pos : 0 < sheetAEps := sheetA_margins_spec.2.2.2.2.1
lemma sheetAEps_le : sheetAEps ≤ 1 / 128 := sheetA_margins_spec.2.2.2.2.2.1
lemma sheetAEps_lt : sheetAEps < sheetAEps0 / 16 := sheetA_margins_spec.2.2.2.2.2.2.1

/-- Smooth `sheetADelta`-approximation to `|x|`. -/
def absSm (x : ℝ) : ℝ := Real.sqrt (x ^ 2 + sheetADelta ^ 2)

lemma contDiff_absSm : ContDiff ℝ ∞ absSm :=
  (contDiff_id.pow 2 |>.add contDiff_const).sqrt fun x => by
    have := sheetADelta_pos; positivity

lemma abs_le_absSm (x : ℝ) : |x| ≤ absSm x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg sheetADelta])

lemma absSm_le_abs_add (x : ℝ) : absSm x ≤ |x| + sheetADelta := by
  have hnn : 0 ≤ |x| + sheetADelta := by linarith [abs_nonneg x, sheetADelta_pos]
  rw [absSm, Real.sqrt_le_left hnn]
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [abs_nonneg x, sheetADelta_pos]

/-- Smooth approximation to `max 0 x`. -/
def max0Sm (x : ℝ) : ℝ := (x + absSm x) / 2

lemma contDiff_max0Sm : ContDiff ℝ ∞ max0Sm :=
  (contDiff_id.add contDiff_absSm).div_const 2

lemma max0_le_max0Sm (x : ℝ) : max 0 x ≤ max0Sm x := by
  unfold max0Sm
  have h := abs_le_absSm x
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]; rw [abs_of_nonneg hx] at h; linarith
  · rw [max_eq_left hx]; rw [abs_of_nonpos hx] at h; linarith

lemma max0Sm_le_max0_add (x : ℝ) : max0Sm x ≤ max 0 x + sheetADelta / 2 := by
  unfold max0Sm
  have h := absSm_le_abs_add x
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]; rw [abs_of_nonneg hx] at h; linarith
  · rw [max_eq_left hx]; rw [abs_of_nonpos hx] at h; linarith

/-- Smooth approximation to `min 1 x`. -/
def min1Sm (x : ℝ) : ℝ := (1 + x - absSm (1 - x)) / 2

lemma contDiff_min1Sm : ContDiff ℝ ∞ min1Sm :=
  ((contDiff_const.add contDiff_id).sub (contDiff_absSm.comp (contDiff_const.sub contDiff_id))).div_const 2

lemma min1Sm_le_min1 (x : ℝ) : min1Sm x ≤ min 1 x := by
  unfold min1Sm
  have h := abs_le_absSm (1 - x)
  rcases le_total 1 x with hx | hx
  · rw [min_eq_left hx]; rw [abs_of_nonpos (by linarith)] at h; linarith
  · rw [min_eq_right hx]; rw [abs_of_nonneg (by linarith)] at h; linarith

lemma min1_sub_le_min1Sm (x : ℝ) : min 1 x - sheetADelta / 2 ≤ min1Sm x := by
  unfold min1Sm
  have h := absSm_le_abs_add (1 - x)
  rcases le_total 1 x with hx | hx
  · rw [min_eq_left hx]; rw [abs_of_nonpos (by linarith)] at h; linarith
  · rw [min_eq_right hx]; rw [abs_of_nonneg (by linarith)] at h; linarith

/-- Globally `C^∞` `25 * sheetADelta`-approximation to `twistedHeightThin`. -/
def hSm (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * min1Sm (max0Sm (8 * (absSm t - 1 / 8)))

lemma contDiff_hSm : ContDiff ℝ ∞ hSm :=
  contDiff_const.sub (contDiff_const.mul
    (contDiff_min1Sm.comp (contDiff_max0Sm.comp (contDiff_const.mul
      (contDiff_absSm.sub contDiff_const)))))

lemma hSm_approx_delta (t : ℝ) : |hSm t - twistedHeightThin t| ≤ 25 * sheetADelta := by
  unfold hSm twistedHeightThin
  have hδp : 0 < sheetADelta := sheetADelta_pos
  have h1 : |t| ≤ absSm t := abs_le_absSm t
  have h2 : absSm t ≤ |t| + sheetADelta := absSm_le_abs_add t
  have h3 : max 0 (8 * (|t| - 1 / 8)) ≤ max0Sm (8 * (absSm t - 1 / 8)) :=
    (max_le_max le_rfl (by linarith)).trans (max0_le_max0Sm _)
  have h4 : max0Sm (8 * (absSm t - 1 / 8)) ≤ max 0 (8 * (|t| - 1 / 8)) + 9 * sheetADelta := by
    have h4a := max0Sm_le_max0_add (8 * (absSm t - 1 / 8))
    have h4b : max 0 (8 * (absSm t - 1 / 8)) ≤ max 0 (8 * (|t| - 1 / 8)) + 8 * sheetADelta := by
      rcases le_total 0 (8 * (|t| - 1 / 8)) with hm | hm
      · rw [max_eq_right hm]
        exact max_le (by linarith) (by linarith)
      · rw [max_eq_left hm]
        exact max_le (by linarith) (by linarith)
    linarith
  have h5 : min1Sm (max0Sm (8 * (absSm t - 1 / 8))) ≤
      min 1 (max 0 (8 * (|t| - 1 / 8))) + 9 * sheetADelta := by
    have h5a := min1Sm_le_min1 (max0Sm (8 * (absSm t - 1 / 8)))
    have h5b : min 1 (max0Sm (8 * (absSm t - 1 / 8))) ≤ min 1 (max 0 (8 * (|t| - 1 / 8))) + 9 * sheetADelta := by
      rcases le_total 1 (max 0 (8 * (|t| - 1 / 8))) with hm | hm
      · rw [min_eq_left hm]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hm]; exact (min_le_right _ _).trans h4
    linarith
  have h6 : min 1 (max 0 (8 * (|t| - 1 / 8))) - sheetADelta / 2 ≤
      min1Sm (max0Sm (8 * (absSm t - 1 / 8))) := by
    have h6a := min1_sub_le_min1Sm (max0Sm (8 * (absSm t - 1 / 8)))
    have h6b : min 1 (max 0 (8 * (|t| - 1 / 8))) ≤ min 1 (max0Sm (8 * (absSm t - 1 / 8))) :=
      min_le_min le_rfl h3
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma hSm_approx (t : ℝ) : |hSm t - twistedHeightThin t| < 1 / 100 := by
  have h1 := hSm_approx_delta t
  have h2 := sheetADelta_le
  linarith

lemma hSm_le_of_any (t : ℝ) : hSm t ≤ 3 / 2 + 1 / 100 := by
  have h1 := (abs_lt.mp (hSm_approx t)).2
  have h2 := twistedHeightThin_le_three_halves t
  linarith

lemma hSm_eq_neg_one_approx {t : ℝ} (ht : 1 / 4 ≤ |t|) : |hSm t - (-1)| < 1 / 100 := by
  rw [← twistedHeightThin_eq_neg_one_of_abs_ge ht]
  exact hSm_approx t

lemma hSm_eq_three_halves_approx {t : ℝ} (ht : |t| ≤ 1 / 8) : |hSm t - 3 / 2| < 1 / 100 := by
  rw [← twistedHeightThin_eq_three_halves_of_abs_le ht]
  exact hSm_approx t

/-- Globally `C^∞`, monotone non-decreasing cap equal to `id` on `r ≤ 41/100` and `≤ 44/100`
everywhere (with `= 44/100` on `r ≥ 43/100`). -/
def cap044 (r : ℝ) : ℝ :=
  44 / 100 - (44 / 100 - r) * (1 - Real.smoothTransition (50 * (r - 41 / 100)))

lemma contDiff_cap044 : ContDiff ℝ ∞ cap044 := by
  unfold cap044
  exact contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

lemma cap044_eq_self {r : ℝ} (hr : r ≤ 41 / 100) : cap044 r = r := by
  unfold cap044
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma cap044_eq_top {r : ℝ} (hr : 43 / 100 ≤ r) : cap044 r = 44 / 100 := by
  unfold cap044
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma cap044_le (r : ℝ) : cap044 r ≤ 44 / 100 := by
  rcases le_or_gt r (43 / 100) with hr | hr
  · unfold cap044
    have h1 : 0 ≤ 44 / 100 - r := by linarith
    have h2 : 0 ≤ 1 - Real.smoothTransition (50 * (r - 41 / 100)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    nlinarith
  · rw [cap044_eq_top hr.le]

lemma cap044_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cap044 r := by
  rcases le_or_gt r (43 / 100) with h | h
  · unfold cap044
    have h1 : 0 ≤ 44 / 100 - r := by linarith
    have h2 : 1 - Real.smoothTransition (50 * (r - 41 / 100)) ≤ 1 :=
      sub_le_self 1 (Real.smoothTransition.nonneg _)
    nlinarith
  · rw [cap044_eq_top h.le]; norm_num

lemma cap044_monotone : Monotone cap044 := by
  have hd : Differentiable ℝ cap044 := contDiff_cap044.differentiable (by simp)
  refine monotone_of_deriv_nonneg hd fun r => ?_
  rcases le_or_gt r (43 / 100) with hr | hr
  · have hτ_cd : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (50 * (x - 41 / 100))) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hτ_diff : DifferentiableAt ℝ (fun x => Real.smoothTransition (50 * (x - 41 / 100))) r :=
      hτ_cd.differentiable (by simp) r
    have hτ_mono : Monotone (fun x : ℝ => Real.smoothTransition (50 * (x - 41 / 100))) := fun a b hab =>
      Real.smoothTransition.monotone (by linarith)
    have hτ_deriv_nn : 0 ≤ deriv (fun x => Real.smoothTransition (50 * (x - 41 / 100))) r :=
      hτ_mono.deriv_nonneg
    have hcap_has : HasDerivAt cap044
        ((1 - Real.smoothTransition (50 * (r - 41 / 100))) +
          (44 / 100 - r) * deriv (fun x => Real.smoothTransition (50 * (x - 41 / 100))) r) r := by
      have hA : HasDerivAt (fun x : ℝ => (44 / 100 : ℝ) - x) (-1) r :=
        (hasDerivAt_id r).const_sub (44 / 100 : ℝ)
      have hB : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.smoothTransition (50 * (x - 41 / 100)))
          (-deriv (fun x => Real.smoothTransition (50 * (x - 41 / 100))) r) r :=
        hτ_diff.hasDerivAt.const_sub (1 : ℝ)
      have hS := (hA.mul hB).const_sub (44 / 100 : ℝ)
      exact hS.congr_deriv (by ring)
    rw [hcap_has.deriv]
    have h1 : 0 ≤ 1 - Real.smoothTransition (50 * (r - 41 / 100)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h2 : 0 ≤ 44 / 100 - r := by linarith
    nlinarith
  · have hev : cap044 =ᶠ[𝓝 r] fun _ => (44 / 100 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact cap044_eq_top hx.le
    rw [hev.deriv_eq, deriv_const]

lemma transition_seven_eighths_gt_fifteen_sixteenths :
    (15 / 16 : ℝ) < Real.smoothTransition (7 / 8 : ℝ) := by
  unfold Real.smoothTransition
  rw [lt_div_iff₀ (Real.smoothTransition.pos_denom _)]
  unfold expNegInvGlue
  norm_num
  have h48 : (15 : ℝ) < Real.exp (48 / 7) := by
    have hquad := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 48 / 7 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hquad
    norm_num at hquad
    linarith
  have hm := mul_lt_mul_of_pos_right h48 (Real.exp_pos (-8))
  rw [← Real.exp_add, show (48 / 7 : ℝ) + -8 = -(8 / 7) by norm_num] at hm
  linarith

/-! ### 1.5 Smooth Inverse-Squash `w2Sm` -/

/-- Smooth radius approximation `cap044 (√(‖u‖² + sheetADelta²))` bounded by `44/100 < 1/2`. -/
def rSm (u : Euc 2) : ℝ :=
  cap044 (Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2))

lemma contDiff_rSm : ContDiff ℝ ∞ rSm :=
  contDiff_cap044.comp ((contDiff_norm_sq_euc2_swarm.add contDiff_const).sqrt fun u => by
    have := sheetADelta_pos; positivity)

lemma rSm_le (u : Euc 2) : rSm u ≤ 44 / 100 := cap044_le _

lemma rSm_nonneg (u : Euc 2) : 0 ≤ rSm u := cap044_nonneg (Real.sqrt_nonneg _)

lemma one_sub_two_rSm_ge (u : Euc 2) : (12 / 100 : ℝ) ≤ 1 - 2 * rSm u := by
  linarith [rSm_le u]

lemma rSm_eq_sqrt_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 2 / 5) :
    rSm u = Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2) := by
  apply cap044_eq_self
  have h1 : ‖u‖ ^ 2 + sheetADelta ^ 2 ≤ (41 / 100 : ℝ) ^ 2 := by
    have hδ := sheetADelta_le
    have hδp := sheetADelta_pos
    nlinarith [norm_nonneg u]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, h1⟩

/-- Smooth approximation to `Outer.euc2HomeoOpenD2.symm (2 • u)` agreeing to `≤ 50 * sheetADelta`
on `‖u‖ < 2/5`, globally `C^∞` on `Euc 2`. -/
def w2Sm (u : Euc 2) : Euc 2 :=
  (1 - 2 * rSm u)⁻¹ • ((2 : ℝ) • u)

lemma contDiff_w2Sm : ContDiff ℝ ∞ w2Sm :=
  ((contDiff_const.sub (contDiff_const.mul contDiff_rSm)).inv fun u => by
    linarith [one_sub_two_rSm_ge u]).smul
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 2 => (2 : ℝ))).smul contDiff_id)

lemma w2Sm_zero : w2Sm 0 = 0 := by simp [w2Sm]

lemma w2Sm_coord (u : Euc 2) (i : Fin 2) :
    w2Sm u i = 2 * u i / (1 - 2 * rSm u) := by
  change (1 - 2 * rSm u)⁻¹ * (2 * u i) = _
  ring

lemma abs_w2Sm_ge_two_abs (u : Euc 2) (i : Fin 2) : 2 * |u i| ≤ |w2Sm u i| := by
  rw [w2Sm_coord, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpos : 0 < 1 - 2 * rSm u := by linarith [one_sub_two_rSm_ge u]
  have hle : 1 - 2 * rSm u ≤ 1 := by linarith [rSm_nonneg u]
  rw [abs_of_pos hpos, le_div_iff₀ hpos]
  nlinarith [abs_nonneg (u i)]

lemma w2Sm_approx_of_norm_lt {u : Euc 2} (hu : ‖u‖ < 2 / 5) :
    ‖w2Sm u - (1 - ‖(2 : ℝ) • u‖)⁻¹ • ((2 : ℝ) • u)‖ ≤ 50 * sheetADelta := by
  have hr : rSm u = Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2) := rSm_eq_sqrt_of_norm_le hu.le
  have hnorm2 : ‖(2 : ℝ) • u‖ = 2 * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden1 : 0 < 1 - 2 * rSm u := by linarith [one_sub_two_rSm_ge u]
  have hden2 : 0 < 1 - 2 * ‖u‖ := by linarith
  have hden1_ge : (18 / 100 : ℝ) ≤ 1 - 2 * rSm u := by
    rw [hr]
    have hsq : ‖u‖ ^ 2 + sheetADelta ^ 2 ≤ (41 / 100 : ℝ) ^ 2 := by
      have hδ := sheetADelta_le; have hδp := sheetADelta_pos
      nlinarith [norm_nonneg u]
    have hle : Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2) ≤ 41 / 100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    linarith
  have hden2_ge : (1 / 5 : ℝ) < 1 - 2 * ‖u‖ := by linarith
  have hdiff_r : 0 ≤ rSm u - ‖u‖ ∧ rSm u - ‖u‖ ≤ sheetADelta := by
    rw [hr]
    constructor
    · have : ‖u‖ ≤ Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg u)]
        exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (sq_nonneg ‖u‖), sq_nonneg sheetADelta])
      linarith
    · have : Real.sqrt (‖u‖ ^ 2 + sheetADelta ^ 2) ≤ ‖u‖ + sheetADelta := by
        rw [Real.sqrt_le_left (by linarith [norm_nonneg u, sheetADelta_pos])]
        nlinarith [norm_nonneg u, sheetADelta_pos]
      linarith
  have hsub : w2Sm u - (1 - ‖(2 : ℝ) • u‖)⁻¹ • ((2 : ℝ) • u) =
      ((1 - 2 * rSm u)⁻¹ - (1 - 2 * ‖u‖)⁻¹) • ((2 : ℝ) • u) := by
    unfold w2Sm; rw [hnorm2, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, hnorm2]
  have hcoeff : (1 - 2 * rSm u)⁻¹ - (1 - 2 * ‖u‖)⁻¹ =
      (2 * (rSm u - ‖u‖)) / ((1 - 2 * rSm u) * (1 - 2 * ‖u‖)) := by
    field_simp [hden1.ne', hden2.ne']; ring
  rw [hcoeff, abs_of_nonneg (div_nonneg (by linarith [hdiff_r.1]) (mul_nonneg hden1.le hden2.le))]
  have hprod : (18 / 500 : ℝ) ≤ (1 - 2 * rSm u) * (1 - 2 * ‖u‖) := by nlinarith
  have hdiv : 2 * (rSm u - ‖u‖) / ((1 - 2 * rSm u) * (1 - 2 * ‖u‖)) ≤
      2 * sheetADelta / (18 / 500) := by
    exact div_le_div₀ (by linarith [sheetADelta_pos]) (by linarith [hdiff_r.2])
      (by norm_num) hprod
  have hu2 : 2 * ‖u‖ ≤ 4 / 5 := by linarith
  have hmul := mul_le_mul hdiv hu2 (by positivity) (by linarith [sheetADelta_pos])
  linarith

lemma w2Sm_fst_strictMono_nonneg (u₁ : ℝ) :
    StrictMonoOn (fun t : ℝ => w2Sm (mkEuc2 t u₁) 0) (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  rw [w2Sm_coord, w2Sm_coord]
  change 2 * a / (1 - 2 * rSm (mkEuc2 a u₁)) < 2 * b / (1 - 2 * rSm (mkEuc2 b u₁))
  have ha_pos : 0 < 1 - 2 * rSm (mkEuc2 a u₁) := by linarith [one_sub_two_rSm_ge (mkEuc2 a u₁)]
  have hb_pos : 0 < 1 - 2 * rSm (mkEuc2 b u₁) := by linarith [one_sub_two_rSm_ge (mkEuc2 b u₁)]
  have hr_le : rSm (mkEuc2 a u₁) ≤ rSm (mkEuc2 b u₁) := by
    apply cap044_monotone
    apply Real.sqrt_le_sqrt
    rw [norm_sq_euc2_swarm, norm_sq_euc2_swarm]
    simp only [mkEuc2_zero, mkEuc2_one]
    have ha0 : 0 ≤ a := ha
    nlinarith
  have hden_le : 1 - 2 * rSm (mkEuc2 b u₁) ≤ 1 - 2 * rSm (mkEuc2 a u₁) := by linarith
  rw [div_lt_div_iff₀ ha_pos hb_pos]
  have ha0 : 0 ≤ a := ha
  nlinarith

lemma w2Sm_fst_deriv_pos {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) :
    0 < deriv (fun t : ℝ => w2Sm (mkEuc2 t u₁) 0) u₀ := by
  let d : ℝ → ℝ := fun t => 1 - 2 * rSm (mkEuc2 t u₁)
  have hd_cd : ContDiff ℝ ∞ d :=
    contDiff_const.sub (contDiff_const.mul (contDiff_rSm.comp (contDiff_mkEuc2_swarm contDiff_id contDiff_const)))
  have hd_anti : AntitoneOn d (Set.Ici 0) := by
    intro a ha b hb hab
    have hr : rSm (mkEuc2 a u₁) ≤ rSm (mkEuc2 b u₁) := by
      apply cap044_monotone; apply Real.sqrt_le_sqrt
      rw [norm_sq_euc2_swarm, norm_sq_euc2_swarm]; simp only [mkEuc2_zero, mkEuc2_one]
      have ha0 : 0 ≤ a := ha; nlinarith
    show 1 - 2 * rSm (mkEuc2 b u₁) ≤ 1 - 2 * rSm (mkEuc2 a u₁)
    linarith
  have hd_deriv_np : deriv d u₀ ≤ 0 := by
    have hmono : MonotoneOn (fun t => -d t) (Set.Ici 0) := fun a ha b hb hab =>
      neg_le_neg (hd_anti ha hb hab)
    have hnn : 0 ≤ deriv (fun t => -d t) u₀ := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hu₀)]
      exact hmono.derivWithin_nonneg
    have hneg : deriv (fun t => -d t) u₀ = -deriv d u₀ := deriv.neg
    linarith
  have hd_pos : 0 < d u₀ := by linarith [one_sub_two_rSm_ge (mkEuc2 u₀ u₁)]
  have hEq : (fun t : ℝ => w2Sm (mkEuc2 t u₁) 0) = fun t => (2 * t) / d t := by
    funext t; rw [w2Sm_coord]; rfl
  rw [hEq]
  have hhas : HasDerivAt (fun t : ℝ => (2 * t) / d t)
      ((2 * d u₀ - (2 * u₀) * deriv d u₀) / (d u₀) ^ 2) u₀ := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul 2
    exact hnum.div (hd_cd.differentiable (by simp) u₀).hasDerivAt hd_pos.ne'
  rw [hhas.deriv]
  exact div_pos (by nlinarith) (sq_pos_of_pos hd_pos)

end SheetPrimitives

/-! ## Section 2: Copy 0 Framed Discs `sheet0ExtFun` (Sheet A') & `sheet1ExtFun` (Sheet B) -/

section Copy0Sheets

/-- Sheet B's `y₁` coordinate as a function of `u ∈ Euc 2`. -/
def y1B (u : Euc 2) : ℝ := 2 * w2Sm u 0

/-- Sheet A's `y₁` coordinate: `y1B u + 1000 * u₁³ + 2 * u₁`. -/
def y1A (u : Euc 2) : ℝ := 2 * w2Sm u 0 + 1000 * (u 1) ^ 3 + 2 * u 1

/-- Strictly monotone cubic offset separating `Sheet A'` and `Sheet B` whenever `u 1 ≠ 0`. -/
def cubicOff (s : ℝ) : ℝ := 1000 * s ^ 3 + 2 * s

lemma y1A_sub_y1B (u : Euc 2) : y1A u - y1B u = cubicOff (u 1) := by
  unfold y1A y1B cubicOff; ring

lemma cubicOff_strictMono : StrictMono cubicOff := by
  intro a b hab
  unfold cubicOff
  have hcube : a ^ 3 < b ^ 3 := by
    have : b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2) := by ring
    have hpos : 0 < b - a := sub_pos.mpr hab
    by_cases ha : a = 0
    · subst ha; have : (0 : ℝ) < b ^ 3 := pow_pos hab 3; linarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have h2 : 0 < (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 := by nlinarith [sq_nonneg (b + a / 2)]
      nlinarith
  linarith

lemma cubicOff_eq_zero_iff (s : ℝ) : cubicOff s = 0 ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h1 := cubicOff_strictMono hlt
      have h0 : cubicOff 0 = 0 := by simp [cubicOff]
      linarith
    · have h1 := cubicOff_strictMono hgt
      have h0 : cubicOff 0 = 0 := by simp [cubicOff]
      linarith
  · rintro rfl; simp [cubicOff]

lemma hasDerivAt_cubicOff (s : ℝ) : HasDerivAt cubicOff (3000 * s ^ 2 + 2) s := by
  unfold cubicOff
  have h1 : HasDerivAt (fun x : ℝ => 1000 * x ^ 3) (1000 * (3 * s ^ 2)) s :=
    ((hasDerivAt_pow 3 s).const_mul 1000).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  exact (h1.add h2).congr_deriv (by ring)

/-- Sheet A's `y₂` coordinate: `fingerAmplitude(w2Sm u 0, y1A u, 0, w2Sm u 1)` minus the tiny
strictly-monotone-in-`u₀²` tilt `sheetAEps * u₀² / (1 + u₀²)`. -/
def y2A (u : Euc 2) : ℝ :=
  fingerAmplitude (DiffTop.mkEuc4 (w2Sm u 0) (y1A u) 0 (w2Sm u 1)) -
    sheetAEps * ((u 0) ^ 2 / (1 + (u 0) ^ 2))

lemma contDiff_y1B : ContDiff ℝ ∞ y1B :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm)

lemma contDiff_y1A : ContDiff ℝ ∞ y1A := by
  unfold y1A
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_y1B.add (contDiff_const.mul (h1.pow 3))).add (contDiff_const.mul h1)

lemma contDiff_y2A : ContDiff ℝ ∞ y2A := by
  unfold y2A fingerAmplitude
  simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three]
  have hw0 : ContDiff ℝ ∞ (fun u : Euc 2 => w2Sm u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm
  have hw1 : ContDiff ℝ ∞ (fun u : Euc 2 => w2Sm u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_w2Sm
  have hu0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hamp : ContDiff ℝ ∞ (fun u : Euc 2 =>
      2 * Real.smoothTransition (1 - (w2Sm u 0 ^ 2 + y1A u ^ 2)) * fingerBump3 (w2Sm u 1)) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((hw0.pow 2).add (contDiff_y1A.pow 2))))).mul
      (fingerBump3.contDiff.comp hw1)
  have htilt : ContDiff ℝ ∞ (fun u : Euc 2 => sheetAEps * (u 0 ^ 2 / (1 + u 0 ^ 2))) :=
    contDiff_const.mul ((hu0.pow 2).div (contDiff_const.add (hu0.pow 2)) fun u => by positivity)
  exact hamp.sub htilt

/-- Unsquashed `w₁` map for Sheet B (`F' 1`). -/
def w1B (u v : Euc 2) : Euc 2 :=
  mkEuc2 (8 * y1B u + sheetAEps * vClamp2D v 0)
    (8 * (1 - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1)

/-- Unsquashed `w₁` map for Sheet A' (`F' 0`). -/
def w1A (u v : Euc 2) : Euc 2 :=
  mkEuc2 (8 * y1A u + sheetAEps * vClamp2D v 0)
    (8 * (y2A u - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1)

lemma w1B_eq_add (u v : Euc 2) :
    w1B u v = w1B u 0 + sheetAEps • vClamp2D v := by
  ext i; fin_cases i <;> simp [w1B, vClamp2D_zero]

lemma w1A_eq_add (u v : Euc 2) :
    w1A u v = w1A u 0 + sheetAEps • vClamp2D v := by
  ext i; fin_cases i <;> simp [w1A, vClamp2D_zero]

lemma norm_eps_vClamp2D_lt (v : Euc 2) : ‖sheetAEps • vClamp2D v‖ < 1 / 32 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos sheetAEps_pos]
  have h1 := sheetAEps_le
  have h2 := norm_vClamp2D_lt_four v
  nlinarith [sheetAEps_pos, norm_nonneg (vClamp2D v)]

lemma abs_eps_vClamp2D_lt (v : Euc 2) (i : Fin 2) : |sheetAEps * vClamp2D v i| < 1 / 32 := by
  have h := PiLp.norm_apply_le (sheetAEps • vClamp2D v) i
  rw [Real.norm_eq_abs] at h
  exact lt_of_le_of_lt h (norm_eps_vClamp2D_lt v)

lemma norm_w1B_gt_one (u v : Euc 2) : 1 < ‖w1B u v‖ := by
  have hε0 := abs_eps_vClamp2D_lt v 0
  have hε1 := abs_eps_vClamp2D_lt v 1
  by_cases h0 : |w2Sm u 0| ≤ 1 / 8
  · have hh := hSm_eq_three_halves_approx h0
    have h1 : |w1B u v 1| > 3 := by
      change |8 * (1 - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1| > 3
      rw [abs_lt] at hh hε1
      have hneg : 8 * (1 - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1 < -3 := by linarith
      rw [abs_of_neg (by linarith)]; linarith
    have hle := PiLp.norm_apply_le (w1B u v) (1 : Fin 2)
    rw [Real.norm_eq_abs] at hle; linarith
  · push Not at h0
    have h1 : |w1B u v 0| > 3 / 2 := by
      change |8 * (2 * w2Sm u 0) + sheetAEps * vClamp2D v 0| > 3 / 2
      have hge : 2 < |8 * (2 * w2Sm u 0)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have htri := abs_sub_abs_le_abs_add (8 * (2 * w2Sm u 0)) (sheetAEps * vClamp2D v 0)
      linarith
    have hle := PiLp.norm_apply_le (w1B u v) (0 : Fin 2)
    rw [Real.norm_eq_abs] at hle; linarith

lemma norm_w1A_gt_one (u v : Euc 2) : 1 < ‖w1A u v‖ := by
  have hε0 := abs_eps_vClamp2D_lt v 0
  have hε1 := abs_eps_vClamp2D_lt v 1
  have htilt_le : sheetAEps * ((u 0) ^ 2 / (1 + (u 0) ^ 2)) ≤ 1 / 128 := by
    have h1 : (u 0) ^ 2 / (1 + (u 0) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 := sheetAEps_le
    nlinarith [sheetAEps_pos, div_nonneg (sq_nonneg (u 0)) (by positivity : (0 : ℝ) ≤ 1 + (u 0) ^ 2)]
  by_cases h0 : 1 / 4 ≤ |w2Sm u 0|
  · have hh := hSm_eq_neg_one_approx h0
    have hamp : 0 ≤ fingerAmplitude (DiffTop.mkEuc4 (w2Sm u 0) (y1A u) 0 (w2Sm u 1)) :=
      fingerAmplitude_nonneg _
    have h1 : 7 < w1A u v 1 := by
      change 7 < 8 * (y2A u - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1
      unfold y2A
      rw [abs_lt] at hh hε1
      linarith
    have hle := PiLp.norm_apply_le (w1A u v) (1 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
  · push Not at h0
    by_cases h1_u : |u 1| ≤ 1 / 8
    · by_cases hy1 : |y1A u| ≤ 1 / 4
      · have hu0 : |u 0| < 1 / 8 := by linarith [abs_w2Sm_ge_two_abs u 0]
        have hunorm_sq : ‖u‖ ^ 2 < 1 / 32 := by
          rw [norm_sq_euc2_swarm]
          have h0s : u 0 ^ 2 < 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
          have h1s : u 1 ^ 2 ≤ 1 / 64 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
          linarith
        have hr_lt : rSm u < 1 / 4 := by
          have hunorm : ‖u‖ ≤ 2 / 5 := by nlinarith [norm_nonneg u]
          rw [rSm_eq_sqrt_of_norm_le hunorm]
          have hsq : ‖u‖ ^ 2 + sheetADelta ^ 2 < (1 / 4 : ℝ) ^ 2 := by
            have hδ := sheetADelta_le; have hδp := sheetADelta_pos; nlinarith
          exact Real.sqrt_lt' (by norm_num) |>.mpr hsq
        have hw1_le : |w2Sm u 1| ≤ 1 / 2 := by
          rw [w2Sm_coord, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hden : 1 / 2 < 1 - 2 * rSm u := by linarith
          rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - 2 * rSm u),
            div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * rSm u)]
          linarith
        have hb3 : fingerBump3 (w2Sm u 1) = 1 :=
          fingerBump3.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hw1_le)
        have harg : (7 / 8 : ℝ) ≤ 1 - (w2Sm u 0 ^ 2 + y1A u ^ 2) := by
          have h0s : w2Sm u 0 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (w2Sm u 0)]
          have h1s : y1A u ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (y1A u)]
          linarith
        have hst : (15 / 16 : ℝ) < Real.smoothTransition (1 - (w2Sm u 0 ^ 2 + y1A u ^ 2)) :=
          transition_seven_eighths_gt_fifteen_sixteenths.trans_le (Real.smoothTransition.monotone harg)
        have hamp_gt : (15 / 8 : ℝ) < fingerAmplitude (DiffTop.mkEuc4 (w2Sm u 0) (y1A u) 0 (w2Sm u 1)) := by
          unfold fingerAmplitude
          simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three, hb3, mul_one]
          linarith
        have hh_le := hSm_le_of_any (w2Sm u 0)
        have h2 : 2 < w1A u v 1 := by
          change 2 < 8 * (y2A u - hSm (w2Sm u 0)) + sheetAEps * vClamp2D v 1
          unfold y2A
          rw [abs_lt] at hε1
          linarith
        have hle := PiLp.norm_apply_le (w1A u v) (1 : Fin 2)
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
      · push Not at hy1
        have h2 : 3 / 2 < |w1A u v 0| := by
          change 3 / 2 < |8 * y1A u + sheetAEps * vClamp2D v 0|
          have hge : 2 < |8 * y1A u| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have htri := abs_sub_abs_le_abs_add (8 * y1A u) (sheetAEps * vClamp2D v 0)
          linarith
        have hle := PiLp.norm_apply_le (w1A u v) (0 : Fin 2)
        rw [Real.norm_eq_abs] at hle; linarith
    · push Not at h1_u
      have hcub : 2 < |cubicOff (u 1)| := by
        unfold cubicOff
        rcases le_or_gt 0 (u 1) with hp | hn
        · rw [abs_of_nonneg hp] at h1_u
          have hpos : 2 < 1000 * u 1 ^ 3 + 2 * u 1 := by nlinarith [sq_nonneg (u 1)]
          rw [abs_of_pos (by linarith)]; exact hpos
        · rw [abs_of_neg hn] at h1_u
          have hneg : 1000 * u 1 ^ 3 + 2 * u 1 < -2 := by nlinarith [sq_nonneg (u 1)]
          rw [abs_of_neg (by linarith)]; linarith
      have hy1_gt : 3 / 2 < |y1A u| := by
        have hEq : y1A u = cubicOff (u 1) + 2 * w2Sm u 0 := by unfold y1A cubicOff; ring
        rw [hEq]
        have htri := abs_sub_abs_le_abs_add (cubicOff (u 1)) (2 * w2Sm u 0)
        have h2w : |2 * w2Sm u 0| < 1 / 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
      have h2 : 10 < |w1A u v 0| := by
        change 10 < |8 * y1A u + sheetAEps * vClamp2D v 0|
        have hge : 12 < |8 * y1A u| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have htri := abs_sub_abs_le_abs_add (8 * y1A u) (sheetAEps * vClamp2D v 0)
        linarith
      have hle := PiLp.norm_apply_le (w1A u v) (0 : Fin 2)
      rw [Real.norm_eq_abs] at hle; linarith

/-- Global `C^∞` extension map of Copy 0 Sheet A' (`F' 0`). -/
def sheet0ExtFun (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (squash2D (w1A (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2),
    (2 : ℝ) • (euc4ToEuc2Prod z).1)

/-- Global `C^∞` extension map of Copy 0 Sheet B (`F' 1`). -/
def sheet1ExtFun (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (squash2D (w1B (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2),
    (2 : ℝ) • (euc4ToEuc2Prod z).1)

lemma sheet0ExtFun_prod (u v : Euc 2) :
    sheet0ExtFun (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (squash2D (w1A u v), (2 : ℝ) • u) := by
  simp [sheet0ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma sheet1ExtFun_prod (u v : Euc 2) :
    sheet1ExtFun (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (squash2D (w1B u v), (2 : ℝ) • u) := by
  simp [sheet1ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma contDiff_euc4ToEuc2Prod_fst : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
  contDiff_mkEuc2_swarm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

lemma contDiff_euc4ToEuc2Prod_snd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
  contDiff_mkEuc2_swarm (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

lemma contDiff_sheet0ExtFun : ContDiff ℝ ∞ sheet0ExtFun := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hwA_cd : ContDiff ℝ ∞ (fun x : Euc4 => w1A (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) := by
    unfold w1A
    refine contDiff_mkEuc2_swarm ?_ ?_
    · exact (contDiff_const.mul (contDiff_y1A.comp contDiff_euc4ToEuc2Prod_fst)).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (contDiff_vClamp2D.comp contDiff_euc4ToEuc2Prod_snd)))
    · exact (contDiff_const.mul ((contDiff_y2A.comp contDiff_euc4ToEuc2Prod_fst).sub
        (contDiff_hSm.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (contDiff_w2Sm.comp contDiff_euc4ToEuc2Prod_fst))))).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
          (contDiff_vClamp2D.comp contDiff_euc4ToEuc2Prod_snd)))
  have hne : w1A (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_w1A_gt_one (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2])
  have hsq_at : ContDiffAt ℝ ∞ (squash2D ∘ fun x : Euc4 => w1A (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) z :=
    (contDiffAt_squash2D hne).comp z hwA_cd.contDiffAt
  have hz2_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (2 : ℝ) • (euc4ToEuc2Prod x).1) z :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : Euc4 => (2 : ℝ))).smul contDiff_euc4ToEuc2Prod_fst).contDiffAt
  have hpair : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      ((squash2D ∘ fun x : Euc4 => w1A (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) x,
        (2 : ℝ) • (euc4ToEuc2Prod x).1)) z := hsq_at.prodMk hz2_at
  have he24 : ContDiff ℝ ∞ euc2ProdToEuc4 :=
    contDiff_euc2ProdToEuc4_swarm contDiff_fst contDiff_snd
  exact he24.contDiffAt.comp z hpair

lemma contDiff_sheet1ExtFun : ContDiff ℝ ∞ sheet1ExtFun := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hwB_cd : ContDiff ℝ ∞ (fun x : Euc4 => w1B (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) := by
    unfold w1B
    refine contDiff_mkEuc2_swarm ?_ ?_
    · exact (contDiff_const.mul (contDiff_y1B.comp contDiff_euc4ToEuc2Prod_fst)).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (contDiff_vClamp2D.comp contDiff_euc4ToEuc2Prod_snd)))
    · exact (contDiff_const.mul (contDiff_const.sub
        (contDiff_hSm.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
          (contDiff_w2Sm.comp contDiff_euc4ToEuc2Prod_fst))))).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
          (contDiff_vClamp2D.comp contDiff_euc4ToEuc2Prod_snd)))
  have hne : w1B (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_w1B_gt_one (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2])
  have hsq_at : ContDiffAt ℝ ∞ (squash2D ∘ fun x : Euc4 => w1B (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) z :=
    (contDiffAt_squash2D hne).comp z hwB_cd.contDiffAt
  have hz2_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (2 : ℝ) • (euc4ToEuc2Prod x).1) z :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : Euc4 => (2 : ℝ))).smul contDiff_euc4ToEuc2Prod_fst).contDiffAt
  have hpair : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      ((squash2D ∘ fun x : Euc4 => w1B (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2) x,
        (2 : ℝ) • (euc4ToEuc2Prod x).1)) z := hsq_at.prodMk hz2_at
  have he24 : ContDiff ℝ ∞ euc2ProdToEuc4 :=
    contDiff_euc2ProdToEuc4_swarm contDiff_fst contDiff_snd
  exact he24.contDiffAt.comp z hpair

lemma sheet0ExtFun_injective : Function.Injective sheet0ExtFun := by
  intro a b hab
  have hp := congrArg euc4ToEuc2Prod hab
  simp only [sheet0ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have hu : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 :=
    smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Prod.snd hp)
  have hw : w1A (euc4ToEuc2Prod a).1 (euc4ToEuc2Prod a).2 =
      w1A (euc4ToEuc2Prod b).1 (euc4ToEuc2Prod b).2 :=
    squash2D_injective (congrArg Prod.fst hp)
  rw [w1A_eq_add (euc4ToEuc2Prod a).1, w1A_eq_add (euc4ToEuc2Prod b).1, hu] at hw
  have hvc : sheetAEps • vClamp2D (euc4ToEuc2Prod a).2 = sheetAEps • vClamp2D (euc4ToEuc2Prod b).2 :=
    add_left_cancel (a := w1A (euc4ToEuc2Prod b).1 0) hw
  have hv : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 :=
    vClamp2D_injective (smul_right_injective (Euc 2) sheetAEps_pos.ne' hvc)
  have hpair : euc4ToEuc2Prod a = euc4ToEuc2Prod b := Prod.ext hu hv
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b, hpair]

lemma sheet1ExtFun_injective : Function.Injective sheet1ExtFun := by
  intro a b hab
  have hp := congrArg euc4ToEuc2Prod hab
  simp only [sheet1ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have hu : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 :=
    smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Prod.snd hp)
  have hw : w1B (euc4ToEuc2Prod a).1 (euc4ToEuc2Prod a).2 =
      w1B (euc4ToEuc2Prod b).1 (euc4ToEuc2Prod b).2 :=
    squash2D_injective (congrArg Prod.fst hp)
  rw [w1B_eq_add (euc4ToEuc2Prod a).1, w1B_eq_add (euc4ToEuc2Prod b).1, hu] at hw
  have hvc : sheetAEps • vClamp2D (euc4ToEuc2Prod a).2 = sheetAEps • vClamp2D (euc4ToEuc2Prod b).2 :=
    add_left_cancel (a := w1B (euc4ToEuc2Prod b).1 0) hw
  have hv : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 :=
    vClamp2D_injective (smul_right_injective (Euc 2) sheetAEps_pos.ne' hvc)
  have hpair : euc4ToEuc2Prod a = euc4ToEuc2Prod b := Prod.ext hu hv
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b, hpair]

/-- General block-triangular bijective-`fderiv` lemma for maps of the form
`z ↦ euc2ProdToEuc4 (squash2D (g u + sheetAEps • vClamp2D v), 2 • u)`. -/
private lemma bijective_fderiv_sheet_template {g : Euc 2 → Euc 2}
    (hg : ContDiff ℝ ∞ g) (hne : ∀ u v, g u + sheetAEps • vClamp2D v ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (fun x : Euc4 =>
      euc2ProdToEuc4 (squash2D (g (euc4ToEuc2Prod x).1 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2),
        (2 : ℝ) • (euc4ToEuc2Prod x).1)) z) := by
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let w := g u + sheetAEps • vClamp2D v
  have hw : w ≠ 0 := hne u v
  let e1 : Euc4 →L[ℝ] Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)])
  let e2 : Euc4 →L[ℝ] Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4),
      EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)])
  let e24 : Euc 2 × Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))])
  have he1 : ∀ x, e1 x = (euc4ToEuc2Prod x).1 := fun x => by
    ext i; fin_cases i <;> rfl
  have he2 : ∀ x, e2 x = (euc4ToEuc2Prod x).2 := fun x => by
    ext i; fin_cases i <;> rfl
  have he24 : ∀ p, e24 p = euc2ProdToEuc4 p := fun p => by
    ext i; fin_cases i <;> rfl
  have hdg : HasFDerivAt (fun x : Euc4 => g (euc4ToEuc2Prod x).1) ((fderiv ℝ g u).comp e1) z := by
    have h1 : (fun x : Euc4 => g (euc4ToEuc2Prod x).1) = g ∘ e1 := by
      funext x; exact congrArg g (he1 x).symm
    rw [h1]
    have hg_at : HasFDerivAt g (fderiv ℝ g u) (e1 z) := by
      rw [he1 z]; exact (hg.differentiable (by simp) u).hasFDerivAt
    exact hg_at.comp z e1.hasFDerivAt
  have hdv : HasFDerivAt (fun x : Euc4 => sheetAEps • vClamp2D (euc4ToEuc2Prod x).2)
      ((sheetAEps • fderiv ℝ vClamp2D v).comp e2) z := by
    have h1 : (fun x : Euc4 => sheetAEps • vClamp2D (euc4ToEuc2Prod x).2) =
        (fun y => sheetAEps • vClamp2D y) ∘ e2 := by
      funext x; exact congrArg (fun y => sheetAEps • vClamp2D y) (he2 x).symm
    rw [h1]
    have hv_at : HasFDerivAt (fun y : Euc 2 => sheetAEps • vClamp2D y)
        (sheetAEps • fderiv ℝ vClamp2D v) (e2 z) := by
      rw [he2 z]; exact (contDiff_vClamp2D.differentiable (by simp) v).hasFDerivAt.const_smul sheetAEps
    exact hv_at.comp z e2.hasFDerivAt
  have hsq : HasFDerivAt (fun x : Euc4 => squash2D (g (euc4ToEuc2Prod x).1 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2))
      ((fderiv ℝ squash2D w).comp ((fderiv ℝ g u).comp e1 + (sheetAEps • fderiv ℝ vClamp2D v).comp e2)) z := by
    have hsum := hdg.add hdv
    have hsq_at : HasFDerivAt squash2D (fderiv ℝ squash2D w)
        (g (euc4ToEuc2Prod z).1 + sheetAEps • vClamp2D (euc4ToEuc2Prod z).2) :=
      ((contDiffAt_squash2D hw).differentiableAt (by simp)).hasFDerivAt
    exact hsq_at.comp z hsum
  have hz2 : HasFDerivAt (fun x : Euc4 => (2 : ℝ) • (euc4ToEuc2Prod x).1) ((2 : ℝ) • e1) z := by
    have h1 : (fun x : Euc4 => (2 : ℝ) • (euc4ToEuc2Prod x).1) = (fun x => (2 : ℝ) • e1 x) := by
      funext x; rw [he1 x]
    rw [h1]; exact (e1.hasFDerivAt (x := z)).const_smul (2 : ℝ)
  have htot := e24.hasFDerivAt.comp z (hsq.prodMk hz2)
  have htot_eq : (fun x : Euc4 =>
      euc2ProdToEuc4 (squash2D (g (euc4ToEuc2Prod x).1 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2),
        (2 : ℝ) • (euc4ToEuc2Prod x).1)) =
      e24 ∘ fun x => (squash2D (g (euc4ToEuc2Prod x).1 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2),
        (2 : ℝ) • (euc4ToEuc2Prod x).1) := by funext x; exact (he24 _).symm
  rw [htot_eq, htot.fderiv]
  have hinj : Function.Injective (e24.comp
      (((fderiv ℝ squash2D w).comp ((fderiv ℝ g u).comp e1 + (sheetAEps • fderiv ℝ vClamp2D v).comp e2)).prod
        ((2 : ℝ) • e1))) := by
    intro a b hab
    have hp := congrArg euc4ToEuc2Prod (by simpa only [ContinuousLinearMap.comp_apply, he24] using hab)
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, ContinuousLinearMap.prod_apply] at hp
    have h1 : e1 a = e1 b :=
      smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Prod.snd hp)
    have h2 : ((fderiv ℝ g u).comp e1 + (sheetAEps • fderiv ℝ vClamp2D v).comp e2) a =
        ((fderiv ℝ g u).comp e1 + (sheetAEps • fderiv ℝ vClamp2D v).comp e2) b :=
      (bijective_fderiv_squash2D hw).1 (congrArg Prod.fst hp)
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, h1] at h2
    have h3 : fderiv ℝ vClamp2D v (e2 a) = fderiv ℝ vClamp2D v (e2 b) :=
      smul_right_injective (Euc 2) sheetAEps_pos.ne' (add_left_cancel h2)
    have h4 : e2 a = e2 b := (bijective_fderiv_vClamp2D v).1 h3
    rw [he1, he1] at h1; rw [he2, he2] at h4
    have hpair : euc4ToEuc2Prod a = euc4ToEuc2Prod b := Prod.ext h1 h4
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b, hpair]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma bijective_fderiv_sheet0ExtFun (z : Euc4) : Function.Bijective (fderiv ℝ sheet0ExtFun z) := by
  have hg : ContDiff ℝ ∞ (fun u : Euc 2 => w1A u 0) :=
    contDiff_mkEuc2_swarm
      ((contDiff_const.mul contDiff_y1A).add contDiff_const)
      ((contDiff_const.mul (contDiff_y2A.sub (contDiff_hSm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm)))).add contDiff_const)
  have hEq : sheet0ExtFun = fun x : Euc4 =>
      euc2ProdToEuc4 (squash2D (w1A (euc4ToEuc2Prod x).1 0 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2),
        (2 : ℝ) • (euc4ToEuc2Prod x).1) := by
    funext x; simp only [sheet0ExtFun, ← w1A_eq_add]
  rw [hEq]
  exact bijective_fderiv_sheet_template hg
    (fun u v => by rw [← w1A_eq_add]; exact norm_ne_zero_iff.mp (by linarith [norm_w1A_gt_one u v])) z

lemma bijective_fderiv_sheet1ExtFun (z : Euc4) : Function.Bijective (fderiv ℝ sheet1ExtFun z) := by
  have hg : ContDiff ℝ ∞ (fun u : Euc 2 => w1B u 0) :=
    contDiff_mkEuc2_swarm
      ((contDiff_const.mul contDiff_y1B).add contDiff_const)
      ((contDiff_const.mul (contDiff_const.sub (contDiff_hSm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm)))).add contDiff_const)
  have hEq : sheet1ExtFun = fun x : Euc4 =>
      euc2ProdToEuc4 (squash2D (w1B (euc4ToEuc2Prod x).1 0 + sheetAEps • vClamp2D (euc4ToEuc2Prod x).2),
        (2 : ℝ) • (euc4ToEuc2Prod x).1) := by
    funext x; simp only [sheet1ExtFun, ← w1B_eq_add]
  rw [hEq]
  exact bijective_fderiv_sheet_template hg
    (fun u v => by rw [← w1B_eq_add]; exact norm_ne_zero_iff.mp (by linarith [norm_w1B_gt_one u v])) z

lemma isOpenEmbedding_sheet0ExtFun : IsOpenEmbedding sheet0ExtFun :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    contDiff_sheet0ExtFun.continuous sheet0ExtFun_injective fun U hU => by
      have hbij : ∀ z ∈ (Set.univ : Set Euc4),
          Function.Bijective (fderiv ℝ (chartAt Euc4 (sheet0ExtFun z) ∘ sheet0ExtFun) z) := fun z _ => by
        simpa [chartAt_self_eq] using bijective_fderiv_sheet0ExtFun z
      exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_univ
        contDiff_sheet0ExtFun.contMDiff.contMDiffOn hbij hU (subset_univ _)

lemma isOpenEmbedding_sheet1ExtFun : IsOpenEmbedding sheet1ExtFun :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    contDiff_sheet1ExtFun.continuous sheet1ExtFun_injective fun U hU => by
      have hbij : ∀ z ∈ (Set.univ : Set Euc4),
          Function.Bijective (fderiv ℝ (chartAt Euc4 (sheet1ExtFun z) ∘ sheet1ExtFun) z) := fun z _ => by
        simpa [chartAt_self_eq] using bijective_fderiv_sheet1ExtFun z
      exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_univ
        contDiff_sheet1ExtFun.contMDiff.contMDiffOn hbij hU (subset_univ _)

lemma sheet0ExtFun_norm_lt_of_u_le {u v : Euc 2} (hu : ‖u‖ ≤ 2) :
    ‖sheet0ExtFun (euc2ProdToEuc4 (u, v))‖ < 5 := by
  rw [sheet0ExtFun_prod]
  have h1 := norm_squash2D_lt_one (w1A u v)
  have h2 : ‖(2 : ℝ) • u‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsq : ‖euc2ProdToEuc4 (squash2D (w1A u v), (2 : ℝ) • u)‖ ^ 2 =
      ‖squash2D (w1A u v)‖ ^ 2 + ‖(2 : ℝ) • u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; nlinarith [sq_abs (u 0), sq_abs (u 1)]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (squash2D (w1A u v), (2 : ℝ) • u)),
    norm_nonneg (squash2D (w1A u v)), norm_nonneg ((2 : ℝ) • u)]

lemma sheet1ExtFun_norm_lt_of_u_le {u v : Euc 2} (hu : ‖u‖ ≤ 2) :
    ‖sheet1ExtFun (euc2ProdToEuc4 (u, v))‖ < 5 := by
  rw [sheet1ExtFun_prod]
  have h1 := norm_squash2D_lt_one (w1B u v)
  have h2 : ‖(2 : ℝ) • u‖ ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsq : ‖euc2ProdToEuc4 (squash2D (w1B u v), (2 : ℝ) • u)‖ ^ 2 =
      ‖squash2D (w1B u v)‖ ^ 2 + ‖(2 : ℝ) • u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; nlinarith [sq_abs (u 0), sq_abs (u 1)]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (squash2D (w1B u v), (2 : ℝ) • u)),
    norm_nonneg (squash2D (w1B u v)), norm_nonneg ((2 : ℝ) • u)]

lemma sheet0ExtFun_z1_gt_half (z : Euc4) :
    (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (sheet0ExtFun z)).1‖ := by
  simp only [sheet0ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact norm_squash2D_gt_half_of_gt_one (norm_w1A_gt_one _ _)

lemma sheet1ExtFun_z1_gt_half (z : Euc4) :
    (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (sheet1ExtFun z)).1‖ := by
  simp only [sheet1ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact norm_squash2D_gt_half_of_gt_one (norm_w1B_gt_one _ _)

lemma sheet0ExtFun_z1_lt_one (z : Euc4) :
    ‖(euc4ToEuc2Prod (sheet0ExtFun z)).1‖ < 1 := by
  simp only [sheet0ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact norm_squash2D_lt_one _

lemma sheet1ExtFun_z1_lt_one (z : Euc4) :
    ‖(euc4ToEuc2Prod (sheet1ExtFun z)).1‖ < 1 := by
  simp only [sheet1ExtFun, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact norm_squash2D_lt_one _

/-- If `sheet0ExtFun (u, v) = sheet1ExtFun (u', v')`, then `u = u'`, `|u 1| < 1/128`,
and `‖u‖ < 2/5`. In particular, for `2/5 ≤ ‖u‖`, the two full extended framings are disjoint! -/
lemma sheet0_eq_sheet1_bounds {u u' v v' : Euc 2}
    (h : sheet0ExtFun (euc2ProdToEuc4 (u, v)) = sheet1ExtFun (euc2ProdToEuc4 (u', v'))) :
    u = u' ∧ |u 1| < 1 / 128 ∧ |y1A u| < 1 ∧ ‖u‖ < 1 / 3 := by
  rw [sheet0ExtFun_prod, sheet1ExtFun_prod] at h
  have hp := congrArg euc4ToEuc2Prod h
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have hu : u = u' := smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Prod.snd hp)
  subst hu
  have hw : w1A u v = w1B u v' := squash2D_injective (congrArg Prod.fst hp)
  have h0 : 8 * cubicOff (u 1) = sheetAEps * vClamp2D v' 0 - sheetAEps * vClamp2D v 0 := by
    have hc := congrArg (fun x : Euc 2 => x 0) hw
    simp only [w1A, w1B, mkEuc2_zero] at hc
    have := y1A_sub_y1B u
    linarith
  have hε0 := abs_eps_vClamp2D_lt v 0
  have hε0' := abs_eps_vClamp2D_lt v' 0
  have hcub_lt : |cubicOff (u 1)| < 1 / 128 := by
    have h8 : |8 * cubicOff (u 1)| < 1 / 16 := by
      rw [h0]
      have htri := abs_sub (sheetAEps * vClamp2D v' 0) (sheetAEps * vClamp2D v 0)
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h8; linarith
  have hu1_lt : |u 1| < 1 / 128 := by
    by_contra! hge
    have hbig : 1 / 64 ≤ |cubicOff (u 1)| := by
      unfold cubicOff
      rcases le_or_gt 0 (u 1) with hp | hn
      · rw [abs_of_nonneg hp] at hge
        have hpos : 1 / 64 ≤ 1000 * u 1 ^ 3 + 2 * u 1 := by nlinarith [sq_nonneg (u 1)]
        rw [abs_of_pos (by linarith)]; exact hpos
      · rw [abs_of_neg hn] at hge
        have hneg : 1000 * u 1 ^ 3 + 2 * u 1 ≤ -(1 / 64) := by nlinarith [sq_nonneg (u 1)]
        rw [abs_of_neg (by linarith)]; linarith
    linarith
  have h1 : 8 * (y2A u - 1) = sheetAEps * vClamp2D v' 1 - sheetAEps * vClamp2D v 1 := by
    have hc := congrArg (fun x : Euc 2 => x 1) hw
    simp only [w1A, w1B, mkEuc2_one] at hc
    linarith
  have hε1 := abs_eps_vClamp2D_lt v 1
  have hε1' := abs_eps_vClamp2D_lt v' 1
  have hy2_gt : 1 / 2 < fingerAmplitude (DiffTop.mkEuc4 (w2Sm u 0) (y1A u) 0 (w2Sm u 1)) := by
    have hsub : |y2A u - 1| < 1 / 128 := by
      have h8 : |8 * (y2A u - 1)| < 1 / 16 := by
        rw [h1]
        have htri := abs_sub (sheetAEps * vClamp2D v' 1) (sheetAEps * vClamp2D v 1)
        linarith
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h8; linarith
    have htilt_nn : 0 ≤ sheetAEps * ((u 0) ^ 2 / (1 + (u 0) ^ 2)) := by
      exact mul_nonneg sheetAEps_pos.le (div_nonneg (sq_nonneg _) (by positivity))
    unfold y2A at hsub
    rw [abs_lt] at hsub
    linarith
  have hst_pos : 0 < Real.smoothTransition (1 - (w2Sm u 0 ^ 2 + y1A u ^ 2)) := by
    by_contra! hle
    have h0' : Real.smoothTransition (1 - (w2Sm u 0 ^ 2 + y1A u ^ 2)) = 0 :=
      le_antisymm hle (Real.smoothTransition.nonneg _)
    unfold fingerAmplitude at hy2_gt
    simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three, h0', mul_zero, zero_mul] at hy2_gt
    linarith
  have harg_pos : 0 < 1 - (w2Sm u 0 ^ 2 + y1A u ^ 2) := by
    by_contra! hnp
    rw [Real.smoothTransition.zero_of_nonpos hnp] at hst_pos
    exact lt_irrefl 0 hst_pos
  have hy1_lt : |y1A u| < 1 := by
    have : y1A u ^ 2 < 1 := by nlinarith [sq_nonneg (w2Sm u 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (y1A u)]
  have hy0_lt : |w2Sm u 0| < 1 / 2 := by
    have hEq : 2 * w2Sm u 0 = y1A u - cubicOff (u 1) := by unfold y1A cubicOff; ring
    have h2lt : |2 * w2Sm u 0| < 1 + 1 / 128 := by
      rw [hEq]; linarith [abs_sub (y1A u) (cubicOff (u 1))]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2lt
    have hsq0 : w2Sm u 0 ^ 2 + (2 * w2Sm u 0 + cubicOff (u 1)) ^ 2 < 1 := by
      have : y1A u = 2 * w2Sm u 0 + cubicOff (u 1) := by unfold y1A cubicOff; ring
      rw [← this]; linarith [harg_pos]
    rw [abs_lt] at hcub_lt
    have h5 : 5 * w2Sm u 0 ^ 2 < 1 + 1 / 32 := by
      nlinarith [sq_nonneg (cubicOff (u 1)), abs_nonneg (w2Sm u 0),
        (abs_lt.mp (show |w2Sm u 0| < 1 by linarith)).1,
        (abs_lt.mp (show |w2Sm u 0| < 1 by linarith)).2]
    have hsq_lt : w2Sm u 0 ^ 2 < 1 / 4 := by linarith
    rw [← sq_abs] at hsq_lt; nlinarith [abs_nonneg (w2Sm u 0)]
  have hu0_lt : |u 0| < 1 / 4 := by linarith [abs_w2Sm_ge_two_abs u 0]
  have hunorm_lt : ‖u‖ < 1 / 3 := by
    have hsq : ‖u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [norm_sq_euc2_swarm]
      have h0s : u 0 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
      have h1s : u 1 ^ 2 < 1 / 16384 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
      linarith
    nlinarith [norm_nonneg u]
  exact ⟨rfl, hu1_lt, hy1_lt, hunorm_lt⟩

lemma sheet0_sheet1_disjoint_of_norm_ge {u u' v v' : Euc 2} (hu : 1 / 3 ≤ ‖u‖) :
    sheet0ExtFun (euc2ProdToEuc4 (u, v)) ≠ sheet1ExtFun (euc2ProdToEuc4 (u', v')) := fun h => by
  have := (sheet0_eq_sheet1_bounds h).2.2.2
  linarith

/-! ### 2.1 Exact Two Opposite-Sign Transverse Intersections `uPos0` and `uNeg0` -/

/-- Auxiliary 1D function `t ↦ y2A (t, 0)` along the `u₁ = 0` axis. -/
def y2A_axis (t : ℝ) : ℝ := y2A (mkEuc2 t 0)

lemma contDiff_y2A_axis : ContDiff ℝ ∞ y2A_axis :=
  contDiff_y2A.comp (contDiff_mkEuc2_swarm contDiff_id contDiff_const)

lemma y2A_axis_even (t : ℝ) : y2A_axis (-t) = y2A_axis t := by
  unfold y2A_axis y2A fingerAmplitude y1A w2Sm rSm
  have hnorm : ‖mkEuc2 (-t) (0 : ℝ)‖ ^ 2 = ‖mkEuc2 t (0 : ℝ)‖ ^ 2 := by
    rw [norm_sq_euc2_swarm, norm_sq_euc2_swarm]; simp
  have hw0 : ((1 - 2 * cap044 (Real.sqrt (‖mkEuc2 (-t) 0‖ ^ 2 + sheetADelta ^ 2)))⁻¹ •
      ((2 : ℝ) • mkEuc2 (-t) 0)) 0 =
      -(((1 - 2 * cap044 (Real.sqrt (‖mkEuc2 t 0‖ ^ 2 + sheetADelta ^ 2)))⁻¹ •
      ((2 : ℝ) • mkEuc2 t 0)) 0) := by
    rw [hnorm]; simp [mkEuc2]
  have hw1 : ((1 - 2 * cap044 (Real.sqrt (‖mkEuc2 (-t) 0‖ ^ 2 + sheetADelta ^ 2)))⁻¹ •
      ((2 : ℝ) • mkEuc2 (-t) 0)) 1 = 0 := by simp [mkEuc2]
  have hw1' : ((1 - 2 * cap044 (Real.sqrt (‖mkEuc2 t 0‖ ^ 2 + sheetADelta ^ 2)))⁻¹ •
      ((2 : ℝ) • mkEuc2 t 0)) 1 = 0 := by simp [mkEuc2]
  simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three, mkEuc2_zero, mkEuc2_one,
    hw0, hw1, hw1', zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero, neg_sq]
  ring_nf

lemma y2A_axis_eq_explicit (t : ℝ) :
    y2A_axis t =
      2 * Real.smoothTransition (1 - 5 * (w2Sm (mkEuc2 t 0) 0) ^ 2) -
        sheetAEps * (t ^ 2 / (1 + t ^ 2)) := by
  unfold y2A_axis y2A fingerAmplitude y1A
  have hw1 : w2Sm (mkEuc2 t 0) 1 = 0 := by rw [w2Sm_coord]; simp
  have hb3 : fingerBump3 (0 : ℝ) = 1 :=
    fingerBump3.one_of_mem_closedBall (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 2; norm_num))
  simp only [mkEuc4_zero, mkEuc4_one, mkEuc4_three, mkEuc2_zero, mkEuc2_one,
    hw1, hb3, mul_one, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
  ring_nf

lemma y2A_axis_zero : y2A_axis 0 = 2 := by
  rw [y2A_axis_eq_explicit]
  have hw0 : w2Sm (mkEuc2 0 0) 0 = 0 := by rw [w2Sm_coord]; simp
  rw [hw0]; norm_num [Real.smoothTransition.one_of_one_le]

lemma y2A_axis_at_third : y2A_axis (1 / 3) < 0 := by
  rw [y2A_axis_eq_explicit]
  have hw0 : 2 / 3 ≤ |w2Sm (mkEuc2 (1 / 3) 0) 0| := by
    have := abs_w2Sm_ge_two_abs (mkEuc2 (1 / 3) 0) 0
    simp only [mkEuc2_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    linarith
  have hsq : 1 ≤ 5 * (w2Sm (mkEuc2 (1 / 3) 0) 0) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (w2Sm (mkEuc2 (1 / 3) 0) 0)]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  have hpos : 0 < sheetAEps * ((1 / 3 : ℝ) ^ 2 / (1 + (1 / 3 : ℝ) ^ 2)) := by
    exact mul_pos sheetAEps_pos (by norm_num)
  linarith

lemma y2A_axis_strictAntiOn : StrictAntiOn y2A_axis (Set.Ici 0) := by
  intro a ha b hb hab
  rw [y2A_axis_eq_explicit, y2A_axis_eq_explicit]
  have hw_lt : w2Sm (mkEuc2 a 0) 0 < w2Sm (mkEuc2 b 0) 0 :=
    w2Sm_fst_strictMono_nonneg 0 ha hb hab
  have hwa_nn : 0 ≤ w2Sm (mkEuc2 a 0) 0 := by
    rw [w2Sm_coord]; simp only [mkEuc2_zero]
    exact div_nonneg (by linarith [show (0 : ℝ) ≤ a from ha]) (by linarith [one_sub_two_rSm_ge (mkEuc2 a 0)])
  have hst : Real.smoothTransition (1 - 5 * (w2Sm (mkEuc2 b 0) 0) ^ 2) ≤
      Real.smoothTransition (1 - 5 * (w2Sm (mkEuc2 a 0) 0) ^ 2) :=
    Real.smoothTransition.monotone (by nlinarith)
  have htilt : a ^ 2 / (1 + a ^ 2) < b ^ 2 / (1 + b ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have ha0 : 0 ≤ a := ha
    nlinarith
  nlinarith [sheetAEps_pos]

lemma deriv_y2A_axis_neg {t : ℝ} (ht : 0 < t) : deriv y2A_axis t < 0 := by
  let f1 : ℝ → ℝ := fun x => 2 * Real.smoothTransition (1 - 5 * (w2Sm (mkEuc2 x 0) 0) ^ 2)
  let f2 : ℝ → ℝ := fun x => sheetAEps * (x ^ 2 / (1 + x ^ 2))
  have hEq : y2A_axis = fun x => f1 x - f2 x := by
    funext x; exact y2A_axis_eq_explicit x
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
        (contDiff_w2Sm.comp (contDiff_mkEuc2_swarm contDiff_id contDiff_const))).pow 2))))
  have hf1_anti : AntitoneOn f1 (Set.Ici 0) := by
    intro a ha b hb hab
    have hw_le : w2Sm (mkEuc2 a 0) 0 ≤ w2Sm (mkEuc2 b 0) 0 :=
      (w2Sm_fst_strictMono_nonneg 0).monotoneOn ha hb hab
    have hwa_nn : 0 ≤ w2Sm (mkEuc2 a 0) 0 := by
      rw [w2Sm_coord]; simp only [mkEuc2_zero]
      exact div_nonneg (by linarith [show (0 : ℝ) ≤ a from ha]) (by linarith [one_sub_two_rSm_ge (mkEuc2 a 0)])
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by nlinarith)) (by norm_num)
  have hf1_deriv_np : deriv f1 t ≤ 0 := by
    have hmono : MonotoneOn (fun x => -f1 x) (Set.Ici 0) := fun a ha b hb hab =>
      neg_le_neg (hf1_anti ha hb hab)
    have hnn : 0 ≤ deriv (fun x => -f1 x) t := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
      exact hmono.derivWithin_nonneg
    have hneg : deriv (fun x => -f1 x) t = -deriv f1 t := deriv.neg
    linarith
  have hf2_has : HasDerivAt f2 (sheetAEps * (2 * t / (1 + t ^ 2) ^ 2)) t := by
    have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun x : ℝ => (1 : ℝ) + x ^ 2) (2 * t) t := by
      have hr : HasDerivAt (fun x : ℝ => (1 : ℝ) + x ^ 2) (0 + 2 * t) t :=
        (hasDerivAt_const t (1 : ℝ)).add hnum
      rwa [zero_add] at hr
    have hdiv := hnum.div hden (by positivity)
    have hmul := hdiv.const_mul sheetAEps
    convert hmul using 1
    field_simp [(by positivity : (1 + t ^ 2) ≠ 0)]
    ring
  rw [hEq]
  have hsub_d : deriv (fun x => f1 x - f2 x) t = deriv f1 t - deriv f2 t :=
    deriv_sub (hf1_cd.differentiable (by simp) t) hf2_has.differentiableAt
  rw [hsub_d, hf2_has.deriv]
  have hpos : 0 < sheetAEps * (2 * t / (1 + t ^ 2) ^ 2) := by
    exact mul_pos sheetAEps_pos (div_pos (by linarith) (by positivity))
  linarith

lemma deriv_y2A_axis_pos {t : ℝ} (ht : t < 0) : 0 < deriv y2A_axis t := by
  have hneg : 0 < -t := by linarith
  have hcomp : HasDerivAt (fun x => y2A_axis (-x)) (-deriv y2A_axis (-t)) t := by
    have h1 := (contDiff_y2A_axis.differentiable (by simp) (-t)).hasDerivAt
    have h2 : HasDerivAt (y2A_axis ∘ fun x : ℝ => -x) (deriv y2A_axis (-t) * (-1)) t :=
      h1.comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h2
  have hEq : (fun x => y2A_axis (-x)) = y2A_axis := by funext x; exact y2A_axis_even x
  rw [hEq] at hcomp
  rw [hcomp.deriv]
  linarith [deriv_y2A_axis_neg hneg]

/-- Existence and uniqueness of `uStar ∈ (0, 1/3)` where `y2A_axis uStar = 1`. -/
lemma exists_unique_uStar : ∃! t : ℝ, 0 < t ∧ y2A_axis t = 1 := by
  have hcont : ContinuousOn y2A_axis (Set.Icc 0 (1 / 3)) :=
    contDiff_y2A_axis.continuous.continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (y2A_axis (1 / 3)) (y2A_axis 0) := by
    rw [y2A_axis_zero]; exact ⟨by linarith [y2A_axis_at_third], by norm_num⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 3) hcont hmem
  have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 fun h0 => by
    rw [← h0, y2A_axis_zero] at ht_eq; norm_num at ht_eq
  refine ⟨t, ⟨ht_pos, ht_eq⟩, fun s ⟨hs_pos, hs_eq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := y2A_axis_strictAntiOn hs_pos.le ht_pos.le hlt; linarith
  · have := y2A_axis_strictAntiOn ht_pos.le hs_pos.le hgt; linarith

def uStar : ℝ := Classical.choose exists_unique_uStar

lemma uStar_pos : 0 < uStar := (Classical.choose_spec exists_unique_uStar).1.1

lemma y2A_axis_uStar : y2A_axis uStar = 1 := (Classical.choose_spec exists_unique_uStar).1.2

lemma uStar_lt_third : uStar < 1 / 3 := by
  by_contra! hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · have := y2A_axis_at_third; rw [heq, y2A_axis_uStar] at this; linarith
  · have := y2A_axis_strictAntiOn (by norm_num : (0 : ℝ) ≤ 1 / 3) uStar_pos.le hlt
    linarith [y2A_axis_at_third, y2A_axis_uStar]

lemma uStar_gt_tenth : (1 / 20 : ℝ) < uStar := by
  by_contra! hle
  have h1 : y2A_axis (1 / 20) ≤ y2A_axis uStar :=
    y2A_axis_strictAntiOn.antitoneOn uStar_pos.le (by norm_num) hle
  rw [y2A_axis_uStar, y2A_axis_eq_explicit] at h1
  have hr : rSm (mkEuc2 (1 / 20) 0) ≤ 1 / 10 := by
    have hun : ‖mkEuc2 (1 / 20) (0 : ℝ)‖ ≤ 2 / 5 := by
      have : ‖mkEuc2 (1 / 20) (0 : ℝ)‖ ^ 2 = (1 / 20 : ℝ) ^ 2 := by
        rw [norm_sq_euc2_swarm]; simp
      nlinarith [norm_nonneg (mkEuc2 (1 / 20) (0 : ℝ))]
    rw [rSm_eq_sqrt_of_norm_le hun]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [norm_sq_euc2_swarm]; simp only [mkEuc2_zero, mkEuc2_one]
    have hδ := sheetADelta_le; have hδp := sheetADelta_pos
    nlinarith
  have hw0 : w2Sm (mkEuc2 (1 / 20) 0) 0 ≤ 1 / 8 := by
    rw [w2Sm_coord]; simp only [mkEuc2_zero]
    rw [div_le_iff₀ (by linarith [one_sub_two_rSm_ge (mkEuc2 (1 / 20) 0)])]
    linarith
  have hw0_nn : 0 ≤ w2Sm (mkEuc2 (1 / 20) 0) 0 := by
    rw [w2Sm_coord]; simp only [mkEuc2_zero]
    exact div_nonneg (by norm_num) (by linarith [one_sub_two_rSm_ge (mkEuc2 (1 / 20) 0)])
  have harg : (7 / 8 : ℝ) ≤ 1 - 5 * (w2Sm (mkEuc2 (1 / 20) 0) 0) ^ 2 := by nlinarith
  have hst := transition_seven_eighths_gt_fifteen_sixteenths.trans_le (Real.smoothTransition.monotone harg)
  have htilt : sheetAEps * ((1 / 20 : ℝ) ^ 2 / (1 + (1 / 20 : ℝ) ^ 2)) ≤ 1 / 128 := by
    have := sheetAEps_le; nlinarith [sheetAEps_pos]
  linarith

/-- Positive-side intersection parameter `uPos0 = (+uStar, 0) ∈ ClosedD2`. -/
def uPos0 : ClosedD2 :=
  ⟨mkEuc2 uStar 0, by
    rw [mem_closedBall_zero_iff]
    have : ‖mkEuc2 uStar (0 : ℝ)‖ ^ 2 = uStar ^ 2 := by rw [norm_sq_euc2_swarm]; simp
    nlinarith [norm_nonneg (mkEuc2 uStar (0 : ℝ)), uStar_pos, uStar_lt_third]⟩

/-- Negative-side intersection parameter `uNeg0 = (-uStar, 0) ∈ ClosedD2`. -/
def uNeg0 : ClosedD2 :=
  ⟨mkEuc2 (-uStar) 0, by
    rw [mem_closedBall_zero_iff]
    have : ‖mkEuc2 (-uStar) (0 : ℝ)‖ ^ 2 = uStar ^ 2 := by rw [norm_sq_euc2_swarm]; simp
    nlinarith [norm_nonneg (mkEuc2 (-uStar) (0 : ℝ)), uStar_pos, uStar_lt_third]⟩

lemma uPos0_ne_uNeg0 : uPos0 ≠ uNeg0 := fun h => by
  have hc := congrArg (fun x : ClosedD2 => (x : Euc 2) 0) h
  simp only [uPos0, uNeg0, mkEuc2_zero] at hc
  linarith [uStar_pos]

lemma sheet0_sheet1_core_inter_iff (u u' : Euc 2) :
    sheet0ExtFun (euc2ProdToEuc4 (u, 0)) = sheet1ExtFun (euc2ProdToEuc4 (u', 0)) ↔
      u = u' ∧ (u = uPos0.1 ∨ u = uNeg0.1) := by
  constructor
  · intro h
    have ⟨hu, _, _, _⟩ := sheet0_eq_sheet1_bounds h
    subst hu
    rw [sheet0ExtFun_prod, sheet1ExtFun_prod] at h
    have hw : w1A u 0 = w1B u 0 :=
      squash2D_injective (by
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun p => (euc4ToEuc2Prod p).1) h)
    have h0 : cubicOff (u 1) = 0 := by
      have hc := congrArg (fun x : Euc 2 => x 0) hw
      simp only [w1A, w1B, mkEuc2_zero, vClamp2D_zero, PiLp.zero_apply, mul_zero, add_zero] at hc
      have := y1A_sub_y1B u
      linarith
    have hu1 : u 1 = 0 := (cubicOff_eq_zero_iff _).mp h0
    have hmk : u = mkEuc2 (u 0) 0 := by ext i; fin_cases i <;> simp [hu1]
    have h1 : y2A_axis (u 0) = 1 := by
      have hc := congrArg (fun x : Euc 2 => x 1) hw
      simp only [w1A, w1B, mkEuc2_one, vClamp2D_zero, PiLp.zero_apply, mul_zero, add_zero] at hc
      change y2A (mkEuc2 (u 0) 0) = 1
      rw [← hmk]; linarith
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy (u 0) 0 with hneg | hzero | hpos
    · right
      have hpos' : 0 < -(u 0) := by linarith
      have heq' : y2A_axis (-(u 0)) = 1 := by rw [y2A_axis_even, h1]
      have huniq := (Classical.choose_spec exists_unique_uStar).2 (-(u 0)) ⟨hpos', heq'⟩
      have hu0_eq : u 0 = -uStar := by change -(u 0) = uStar at huniq; linarith
      rw [hmk, hu0_eq]; rfl
    · rw [hzero, y2A_axis_zero] at h1; norm_num at h1
    · left
      have huniq := (Classical.choose_spec exists_unique_uStar).2 (u 0) ⟨hpos, h1⟩
      change u 0 = uStar at huniq
      rw [hmk, huniq]; rfl
  · rintro ⟨rfl, h | h⟩
    · rw [sheet0ExtFun_prod, sheet1ExtFun_prod, h]
      refine congrArg euc2ProdToEuc4 (Prod.ext (congrArg squash2D ?_) rfl)
      ext i; fin_cases i
      · simp [w1A, w1B, y1A, y1B, uPos0, vClamp2D_zero]
      · change 8 * (y2A uPos0.1 - hSm (w2Sm uPos0.1 0)) + sheetAEps * vClamp2D 0 1 =
          8 * (1 - hSm (w2Sm uPos0.1 0)) + sheetAEps * vClamp2D 0 1
        rw [show y2A uPos0.1 = 1 from y2A_axis_uStar]
    · rw [sheet0ExtFun_prod, sheet1ExtFun_prod, h]
      refine congrArg euc2ProdToEuc4 (Prod.ext (congrArg squash2D ?_) rfl)
      ext i; fin_cases i
      · simp [w1A, w1B, y1A, y1B, uNeg0, vClamp2D_zero]
      · change 8 * (y2A uNeg0.1 - hSm (w2Sm uNeg0.1 0)) + sheetAEps * vClamp2D 0 1 =
          8 * (1 - hSm (w2Sm uNeg0.1 0)) + sheetAEps * vClamp2D 0 1
        rw [show y2A uNeg0.1 = 1 by change y2A_axis (-uStar) = 1; rw [y2A_axis_even, y2A_axis_uStar]]

/-- Core map `u ↦ sheet0ExtFun (u, 0)` on `Euc 2`. -/
def sheet0CoreMap (u : Euc 2) : Euc4 := sheet0ExtFun (euc2ProdToEuc4 (u, 0))

/-- Core map `u ↦ sheet1ExtFun (u, 0)` on `Euc 2`. -/
def sheet1CoreMap (u : Euc 2) : Euc4 := sheet1ExtFun (euc2ProdToEuc4 (u, 0))

private lemma det_transverse_sheet0_sheet1_axis (t : ℝ)
    (heq : w1A (mkEuc2 t 0) 0 = w1B (mkEuc2 t 0) 0) :
    LinearMap.det
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        sheet0CoreMap sheet1CoreMap (mkEuc2 t 0) (mkEuc2 t 0)).toLinearMap =
      -(4 * LinearMap.det (fderiv ℝ squash2D (w1A (mkEuc2 t 0) 0)).toLinearMap *
        (16 * (8 * deriv y2A_axis t))) := by
  let u := mkEuc2 t 0
  let w := w1A u 0
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_w1A_gt_one u 0])
  have hwB_eq : w1B u 0 = w := heq.symm
  let gA : Euc 2 → Euc 2 := fun x => w1A x 0
  let gB : Euc 2 → Euc 2 := fun x => w1B x 0
  have hgA_cd : ContDiff ℝ ∞ gA :=
    contDiff_mkEuc2_swarm ((contDiff_const.mul contDiff_y1A).add contDiff_const)
      ((contDiff_const.mul (contDiff_y2A.sub (contDiff_hSm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm)))).add contDiff_const)
  have hgB_cd : ContDiff ℝ ∞ gB :=
    contDiff_mkEuc2_swarm ((contDiff_const.mul contDiff_y1B).add contDiff_const)
      ((contDiff_const.mul (contDiff_const.sub (contDiff_hSm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_w2Sm)))).add contDiff_const)
  let e24 : Euc 2 × Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))])
  have he24 : ∀ p, e24 p = euc2ProdToEuc4 p := fun p => by ext i; fin_cases i <;> rfl
  have hfA : HasFDerivAt sheet0CoreMap
      (e24.comp (((fderiv ℝ squash2D w).comp (fderiv ℝ gA u)).prod ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)))) u := by
    have hEq : sheet0CoreMap = e24 ∘ fun x => (squash2D (gA x), (2 : ℝ) • x) := by
      funext x; rw [Function.comp_apply, he24]; exact sheet0ExtFun_prod x 0
    rw [hEq]
    have h1 := ((contDiffAt_squash2D hw_ne).differentiableAt (by simp)).hasFDerivAt.comp u
      (hgA_cd.differentiable (by simp) u).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Euc 2 => (2 : ℝ) • x)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      (hasFDerivAt_id (𝕜 := ℝ) u).const_smul (2 : ℝ)
    exact e24.hasFDerivAt.comp u (h1.prodMk h2)
  have hfB : HasFDerivAt sheet1CoreMap
      (e24.comp (((fderiv ℝ squash2D w).comp (fderiv ℝ gB u)).prod ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)))) u := by
    have hEq : sheet1CoreMap = e24 ∘ fun x => (squash2D (gB x), (2 : ℝ) • x) := by
      funext x; rw [Function.comp_apply, he24]; exact sheet1ExtFun_prod x 0
    rw [hEq]
    have hgBu : gB u = w := hwB_eq
    have hwB_ne : gB u ≠ 0 := by rw [hgBu]; exact hw_ne
    have h1 := ((contDiffAt_squash2D hwB_ne).differentiableAt (by simp)).hasFDerivAt.comp u
      (hgB_cd.differentiable (by simp) u).hasFDerivAt
    rw [hgBu] at h1
    have h2 : HasFDerivAt (fun x : Euc 2 => (2 : ℝ) • x)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      (hasFDerivAt_id (𝕜 := ℝ) u).const_smul (2 : ℝ)
    exact e24.hasFDerivAt.comp u (h1.prodMk h2)
  let D : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ gA u - fderiv ℝ gB u
  let S : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ squash2D w
  let p1 : Euc4 →L[ℝ] Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)])
  let p2 : Euc4 →L[ℝ] Euc 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4),
      EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)])
  let M1 : Euc4 →L[ℝ] Euc4 := e24.comp ((S.comp p1).prod ((2 : ℝ) • p2))
  let M2 : Euc4 →L[ℝ] Euc4 := e24.comp (((fderiv ℝ gA u).comp p1 + (fderiv ℝ gB u).comp p2).prod (p1 + p2))
  let E_col : Euc4 →L[ℝ] Euc4 := e24.comp (p1.prod (p2 - p1))
  let M3 : Euc4 →L[ℝ] Euc4 := e24.comp ((D.comp p1 + (fderiv ℝ gB u).comp p2).prod p2)
  have hT_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num) sheet0CoreMap sheet1CoreMap u u =
      M1.comp M2 := by
    ext v i
    rw [transverseDiffMap, hfA.fderiv, hfB.fderiv]
    have hL : (projLeft (show 2 + 2 = 4 by norm_num)) v = p1 v := by ext k; fin_cases k <;> rfl
    have hR : (projRight (show 2 + 2 = 4 by norm_num)) v = p2 v := by ext k; fin_cases k <;> rfl
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, smul_apply, hL, hR, M1, M2, S, he24]
    have hp1 : p1 (euc2ProdToEuc4 ((fderiv ℝ gA u) (p1 v) + (fderiv ℝ gB u) (p2 v), p1 v + p2 v)) =
        (fderiv ℝ gA u) (p1 v) + (fderiv ℝ gB u) (p2 v) := by ext k; fin_cases k <;> rfl
    have hp2 : p2 (euc2ProdToEuc4 ((fderiv ℝ gA u) (p1 v) + (fderiv ℝ gB u) (p2 v), p1 v + p2 v)) =
        p1 v + p2 v := by ext k; fin_cases k <;> rfl
    rw [hp1, hp2, map_add, smul_add]
    fin_cases i <;> simp [euc2ProdToEuc4]
  have hM2_eq : M2.comp E_col = M3 := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, M2, E_col, M3, D, he24]
    have hp1 : p1 (euc2ProdToEuc4 (p1 v, p2 v - p1 v)) = p1 v := by ext k; fin_cases k <;> rfl
    have hp2 : p2 (euc2ProdToEuc4 (p1 v, p2 v - p1 v)) = p2 v - p1 v := by ext k; fin_cases k <;> rfl
    rw [hp1, hp2, map_sub]
    have hsub1 : (fderiv ℝ gA u) (p1 v) + ((fderiv ℝ gB u) (p2 v) - (fderiv ℝ gB u) (p1 v)) =
        ((fderiv ℝ gA u) (p1 v) - (fderiv ℝ gB u) (p1 v)) + (fderiv ℝ gB u) (p2 v) := by abel
    have hsub2 : p1 v + (p2 v - p1 v) = p2 v := by abel
    rw [hsub1, hsub2]
  have hdet_E : LinearMap.det E_col.toLinearMap = 1 := by
    rw [det_euc4_eq_matrix_swarm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [E_col, e24, p1, p2, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      EuclideanSpace.single]
  have hp1_0 : p1 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp [p1, EuclideanSpace.single]
  have hp1_1 : p1 (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp [p1, EuclideanSpace.single]
  have hp1_2 : p1 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 := by
    ext k; fin_cases k <;> simp [p1, EuclideanSpace.single]
  have hp1_3 : p1 (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
    ext k; fin_cases k <;> simp [p1, EuclideanSpace.single]
  have hp2_0 : p2 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
    ext k; fin_cases k <;> simp [p2, EuclideanSpace.single]
  have hp2_1 : p2 (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 0 := by
    ext k; fin_cases k <;> simp [p2, EuclideanSpace.single]
  have hp2_2 : p2 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp [p2, EuclideanSpace.single]
  have hp2_3 : p2 (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = EuclideanSpace.single (1 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp [p2, EuclideanSpace.single]
  have hM1_val : ∀ v : Euc4, M1 v = euc2ProdToEuc4 (S (p1 v), (2 : ℝ) • p2 v) := fun v => he24 _
  have hM3_val : ∀ v : Euc4, M3 v = euc2ProdToEuc4 (D (p1 v) + (fderiv ℝ gB u) (p2 v), p2 v) :=
    fun v => he24 _
  have hdet_M1 : LinearMap.det M1.toLinearMap = 4 * LinearMap.det S.toLinearMap := by
    rw [det_euc4_eq_matrix_swarm, det_euc2_eq_matrix_swarm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [hM1_val, hp1_0, hp1_1, hp1_2, hp1_3, hp2_0, hp2_1, hp2_2, hp2_3,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, euc2ProdToEuc4,
      EuclideanSpace.single]
    ring
  have hdet_M3 : LinearMap.det M3.toLinearMap = LinearMap.det D.toLinearMap := by
    rw [det_euc4_eq_matrix_swarm, det_euc2_eq_matrix_swarm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [hM3_val, hp1_0, hp1_1, hp1_2, hp1_3, hp2_0, hp2_1, hp2_2, hp2_3,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, euc2ProdToEuc4,
      EuclideanSpace.single]
    ring
  have hD_eq : D = fderiv ℝ (fun x : Euc 2 => gA x - gB x) u :=
    (fderiv_sub (hgA_cd.differentiable (by simp) u) (hgB_cd.differentiable (by simp) u)).symm
  have hdiff_eq : ∀ x : Euc 2, gA x - gB x =
      mkEuc2 (8 * cubicOff (x 1)) (8 * (y2A x - 1)) := by
    intro x; ext i; fin_cases i
    · change gA x 0 - gB x 0 = 8 * cubicOff (x 1)
      simp only [gA, gB, w1A, w1B, mkEuc2_zero, vClamp2D_zero, PiLp.zero_apply, mul_zero, add_zero]
      have := y1A_sub_y1B x; linarith
    · change gA x 1 - gB x 1 = 8 * (y2A x - 1)
      simp only [gA, gB, w1A, w1B, mkEuc2_one, vClamp2D_zero, PiLp.zero_apply, mul_zero, add_zero]
      ring
  have hD0 : ∀ v : Euc 2, (D v) 0 = 16 * v 1 := by
    intro v
    have hc0 : HasFDerivAt (fun x : Euc 2 => (gA x - gB x) 0)
        ((16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
      have hfun : (fun x : Euc 2 => (gA x - gB x) 0) = fun x => 8 * cubicOff (x 1) := by
        funext x; rw [hdiff_eq x]; rfl
      rw [hfun]
      have hu1 : u 1 = 0 := rfl
      have h1 : HasDerivAt (fun s : ℝ => 8 * cubicOff s) 16 (u 1) := by
        rw [hu1]
        exact ((hasDerivAt_cubicOff (0 : ℝ)).const_mul 8).congr_deriv (by norm_num)
      have h2 := h1.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      convert h2 using 1
      ext x; simp
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp u
      ((hgA_cd.sub hgB_cd).differentiable (by simp) u).hasFDerivAt
    have huniq := hcomp.unique hc0
    rw [hD_eq]
    have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) huniq
    simpa using this
  have hD1_e0 : (D (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 = 8 * deriv y2A_axis t := by
    have hline : (fun s : ℝ => (gA (mkEuc2 s 0) - gB (mkEuc2 s 0)) 1) =
        fun s => 8 * (y2A_axis s - 1) := by
      funext s; rw [hdiff_eq (mkEuc2 s 0)]; rfl
    have hder1 : HasDerivAt (fun s : ℝ => (gA (mkEuc2 s 0) - gB (mkEuc2 s 0)) 1)
        (8 * deriv y2A_axis t) t := by
      rw [hline]
      have h1 := ((contDiff_y2A_axis.differentiable (by simp) t).hasDerivAt.sub_const 1).const_mul 8
      simpa using h1
    have hmk_has : HasDerivAt (fun s : ℝ => mkEuc2 s (0 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
      have hEq : (fun s : ℝ => mkEuc2 s (0 : ℝ)) =
          fun s => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        funext s; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hEq]
      exact ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv
        (one_smul _ _)
    have hder2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp u
      ((hgA_cd.sub hgB_cd).differentiable (by simp) u).hasFDerivAt).comp_hasDerivAt t hmk_has
    have huniq := hder2.unique hder1
    rw [hD_eq]; exact huniq
  have hdet_D : LinearMap.det D.toLinearMap = -(16 * (8 * deriv y2A_axis t)) := by
    rw [det_euc2_eq_matrix_swarm, hD0, hD0, hD1_e0]
    simp [EuclideanSpace.single]
  have hdet_M2 : LinearMap.det M2.toLinearMap = LinearMap.det D.toLinearMap := by
    have hcomp1 : (M2.comp E_col).toLinearMap = M2.toLinearMap.comp E_col.toLinearMap := rfl
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hM2_eq
    rw [hcomp1, LinearMap.det_comp, hdet_E, mul_one] at this
    rw [this, hdet_M3]
  have hcomp2 : (M1.comp M2).toLinearMap = M1.toLinearMap.comp M2.toLinearMap := rfl
  rw [hT_eq, hcomp2, LinearMap.det_comp, hdet_M1, hdet_M2, hdet_D]
  ring

lemma w1A_eq_w1B_uPos0 : w1A uPos0.1 0 = w1B uPos0.1 0 := by
  ext i; fin_cases i
  · simp [w1A, w1B, y1A, y1B, uPos0, vClamp2D_zero]
  · change 8 * (y2A uPos0.1 - hSm (w2Sm uPos0.1 0)) + sheetAEps * vClamp2D 0 1 =
      8 * (1 - hSm (w2Sm uPos0.1 0)) + sheetAEps * vClamp2D 0 1
    have hy : y2A uPos0.1 = 1 := y2A_axis_uStar
    rw [hy]

lemma w1A_eq_w1B_uNeg0 : w1A uNeg0.1 0 = w1B uNeg0.1 0 := by
  ext i; fin_cases i
  · simp [w1A, w1B, y1A, y1B, uNeg0, vClamp2D_zero]
  · change 8 * (y2A uNeg0.1 - hSm (w2Sm uNeg0.1 0)) + sheetAEps * vClamp2D 0 1 =
      8 * (1 - hSm (w2Sm uNeg0.1 0)) + sheetAEps * vClamp2D 0 1
    have hy : y2A uNeg0.1 = 1 := by change y2A_axis (-uStar) = 1; rw [y2A_axis_even, y2A_axis_uStar]
    rw [hy]

lemma sheet0_sheet1_det_uPos0_pos :
    0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      sheet0CoreMap sheet1CoreMap uPos0.1 uPos0.1).toLinearMap := by
  change 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
    sheet0CoreMap sheet1CoreMap (mkEuc2 uStar 0) (mkEuc2 uStar 0)).toLinearMap
  rw [det_transverse_sheet0_sheet1_axis uStar w1A_eq_w1B_uPos0]
  have hw_ne : w1A (mkEuc2 uStar 0) 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_w1A_gt_one (mkEuc2 uStar 0) 0])
  have hsq_pos := det_fderiv_squash2D_pos hw_ne
  have hder_neg := deriv_y2A_axis_neg uStar_pos
  nlinarith

lemma sheet0_sheet1_det_uNeg0_neg :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      sheet0CoreMap sheet1CoreMap uNeg0.1 uNeg0.1).toLinearMap < 0 := by
  change LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
    sheet0CoreMap sheet1CoreMap (mkEuc2 (-uStar) 0) (mkEuc2 (-uStar) 0)).toLinearMap < 0
  rw [det_transverse_sheet0_sheet1_axis (-uStar) w1A_eq_w1B_uNeg0]
  have hw_ne : w1A (mkEuc2 (-uStar) 0) 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_w1A_gt_one (mkEuc2 (-uStar) 0) 0])
  have hsq_pos := det_fderiv_squash2D_pos hw_ne
  have hneg : -uStar < 0 := by linarith [uStar_pos]
  have hder_pos := deriv_y2A_axis_pos hneg
  nlinarith

lemma isManifoldTransverseAt_euc4_of_det_ne_zero (f g : Euc 2 → Euc4) (u v : Euc 2)
    (hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f g u v).toLinearMap ≠ 0) :
    IsManifoldTransverseAt 4 f g u v := by
  intro _
  have hsurj := (bijective_of_det_ne_zero_euc4 _ hdet).2
  rw [eq_top_iff]
  intro w _
  obtain ⟨z, hz⟩ := hsurj w
  have hf_id : (↑(chartAt (Euc 4) (f u)) ∘ f) = f := rfl
  have hg_id : (↑(chartAt (Euc 4) (f u)) ∘ g) = g := rfl
  rw [hf_id, hg_id, ← hz]
  exact Submodule.add_mem_sup
    (LinearMap.mem_range.mpr ⟨projLeft (show 2 + 2 = 4 by norm_num) z, rfl⟩)
    (LinearMap.mem_range.mpr ⟨projRight (show 2 + 2 = 4 by norm_num) z, rfl⟩)

lemma sheet0_sheet1_transverse_uPos0 :
    IsManifoldTransverseAt 4 sheet0CoreMap sheet1CoreMap uPos0.1 uPos0.1 :=
  isManifoldTransverseAt_euc4_of_det_ne_zero _ _ _ _ sheet0_sheet1_det_uPos0_pos.ne'

lemma sheet0_sheet1_transverse_uNeg0 :
    IsManifoldTransverseAt 4 sheet0CoreMap sheet1CoreMap uNeg0.1 uNeg0.1 :=
  isManifoldTransverseAt_euc4_of_det_ne_zero _ _ _ _ sheet0_sheet1_det_uNeg0_neg.ne

lemma sheet0_sheet1_sign_uPos0 :
    manifoldTransverseSign4D a4Euc4Orientation sheet0CoreMap sheet1CoreMap uPos0.1 uPos0.1 = 1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num) sheet0CoreMap sheet1CoreMap uPos0.1 uPos0.1 = 1
  unfold transverseSign
  rw [ite_eq_left sheet0_sheet1_det_uPos0_pos]

lemma sheet0_sheet1_sign_uNeg0 :
    manifoldTransverseSign4D a4Euc4Orientation sheet0CoreMap sheet1CoreMap uNeg0.1 uNeg0.1 = -1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num) sheet0CoreMap sheet1CoreMap uNeg0.1 uNeg0.1 = -1
  unfold transverseSign
  rw [ite_eq_right (not_lt.mpr sheet0_sheet1_det_uNeg0_neg.le), ite_eq_left sheet0_sheet1_det_uNeg0_neg]

end Copy0Sheets

/-! ## Section 3: Copy 0 Bundled Discs, Outer Collar & Boundary Tubes -/

section Copy0Objects

/-- Framed boundary of Copy 0 Sheet A' (`F' 0`). -/
def bdySheet0 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := sheet0ExtFun (handleToEuc4 p.1)
  isEmbedding := isOpenEmbedding_sheet0ExtFun.isEmbedding.comp
    (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

/-- Framed boundary of Copy 0 Sheet B (`F' 1`). -/
def bdySheet1 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := sheet1ExtFun (handleToEuc4 p.1)
  isEmbedding := isOpenEmbedding_sheet1ExtFun.isEmbedding.comp
    (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

/-- Copy 0 Sheet A' (`F' 0`) as a `CInfFramedDisc`. -/
def discSheet0 : CInfFramedDisc bdySheet0 where
  framing := ⟨fun p => sheet0ExtFun (handleToEuc4 p),
    contDiff_sheet0ExtFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary _ := rfl
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    isEmbedding_handleToEuc4.injective (sheet0ExtFun_injective h)⟩
  extMap := sheet0ExtFun
  contMDiff_extMap := contDiff_sheet0ExtFun.contMDiff
  extMap_eq _ := rfl

/-- Copy 0 Sheet B (`F' 1`) as a `CInfFramedDisc`. -/
def discSheet1 : CInfFramedDisc bdySheet1 where
  framing := ⟨fun p => sheet1ExtFun (handleToEuc4 p),
    contDiff_sheet1ExtFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary _ := rfl
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    isEmbedding_handleToEuc4.injective (sheet1ExtFun_injective h)⟩
  extMap := sheet1ExtFun
  contMDiff_extMap := contDiff_sheet1ExtFun.contMDiff
  extMap_eq _ := rfl

lemma discCoreMap4D_discSheet0 : discCoreMap4D discSheet0 = sheet0CoreMap := rfl
lemma discCoreMap4D_discSheet1 : discCoreMap4D discSheet1 = sheet1CoreMap := rfl

lemma discSheet0_framing_injective : Function.Injective discSheet0.framing :=
  fun _ _ h => isEmbedding_handleToEuc4.injective (sheet0ExtFun_injective h)

lemma discSheet1_framing_injective : Function.Injective discSheet1.framing :=
  fun _ _ h => isEmbedding_handleToEuc4.injective (sheet1ExtFun_injective h)

lemma discSheet0_range_subset_ball5 : Set.range discSheet0.framing ⊆ Metric.ball (0 : Euc4) 5 := by
  rintro _ ⟨p, rfl⟩
  rw [mem_ball_zero_iff]
  exact sheet0ExtFun_norm_lt_of_u_le ((norm_le_one_of_closedD2 p.1).trans (by norm_num))

lemma discSheet1_range_subset_ball5 : Set.range discSheet1.framing ⊆ Metric.ball (0 : Euc4) 5 := by
  rintro _ ⟨p, rfl⟩
  rw [mem_ball_zero_iff]
  exact sheet1ExtFun_norm_lt_of_u_le ((norm_le_one_of_closedD2 p.1).trans (by norm_num))

lemma discSheet0_disjoint_bdy1 : Disjoint (Set.range discSheet0.framing) (Set.range bdySheet1.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hbounds := sheet0_eq_sheet1_bounds hq.symm
  have hlt : ‖(q.1.1 : Euc 2)‖ < 1 / 3 := hbounds.1 ▸ hbounds.2.2.2
  linarith

lemma discSheet1_disjoint_bdy0 : Disjoint (Set.range discSheet1.framing) (Set.range bdySheet0.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hbounds := sheet0_eq_sheet1_bounds hq
  linarith [hbounds.2.2.2]

lemma discSheet0_int_disjoint_bdy0 :
    Disjoint (discSheet0.framing '' handleInterior) (Set.range bdySheet0.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have hpq : p = q.1 := discSheet0_framing_injective hq.symm
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp.1
  have heq : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at hlt; linarith

lemma discSheet1_int_disjoint_bdy1 :
    Disjoint (discSheet1.framing '' handleInterior) (Set.range bdySheet1.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have hpq : p = q.1 := discSheet1_framing_injective hq.symm
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp.1
  have heq : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at hlt; linarith

/-- Copy 0 inner Whitney boundary `b_W0` (`‖z₁‖ = 1/2, ‖z₂‖ ≤ 1`), avoiding ANY obstacle
consisting of `F' 0, F' 1` (which have `‖z₁‖ > 1/2` everywhere) and Copy 1 (`‖z₁‖ > 25`). -/
def bdyW0_raw (p : attachingRegion) : Euc4 :=
  euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2))

lemma euc4HomeoEuc2ProdEuc2_apply (z : Euc4) :
    Outer.euc4HomeoEuc2ProdEuc2 z = euc4ToEuc2Prod z := by
  apply Prod.ext <;> (ext i; fin_cases i <;> rfl)

lemma euc4HomeoEuc2ProdEuc2_symm_apply (p : Euc 2 × Euc 2) :
    Outer.euc4HomeoEuc2ProdEuc2.symm p = euc2ProdToEuc4 p := by
  ext i; fin_cases i <;> rfl

lemma isEmbedding_bdyW0_raw : IsEmbedding bdyW0_raw := by
  let L : Euc4 ≃ₜ Euc4 :=
    Outer.euc4HomeoEuc2ProdEuc2.trans
      (((Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).prodCongr (Homeomorph.refl (Euc 2))).trans
        Outer.euc4HomeoEuc2ProdEuc2.symm)
  have hEq : bdyW0_raw = L ∘ handleToEuc4 ∘ Subtype.val := by
    funext p
    change euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2)) =
      Outer.euc4HomeoEuc2ProdEuc2.symm ((1 / 2 : ℝ) • (Outer.euc4HomeoEuc2ProdEuc2 (handleToEuc4 p.1)).1,
        (Outer.euc4HomeoEuc2ProdEuc2 (handleToEuc4 p.1)).2)
    rw [euc4HomeoEuc2ProdEuc2_symm_apply, euc4HomeoEuc2ProdEuc2_apply, euc4ToEuc2Prod_handleToEuc4]
  rw [hEq]
  exact L.isEmbedding.comp (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)

lemma norm_z1_bdyW0_raw (p : attachingRegion) :
    ‖(euc4ToEuc2Prod (bdyW0_raw p)).1‖ = 1 / 2 := by
  simp only [bdyW0_raw, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm.mp p.2, mul_one]

/-- Copy 0 outer Whitney boundary `b_WK0` (`‖z₁‖ = 1, ‖z₂‖ ≤ 1`). -/
def bdyWK0 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal
  disjoint_obstacle := disjoint_empty _

/-- Copy 0 outer collar `outerCollar0` (`collarMap = handleToEuc4` on `outerCollarAnnulus`)
for ANY inner boundary `b_int` whose map is `bdyW0_raw`. -/
def outerCollar0_of {K_int : Set Euc4} (b_int : FramedDiskBoundary Euc4 K_int)
    (hb : ∀ p, b_int.map p = bdyW0_raw p) :
    OuterWhitneyCollar4D b_int bdyWK0 where
  hK_sub := empty_subset K_int
  collarMap p := handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal
  isOpen_collarInt := by
    have hEq : (fun p : outerCollarAnnulus => handleToEuc4 p.1) ''
        {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
          ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} =
        {z : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1} := by
      ext z; constructor
      · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1,
          by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2,
          by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2.le⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3.le⟩), h1.le⟩,
          ⟨h1, h2, h3⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]
    have hc1 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) :=
      contDiff_euc4ToEuc2Prod_fst.continuous.norm
    have hc2 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
      contDiff_euc4ToEuc2Prod_snd.continuous.norm
    exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt hc1 continuous_const).inter
      (isOpen_lt hc2 continuous_const))
  seam_eq p := (hb p).symm
  outer_eq _ := rfl
  disjoint_K := disjoint_empty _

/-- Open collar extension domain `collarDomain0 = {z | 1/8 < ‖z₁‖}` with `collarExt0 = id`. -/
def collarDomain0 : Set Euc4 := {z : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod z).1‖}

lemma isOpen_collarDomain0 : IsOpen collarDomain0 :=
  isOpen_lt continuous_const contDiff_euc4ToEuc2Prod_fst.continuous.norm

lemma collarDomain0_contains (p : outerCollarAnnulus) : handleToEuc4 p.1 ∈ collarDomain0 := by
  change (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖
  rw [euc4ToEuc2Prod_handleToEuc4]
  have hp : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
  linarith

lemma outerCollar0_range_eq :
    Set.range (fun p : outerCollarAnnulus => handleToEuc4 p.1) =
      {z : Euc4 | (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  ext z; constructor
  · rintro ⟨p, rfl⟩
    change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ ∧
      ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1
    rw [euc4ToEuc2Prod_handleToEuc4]
    exact ⟨p.2, norm_le_one_of_closedD2 p.1.1, norm_le_one_of_closedD2 p.1.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3⟩), h1⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩

lemma outerCollar0_subset_ball2 :
    Set.range (fun p : outerCollarAnnulus => handleToEuc4 p.1) ⊆ Metric.ball (0 : Euc4) 2 := by
  rw [outerCollar0_range_eq]
  rintro z ⟨_, h2, h3⟩
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

lemma outerCollar0_avoid_bdySheet0 :
    Disjoint (Set.range (fun p : outerCollarAnnulus => handleToEuc4 p.1)) (Set.range bdySheet0.map) := by
  rw [outerCollar0_range_eq, Set.disjoint_left]
  rintro _ ⟨_, _, hz2⟩ ⟨q, hq⟩
  rw [← hq] at hz2
  simp only [bdySheet0, handleToEuc4, sheet0ExtFun_prod, euc4ToEuc2Prod_euc2ProdToEuc4,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mem_sphere_zero_iff_norm.mp q.2, mul_one] at hz2
  norm_num at hz2

lemma outerCollar0_avoid_bdySheet1 :
    Disjoint (Set.range (fun p : outerCollarAnnulus => handleToEuc4 p.1)) (Set.range bdySheet1.map) := by
  rw [outerCollar0_range_eq, Set.disjoint_left]
  rintro _ ⟨_, _, hz2⟩ ⟨q, hq⟩
  rw [← hq] at hz2
  simp only [bdySheet1, handleToEuc4, sheet1ExtFun_prod, euc4ToEuc2Prod_euc2ProdToEuc4,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mem_sphere_zero_iff_norm.mp q.2, mul_one] at hz2
  norm_num at hz2

/-! ## Section 4: Twisted-Model Match (`OuterCollarMatchesTwistedModel`) on Copy 0 -/

/-- The raw twisted-model chart map for Copy 0 (`handleToEuc4 ∘ Outer.euc4ToHandleInterior ∘ twistedWhitneyModel.symm`). -/
def twistedChart0Fun (x : twistedWhitneyCollarDomain) : Euc4 :=
  handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x.1))

lemma twistedWhitneyModel_symm_apply (y : Euc4) :
    twistedWhitneyModel.symm y =
      DiffTop.mkEuc4 (8 * y 1) (8 * (y 2 - twistedHeightThin (y 0))) (y 0) (y 3) := by
  ext i; fin_cases i <;> rfl

lemma handleToEuc4_euc4ToHandleInterior (z : Euc4) :
    handleToEuc4 (Outer.euc4ToHandleInterior z) =
      euc2ProdToEuc4 (squash2D (euc4ToEuc2Prod z).1, squash2D (euc4ToEuc2Prod z).2) := by
  change euc2ProdToEuc4 ((Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 z).1).1,
    (Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 z).2).1) = _
  rw [euc4HomeoEuc2ProdEuc2_apply]
  rfl

lemma twistedChart0Fun_eq_prod (x : twistedWhitneyCollarDomain) :
    twistedChart0Fun x =
      euc2ProdToEuc4
        (squash2D (mkEuc2 (8 * x.1 1) (8 * (x.1 2 - twistedHeightThin (x.1 0)))),
          squash2D (mkEuc2 (x.1 0) (x.1 3))) := by
  rw [twistedChart0Fun, handleToEuc4_euc4ToHandleInterior, twistedWhitneyModel_symm_apply]
  have h1 : (euc4ToEuc2Prod (DiffTop.mkEuc4 (8 * x.1 1) (8 * (x.1 2 - twistedHeightThin (x.1 0)))
      (x.1 0) (x.1 3))).1 = mkEuc2 (8 * x.1 1) (8 * (x.1 2 - twistedHeightThin (x.1 0))) := by
    ext i; fin_cases i <;> rfl
  have h2 : (euc4ToEuc2Prod (DiffTop.mkEuc4 (8 * x.1 1) (8 * (x.1 2 - twistedHeightThin (x.1 0)))
      (x.1 0) (x.1 3))).2 = mkEuc2 (x.1 0) (x.1 3) := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2]

lemma isOpen_range_twistedChart0Fun : IsOpen (Set.range twistedChart0Fun) := by
  let f : Euc4 → Euc4 := fun y =>
    handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm y))
  have hf_oe : IsOpenEmbedding f := by
    have h1 : IsOpenEmbedding (handleToEuc4 ∘ Outer.euc4ToHandleInterior) := by
      have hEq : handleToEuc4 ∘ Outer.euc4ToHandleInterior =
          Outer.euc4HomeoEuc2ProdEuc2.symm ∘
            Prod.map (Subtype.val ∘ Outer.euc2HomeoOpenD2) (Subtype.val ∘ Outer.euc2HomeoOpenD2) ∘
            Outer.euc4HomeoEuc2ProdEuc2 := by
        funext y
        rw [Function.comp_apply, handleToEuc4_euc4ToHandleInterior]
        change _ = Outer.euc4HomeoEuc2ProdEuc2.symm
          ((Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 y).1).1,
           (Outer.euc2HomeoOpenD2 (Outer.euc4HomeoEuc2ProdEuc2 y).2).1)
        rw [euc4HomeoEuc2ProdEuc2_symm_apply, euc4HomeoEuc2ProdEuc2_apply]
        rfl
      rw [hEq]
      have hoe2 : IsOpenEmbedding (Subtype.val ∘ Outer.euc2HomeoOpenD2) :=
        isOpen_ball.isOpenEmbedding_subtypeVal.comp Outer.euc2HomeoOpenD2.isOpenEmbedding
      exact Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenEmbedding.comp
        ((hoe2.prodMap hoe2).comp Outer.euc4HomeoEuc2ProdEuc2.isOpenEmbedding)
    exact h1.comp twistedWhitneyModel.symm.isOpenEmbedding
  have hdom_open : IsOpen twistedWhitneyCollarDomain := by
    unfold twistedWhitneyCollarDomain
    exact isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp
        twistedWhitneyModel.symm.continuous)).norm)
  have hEq : Set.range twistedChart0Fun = f '' twistedWhitneyCollarDomain := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  rw [hEq]
  exact hf_oe.isOpenMap _ hdom_open

/-- Exact coordinate recovery when `euc2ProdToEuc4 (squash2D w₁, 2 • u) = twistedChart0Fun x`. -/
lemma twistedChart0_recover {w₁ u : Euc 2} {x : twistedWhitneyCollarDomain}
    (h : euc2ProdToEuc4 (squash2D w₁, (2 : ℝ) • u) = twistedChart0Fun x) :
    w₁ 0 = 8 * x.1 1 ∧
    w₁ 1 = 8 * (x.1 2 - twistedHeightThin (x.1 0)) ∧
    ‖u‖ < 2 / 5 ∧
    mkEuc2 (x.1 0) (x.1 3) = (1 - ‖(2 : ℝ) • u‖)⁻¹ • ((2 : ℝ) • u) := by
  rw [twistedChart0Fun_eq_prod] at h
  have hp := congrArg euc4ToEuc2Prod h
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have hw1 : w₁ = mkEuc2 (8 * x.1 1) (8 * (x.1 2 - twistedHeightThin (x.1 0))) :=
    squash2D_injective (congrArg Prod.fst hp)
  have hz2 : (2 : ℝ) • u = squash2D (mkEuc2 (x.1 0) (x.1 3)) := congrArg Prod.snd hp
  have hx_lt4 : ‖x.1‖ < 4 := mem_ball_zero_iff.mp x.2.1
  have h03_lt4 : ‖mkEuc2 (x.1 0) (x.1 3)‖ < 4 := by
    have hsq : ‖mkEuc2 (x.1 0) (x.1 3)‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
      rw [norm_sq_euc2_swarm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
    nlinarith [norm_nonneg (mkEuc2 (x.1 0) (x.1 3)), norm_nonneg x.1]
  have hu_lt : ‖u‖ < 2 / 5 := by
    have hn : ‖(2 : ℝ) • u‖ = ‖mkEuc2 (x.1 0) (x.1 3)‖ / (1 + ‖mkEuc2 (x.1 0) (x.1 3)‖) := by
      rw [hz2, norm_squash2D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn
    have hpos : 0 < 1 + ‖mkEuc2 (x.1 0) (x.1 3)‖ := by positivity
    have hdiv : ‖mkEuc2 (x.1 0) (x.1 3)‖ / (1 + ‖mkEuc2 (x.1 0) (x.1 3)‖) < 4 / 5 := by
      rw [div_lt_iff₀ hpos]; linarith
    linarith
  have hinv : mkEuc2 (x.1 0) (x.1 3) = (1 - ‖(2 : ℝ) • u‖)⁻¹ • ((2 : ℝ) • u) := by
    have h2u_lt1 : ‖(2 : ℝ) • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hsym := Outer.euc2HomeoOpenD2.symm_apply_apply (mkEuc2 (x.1 0) (x.1 3))
    have heq2 : Outer.euc2HomeoOpenD2 (mkEuc2 (x.1 0) (x.1 3)) =
        ⟨(2 : ℝ) • u, mem_ball_zero_iff.mpr h2u_lt1⟩ := Subtype.ext hz2.symm
    rw [heq2] at hsym
    exact hsym.symm
  exact ⟨by rw [hw1]; rfl, by rw [hw1]; rfl, hu_lt, hinv⟩

lemma abs_twistedHeightThin_sub_le (a b : ℝ) :
    |twistedHeightThin a - twistedHeightThin b| ≤ 20 * |a - b| := by
  unfold twistedHeightThin
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v => by
    rw [abs_le]
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv] <;>
      exact ⟨by linarith [abs_nonneg (u - v), neg_le_abs (u - v)],
             by linarith [abs_nonneg (u - v), le_abs_self (u - v)]⟩
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v => by
    rw [abs_le]
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
      simp only [max_eq_left, max_eq_right, hu, hv] <;>
      exact ⟨by linarith [abs_nonneg (u - v), neg_le_abs (u - v)],
             by linarith [abs_nonneg (u - v), le_abs_self (u - v)]⟩
  have h1 : |min 1 (max 0 (8 * (|a| - 1 / 8))) - min 1 (max 0 (8 * (|b| - 1 / 8)))| ≤
      8 * |a - b| := by
    have hstep := (hmin (max 0 (8 * (|a| - 1 / 8))) (max 0 (8 * (|b| - 1 / 8)))).trans
      (hmax (8 * (|a| - 1 / 8)) (8 * (|b| - 1 / 8)))
    have hlin : 8 * (|a| - 1 / 8) - 8 * (|b| - 1 / 8) = 8 * (|a| - |b|) := by ring
    rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by norm_num))
  have hmul : (3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|a| - 1 / 8)))) -
      (3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|b| - 1 / 8)))) =
      -(5 / 2) * (min 1 (max 0 (8 * (|a| - 1 / 8))) -
        min 1 (max 0 (8 * (|b| - 1 / 8)))) := by ring
  rw [hmul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  linarith

/-- Every point of `discSheet0.framing` in `Set.range twistedChart0Fun` lands in `thickModelSheetA'`. -/
lemma sheet0_mem_thickModelSheetA'_of_twistedChart0 {p : StandardHandle}
    {x : twistedWhitneyCollarDomain} (h : discSheet0.framing p = twistedChart0Fun x) :
    x.1 ∈ thickModelSheetA' := by
  have hprod : euc2ProdToEuc4 (squash2D (w1A p.1.1 p.2.1), (2 : ℝ) • p.1.1) = twistedChart0Fun x := by
    change sheet0ExtFun (handleToEuc4 p) = twistedChart0Fun x at h
    rw [← h]; exact (sheet0ExtFun_prod p.1.1 p.2.1).symm
  obtain ⟨hw0, hw1, hu_lt, hinv⟩ := twistedChart0_recover hprod
  have hx_lt4 : ‖x.1‖ < 4 := mem_ball_zero_iff.mp x.2.1
  have hx_sq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 3 ^ 2 ≤ 25 := by
    have h4 : ‖x.1‖ ^ 2 < 16 := by nlinarith [norm_nonneg x.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h4
    simp only [Real.norm_eq_abs, sq_abs] at h4
    nlinarith [sq_nonneg (x.1 2)]
  have happrox := w2Sm_approx_of_norm_lt hu_lt
  rw [← hinv] at happrox
  have hdiff0 : |w2Sm p.1.1 0 - x.1 0| ≤ 50 * sheetADelta := by
    have := PiLp.norm_apply_le (w2Sm p.1.1 - mkEuc2 (x.1 0) (x.1 3)) (0 : Fin 2)
    rw [Real.norm_eq_abs] at this; exact this.trans happrox
  have hdiff3 : |w2Sm p.1.1 1 - x.1 3| ≤ 50 * sheetADelta := by
    have := PiLp.norm_apply_le (w2Sm p.1.1 - mkEuc2 (x.1 0) (x.1 3)) (1 : Fin 2)
    rw [Real.norm_eq_abs] at this; exact this.trans happrox
  have hdiff1 : |y1A p.1.1 - x.1 1| ≤ sheetAEps := by
    have h0' : 8 * y1A p.1.1 + sheetAEps * vClamp2D p.2.1 0 = 8 * x.1 1 := hw0
    have hv0 : |vClamp2D p.2.1 0| < 4 := by
      have := PiLp.norm_apply_le (vClamp2D p.2.1) (0 : Fin 2)
      rw [Real.norm_eq_abs] at this; exact this.trans_lt (norm_vClamp2D_lt_four p.2.1)
    have hsub : y1A p.1.1 - x.1 1 = -(sheetAEps * vClamp2D p.2.1 0) / 8 := by linarith
    rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos sheetAEps_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := sheetAEps_pos
    nlinarith
  have hsm_sq : w2Sm p.1.1 0 ^ 2 + y1A p.1.1 ^ 2 + w2Sm p.1.1 1 ^ 2 ≤ 25 := by
    have h50 : 50 * sheetADelta ≤ 1 / 200 := by linarith [sheetADelta_le]
    have hε : sheetAEps ≤ 1 / 128 := sheetAEps_le
    have hx0 : |x.1 0| < 4 := by
      have := PiLp.norm_apply_le x.1 (0 : Fin 4); rw [Real.norm_eq_abs] at this; linarith
    have hx1 : |x.1 1| < 4 := by
      have := PiLp.norm_apply_le x.1 (1 : Fin 4); rw [Real.norm_eq_abs] at this; linarith
    have hx3 : |x.1 3| < 4 := by
      have := PiLp.norm_apply_le x.1 (3 : Fin 4); rw [Real.norm_eq_abs] at this; linarith
    have ha0 : (w2Sm p.1.1 0) ^ 2 ≤ x.1 0 ^ 2 + 1 := by
      have hsq1 : (w2Sm p.1.1 0) ^ 2 ≤ (|x.1 0| + 1 / 200) ^ 2 := by
        rw [← sq_abs (w2Sm p.1.1 0)]
        have htri : |w2Sm p.1.1 0| ≤ |x.1 0| + 1 / 200 := by
          linarith [abs_sub_abs_le_abs_sub (w2Sm p.1.1 0) (x.1 0)]
        nlinarith [abs_nonneg (w2Sm p.1.1 0), abs_nonneg (x.1 0)]
      have hexp : (|x.1 0| + 1 / 200) ^ 2 = x.1 0 ^ 2 + |x.1 0| / 100 + 1 / 40000 := by
        rw [← sq_abs (x.1 0)]; ring
      linarith
    have ha1 : (y1A p.1.1) ^ 2 ≤ x.1 1 ^ 2 + 1 := by
      have hsq1 : (y1A p.1.1) ^ 2 ≤ (|x.1 1| + 1 / 128) ^ 2 := by
        rw [← sq_abs (y1A p.1.1)]
        have htri : |y1A p.1.1| ≤ |x.1 1| + 1 / 128 := by
          linarith [abs_sub_abs_le_abs_sub (y1A p.1.1) (x.1 1)]
        nlinarith [abs_nonneg (y1A p.1.1), abs_nonneg (x.1 1)]
      have hexp : (|x.1 1| + 1 / 128) ^ 2 = x.1 1 ^ 2 + |x.1 1| / 64 + 1 / 16384 := by
        rw [← sq_abs (x.1 1)]; ring
      linarith
    have ha3 : (w2Sm p.1.1 1) ^ 2 ≤ x.1 3 ^ 2 + 1 := by
      have hsq1 : (w2Sm p.1.1 1) ^ 2 ≤ (|x.1 3| + 1 / 200) ^ 2 := by
        rw [← sq_abs (w2Sm p.1.1 1)]
        have htri : |w2Sm p.1.1 1| ≤ |x.1 3| + 1 / 200 := by
          linarith [abs_sub_abs_le_abs_sub (w2Sm p.1.1 1) (x.1 3)]
        nlinarith [abs_nonneg (w2Sm p.1.1 1), abs_nonneg (x.1 3)]
      have hexp : (|x.1 3| + 1 / 200) ^ 2 = x.1 3 ^ 2 + |x.1 3| / 100 + 1 / 40000 := by
        rw [← sq_abs (x.1 3)]; ring
      linarith
    have h4 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 3 ^ 2 < 16 := by
      have hn : ‖x.1‖ ^ 2 < 16 := by nlinarith [norm_nonneg x.1]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
      simp only [Real.norm_eq_abs, sq_abs] at hn
      nlinarith [sq_nonneg (x.1 2)]
    linarith
  have hamp_diff := sheetA_margins_spec.2.2.2.2.2.2.2.2
    (w2Sm p.1.1 0) (y1A p.1.1) (w2Sm p.1.1 1) (x.1 0) (x.1 1) (x.1 3)
    hsm_sq hx_sq hdiff0 hdiff1 hdiff3
  have htw_lip : |twistedHeightThin (w2Sm p.1.1 0) - twistedHeightThin (x.1 0)| ≤
      20 * |w2Sm p.1.1 0 - x.1 0| := abs_twistedHeightThin_sub_le _ _
  have hv1 : |vClamp2D p.2.1 1| < 4 := by
    have := PiLp.norm_apply_le (vClamp2D p.2.1) (1 : Fin 2)
    rw [Real.norm_eq_abs] at this; exact this.trans_lt (norm_vClamp2D_lt_four p.2.1)
  have hx2_sub : x.1 2 - y2A p.1.1 =
      (twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)) +
      (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)) +
      (sheetAEps * vClamp2D p.2.1 1) / 8 := by
    have hw1' : 8 * (y2A p.1.1 - hSm (w2Sm p.1.1 0)) + sheetAEps * vClamp2D p.2.1 1 =
        8 * (x.1 2 - twistedHeightThin (x.1 0)) := hw1
    linarith
  have hx2_err : |x.1 2 - y2A p.1.1| ≤ 1025 * sheetADelta + sheetAEps / 2 := by
    rw [hx2_sub]
    have h1a := abs_add_le
      ((twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)) +
        (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)))
      (sheetAEps * vClamp2D p.2.1 1 / 8)
    have h1b := abs_add_le
      (twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0))
      (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0))
    have h2 : |twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)| ≤ 1000 * sheetADelta := by
      rw [abs_sub_comm]; exact htw_lip.trans (by linarith)
    have h3 : |twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)| ≤ 25 * sheetADelta := by
      rw [abs_sub_comm]; exact hSm_approx_delta _
    have h4 : |sheetAEps * vClamp2D p.2.1 1 / 8| ≤ sheetAEps / 2 := by
      rw [abs_div, abs_mul, abs_of_pos sheetAEps_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have hm : sheetAEps * |vClamp2D p.2.1 1| ≤ sheetAEps * 4 :=
        mul_le_mul_of_nonneg_left hv1.le sheetAEps_pos.le
      linarith
    linarith
  have hy2_sub : |y2A p.1.1 - fingerAmplitude (DiffTop.mkEuc4 (w2Sm p.1.1 0) (y1A p.1.1) 0 (w2Sm p.1.1 1))| ≤
      sheetAEps := by
    unfold y2A
    have hEq : (fingerAmplitude (DiffTop.mkEuc4 (w2Sm p.1.1 0) (y1A p.1.1) 0 (w2Sm p.1.1 1)) -
        sheetAEps * ((p.1.1 0) ^ 2 / (1 + (p.1.1 0) ^ 2))) -
        fingerAmplitude (DiffTop.mkEuc4 (w2Sm p.1.1 0) (y1A p.1.1) 0 (w2Sm p.1.1 1)) =
        -(sheetAEps * ((p.1.1 0) ^ 2 / (1 + (p.1.1 0) ^ 2))) := by ring
    rw [hEq, abs_neg, abs_mul, abs_of_pos sheetAEps_pos]
    have hpos : 0 < 1 + (p.1.1 0) ^ 2 := by positivity
    have hdiv : (p.1.1 0) ^ 2 / (1 + (p.1.1 0) ^ 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have hnn : 0 ≤ (p.1.1 0) ^ 2 / (1 + (p.1.1 0) ^ 2) := by positivity
    rw [abs_of_nonneg hnn]
    exact mul_le_of_le_one_right sheetAEps_pos.le hdiv
  have htot : |x.1 2 - fingerAmplitude (DiffTop.mkEuc4 (x.1 0) (x.1 1) 0 (x.1 3))| < sheetAEps0 := by
    have htri1 := abs_sub_le (x.1 2) (y2A p.1.1) (fingerAmplitude (DiffTop.mkEuc4 (x.1 0) (x.1 1) 0 (x.1 3)))
    have htri2 := abs_sub_le (y2A p.1.1)
      (fingerAmplitude (DiffTop.mkEuc4 (w2Sm p.1.1 0) (y1A p.1.1) 0 (w2Sm p.1.1 1)))
      (fingerAmplitude (DiffTop.mkEuc4 (x.1 0) (x.1 1) 0 (x.1 3)))
    have hδ0 := sheetADelta_le_eps0
    have hε0 := sheetAEps_lt
    have hε0p := sheetAEps0_pos
    linarith
  have hmk : DiffTop.mkEuc4 (x.1 0) (x.1 1) (x.1 2) (x.1 3) = x.1 := by
    apply euc4_ext <;> simp
  rw [← hmk]
  exact sheetA_margins_spec.2.2.2.2.2.2.2.1 (x.1 0) (x.1 1) (x.1 2) (x.1 3) hx_sq htot

/-- Every point of `discSheet1.framing` in `Set.range twistedChart0Fun` lands in `thickModelSheetB`. -/
lemma sheet1_mem_thickModelSheetB_of_twistedChart0 {p : StandardHandle}
    {x : twistedWhitneyCollarDomain} (h : discSheet1.framing p = twistedChart0Fun x) :
    x.1 ∈ thickModelSheetB := by
  have hprod : euc2ProdToEuc4 (squash2D (w1B p.1.1 p.2.1), (2 : ℝ) • p.1.1) = twistedChart0Fun x := by
    change sheet1ExtFun (handleToEuc4 p) = twistedChart0Fun x at h
    rw [← h]; exact (sheet1ExtFun_prod p.1.1 p.2.1).symm
  obtain ⟨_, hw1, hu_lt, hinv⟩ := twistedChart0_recover hprod
  have happrox := w2Sm_approx_of_norm_lt hu_lt
  rw [← hinv] at happrox
  have hdiff0 : |w2Sm p.1.1 0 - x.1 0| ≤ 50 * sheetADelta := by
    have := PiLp.norm_apply_le (w2Sm p.1.1 - mkEuc2 (x.1 0) (x.1 3)) (0 : Fin 2)
    rw [Real.norm_eq_abs] at this; exact this.trans happrox
  have htw_lip : |twistedHeightThin (w2Sm p.1.1 0) - twistedHeightThin (x.1 0)| ≤
      20 * |w2Sm p.1.1 0 - x.1 0| := abs_twistedHeightThin_sub_le _ _
  have hv1 : |vClamp2D p.2.1 1| < 4 := by
    have := PiLp.norm_apply_le (vClamp2D p.2.1) (1 : Fin 2)
    rw [Real.norm_eq_abs] at this; exact this.trans_lt (norm_vClamp2D_lt_four p.2.1)
  have hx2_sub : x.1 2 - 1 =
      (twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)) +
      (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)) +
      (sheetAEps * vClamp2D p.2.1 1) / 8 := by
    have hw1' : 8 * (1 - hSm (w2Sm p.1.1 0)) + sheetAEps * vClamp2D p.2.1 1 =
        8 * (x.1 2 - twistedHeightThin (x.1 0)) := hw1
    linarith
  show |x.1 2 - 1| < 1 / 4
  rw [hx2_sub]
  have h1a := abs_add_le
    ((twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)) +
      (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)))
    (sheetAEps * vClamp2D p.2.1 1 / 8)
  have h1b := abs_add_le
    (twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0))
    (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0))
  have h2 : |twistedHeightThin (x.1 0) - twistedHeightThin (w2Sm p.1.1 0)| ≤ 1000 * sheetADelta := by
    rw [abs_sub_comm]; exact htw_lip.trans (by linarith)
  have h3 : |twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)| < 1 / 100 := by
    rw [abs_sub_comm]; exact hSm_approx _
  have h4 : |sheetAEps * vClamp2D p.2.1 1 / 8| ≤ sheetAEps / 2 := by
    rw [abs_div, abs_mul, abs_of_pos sheetAEps_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := sheetAEps_pos; nlinarith
  have hδ := sheetADelta_le
  have hε := sheetAEps_le
  linarith

/-- Every framing collision between `discSheet0` and `discSheet1` lies strictly inside
`Set.range twistedChart0Fun`! -/
lemma sheet0_eq_sheet1_mem_range_twistedChart0 {p q : StandardHandle}
    (h : discSheet0.framing p = discSheet1.framing q) :
    discSheet0.framing p ∈ Set.range twistedChart0Fun := by
  have hExt : sheet0ExtFun (handleToEuc4 p) = sheet1ExtFun (handleToEuc4 q) := h
  obtain ⟨hu_eq, hy0, hy1, hu_lt⟩ := sheet0_eq_sheet1_bounds hExt
  have h2u_lt1 : ‖(2 : ℝ) • p.1.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  let w₂ : Euc 2 := (1 - ‖(2 : ℝ) • p.1.1‖)⁻¹ • ((2 : ℝ) • p.1.1)
  have hw2_squash : squash2D w₂ = (2 : ℝ) • p.1.1 := by
    have hsym := Outer.euc2HomeoOpenD2.apply_symm_apply ⟨(2 : ℝ) • p.1.1, mem_ball_zero_iff.mpr h2u_lt1⟩
    exact congrArg Subtype.val hsym
  have hw2_norm : ‖w₂‖ < 2 := by
    have hpos : 0 < 1 - ‖(2 : ℝ) • p.1.1‖ := sub_pos.mpr h2u_lt1
    have h2u_le : ‖(2 : ℝ) • p.1.1‖ < 2 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    dsimp [w₂]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    linarith
  let w₁ : Euc 2 := w1A p.1.1 p.2.1
  let y : Euc4 := DiffTop.mkEuc4 (w₂ 0) (w₁ 0 / 8) (twistedHeightThin (w₂ 0) + w₁ 1 / 8) (w₂ 1)
  have hy_norm : ‖y‖ < 4 := by
    have hsq : ‖y‖ ^ 2 = (w₂ 0) ^ 2 + (w₁ 0 / 8) ^ 2 +
        (twistedHeightThin (w₂ 0) + w₁ 1 / 8) ^ 2 + (w₂ 1) ^ 2 := by
      rw [norm_sq_euc4]; simp [y]
    have hw2_sq : (w₂ 0) ^ 2 + (w₂ 1) ^ 2 < 4 := by
      rw [← norm_sq_euc2_swarm]; nlinarith [norm_nonneg w₂]
    have hw1_0 : |w₁ 0 / 8| < 2 := by
      have h0 : w₁ 0 / 8 = y1A p.1.1 + sheetAEps * vClamp2D p.2.1 0 / 8 := by
        dsimp [w₁, w1A]; ring
      rw [h0]
      have hv0 : |vClamp2D p.2.1 0| < 4 := by
        have := PiLp.norm_apply_le (vClamp2D p.2.1) (0 : Fin 2)
        rw [Real.norm_eq_abs] at this; exact this.trans_lt (norm_vClamp2D_lt_four p.2.1)
      have htri := abs_add_le (y1A p.1.1) (sheetAEps * vClamp2D p.2.1 0 / 8)
      have hve : |sheetAEps * vClamp2D p.2.1 0 / 8| < 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos sheetAEps_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := sheetAEps_le; have := sheetAEps_pos; nlinarith
      linarith
    have hw1_1 : |twistedHeightThin (w₂ 0) + w₁ 1 / 8| < 2 := by
      have h1 : w₁ 1 = w1B p.1.1 q.2.1 1 := by
        have hp := congrArg euc4ToEuc2Prod hExt
        rw [handleToEuc4, handleToEuc4, sheet0ExtFun_prod, sheet1ExtFun_prod,
          euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
        have hw := squash2D_injective (congrArg Prod.fst hp)
        rw [← hu_eq] at hw
        exact congrArg (fun z : Euc 2 => z 1) hw
      have hval : twistedHeightThin (w₂ 0) + w₁ 1 / 8 =
          1 + (twistedHeightThin (w₂ 0) - twistedHeightThin (w2Sm p.1.1 0)) +
          (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)) +
          sheetAEps * vClamp2D q.2.1 1 / 8 := by
        rw [h1]; dsimp [w1B]; ring
      rw [hval]
      have happrox := w2Sm_approx_of_norm_lt (by linarith : ‖p.1.1‖ < 2 / 5)
      have hdiff0 : |w2Sm p.1.1 0 - w₂ 0| ≤ 50 * sheetADelta := by
        have := PiLp.norm_apply_le (w2Sm p.1.1 - w₂) (0 : Fin 2)
        rw [Real.norm_eq_abs] at this; exact this.trans happrox
      have htw_lip : |twistedHeightThin (w₂ 0) - twistedHeightThin (w2Sm p.1.1 0)| ≤ 1000 * sheetADelta := by
        have hlip := abs_twistedHeightThin_sub_le (w₂ 0) (w2Sm p.1.1 0)
        rw [abs_sub_comm (w₂ 0)] at hlip
        linarith
      have hv1 : |vClamp2D q.2.1 1| < 4 := by
        have := PiLp.norm_apply_le (vClamp2D q.2.1) (1 : Fin 2)
        rw [Real.norm_eq_abs] at this; exact this.trans_lt (norm_vClamp2D_lt_four q.2.1)
      have hve : |sheetAEps * vClamp2D q.2.1 1 / 8| < 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos sheetAEps_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := sheetAEps_le; have := sheetAEps_pos; nlinarith
      have hhs : |twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)| < 1 / 100 := by
        rw [abs_sub_comm]; exact hSm_approx _
      have hδ := sheetADelta_le
      have htri1 := abs_add_le
        ((1 + (twistedHeightThin (w₂ 0) - twistedHeightThin (w2Sm p.1.1 0))) +
          (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0)))
        (sheetAEps * vClamp2D q.2.1 1 / 8)
      have htri2 := abs_add_le
        (1 + (twistedHeightThin (w₂ 0) - twistedHeightThin (w2Sm p.1.1 0)))
        (twistedHeightThin (w2Sm p.1.1 0) - hSm (w2Sm p.1.1 0))
      have htri3 := abs_add_le (1 : ℝ)
        (twistedHeightThin (w₂ 0) - twistedHeightThin (w2Sm p.1.1 0))
      rw [abs_one] at htri3
      linarith
    have hs1 : (w₁ 0 / 8) ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (w₁ 0 / 8)]
    have hs2 : (twistedHeightThin (w₂ 0) + w₁ 1 / 8) ^ 2 < 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (twistedHeightThin (w₂ 0) + w₁ 1 / 8)]
    nlinarith [norm_nonneg y]
  have hy_dom : y ∈ twistedWhitneyCollarDomain := by
    refine ⟨mem_ball_zero_iff.mpr hy_norm, ?_⟩
    have hfst : (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y)).1 = w₁ := by
      rw [euc4HomeoEuc2ProdEuc2_apply, twistedWhitneyModel_symm_apply]
      ext i; fin_cases i <;> (simp [euc4ToEuc2Prod, y]; ring)
    show 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm y)).1‖
    rw [hfst]
    exact norm_w1A_gt_one p.1.1 p.2.1
  refine ⟨⟨y, hy_dom⟩, ?_⟩
  rw [twistedChart0Fun_eq_prod]
  have hLHS : discSheet0.framing p = euc2ProdToEuc4 (squash2D w₁, (2 : ℝ) • p.1.1) :=
    sheet0ExtFun_prod p.1.1 p.2.1
  rw [hLHS, ← hw2_squash]
  refine congrArg euc2ProdToEuc4 (Prod.ext (congrArg squash2D ?_) (congrArg squash2D ?_))
  · ext i; fin_cases i <;> (simp [y]; ring)
  · ext i; fin_cases i <;> simp [y]

/-- Open moving patch for Copy 0 (`movingDisc 0 = 0`, i.e., `discSheet0`). -/
def movingPatch0 : Set StandardHandle :=
  {p : StandardHandle | discSheet0.framing p ∈ Set.range twistedChart0Fun}

lemma isOpen_movingPatch0 : IsOpen movingPatch0 :=
  isOpen_range_twistedChart0Fun.preimage discSheet0.framing.continuous

/-! ## Section 5: Copy 0 Pushout Tubes & Arbitrarily Thin Boundary Tubes -/

/-- Open base `{u : Euc 2 | 1/2 < ‖u‖ ∧ ‖u‖ < 1}` for Copy 0 framing pushout tubes. -/
def pushoutBase0 : Set (Euc 2) := {u : Euc 2 | (1 / 2 : ℝ) < ‖u‖ ∧ ‖u‖ < 1}

lemma isOpen_pushoutBase0 : IsOpen pushoutBase0 :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma pushoutBase0_subset_openD2 : pushoutBase0 ⊆ OpenD2 := fun _ hu => mem_ball_zero_iff.mpr hu.2

/-- Copy 0 pushout tube map for Sheet A' (`radius = 5/4`). -/
def pushoutMap0 (p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4)) : Euc4 :=
  sheet0ExtFun (euc2ProdToEuc4 (p.1.1, p.2.1))

/-- Copy 0 pushout tube map for Sheet B (`radius = 5/4`). -/
def pushoutMap1 (p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4)) : Euc4 :=
  sheet1ExtFun (euc2ProdToEuc4 (p.1.1, p.2.1))

lemma isOpenEmbedding_pushoutMap0 : IsOpenEmbedding pushoutMap0 := by
  have h1 : IsOpenEmbedding (fun p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4) =>
      euc2ProdToEuc4 (p.1.1, p.2.1)) := by
    have hEq : (fun p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4) =>
        euc2ProdToEuc4 (p.1.1, p.2.1)) =
        Outer.euc4HomeoEuc2ProdEuc2.symm ∘ Prod.map Subtype.val Subtype.val := by
      funext p; rw [Function.comp_apply, euc4HomeoEuc2ProdEuc2_symm_apply]; rfl
    rw [hEq]
    exact Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenEmbedding.comp
      (isOpen_pushoutBase0.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  exact isOpenEmbedding_sheet0ExtFun.comp h1

lemma isOpenEmbedding_pushoutMap1 : IsOpenEmbedding pushoutMap1 := by
  have h1 : IsOpenEmbedding (fun p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4) =>
      euc2ProdToEuc4 (p.1.1, p.2.1)) := by
    have hEq : (fun p : pushoutBase0 × Metric.ball (0 : Euc 2) (5 / 4) =>
        euc2ProdToEuc4 (p.1.1, p.2.1)) =
        Outer.euc4HomeoEuc2ProdEuc2.symm ∘ Prod.map Subtype.val Subtype.val := by
      funext p; rw [Function.comp_apply, euc4HomeoEuc2ProdEuc2_symm_apply]; rfl
    rw [hEq]
    exact Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenEmbedding.comp
      (isOpen_pushoutBase0.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  exact isOpenEmbedding_sheet1ExtFun.comp h1

lemma pushoutMap0_disjoint_pushoutMap1 :
    Disjoint (Set.range pushoutMap0) (Set.range pushoutMap1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hbounds := sheet0_eq_sheet1_bounds hq.symm
  have h1 : (1 / 2 : ℝ) < ‖p.1.1‖ := p.1.2.1
  have h2 : ‖p.1.1‖ < 1 / 3 := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hbounds.2.2.2
  linarith

lemma pushoutMap0_subset_ball5 : Set.range pushoutMap0 ⊆ Metric.ball (0 : Euc4) 5 := by
  rintro _ ⟨p, rfl⟩
  rw [mem_ball_zero_iff]
  exact sheet0ExtFun_norm_lt_of_u_le (by
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (p.1.2.2.le.trans (by norm_num : (1 : ℝ) ≤ 2)))

lemma pushoutMap1_subset_ball5 : Set.range pushoutMap1 ⊆ Metric.ball (0 : Euc4) 5 := by
  rintro _ ⟨p, rfl⟩
  rw [mem_ball_zero_iff]
  exact sheet1ExtFun_norm_lt_of_u_le (by
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (p.1.2.2.le.trans (by norm_num : (1 : ℝ) ≤ 2)))

/-- Arbitrarily thin `S¹ × Q3Open (1 + 1/64)` boundary tube around `bdySheet0` or `bdySheet1`,
built directly from the global `C^∞` diffeomorphism `F_ext`. -/
def sheetBdyTube (F_ext : Euc4 → Euc4) (r_rad : ℝ)
    (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) : Euc4 :=
  F_ext (euc2ProdToEuc4 ((1 + r_rad * p.2.1 0) • p.1.1,
    mkEuc2 (p.2.1 1) (p.2.1 2)))

lemma isOpenEmbedding_sheetBdyTube {F_ext : Euc4 → Euc4} (hF : IsOpenEmbedding F_ext)
    {r_rad : ℝ} (hr_pos : 0 < r_rad) (hr_lt : r_rad < 1 / 4) :
    IsOpenEmbedding (sheetBdyTube F_ext r_rad) := by
  let A : Set (Euc 2) := {u : Euc 2 | 1 - r_rad * (1 + 1 / 64) < ‖u‖ ∧ ‖u‖ < 1 + r_rad * (1 + 1 / 64)}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hlo_pos : 0 < 1 - r_rad * (1 + 1 / 64) := by linarith
  let B : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 + 1 / 64)
  let e_dom : (BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) ≃ₜ (A × B) :=
    { toFun := fun p =>
        (⟨(1 + r_rad * p.2.1 0) • p.1.1, by
          have hq := p.2.2
          have h0 : |p.2.1 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hq
          have h1pos : 0 < 1 + r_rad * p.2.1 0 := by nlinarith [(abs_lt.mp h0).1]
          have hnorm : ‖(1 + r_rad * p.2.1 0) • p.1.1‖ = 1 + r_rad * p.2.1 0 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1pos, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
          show 1 - r_rad * (1 + 1 / 64) < ‖(1 + r_rad * p.2.1 0) • p.1.1‖ ∧
            ‖(1 + r_rad * p.2.1 0) • p.1.1‖ < 1 + r_rad * (1 + 1 / 64)
          rw [hnorm]
          exact ⟨by nlinarith [(abs_lt.mp h0).1], by nlinarith [(abs_lt.mp h0).2]⟩⟩,
         ⟨mkEuc2 (p.2.1 1) (p.2.1 2), by
          rw [mem_ball_zero_iff]
          have hq := p.2.2
          have h12 : Real.sqrt (p.2.1 1 ^ 2 + p.2.1 2 ^ 2) < 1 + 1 / 64 :=
            lt_of_le_of_lt (le_max_right _ _) hq
          have hsq : ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ = Real.sqrt (p.2.1 1 ^ 2 + p.2.1 2 ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euc2_swarm]; simp
          rw [hsq]; exact h12⟩)
      invFun := fun q =>
        (⟨‖q.1.1‖⁻¹ • q.1.1, by
          have hpos : 0 < ‖q.1.1‖ := hlo_pos.trans q.1.2.1
          rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩,
         ⟨WithLp.toLp 2 ![(‖q.1.1‖ - 1) / r_rad, q.2.1 0, q.2.1 1], by
          change max |(‖q.1.1‖ - 1) / r_rad| (Real.sqrt (q.2.1 0 ^ 2 + q.2.1 1 ^ 2)) < 1 + 1 / 64
          apply max_lt
          · rw [abs_div, abs_of_pos hr_pos, div_lt_iff₀ hr_pos, abs_lt]
            exact ⟨by linarith [q.1.2.1], by linarith [q.1.2.2]⟩
          · have hlt : ‖q.2.1‖ < 1 + 1 / 64 := mem_ball_zero_iff.mp q.2.2
            have hsq : Real.sqrt (q.2.1 0 ^ 2 + q.2.1 1 ^ 2) = ‖q.2.1‖ := by
              rw [← norm_sq_euc2_swarm, Real.sqrt_sq (norm_nonneg _)]
            rw [hsq]; exact hlt⟩)
      left_inv := fun p => by
        have hq := p.2.2
        have h0 : |p.2.1 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hq
        have h1pos : 0 < 1 + r_rad * p.2.1 0 := by nlinarith [(abs_lt.mp h0).1]
        have hnorm : ‖(1 + r_rad * p.2.1 0) • p.1.1‖ = 1 + r_rad * p.2.1 0 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1pos, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change ‖(1 + r_rad * p.2.1 0) • p.1.1‖⁻¹ • ((1 + r_rad * p.2.1 0) • p.1.1) = p.1.1
          rw [hnorm, smul_smul, inv_mul_cancel₀ h1pos.ne', one_smul]
        · apply Subtype.ext; ext i; fin_cases i
          · change (‖(1 + r_rad * p.2.1 0) • p.1.1‖ - 1) / r_rad = p.2.1 0
            rw [hnorm]; field_simp [hr_pos.ne']; ring
          · rfl
          · rfl
      right_inv := fun q => by
        have hpos : 0 < ‖q.1.1‖ := hlo_pos.trans q.1.2.1
        apply Prod.ext
        · apply Subtype.ext
          change (1 + r_rad * ((‖q.1.1‖ - 1) / r_rad)) • (‖q.1.1‖⁻¹ • q.1.1) = q.1.1
          have hsc : 1 + r_rad * ((‖q.1.1‖ - 1) / r_rad) = ‖q.1.1‖ := by
            field_simp [hr_pos.ne']; ring
          rw [hsc, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        · apply Subtype.ext; ext i; fin_cases i <;> rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · have hc0 : Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.2.1 0) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)
          exact (continuous_const.add (continuous_const.mul hc0)).smul
            (continuous_subtype_val.comp continuous_fst)
        · have hc1 : Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.2.1 1) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)
          have hc2 : Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.2.1 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact hc1
          · exact hc2
      continuous_invFun := by
        have hn : Continuous (fun q : A × B => ‖q.1.1‖) :=
          (continuous_subtype_val.comp continuous_fst).norm
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact (hn.inv₀ fun q => (hlo_pos.trans q.1.2.1).ne').smul
            (continuous_subtype_val.comp continuous_fst)
        · refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (hn.sub continuous_const).div_const r_rad
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd) }
  have hEq : sheetBdyTube F_ext r_rad =
      F_ext ∘ Outer.euc4HomeoEuc2ProdEuc2.symm ∘ Prod.map Subtype.val Subtype.val ∘ e_dom := by
    funext p
    simp only [Function.comp_apply, euc4HomeoEuc2ProdEuc2_symm_apply]
    rfl
  rw [hEq]
  exact hF.comp (Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenEmbedding.comp
    ((hA_open.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal).comp
      e_dom.isOpenEmbedding))

lemma exists_copy0_sheetBdyTubes (d_gap : ℝ) (hd : 0 < d_gap) :
    ∃ r_rad : ℝ, 0 < r_rad ∧ r_rad < 1 / 4 ∧
      IsOpenEmbedding (sheetBdyTube sheet0ExtFun r_rad) ∧
      IsOpenEmbedding (sheetBdyTube sheet1ExtFun r_rad) ∧
      Disjoint (Set.range (sheetBdyTube sheet0ExtFun r_rad))
        (Set.range (sheetBdyTube sheet1ExtFun r_rad)) ∧
      Set.range (sheetBdyTube sheet0ExtFun r_rad) ⊆ Metric.ball (0 : Euc4) 15 ∧
      Set.range (sheetBdyTube sheet1ExtFun r_rad) ⊆ Metric.ball (0 : Euc4) 15 ∧
      (Set.range bdySheet0.map ⊆ sheetBdyTube sheet0ExtFun r_rad ''
        {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}) ∧
      (Set.range bdySheet1.map ⊆ sheetBdyTube sheet1ExtFun r_rad ''
        {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}) ∧
      (∀ p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64), Outer.q3Gauge p.2.1 ≤ 1 →
        ∃ q : attachingRegion, dist (sheetBdyTube sheet0ExtFun r_rad p) (bdySheet0.map q) < d_gap) ∧
      (∀ p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64), Outer.q3Gauge p.2.1 ≤ 1 →
        ∃ q : attachingRegion, dist (sheetBdyTube sheet1ExtFun r_rad p) (bdySheet1.map q) < d_gap) := by
  let K4 : Set Euc4 := Metric.closedBall 0 4
  have hK4_cpt : IsCompact K4 := isCompact_closedBall 0 4
  have hUC0 := hK4_cpt.uniformContinuousOn_of_continuous contDiff_sheet0ExtFun.continuous.continuousOn
  have hUC1 := hK4_cpt.uniformContinuousOn_of_continuous contDiff_sheet1ExtFun.continuous.continuousOn
  obtain ⟨η0, hη0_pos, hη0⟩ := Metric.uniformContinuousOn_iff.mp hUC0 d_gap hd
  obtain ⟨η1, hη1_pos, hη1⟩ := Metric.uniformContinuousOn_iff.mp hUC1 d_gap hd
  let r_rad : ℝ := min (1 / 8) (min (η0 / 2) (η1 / 2))
  have hr_pos : 0 < r_rad := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr_lt : r_rad < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_le8 : r_rad ≤ 1 / 8 := min_le_left _ _
  have hr_η0 : r_rad < η0 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr_η1 : r_rad < η1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have htube_u : ∀ p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64),
      1 / 2 < ‖(1 + r_rad * p.2.1 0) • p.1.1‖ ∧ ‖(1 + r_rad * p.2.1 0) • p.1.1‖ < 2 := fun p => by
    have h0 : |p.2.1 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) p.2.2
    have hpos : 0 < 1 + r_rad * p.2.1 0 := by nlinarith [(abs_lt.mp h0).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    exact ⟨by nlinarith [(abs_lt.mp h0).1], by nlinarith [(abs_lt.mp h0).2]⟩
  refine ⟨r_rad, hr_pos, hr_lt,
    isOpenEmbedding_sheetBdyTube isOpenEmbedding_sheet0ExtFun hr_pos hr_lt,
    isOpenEmbedding_sheetBdyTube isOpenEmbedding_sheet1ExtFun hr_pos hr_lt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hbounds := sheet0_eq_sheet1_bounds hq.symm
    have hlt : ‖(1 + r_rad * p.2.1 0) • p.1.1‖ < 1 / 3 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hbounds.2.2.2
    linarith [(htube_u p).1]
  · rintro _ ⟨p, rfl⟩
    rw [mem_ball_zero_iff]
    exact (sheet0ExtFun_norm_lt_of_u_le (by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (htube_u p).2.le)).trans (by norm_num)
  · rintro _ ⟨p, rfl⟩
    rw [mem_ball_zero_iff]
    exact (sheet1ExtFun_norm_lt_of_u_le (by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (htube_u p).2.le)).trans (by norm_num)
  · rintro _ ⟨q, rfl⟩
    let v3 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), q.1.2.1 0, q.1.2.1 1]
    have hv3_g : Outer.q3Gauge v3 ≤ 1 := by
      change max |(0 : ℝ)| (Real.sqrt (q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2)) ≤ 1
      rw [abs_zero, ← norm_sq_euc2_swarm, Real.sqrt_sq (norm_nonneg _)]
      exact max_le zero_le_one (norm_le_one_of_closedD2 q.1.2)
    refine ⟨(⟨q.1.1.1, q.2⟩, ⟨v3, hv3_g.trans_lt (by norm_num)⟩), hv3_g, ?_⟩
    unfold sheetBdyTube bdySheet0
    congr 1; ext i; fin_cases i <;>
      simp [handleToEuc4, euc2ProdToEuc4, mkEuc2, v3]
  · rintro _ ⟨q, rfl⟩
    let v3 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), q.1.2.1 0, q.1.2.1 1]
    have hv3_g : Outer.q3Gauge v3 ≤ 1 := by
      change max |(0 : ℝ)| (Real.sqrt (q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2)) ≤ 1
      rw [abs_zero, ← norm_sq_euc2_swarm, Real.sqrt_sq (norm_nonneg _)]
      exact max_le zero_le_one (norm_le_one_of_closedD2 q.1.2)
    refine ⟨(⟨q.1.1.1, q.2⟩, ⟨v3, hv3_g.trans_lt (by norm_num)⟩), hv3_g, ?_⟩
    unfold sheetBdyTube bdySheet1
    congr 1; ext i; fin_cases i <;>
      simp [handleToEuc4, euc2ProdToEuc4, mkEuc2, v3]
  · intro p hp
    have h0 : |p.2.1 0| ≤ 1 := (le_max_left _ _).trans hp
    have h12 : ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euc2_swarm]
      simpa only [mkEuc2_zero, mkEuc2_one] using (le_max_right _ _).trans hp
    let q : attachingRegion :=
      ⟨(⟨p.1.1, by rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp p.1.2]⟩,
        ⟨mkEuc2 (p.2.1 1) (p.2.1 2), mem_closedBall_zero_iff.mpr h12⟩), p.1.2⟩
    refine ⟨q, ?_⟩
    let z₁ := euc2ProdToEuc4 ((1 + r_rad * p.2.1 0) • p.1.1, mkEuc2 (p.2.1 1) (p.2.1 2))
    let z₂ := handleToEuc4 q.1
    have hz₁_mem : z₁ ∈ K4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z₁‖ ^ 2 = ‖(1 + r_rad * p.2.1 0) • p.1.1‖ ^ 2 + ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
        change ‖((1 + r_rad * p.2.1 0) • p.1.1) 0‖ ^ 2 + ‖((1 + r_rad * p.2.1 0) • p.1.1) 1‖ ^ 2 +
            ‖p.2.1 1‖ ^ 2 + ‖p.2.1 2‖ ^ 2 = _
        simp only [Real.norm_eq_abs, sq_abs, mkEuc2_zero, mkEuc2_one]
        ring
      nlinarith [norm_nonneg z₁, (htube_u p).2, norm_nonneg ((1 + r_rad * p.2.1 0) • p.1.1),
        norm_nonneg (mkEuc2 (p.2.1 1) (p.2.1 2))]
    have hz₂_mem : z₂ ∈ K4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z₂‖ ^ 2 = ‖p.1.1‖ ^ 2 + ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
        simp [z₂, q, handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [mem_sphere_zero_iff_norm.mp p.1.2] at hsq
      nlinarith [norm_nonneg z₂, norm_nonneg (mkEuc2 (p.2.1 1) (p.2.1 2))]
    have hdist : dist z₁ z₂ < η0 := by
      rw [dist_eq_norm]
      have hsub : z₁ - z₂ = euc2ProdToEuc4 ((r_rad * p.2.1 0) • p.1.1, 0) := by
        ext i; fin_cases i <;> simp [z₁, z₂, q, handleToEuc4, euc2ProdToEuc4] <;> ring
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((r_rad * p.2.1 0) • p.1.1, 0)‖ = |r_rad * p.2.1 0| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        change Real.sqrt (‖r_rad * p.2.1 0 * p.1.1 0‖ ^ 2 + ‖r_rad * p.2.1 0 * p.1.1 1‖ ^ 2 +
            ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = |r_rad * p.2.1 0|
        simp only [Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        have hp1 : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
          rw [← norm_sq_euc2_swarm, mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
        have hfac : (r_rad * p.2.1 0 * p.1.1 0) ^ 2 + (r_rad * p.2.1 0 * p.1.1 1) ^ 2 =
            (r_rad * p.2.1 0) ^ 2 := by
          nlinarith [hp1]
        rw [hfac, Real.sqrt_sq_eq_abs]
      rw [hsq, abs_mul, abs_of_pos hr_pos]
      nlinarith
    exact hη0 z₁ hz₁_mem z₂ hz₂_mem hdist
  · intro p hp
    have h0 : |p.2.1 0| ≤ 1 := (le_max_left _ _).trans hp
    have h12 : ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euc2_swarm]
      simpa only [mkEuc2_zero, mkEuc2_one] using (le_max_right _ _).trans hp
    let q : attachingRegion :=
      ⟨(⟨p.1.1, by rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp p.1.2]⟩,
        ⟨mkEuc2 (p.2.1 1) (p.2.1 2), mem_closedBall_zero_iff.mpr h12⟩), p.1.2⟩
    refine ⟨q, ?_⟩
    let z₁ := euc2ProdToEuc4 ((1 + r_rad * p.2.1 0) • p.1.1, mkEuc2 (p.2.1 1) (p.2.1 2))
    let z₂ := handleToEuc4 q.1
    have hz₁_mem : z₁ ∈ K4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z₁‖ ^ 2 = ‖(1 + r_rad * p.2.1 0) • p.1.1‖ ^ 2 + ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
        change ‖((1 + r_rad * p.2.1 0) • p.1.1) 0‖ ^ 2 + ‖((1 + r_rad * p.2.1 0) • p.1.1) 1‖ ^ 2 +
            ‖p.2.1 1‖ ^ 2 + ‖p.2.1 2‖ ^ 2 = _
        simp only [Real.norm_eq_abs, sq_abs, mkEuc2_zero, mkEuc2_one]
        ring
      nlinarith [norm_nonneg z₁, (htube_u p).2, norm_nonneg ((1 + r_rad * p.2.1 0) • p.1.1),
        norm_nonneg (mkEuc2 (p.2.1 1) (p.2.1 2))]
    have hz₂_mem : z₂ ∈ K4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z₂‖ ^ 2 = ‖p.1.1‖ ^ 2 + ‖mkEuc2 (p.2.1 1) (p.2.1 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, norm_sq_euc2_swarm, norm_sq_euc2_swarm]
        simp [z₂, q, handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      rw [mem_sphere_zero_iff_norm.mp p.1.2] at hsq
      nlinarith [norm_nonneg z₂, norm_nonneg (mkEuc2 (p.2.1 1) (p.2.1 2))]
    have hdist : dist z₁ z₂ < η1 := by
      rw [dist_eq_norm]
      have hsub : z₁ - z₂ = euc2ProdToEuc4 ((r_rad * p.2.1 0) • p.1.1, 0) := by
        ext i; fin_cases i <;> simp [z₁, z₂, q, handleToEuc4, euc2ProdToEuc4] <;> ring
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((r_rad * p.2.1 0) • p.1.1, 0)‖ = |r_rad * p.2.1 0| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        change Real.sqrt (‖r_rad * p.2.1 0 * p.1.1 0‖ ^ 2 + ‖r_rad * p.2.1 0 * p.1.1 1‖ ^ 2 +
            ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = |r_rad * p.2.1 0|
        simp only [Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        have hp1 : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
          rw [← norm_sq_euc2_swarm, mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
        have hfac : (r_rad * p.2.1 0 * p.1.1 0) ^ 2 + (r_rad * p.2.1 0 * p.1.1 1) ^ 2 =
            (r_rad * p.2.1 0) ^ 2 := by
          nlinarith [hp1]
        rw [hfac, Real.sqrt_sq_eq_abs]
      rw [hsq, abs_mul, abs_of_pos hr_pos]
      nlinarith
    exact hη1 z₁ hz₁_mem z₂ hz₂_mem hdist

end Copy0Objects

#print axioms isOpenEmbedding_sheet0ExtFun
#print axioms isOpenEmbedding_sheet1ExtFun
#print axioms sheet0_sheet1_sign_uPos0
#print axioms sheet0_sheet1_sign_uNeg0
#print axioms sheet0_mem_thickModelSheetA'_of_twistedChart0
#print axioms sheet1_mem_thickModelSheetB_of_twistedChart0
#print axioms sheet0_eq_sheet1_mem_range_twistedChart0
#print axioms exists_copy0_sheetBdyTubes

end Poincare4DModern.Final

