import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.AnnularFramedSphere4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CliffordTubingAndSardDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Steps345_EndToEndProduct5D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldNormalFramingAndGeneric4D
import Submission.P4D.Poincare4DModern.DiffTop.SurfaceImmersions4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Constructive Outer Whitney Collars, Expanded Thin-Box Avoidance,
and Relative Generic Immersed Framed Inner Whitney Discs

This module constructs the first half of the unconditional BKKPR Chapter 20 Step 3 geometric bridge
producing `BKKPR20Step34GeomData` (continued in `BKKPR20_Step3_UnconditionalGeomData5D.lean`):

1. **Part 1 — Smooth Outer Whitney Collars, Expanded `1/1024`-Margin Collar Tube, & Automatic
   `SphereCollarDualSystem` (with Zero-Assumption `path_to_dual`)**:
   - Proves exact geometric inclusions for `whitneyModelOuterThickOpen`, `whitneyInnerParam`,
     `whitneyInnerCoreEuc4`, and the expanded `1/1024`-margin collar `whitneyModelBigCollar`:
     - `thinBox (1/4096) ⊆ whitneyModelBigCollar ⊂ whitneyModelOuterThickOpen`,
     - `whitneyInnerCoreEuc4 u ∉ whitneyModelBigCollar` for `‖u‖ ≤ 31/32`,
     - `whitneyInnerParam (u, v) ∈ whitneyModelOuterThickOpen` for `15/16 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1`.
   - Defines `SmoothOuterCollarSystem`, automatically deriving `colTube`, `colTubeBig`, `K_W`,
     `b_int`, `col : WhitneyOuterCollarData (b_int k)`, `K_W_eq`, `col_range_eq`, **AUTOMATIC**
     collared open-rectangle charts on `SphereS2` for BOTH `colCore` and `colCoreBig`, and
     **AUTOMATIC** `SphereCollarDualSystem` (`S_sys` AND `S_sys_big`) with `path_to_dual` discharged
     via `exists_path_to_dual_on_sphereS2_4d`!
   - Also provides `exists_smoothOuterCollar_of_guided_arc_4d` constructing a smooth open collar
     embedding `φ` directly from a smooth embedded guiding arc via
     `GuidingArcChart4D.exists_smoothChart4D_along_embedded_arc`.

2. **Part 2 — Relative Generic Self-Transverse `C^∞` Immersion + Kink-Adjusted Relative Normal
   Framing → Genuine `CInfFramedDisc (b_int k)`**:
   - `exists_rel_generic_immersion_inward_collar_4d`: upgrades `exists_smooth_inner_disc_rel_inward_collar_4d`
     on `S_sys_big` to a `C^∞` self-transverse immersion fixing `{62/64 ≤ ‖u‖ ≤ 1}` identically,
     avoiding `S_sys_big.ObsAll` on `closedBall 0 (62/64)`, with finite double points all in `OpenD2`,
     and transverse to finitely many target `CInfFramedSphere`s!
   - Explicit global normal frame & `±2` framing-twist calculus for `SurfaceImmersions4D.kinkMap`,
     `Spin(4) = S³ × S³` quaternion parity criterion (`even_relFramingTwist_of_spinCompatible_collar`),
     and `exists_cinfFramedDisc_rel_inward_collar_4d` producing genuine `CInfFramedDisc (b_int k)`
     agreeing identically with `φ k ∘ whitneyInnerParam` on `{63/64 ≤ ‖u‖ ≤ 1}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap Manifold ContDiff BigOperators

/-! ## Part 1 — Model Collar Geometry, Expanded `1/1024`-Margin Collar Tube, & Automatic
`SphereCollarDualSystem` -/

section Part1OuterCollarsAndExpandedSystem

/-! ### Part 1A — `whitneyModelOuterThickOpen`, `whitneyInnerParam`, & Sheet-Rectangle Inclusions -/

lemma whitneyModelOuterCollar_subset_outerThickOpen' :
    whitneyModelOuterCollar ⊆ whitneyModelOuterThickOpen := by
  rw [← whitneyCollarTubeParam_image_Q3Closed_one, whitneyModelOuterThickOpen]
  refine Set.image_mono (Set.prod_mono Subset.rfl ?_)
  intro y hy
  change q3Gauge y < 1 + 1 / 64
  have hy1 : q3Gauge y ≤ 1 := hy
  linarith

lemma whitneyInnerParam_not_mem_outerOpen_of_attaching' (p : attachingRegion) :
    whitneyInnerParam p.1 ∉ whitneyModelOuterOpen := by
  intro hmem
  have hlt : (1 / 8 : ℝ) ^ 2 <
      (whitneyInnerParam p.1) 0 ^ 2 + ((whitneyInnerParam p.1) 1 - 3 / 2) ^ 2 := hmem.2
  have heq : (whitneyInnerParam p.1) 0 ^ 2 + ((whitneyInnerParam p.1) 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
    (whitneyInnerParam_attaching_iff p.1).mp p.2
  linarith

/-- Polar coordinate membership criterion for `whitneyModelOuterThickOpen`:
if `r = √(x₀² + (x₁ - 3/2)²) > 0`, `θ = (x₀/r, (x₁ - 3/2)/r) ∈ S¹`,
`whitneyCollarRad θ (-(1 + 1/64)) < r < whitneyCollarRad θ (1 + 1/64)`, and
`x₂² + x₃² < (1 + 1/64)²`, then `x ∈ whitneyModelOuterThickOpen`! -/
lemma mem_whitneyModelOuterThickOpen_of_polar {x : Euc4}
    (hr_pos : 0 < Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2))
    (h23 : x 2 ^ 2 + x 3 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2)
    (hlo : ∀ θ : BoundaryS1,
      θ.1 0 = x 0 / Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) →
      θ.1 1 = (x 1 - 3 / 2) / Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) →
      whitneyCollarRad θ (-(1 + 1 / 64)) < Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2))
    (hhi : ∀ θ : BoundaryS1,
      θ.1 0 = x 0 / Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) →
      θ.1 1 = (x 1 - 3 / 2) / Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) →
      Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2) < whitneyCollarRad θ (1 + 1 / 64)) :
    x ∈ whitneyModelOuterThickOpen := by
  set r : ℝ := Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2)
  have hr_sq : r ^ 2 = x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 := Real.sq_sqrt (by positivity)
  let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![x 0 / r, (x 1 - 3 / 2) / r], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (x 0 / r) ^ 2 + ((x 1 - 3 / 2) / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']; linarith [hr_sq]
    rw [h1, Real.sqrt_one]⟩
  have hθ0 : θ.1 0 = x 0 / r := rfl
  have hθ1 : θ.1 1 = (x 1 - 3 / 2) / r := rfl
  have hhalf_pos : 0 < (whitneyROut θ - 1 / 8) / 2 := by linarith [(whitneyROut_bounds θ).1]
  let s : ℝ := (r - (1 / 8 + whitneyROut θ) / 2) / ((whitneyROut θ - 1 / 8) / 2)
  have hs_abs : |s| < 1 + 1 / 64 := by
    rw [abs_lt]
    have h1 := hlo θ hθ0 hθ1
    have h2 := hhi θ hθ0 hθ1
    unfold whitneyCollarRad at h1 h2
    dsimp only [s]
    rw [lt_div_iff₀ hhalf_pos, div_lt_iff₀ hhalf_pos]
    constructor <;> linarith
  let y : Euc 3 := WithLp.toLp 2 ![s, x 2, x 3]
  have hy_mem : y ∈ Q3Open (1 + 1 / 64) := by
    change max |s| (Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) < 1 + 1 / 64
    refine max_lt hs_abs ?_
    have hsq : Real.sqrt (x 2 ^ 2 + x 3 ^ 2) < Real.sqrt ((1 + 1 / 64 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) h23
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  refine ⟨(θ, y), ⟨trivial, hy_mem⟩, ?_⟩
  have hrad_eq : whitneyCollarRad θ (y 0) = r := by
    change (1 / 8 + whitneyROut θ) / 2 + s * ((whitneyROut θ - 1 / 8) / 2) = r
    dsimp only [s]; rw [div_mul_cancel₀ _ hhalf_pos.ne']; ring
  ext i; fin_cases i
  · change whitneyCollarRad θ (y 0) * (x 0 / r) = x 0
    rw [hrad_eq]; field_simp [hr_pos.ne']
  · change 3 / 2 + whitneyCollarRad θ (y 0) * ((x 1 - 3 / 2) / r) = x 1
    rw [hrad_eq]; field_simp [hr_pos.ne']; ring
  · rfl
  · rfl

/-- Explicit `Euc4` extension of `whitneyInnerParam` on `Euc 2 × Euc 2` (`(u, v) ↦ (u₀/8, 3/2 + u₁/8, v₀, v₁)`). -/
def whitneyInnerExt (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) * z 0, 3 / 2 + (1 / 8 : ℝ) * z 1, z 2, z 3]

lemma contDiff_whitneyInnerExt : ContDiff ℝ ∞ whitneyInnerExt := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.add (contDiff_const.mul (hc 1))
  · exact hc 2
  · exact hc 3

lemma whitneyInnerExt_handle (p : StandardHandle) :
    whitneyInnerExt (handleToEuc4 p) = whitneyInnerParam p := by
  ext i; fin_cases i <;> rfl

lemma whitneyInnerExt_core (u : Euc 2) :
    whitneyInnerExt (euc2ProdToEuc4 (u, (0 : Euc 2))) = whitneyInnerCoreEuc4 u := by
  ext i; fin_cases i <;> simp [whitneyInnerExt, whitneyInnerCoreEuc4, euc2ProdToEuc4]

lemma bijective_fderiv_whitneyInnerExt (z : Euc4) :
    Function.Bijective (fderiv ℝ whitneyInnerExt z) := by
  let L : Euc4 →L[ℝ] Euc4 :=
    ({ toFun := fun w => WithLp.toLp 2 ![(1 / 8 : ℝ) * w 0, (1 / 8 : ℝ) * w 1, w 2, w 3]
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> (simp; try ring) } : Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap
  have haff : whitneyInnerExt = fun w => L w + WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] := by
    funext w; ext i; fin_cases i <;> (simp [whitneyInnerExt, L]; try ring)
  have hfd : HasFDerivAt whitneyInnerExt L z := by
    rw [haff]
    exact (L.hasFDerivAt (x := z)).add_const (WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] : Euc4)
  rw [hfd.fderiv]
  let Linv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![8 * w 0, 8 * w 1, w 2, w 3]
  refine ⟨Function.LeftInverse.injective (g := Linv) fun w => ?_,
    Function.RightInverse.surjective (g := Linv) fun w => ?_⟩
  · ext i; fin_cases i <;> simp [L, Linv]
  · ext i; fin_cases i <;> simp [L, Linv]

/-- For ALL `(u, v) ∈ Euc 2 × Euc 2` with `15/16 ≤ ‖u‖ ≤ 2` and `‖v‖ ≤ 1`,
`whitneyInnerExt (euc2ProdToEuc4 (u, v)) ∈ whitneyModelOuterThickOpen`! -/
lemma whitneyInnerExt_mem_outerThickOpen {u v : Euc 2}
    (hu_lo : 15 / 16 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 1) :
    whitneyInnerExt (euc2ProdToEuc4 (u, v)) ∈ whitneyModelOuterThickOpen := by
  have heq : whitneyInnerExt (euc2ProdToEuc4 (u, v)) =
      WithLp.toLp 2 ![(1 / 8 : ℝ) * u 0, 3 / 2 + (1 / 8 : ℝ) * u 1, v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hrad : Real.sqrt (((1 / 8 : ℝ) * u 0) ^ 2 + (3 / 2 + (1 / 8 : ℝ) * u 1 - 3 / 2) ^ 2) =
      (1 / 8 : ℝ) * ‖u‖ := by
    have h1 : ((1 / 8 : ℝ) * u 0) ^ 2 + (3 / 2 + (1 / 8 : ℝ) * u 1 - 3 / 2) ^ 2 = ((1 / 8 : ℝ) * ‖u‖) ^ 2 := by
      nlinarith [hu_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  refine mem_whitneyModelOuterThickOpen_of_polar ?_ ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrad]; linarith
  · simp only [Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
    have hv1 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by nlinarith [hv_sq, norm_nonneg v]
    nlinarith
  · intro θ _ _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrad]
    unfold whitneyCollarRad
    have hro := (whitneyROut_bounds θ).1
    nlinarith
  · intro θ _ _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrad]
    unfold whitneyCollarRad
    have hro := (whitneyROut_bounds θ).1
    nlinarith

lemma whitneyInnerCoreEuc4_mem_outerThickOpen {u : Euc 2}
    (hu_lo : 15 / 16 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2) :
    whitneyInnerCoreEuc4 u ∈ whitneyModelOuterThickOpen := by
  rw [← whitneyInnerExt_core u]
  exact whitneyInnerExt_mem_outerThickOpen hu_lo hu_hi (by simp)

lemma whitneyInnerParam_mem_outerThickOpen_of_norm_ge {p : StandardHandle}
    (hp : 15 / 16 ≤ ‖(p.1 : Euc 2)‖) :
    whitneyInnerParam p ∈ whitneyModelOuterThickOpen := by
  rw [← whitneyInnerExt_handle p]
  exact whitneyInnerExt_mem_outerThickOpen hp
    ((mem_closedBall_zero_iff.mp p.1.2).trans (by norm_num))
    (mem_closedBall_zero_iff.mp p.2.2)

/-- Open rectangle `(-3/2 - 1/256, 3/2 + 1/256) × (-1 - 1/128, 1 + 1/128)` maps into
`whitneyModelOuterThickOpen` along the parabolic arch `SheetA` (`x₁ = 2 - 2 x₀², x₃ = 0`)! -/
lemma archSheet4D_mem_outerThickOpen {v : Euc 2}
    (hv0 : |v 0| < 3 / 2 + 1 / 256) (hv1 : |v 1| < 1 + 1 / 128) :
    archSheet4D v ∈ whitneyModelOuterThickOpen := by
  have hv0_sq : v 0 ^ 2 < (3 / 2 + 1 / 256 : ℝ) ^ 2 := by
    have h := abs_lt.mp hv0; nlinarith
  have hrad_ge : (3 / 16 : ℝ) ≤ v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2 := by
    have hsq : (2 * v 0 ^ 2 - 1 / 4) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hr_pos : 0 < Real.sqrt (v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hr_ge_38 : (3 / 8 : ℝ) < Real.sqrt (v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2) := by
    have h1 : (3 / 8 : ℝ) ^ 2 < 3 / 16 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le h1 hrad_ge)
    rwa [Real.sqrt_sq (by norm_num)] at h2
  refine mem_whitneyModelOuterThickOpen_of_polar ?_ ?_ ?_ ?_
  · simpa [archSheet4D] using hr_pos
  · simp only [archSheet4D, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have h := abs_lt.mp hv1; nlinarith
  · intro θ _ _
    simp only [archSheet4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold whitneyCollarRad
    have hro := (whitneyROut_bounds θ).1
    nlinarith
  · intro θ hθ0 hθ1
    simp only [archSheet4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hθ0 hθ1 ⊢
    set r : ℝ := Real.sqrt (v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2)
    have hr_le_out : r * whitneyRecGauge θ < 1 + 1 / 384 := by
      unfold whitneyRecGauge
      rw [mul_max_of_nonneg _ _ hr_pos.le, mul_max_of_nonneg _ _ hr_pos.le]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [hθ0, abs_div, abs_of_pos hr_pos]
        have : r * (|v 0| / r / (3 / 2)) = |v 0| / (3 / 2) := by field_simp [hr_pos.ne']
        rw [this]; linarith
      · rw [hθ1]
        have : r * ((2 - 2 * v 0 ^ 2 - 3 / 2) / r / (3 / 2)) = (1 / 2 - 2 * v 0 ^ 2) / (3 / 2) := by
          field_simp [hr_pos.ne']; ring
        rw [this]; nlinarith [sq_nonneg (v 0)]
      · rw [hθ1]
        have : r * (-((2 - 2 * v 0 ^ 2 - 3 / 2) / r) / (9 / 2)) = (2 * v 0 ^ 2 - 1 / 2) / (9 / 2) := by
          field_simp [hr_pos.ne']; ring
        rw [this]; nlinarith
    have hgpos : 0 < whitneyRecGauge θ := by linarith [(whitneyRecGauge_bounds θ).1]
    have hr_lt_mul : r < (1 + 1 / 384) * whitneyROut θ := by
      unfold whitneyROut
      rw [mul_one_div, lt_div_iff₀ hgpos]; exact hr_le_out
    have hro := (whitneyROut_bounds θ).1
    unfold whitneyCollarRad
    nlinarith

/-- Open rectangle `(-3/2 - 1/256, 3/2 + 1/256) × (-1 - 1/128, 1 + 1/128)` maps into
`whitneyModelOuterThickOpen` along the flat sheet `SheetB` (`x₁ = 1, x₂ = 0`)! -/
def flatSheetB4D (v : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![v 0, 1, 0, v 1]

lemma flatSheetB4D_mem_outerThickOpen {v : Euc 2}
    (hv0 : |v 0| < 3 / 2 + 1 / 256) (hv1 : |v 1| < 1 + 1 / 128) :
    flatSheetB4D v ∈ whitneyModelOuterThickOpen := by
  have hrad_ge : (1 / 4 : ℝ) ≤ v 0 ^ 2 + (1 - 3 / 2) ^ 2 := by nlinarith [sq_nonneg (v 0)]
  have hr_pos : 0 < Real.sqrt (v 0 ^ 2 + (1 - 3 / 2) ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hr_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (v 0 ^ 2 + (1 - 3 / 2) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hrad_ge
    rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  refine mem_whitneyModelOuterThickOpen_of_polar ?_ ?_ ?_ ?_
  · simpa [flatSheetB4D] using hr_pos
  · simp only [flatSheetB4D, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have h := abs_lt.mp hv1; nlinarith
  · intro θ _ _
    simp only [flatSheetB4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold whitneyCollarRad
    have hro := (whitneyROut_bounds θ).1
    nlinarith
  · intro θ hθ0 hθ1
    simp only [flatSheetB4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hθ0 hθ1 ⊢
    set r : ℝ := Real.sqrt (v 0 ^ 2 + (1 - 3 / 2) ^ 2)
    have hr_le_out : r * whitneyRecGauge θ < 1 + 1 / 384 := by
      unfold whitneyRecGauge
      rw [mul_max_of_nonneg _ _ hr_pos.le, mul_max_of_nonneg _ _ hr_pos.le]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [hθ0, abs_div, abs_of_pos hr_pos]
        have : r * (|v 0| / r / (3 / 2)) = |v 0| / (3 / 2) := by field_simp [hr_pos.ne']
        rw [this]; linarith
      · rw [hθ1]
        have : r * ((1 - 3 / 2) / r / (3 / 2)) = -(1 / 3) := by field_simp [hr_pos.ne']; ring
        rw [this]; norm_num
      · rw [hθ1]
        have : r * (-((1 - 3 / 2) / r) / (9 / 2)) = 1 / 9 := by field_simp [hr_pos.ne']; ring
        rw [this]; norm_num
    have hgpos : 0 < whitneyRecGauge θ := by linarith [(whitneyRecGauge_bounds θ).1]
    have hr_lt_mul : r < (1 + 1 / 384) * whitneyROut θ := by
      unfold whitneyROut
      rw [mul_one_div, lt_div_iff₀ hgpos]; exact hr_le_out
    have hro := (whitneyROut_bounds θ).1
    unfold whitneyCollarRad
    nlinarith

/-! ### Part 1B — Expanded `1/1024`-Margin Collar Tube (`whitneyModelBigCollar`) Containing `thinBox (1/4096)` -/

/-- Slightly expanded closed Whitney box with `1/1024` outer margin. -/
def whitneyModelBigBox : Set Euc4 :=
  {x : Euc4 | |x 0| ≤ 3 / 2 + 1 / 1024 ∧ |x 1| ≤ 3 + 1 / 1024 ∧
    x 2 ^ 2 + x 3 ^ 2 ≤ (1 + 1 / 1024) ^ 2}

/-- Slightly expanded closed outer Whitney collar (`1/1024` outer and inner margin):
contains BOTH `whitneyModelOuterCollar` AND the entire `thinBox (1/4096)` (hence
`thinSuperEllipsoidSphere4D m (1/4096)`!), while still avoiding `whitneyInnerCoreEuc4 '' closedBall 0 (31/32)`! -/
def whitneyModelBigCollar : Set Euc4 :=
  {x : Euc4 | x ∈ whitneyModelBigBox ∧ (127 / 1024 : ℝ) ^ 2 ≤ x 0 ^ 2 + (x 1 - 3 / 2) ^ 2}

lemma whitneyModelOuterCollar_subset_bigCollar :
    whitneyModelOuterCollar ⊆ whitneyModelBigCollar := by
  rintro x ⟨⟨hx0, hx1, hx23⟩, hrad⟩
  refine ⟨⟨by linarith, by linarith, by nlinarith⟩, by nlinarith⟩

/-- **Exact Thin-Box Containment**: the ENTIRE `thinBox (1/4096)` (and hence the full framed tube
of `thinSuperEllipsoidSphere4D m (1/4096)`) lies inside `whitneyModelBigCollar`! -/
lemma thinBox_1_4096_subset_bigCollar :
    {x : Euc4 | |x 0| < 1 / 4096 ∧ 13 / 8 - 1 / 4096 < x 1 ∧ x 1 < 3 + 1 / 4096 ∧
      x 2 ^ 2 + x 3 ^ 2 < (1 + 1 / 4096) ^ 2} ⊆ whitneyModelBigCollar := by
  rintro x ⟨hx0, hx1_lo, hx1_hi, hx23⟩
  refine ⟨⟨by linarith, ?_, by nlinarith⟩, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have h1 : (127 / 1024 : ℝ) ≤ x 1 - 3 / 2 := by linarith
    nlinarith [sq_nonneg (x 0)]

/-- Every inner disc core point with `‖u‖ ≤ 31/32` lies STRICTLY OUTSIDE `whitneyModelBigCollar`! -/
lemma whitneyInnerCoreEuc4_not_mem_bigCollar_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 31 / 32) :
    whitneyInnerCoreEuc4 u ∉ whitneyModelBigCollar := by
  intro ⟨_, hrad⟩
  simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hrad
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg u]

/-- Rectangle gauge for `whitneyModelBigBox` centered at `(0, 3/2)`. -/
def whitneyBigRecGauge (θ : BoundaryS1) : ℝ :=
  max (|θ.1 0| / (3 / 2 + 1 / 1024 : ℝ))
    (max (θ.1 1 / (3 / 2 + 1 / 1024 : ℝ)) (-(θ.1 1) / (9 / 2 + 1 / 1024 : ℝ)))

lemma continuous_whitneyBigRecGauge : Continuous whitneyBigRecGauge :=
  (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).abs.div_const _).max
    ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).div_const _).max
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).neg).div_const _))

private lemma max_div_of_pos' {a b c : ℝ} (hc : 0 < c) :
    max a b / c = max (a / c) (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hc.le)]

lemma whitneyBigRecGauge_compare (θ : BoundaryS1) :
    whitneyRecGauge θ / (1 + 1 / 1536) ≤ whitneyBigRecGauge θ ∧
    whitneyBigRecGauge θ ≤ whitneyRecGauge θ := by
  have h1 : |θ.1 0| / (3 / 2) / (1 + 1 / 1536) ≤ |θ.1 0| / (3 / 2 + 1 / 1024) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
  have h2 : |θ.1 0| / (3 / 2 + 1 / 1024) ≤ |θ.1 0| / (3 / 2) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
  have hinner_ge : max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) / (1 + 1 / 1536) ≤
      max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) := by
    by_cases h : 0 ≤ θ.1 1
    · have hm1 : max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) = θ.1 1 / (3 / 2) :=
        max_eq_left (by
          have ha : -(θ.1 1) / (9 / 2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
          have hb : (0 : ℝ) ≤ θ.1 1 / (3 / 2) := div_nonneg h (by norm_num)
          linarith)
      have hm2 : max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) =
          θ.1 1 / (3 / 2 + 1 / 1024) :=
        max_eq_left (by
          have ha : -(θ.1 1) / (9 / 2 + 1 / 1024 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
          have hb : (0 : ℝ) ≤ θ.1 1 / (3 / 2 + 1 / 1024) := div_nonneg h (by norm_num)
          linarith)
      rw [hm1, hm2, div_div, show (3 / 2 : ℝ) * (1 + 1 / 1536) = 3 / 2 + 1 / 1024 by norm_num]
    · push Not at h
      have hm1 : max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) = -(θ.1 1) / (9 / 2) :=
        max_eq_right (by
          have ha : θ.1 1 / (3 / 2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by norm_num)
          have hb : (0 : ℝ) ≤ -(θ.1 1) / (9 / 2) := div_nonneg (by linarith) (by norm_num)
          linarith)
      have hm2 : max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) =
          -(θ.1 1) / (9 / 2 + 1 / 1024) :=
        max_eq_right (by
          have ha : θ.1 1 / (3 / 2 + 1 / 1024 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg h.le (by norm_num)
          have hb : (0 : ℝ) ≤ -(θ.1 1) / (9 / 2 + 1 / 1024) := div_nonneg (by linarith) (by norm_num)
          linarith)
      rw [hm1, hm2, div_div]
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  have hinner_le : max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) ≤
      max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) := by
    by_cases h : 0 ≤ θ.1 1
    · have hm1 : max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) =
          θ.1 1 / (3 / 2 + 1 / 1024) :=
        max_eq_left (by
          have ha : -(θ.1 1) / (9 / 2 + 1 / 1024 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
          have hb : (0 : ℝ) ≤ θ.1 1 / (3 / 2 + 1 / 1024) := div_nonneg h (by norm_num)
          linarith)
      have hm2 : max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) = θ.1 1 / (3 / 2) :=
        max_eq_left (by
          have ha : -(θ.1 1) / (9 / 2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
          have hb : (0 : ℝ) ≤ θ.1 1 / (3 / 2) := div_nonneg h (by norm_num)
          linarith)
      rw [hm1, hm2]
      exact div_le_div_of_nonneg_left h (by norm_num) (by norm_num)
    · push Not at h
      have hm1 : max (θ.1 1 / (3 / 2 + 1 / 1024)) (-(θ.1 1) / (9 / 2 + 1 / 1024)) =
          -(θ.1 1) / (9 / 2 + 1 / 1024) :=
        max_eq_right (by
          have ha : θ.1 1 / (3 / 2 + 1 / 1024 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg h.le (by norm_num)
          have hb : (0 : ℝ) ≤ -(θ.1 1) / (9 / 2 + 1 / 1024) := div_nonneg (by linarith) (by norm_num)
          linarith)
      have hm2 : max (θ.1 1 / (3 / 2)) (-(θ.1 1) / (9 / 2)) = -(θ.1 1) / (9 / 2) :=
        max_eq_right (by
          have ha : θ.1 1 / (3 / 2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by norm_num)
          have hb : (0 : ℝ) ≤ -(θ.1 1) / (9 / 2) := div_nonneg (by linarith) (by norm_num)
          linarith)
      rw [hm1, hm2]
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  constructor
  · unfold whitneyRecGauge whitneyBigRecGauge
    rw [max_div_of_pos' (by norm_num : (0 : ℝ) < 1 + 1 / 1536)]
    exact max_le_max h1 hinner_ge
  · unfold whitneyRecGauge whitneyBigRecGauge
    exact max_le_max h2 hinner_le

lemma whitneyBigRecGauge_bounds (θ : BoundaryS1) :
    (1 / 10 : ℝ) ≤ whitneyBigRecGauge θ ∧ whitneyBigRecGauge θ ≤ 2 / 3 := by
  have h1 := whitneyRecGauge_bounds θ
  have hcmp := whitneyBigRecGauge_compare θ
  constructor
  · have hnum : (1 / 10 : ℝ) ≤ (1 / 9 : ℝ) / (1 + 1 / 1536) := by norm_num
    have hdiv : (1 / 9 : ℝ) / (1 + 1 / 1536) ≤ whitneyRecGauge θ / (1 + 1 / 1536) :=
      div_le_div_of_nonneg_right h1.1 (by norm_num)
    linarith [hcmp.1]
  · linarith [h1.2, hcmp.2]

/-- Outer ray radius for `whitneyModelBigBox`: `whitneyBigROut θ = 1 / whitneyBigRecGauge θ`. -/
def whitneyBigROut (θ : BoundaryS1) : ℝ := 1 / whitneyBigRecGauge θ

lemma continuous_whitneyBigROut : Continuous whitneyBigROut :=
  continuous_const.div continuous_whitneyBigRecGauge fun θ => by
    linarith [(whitneyBigRecGauge_bounds θ).1]

lemma whitneyBigROut_compare (θ : BoundaryS1) :
    whitneyROut θ ≤ whitneyBigROut θ ∧ whitneyBigROut θ ≤ (1 + 1 / 1536) * whitneyROut θ := by
  have hgb := whitneyBigRecGauge_bounds θ
  have hgo := whitneyRecGauge_bounds θ
  have hgpos : 0 < whitneyBigRecGauge θ := by linarith
  have hopos : 0 < whitneyRecGauge θ := by linarith
  have hcmp := whitneyBigRecGauge_compare θ
  unfold whitneyBigROut whitneyROut
  constructor
  · exact one_div_le_one_div_of_le hgpos hcmp.2
  · rw [mul_one_div, div_le_div_iff₀ hgpos hopos, one_mul]
    have hlo := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 1 / 1536)).mp hcmp.1
    linarith

lemma whitneyBigROut_bounds (θ : BoundaryS1) :
    (3 / 2 : ℝ) ≤ whitneyBigROut θ ∧ whitneyBigROut θ ≤ 10 := by
  have h1 := whitneyBigRecGauge_bounds θ
  have hpos : 0 < whitneyBigRecGauge θ := by linarith
  unfold whitneyBigROut
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- Piecewise-linear margin slowdown `ℝ → ℝ` equal to `id` on `[-1, 1]` and mapping
`(-1 - 1/64, 1 + 1/64)` homeomorphically onto `(-1 - 1/512, 1 + 1/512)`! -/
def slowMargin1D (t : ℝ) : ℝ :=
  if t < -1 then -1 + (t + 1) / 8
  else if t ≤ 1 then t
  else 1 + (t - 1) / 8

def slowMargin1DInv (s : ℝ) : ℝ :=
  if s < -1 then -1 + 8 * (s + 1)
  else if s ≤ 1 then s
  else 1 + 8 * (s - 1)

lemma continuous_slowMargin1D : Continuous slowMargin1D := by
  have h1 : ContinuousOn slowMargin1D (Iic (-1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => -1 + (t + 1) / 8) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1D
    by_cases h : t < -1
    · simp only [h, ↓reduceIte]
    · have hEq : t = -1 := le_antisymm ht (not_lt.mp h)
      subst hEq; norm_num
  have h2 : ContinuousOn slowMargin1D (Icc (-1 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => t) := continuous_id
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1D; simp only [not_lt.mpr ht.1, ht.2, ↓reduceIte]
  have h3 : ContinuousOn slowMargin1D (Ici (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => 1 + (t - 1) / 8) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1D
    by_cases h : t ≤ 1
    · have hEq : t = 1 := le_antisymm h ht
      subst hEq; norm_num
    · have hnl : ¬ t < -1 := by linarith
      simp only [hnl, h, ↓reduceIte]
  have h12 : ContinuousOn slowMargin1D (Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hall : (Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ici (1 : ℝ) = Set.univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases ha : t ≤ -1
    · exact Or.inl (Or.inl ha)
    · by_cases hb : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
      · exact Or.inr (by linarith)
  rw [← continuousOn_univ, ← hall]
  exact h12.union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici

lemma continuous_slowMargin1DInv : Continuous slowMargin1DInv := by
  have h1 : ContinuousOn slowMargin1DInv (Iic (-1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => -1 + 8 * (t + 1)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1DInv
    by_cases h : t < -1
    · simp only [h, ↓reduceIte]
    · have hEq : t = -1 := le_antisymm ht (not_lt.mp h)
      subst hEq; norm_num
  have h2 : ContinuousOn slowMargin1DInv (Icc (-1 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => t) := continuous_id
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1DInv; simp only [not_lt.mpr ht.1, ht.2, ↓reduceIte]
  have h3 : ContinuousOn slowMargin1DInv (Ici (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => 1 + 8 * (t - 1)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold slowMargin1DInv
    by_cases h : t ≤ 1
    · have hEq : t = 1 := le_antisymm h ht
      subst hEq; norm_num
    · have hnl : ¬ t < -1 := by linarith
      simp only [hnl, h, ↓reduceIte]
  have h12 : ContinuousOn slowMargin1DInv (Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) :=
    h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hall : (Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ici (1 : ℝ) = Set.univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases ha : t ≤ -1
    · exact Or.inl (Or.inl ha)
    · by_cases hb : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
      · exact Or.inr (by linarith)
  rw [← continuousOn_univ, ← hall]
  exact h12.union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici

lemma slowMargin1D_leftInv (t : ℝ) : slowMargin1DInv (slowMargin1D t) = t := by
  unfold slowMargin1D slowMargin1DInv
  split_ifs with h1 h2 h3 h4 h5 h6 <;> linarith

lemma slowMargin1D_rightInv (s : ℝ) : slowMargin1D (slowMargin1DInv s) = s := by
  unfold slowMargin1D slowMargin1DInv
  split_ifs with h1 h2 h3 h4 h5 h6 <;> linarith

lemma slowMargin1D_abs_le_one_iff (t : ℝ) : |slowMargin1D t| ≤ 1 ↔ |t| ≤ 1 := by
  unfold slowMargin1D
  split_ifs with h1 h2
  · rw [abs_le, abs_le]; constructor <;> intro h <;> linarith
  · rfl
  · rw [abs_le, abs_le]; constructor <;> intro h <;> linarith

lemma slowMargin1D_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : slowMargin1D t = t := by
  have h := abs_le.mp ht
  have hnl : ¬ t < -1 := by linarith
  unfold slowMargin1D; simp only [hnl, h.2, ↓reduceIte]

lemma slowMargin1D_lt_of_abs_lt {t : ℝ} (ht : |t| < 1 + 1 / 64) : |slowMargin1D t| < 1 + 1 / 512 := by
  have h := abs_lt.mp ht
  unfold slowMargin1D
  split_ifs with h1 h2 <;> rw [abs_lt] <;> constructor <;> linarith

lemma slowMargin1DInv_lt_of_abs_lt {s : ℝ} (hs : |s| < 1 + 1 / 512) : |slowMargin1DInv s| < 1 + 1 / 64 := by
  have h := abs_lt.mp hs
  unfold slowMargin1DInv
  split_ifs with h1 h2 <;> rw [abs_lt] <;> constructor <;> linarith

/-- Radial slowdown `Euc 2 → Euc 2` multiplying `closedBall 0 1` by `1 + 1/1024` and mapping
`ball 0 (1 + 1/64)` homeomorphically onto `ball 0 ((1 + 1/1024) * (1 + 1/512))`! -/
def slowRadial2D (w : Euc 2) : Euc 2 :=
  let ρ := ‖w‖
  if ρ ≤ 1 then (1 + 1 / 1024 : ℝ) • w
  else ((1 + 1 / 1024 : ℝ) * (1 + (ρ - 1) / 8) / ρ) • w

def slowRadial2DInv (z : Euc 2) : Euc 2 :=
  let R : ℝ := 1 + 1 / 1024
  let ρ := ‖z‖
  if ρ ≤ R then (1 / R) • z
  else ((1 + 8 * (ρ / R - 1)) / ρ) • z

lemma continuous_slowRadial2D : Continuous slowRadial2D := by
  let F₁ : Set (Euc 2) := {w | ‖w‖ ≤ 1}
  let F₂ : Set (Euc 2) := {w | 1 ≤ ‖w‖}
  have hcov : F₁ ∪ F₂ = Set.univ := by ext w; simp [F₁, F₂]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
  · have hc1 : Continuous (fun w : Euc 2 => (1 + 1 / 1024 : ℝ) • w) := by fun_prop
    exact hc1.continuousOn.congr fun w hw => by
      have hw' : ‖w‖ ≤ 1 := hw
      unfold slowRadial2D; simp only [hw', ↓reduceIte]
  · have hc2 : ContinuousOn (fun w : Euc 2 => ((1 + 1 / 1024 : ℝ) * (1 + (‖w‖ - 1) / 8) / ‖w‖) • w) F₂ :=
      (((continuous_const.mul (continuous_const.add ((continuous_norm.sub continuous_const).div_const 8))).continuousOn.div
        continuous_norm.continuousOn (fun w hw => by have h1 : (1 : ℝ) ≤ ‖w‖ := hw; linarith)).smul
        continuous_id.continuousOn)
    refine hc2.congr fun w hw => ?_
    unfold slowRadial2D
    by_cases h : ‖w‖ ≤ 1
    · have h1 : ‖w‖ = 1 := le_antisymm h hw
      simp only [h1]; norm_num
    · simp only [h, ↓reduceIte]

lemma continuous_slowRadial2DInv : Continuous slowRadial2DInv := by
  let R : ℝ := 1 + 1 / 1024
  let F₁ : Set (Euc 2) := {z | ‖z‖ ≤ R}
  let F₂ : Set (Euc 2) := {z | R ≤ ‖z‖}
  have hcov : F₁ ∪ F₂ = Set.univ := by ext z; simp [F₁, F₂]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
  · have hc1 : Continuous (fun z : Euc 2 => (1 / R) • z) := by fun_prop
    exact hc1.continuousOn.congr fun z hz => by
      have hz' : ‖z‖ ≤ R := hz
      unfold slowRadial2DInv; simp only [R, hz', ↓reduceIte]
  · have hc2 : ContinuousOn (fun z : Euc 2 => ((1 + 8 * (‖z‖ / R - 1)) / ‖z‖) • z) F₂ :=
      (((continuous_const.add (continuous_const.mul ((continuous_norm.div_const R).sub continuous_const))).continuousOn.div
        continuous_norm.continuousOn (fun z hz => by have h1 : R ≤ ‖z‖ := hz; dsimp [R] at h1; linarith)).smul
        continuous_id.continuousOn)
    refine hc2.congr fun z hz => ?_
    unfold slowRadial2DInv
    by_cases h : ‖z‖ ≤ R
    · have h1 : ‖z‖ = R := le_antisymm h hz
      simp only [R, h1]; norm_num
    · simp only [R, h, ↓reduceIte]

lemma norm_slowRadial2D (w : Euc 2) :
    ‖slowRadial2D w‖ = (1 + 1 / 1024 : ℝ) * slowMargin1D ‖w‖ := by
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have hnl : ¬ ‖w‖ < -1 := by linarith
  by_cases h : ‖w‖ ≤ 1
  · unfold slowRadial2D slowMargin1D
    simp only [h, hnl, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1024)]
  · unfold slowRadial2D slowMargin1D
    simp only [h, hnl, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hgt : 1 < ‖w‖ := not_le.mp h
    have hpos : 0 < (1 + 1 / 1024 : ℝ) * (1 + (‖w‖ - 1) / 8) / ‖w‖ := by positivity
    rw [abs_of_pos hpos, div_mul_cancel₀ _ (by linarith)]

lemma slowRadial2D_leftInv (w : Euc 2) : slowRadial2DInv (slowRadial2D w) = w := by
  have hnorm := norm_slowRadial2D w
  unfold slowRadial2DInv
  by_cases h : ‖w‖ ≤ 1
  · have hle : ‖slowRadial2D w‖ ≤ 1 + 1 / 1024 := by
      rw [hnorm, slowMargin1D_eq_self_of_abs_le_one (by rw [abs_of_nonneg (norm_nonneg w)]; exact h)]
      nlinarith
    simp only [hle, ↓reduceIte]
    unfold slowRadial2D; simp only [h, ↓reduceIte, smul_smul]; norm_num
  · have hgt : 1 < ‖w‖ := not_le.mp h
    have hnl : ¬ ‖w‖ < -1 := by linarith
    have hval : ‖slowRadial2D w‖ = (1 + 1 / 1024 : ℝ) * (1 + (‖w‖ - 1) / 8) := by
      rw [hnorm]; unfold slowMargin1D; simp only [hnl, h, ↓reduceIte]
    have hgtR : ¬ (‖slowRadial2D w‖ ≤ 1 + 1 / 1024) := by rw [hval]; nlinarith
    dsimp only
    rw [ite_eq_right hgtR, hval]
    unfold slowRadial2D; dsimp only; simp only [h, ↓reduceIte, smul_smul]
    have hc : (1 + 8 * ((1 + 1 / 1024 : ℝ) * (1 + (‖w‖ - 1) / 8) / (1 + 1 / 1024) - 1)) /
        ((1 + 1 / 1024) * (1 + (‖w‖ - 1) / 8)) *
        ((1 + 1 / 1024) * (1 + (‖w‖ - 1) / 8) / ‖w‖) = 1 := by
      have h1 : (1 + 1 / 1024 : ℝ) ≠ 0 := by norm_num
      have h2 : (1 + (‖w‖ - 1) / 8 : ℝ) ≠ 0 := by linarith
      have h3 : ‖w‖ ≠ 0 := by linarith
      field_simp [h1, h2, h3]; ring
    rw [hc, one_smul]

lemma slowRadial2D_rightInv (z : Euc 2) : slowRadial2D (slowRadial2DInv z) = z := by
  let R : ℝ := 1 + 1 / 1024
  have hR_pos : 0 < R := by dsimp [R]; norm_num
  by_cases h : ‖z‖ ≤ R
  · have hinv : slowRadial2DInv z = (1 / R) • z := by unfold slowRadial2DInv; dsimp only; simp only [R, h, ↓reduceIte]
    have hnorm : ‖slowRadial2DInv z‖ ≤ 1 := by
      rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hR_pos),
        one_div, inv_mul_le_iff₀ hR_pos, mul_one]; exact h
    unfold slowRadial2D; dsimp only
    rw [ite_eq_left hnorm, hinv, smul_smul]
    have : R * (1 / R) = 1 := mul_one_div_cancel hR_pos.ne'
    change (R * (1 / R)) • z = z; rw [this, one_smul]
  · have hgt : R < ‖z‖ := not_le.mp h
    have hz_pos : 0 < ‖z‖ := lt_trans hR_pos hgt
    have hinv : slowRadial2DInv z = ((1 + 8 * (‖z‖ / R - 1)) / ‖z‖) • z := by
      unfold slowRadial2DInv; dsimp only; simp only [R, h, ↓reduceIte]
    have hnum_gt : 1 < 1 + 8 * (‖z‖ / R - 1) := by
      have : 1 < ‖z‖ / R := (one_lt_div hR_pos).mpr hgt
      linarith
    have hnorm : ‖slowRadial2DInv z‖ = 1 + 8 * (‖z‖ / R - 1) := by
      rw [hinv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hz_pos),
        div_mul_cancel₀ _ hz_pos.ne']
    have hnle : ¬ ‖slowRadial2DInv z‖ ≤ 1 := not_le.mpr (hnorm ▸ hnum_gt)
    unfold slowRadial2D; dsimp only
    rw [ite_eq_right hnle, hnorm, hinv, smul_smul]
    have hc : (R * (1 + (1 + 8 * (‖z‖ / R - 1) - 1) / 8) / (1 + 8 * (‖z‖ / R - 1))) *
        ((1 + 8 * (‖z‖ / R - 1)) / ‖z‖) = 1 := by
      have h1 : (1 + 8 * (‖z‖ / R - 1)) ≠ 0 := by linarith
      field_simp [hR_pos.ne', hz_pos.ne', h1]; ring
    change ((R * (1 + (1 + 8 * (‖z‖ / R - 1) - 1) / 8) / (1 + 8 * (‖z‖ / R - 1))) *
        ((1 + 8 * (‖z‖ / R - 1)) / ‖z‖)) • z = z
    rw [hc, one_smul]

/-- Explicit expanded collar radius `r_big(θ, s)` sending `s = -1 ↦ 127/1024` and `s = 1 ↦ whitneyBigROut θ`. -/
def whitneyBigCollarRad (θ : BoundaryS1) (s : ℝ) : ℝ :=
  (127 / 1024 + whitneyBigROut θ) / 2 + slowMargin1D s * ((whitneyBigROut θ - 127 / 1024) / 2)

lemma whitneyBigCollarRad_pos {θ : BoundaryS1} {s : ℝ} (hs : |s| < 1 + 1 / 64) :
    0 < whitneyBigCollarRad θ s := by
  have hsm := (abs_lt.mp (slowMargin1D_lt_of_abs_lt hs)).1
  have hro := whitneyBigROut_bounds θ
  unfold whitneyBigCollarRad
  nlinarith

/-- Explicit expanded collar tube parametrization `S¹ × Euc 3 → Euc 4` mapping:
- `S¹ × Q3Closed 1` bijectively onto `whitneyModelBigCollar`,
- `S¹ × Q3Open (1 + 1/64)` as an `IsOpenEmbedding` STRICTLY INSIDE `whitneyModelOuterThickOpen`! -/
def whitneyBigCollarTubeParam (p : BoundaryS1 × Euc 3) : Euc4 :=
  let r := whitneyBigCollarRad p.1 (p.2 0)
  let w23 := slowRadial2D (WithLp.toLp 2 ![p.2 1, p.2 2])
  WithLp.toLp 2 ![r * p.1.1 0, 3 / 2 + r * p.1.1 1, w23 0, w23 1]

lemma continuous_whitneyBigCollarTubeParam : Continuous whitneyBigCollarTubeParam := by
  have hrad : Continuous (fun p : BoundaryS1 × Euc 3 => whitneyBigCollarRad p.1 (p.2 0)) := by
    unfold whitneyBigCollarRad
    exact ((continuous_const.add (continuous_whitneyBigROut.comp continuous_fst)).div_const 2).add
      ((continuous_slowMargin1D.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).mul
        (((continuous_whitneyBigROut.comp continuous_fst).sub continuous_const).div_const 2))
  have hw23 : Continuous (fun p : BoundaryS1 × Euc 3 => slowRadial2D (WithLp.toLp 2 ![p.2 1, p.2 2])) :=
    continuous_slowRadial2D.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hrad.mul ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))
  · exact continuous_const.add
      (hrad.mul ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)))
  · exact (PiLp.continuous_apply 2 _ 0).comp hw23
  · exact (PiLp.continuous_apply 2 _ 1).comp hw23

/-- Exact image of `S¹ × Q3Closed 1` under `whitneyBigCollarTubeParam` is `whitneyModelBigCollar`! -/
theorem whitneyBigCollarTubeParam_image_Q3Closed_one :
    whitneyBigCollarTubeParam '' (Set.univ ×ˢ Q3Closed 1) = whitneyModelBigCollar := by
  ext x; constructor
  · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
    have hy0 : |y 0| ≤ 1 := (le_max_left _ _).trans hy
    have hy12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hy
    have hy12_sq : y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy12 2
      rwa [Real.sq_sqrt (by positivity), one_pow] at this
    have hsm : slowMargin1D (y 0) = y 0 := slowMargin1D_eq_self_of_abs_le_one hy0
    have hrad_lo : (127 / 1024 : ℝ) ≤ whitneyBigCollarRad θ (y 0) := by
      unfold whitneyBigCollarRad; rw [hsm]
      have hro := (whitneyBigROut_bounds θ).1
      nlinarith [(abs_le.mp hy0).1]
    have hrad_hi : whitneyBigCollarRad θ (y 0) ≤ whitneyBigROut θ := by
      unfold whitneyBigCollarRad; rw [hsm]
      have hro := (whitneyBigROut_bounds θ).1
      nlinarith [(abs_le.mp hy0).2]
    have hgpos : 0 < whitneyBigRecGauge θ := by linarith [(whitneyBigRecGauge_bounds θ).1]
    have hrg : whitneyBigCollarRad θ (y 0) * whitneyBigRecGauge θ ≤ 1 := by
      calc whitneyBigCollarRad θ (y 0) * whitneyBigRecGauge θ
          ≤ whitneyBigROut θ * whitneyBigRecGauge θ := mul_le_mul_of_nonneg_right hrad_hi hgpos.le
        _ = 1 := by unfold whitneyBigROut; field_simp [hgpos.ne']
    have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hw_norm : ‖(WithLp.toLp 2 ![y 1, y 2] : Euc 2)‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hy12
    have hw23_sq : (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 0 ^ 2 +
        (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 1 ^ 2 ≤ (1 + 1 / 1024 : ℝ) ^ 2 := by
      have hn := norm_slowRadial2D (WithLp.toLp 2 ![y 1, y 2])
      rw [slowMargin1D_eq_self_of_abs_le_one (by rw [abs_of_nonneg (norm_nonneg _)]; exact hw_norm)] at hn
      have hsq : (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 0 ^ 2 +
          (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 1 ^ 2 =
          ‖slowRadial2D (WithLp.toLp 2 ![y 1, y 2])‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      rw [hsq, hn]; nlinarith [norm_nonneg (WithLp.toLp 2 ![y 1, y 2] : Euc 2)]
    refine ⟨⟨?_, ?_, hw23_sq⟩, ?_⟩
    · change |whitneyBigCollarRad θ (y 0) * θ.1 0| ≤ 3 / 2 + 1 / 1024
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have hle : |θ.1 0| ≤ whitneyBigRecGauge θ * (3 / 2 + 1 / 1024) :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2 + 1 / 1024)).mp (le_max_left _ _)
      nlinarith [hrg, hrad_lo]
    · change |3 / 2 + whitneyBigCollarRad θ (y 0) * θ.1 1| ≤ 3 + 1 / 1024
      rw [abs_le]
      have hle1 : θ.1 1 ≤ whitneyBigRecGauge θ * (3 / 2 + 1 / 1024) :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2 + 1 / 1024)).mp
          ((le_max_left _ _).trans (le_max_right _ _))
      have hle2 : -(θ.1 1) ≤ whitneyBigRecGauge θ * (9 / 2 + 1 / 1024) :=
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 2 + 1 / 1024)).mp
          ((le_max_right _ _).trans (le_max_right _ _))
      constructor <;> nlinarith [hrg, hrad_lo]
    · change (127 / 1024 : ℝ) ^ 2 ≤ (whitneyBigCollarRad θ (y 0) * θ.1 0) ^ 2 +
        (3 / 2 + whitneyBigCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2
      have hEq : (whitneyBigCollarRad θ (y 0) * θ.1 0) ^ 2 +
          (3 / 2 + whitneyBigCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2 =
          whitneyBigCollarRad θ (y 0) ^ 2 := by nlinarith [hsqθ]
      rw [hEq]; nlinarith
  · rintro ⟨⟨hx0, hx1, hx23⟩, hrad2⟩
    let r : ℝ := Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2)
    have hr_ge : (127 / 1024 : ℝ) ≤ r := by
      have h1 : Real.sqrt ((127 / 1024 : ℝ) ^ 2) ≤ r := Real.sqrt_le_sqrt hrad2
      rwa [Real.sqrt_sq (by norm_num)] at h1
    have hr_pos : 0 < r := by linarith
    have hr_sq : r ^ 2 = x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 := Real.sq_sqrt (by positivity)
    let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![x 0 / r, (x 1 - 3 / 2) / r], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (x 0 / r) ^ 2 + ((x 1 - 3 / 2) / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']; linarith [hr_sq]
      rw [h1, Real.sqrt_one]⟩
    have hr_le_out : r ≤ whitneyBigROut θ := by
      have hgpos : 0 < whitneyBigRecGauge θ := by linarith [(whitneyBigRecGauge_bounds θ).1]
      unfold whitneyBigROut
      rw [le_div_iff₀ hgpos]
      unfold whitneyBigRecGauge
      rw [mul_max_of_nonneg _ _ hr_pos.le, mul_max_of_nonneg _ _ hr_pos.le]
      refine max_le ?_ (max_le ?_ ?_)
      · change r * (|x 0 / r| / (3 / 2 + 1 / 1024)) ≤ 1
        rw [abs_div, abs_of_pos hr_pos]; field_simp [hr_pos.ne']; linarith
      · change r * (((x 1 - 3 / 2) / r) / (3 / 2 + 1 / 1024)) ≤ 1
        field_simp [hr_pos.ne']; linarith [(abs_le.mp hx1).2]
      · change r * (-((x 1 - 3 / 2) / r) / (9 / 2 + 1 / 1024)) ≤ 1
        field_simp [hr_pos.ne']; linarith [(abs_le.mp hx1).1]
    have hhalf_pos : 0 < (whitneyBigROut θ - 127 / 1024) / 2 := by linarith [(whitneyBigROut_bounds θ).1]
    let s : ℝ := (r - (127 / 1024 + whitneyBigROut θ) / 2) / ((whitneyBigROut θ - 127 / 1024) / 2)
    have hs_abs : |s| ≤ 1 := by
      rw [abs_le]; dsimp only [s]
      rw [le_div_iff₀ hhalf_pos, div_le_iff₀ hhalf_pos]
      constructor <;> linarith
    let z23 : Euc 2 := WithLp.toLp 2 ![x 2, x 3]
    let w23 : Euc 2 := slowRadial2DInv z23
    have hz_norm : ‖z23‖ ≤ 1 + 1 / 1024 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [z23, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := Real.sqrt_le_sqrt hx23
      rwa [Real.sqrt_sq (by norm_num)] at h1
    have hw_norm : ‖w23‖ ≤ 1 := by
      dsimp only [w23, slowRadial2DInv]; simp only [hz_norm, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / (1 + 1 / 1024))]
      nlinarith
    let y : Euc 3 := WithLp.toLp 2 ![s, w23 0, w23 1]
    have hy_mem : y ∈ Q3Closed 1 := by
      change max |s| (Real.sqrt (w23 0 ^ 2 + w23 1 ^ 2)) ≤ 1
      refine max_le hs_abs ?_
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hw_norm
    refine ⟨(θ, y), ⟨trivial, hy_mem⟩, ?_⟩
    have hrad_eq : whitneyBigCollarRad θ (y 0) = r := by
      change (127 / 1024 + whitneyBigROut θ) / 2 + slowMargin1D s * ((whitneyBigROut θ - 127 / 1024) / 2) = r
      rw [slowMargin1D_eq_self_of_abs_le_one hs_abs]
      dsimp only [s]; rw [div_mul_cancel₀ _ hhalf_pos.ne']; ring
    have hw_eq : slowRadial2D (WithLp.toLp 2 ![y 1, y 2]) = z23 := by
      have : (WithLp.toLp 2 ![y 1, y 2] : Euc 2) = w23 := by ext i; fin_cases i <;> rfl
      rw [this]; exact slowRadial2D_rightInv z23
    ext i; fin_cases i
    · change whitneyBigCollarRad θ (y 0) * (x 0 / r) = x 0
      rw [hrad_eq]; field_simp [hr_pos.ne']
    · change 3 / 2 + whitneyBigCollarRad θ (y 0) * ((x 1 - 3 / 2) / r) = x 1
      rw [hrad_eq]; field_simp [hr_pos.ne']; ring
    · change (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 0 = x 2
      rw [hw_eq]; rfl
    · change (slowRadial2D (WithLp.toLp 2 ![y 1, y 2])) 1 = x 3
      rw [hw_eq]; rfl

/-- **Exact Open Inclusion**: `whitneyBigCollarTubeParam '' (S¹ × Q3Open (1 + 1/64))` sits
STRICTLY INSIDE `whitneyModelOuterThickOpen`! -/
theorem whitneyBigCollarTubeParam_image_open_subset_outerThickOpen :
    whitneyBigCollarTubeParam '' (Set.univ ×ˢ Q3Open (1 + 1 / 64)) ⊆ whitneyModelOuterThickOpen := by
  rintro _ ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
  have hy0 : |y 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hy
  have hy12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) < 1 + 1 / 64 := lt_of_le_of_lt (le_max_right _ _) hy
  have hr_pos : 0 < whitneyBigCollarRad θ (y 0) := whitneyBigCollarRad_pos hy0
  have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hrad_val : Real.sqrt ((whitneyBigCollarRad θ (y 0) * θ.1 0) ^ 2 +
      (3 / 2 + whitneyBigCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2) = whitneyBigCollarRad θ (y 0) := by
    have h1 : (whitneyBigCollarRad θ (y 0) * θ.1 0) ^ 2 +
        (3 / 2 + whitneyBigCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2 = whitneyBigCollarRad θ (y 0) ^ 2 := by
      nlinarith [hsqθ]
    rw [h1, Real.sqrt_sq hr_pos.le]
  have hsm := abs_lt.mp (slowMargin1D_lt_of_abs_lt hy0)
  have hcmp := whitneyBigROut_compare θ
  have hro_lo := (whitneyROut_bounds θ).1
  refine mem_whitneyModelOuterThickOpen_of_polar ?_ ?_ ?_ ?_
  · simp only [whitneyBigCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrad_val]; exact hr_pos
  · simp only [whitneyBigCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.tail_cons, Matrix.head_cons]
    let w : Euc 2 := WithLp.toLp 2 ![y 1, y 2]
    have hw_lt : ‖w‖ < 1 + 1 / 64 := by
      simpa [w, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hy12
    have hsm_w : slowMargin1D ‖w‖ < 1 + 1 / 512 :=
      (abs_lt.mp (slowMargin1D_lt_of_abs_lt (by rw [abs_of_nonneg (norm_nonneg w)]; exact hw_lt))).2
    have hn := norm_slowRadial2D w
    have hsq : (slowRadial2D w) 0 ^ 2 + (slowRadial2D w) 1 ^ 2 = ‖slowRadial2D w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [hsq, hn]
    have hsm_nn : 0 ≤ slowMargin1D ‖w‖ := by
      unfold slowMargin1D; split_ifs with ha hb <;> linarith [norm_nonneg w]
    nlinarith
  · intro θ' h0 h1
    simp only [whitneyBigCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
    rw [hrad_val] at h0 h1 ⊢
    have hθ_eq : θ' = θ := by
      apply Subtype.ext; ext i; fin_cases i
      · change θ'.1 0 = θ.1 0; rw [h0]; field_simp [hr_pos.ne']
      · change θ'.1 1 = θ.1 1; rw [h1]; field_simp [hr_pos.ne']; ring
    rw [hθ_eq]
    unfold whitneyCollarRad whitneyBigCollarRad
    nlinarith [hsm.1, hcmp.1, hcmp.2, hro_lo]
  · intro θ' h0 h1
    simp only [whitneyBigCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
    rw [hrad_val] at h0 h1 ⊢
    have hθ_eq : θ' = θ := by
      apply Subtype.ext; ext i; fin_cases i
      · change θ'.1 0 = θ.1 0; rw [h0]; field_simp [hr_pos.ne']
      · change θ'.1 1 = θ.1 1; rw [h1]; field_simp [hr_pos.ne']; ring
    rw [hθ_eq]
    unfold whitneyCollarRad whitneyBigCollarRad
    nlinarith [hsm.2, hcmp.1, hcmp.2, hro_lo]

/-- `whitneyBigCollarTubeParam` restricted to `BoundaryS1 × Q3Open (1 + 1/64)` is an `IsOpenEmbedding`
into `Euc4` (via its explicit continuous inverse on the open set `whitneyBigCollarTubeParam '' ...`)! -/
theorem isOpenEmbedding_whitneyBigCollarTubeParam :
    Topology.IsOpenEmbedding (fun p : BoundaryS1 × Q3Open (1 + 1 / 64) =>
      whitneyBigCollarTubeParam (p.1, p.2.1)) := by
  let Ω₀ : Set Euc4 := {x : Euc4 | 0 < x 0 ^ 2 + (x 1 - 3 / 2) ^ 2}
  have hΩ₀_open : IsOpen Ω₀ :=
    isOpen_lt continuous_const (((PiLp.continuous_apply 2 _ 0).pow 2).add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2))
  let rFun : Euc4 → ℝ := fun x => Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2)
  have hrFun_cont : Continuous rFun :=
    (((PiLp.continuous_apply 2 _ 0).pow 2).add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2)).sqrt
  have hrFun_pos : ∀ x ∈ Ω₀, 0 < rFun x := fun x hx => Real.sqrt_pos.mpr hx
  let invMap : Ω₀ → BoundaryS1 × Euc 3 := fun x =>
    let r := rFun x.1
    let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![x.1 0 / r, (x.1 1 - 3 / 2) / r], by
      have hrp : 0 < r := hrFun_pos x.1 x.2
      have hrsq : r ^ 2 = x.1 0 ^ 2 + (x.1 1 - 3 / 2) ^ 2 := Real.sq_sqrt (le_of_lt x.2)
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (x.1 0 / r) ^ 2 + ((x.1 1 - 3 / 2) / r) ^ 2 = 1 := by
        field_simp [hrp.ne']; linarith [hrsq]
      rw [h1, Real.sqrt_one]⟩
    let s : ℝ := slowMargin1DInv ((r - (127 / 1024 + whitneyBigROut θ) / 2) /
      ((whitneyBigROut θ - 127 / 1024) / 2))
    let w23 : Euc 2 := slowRadial2DInv (WithLp.toLp 2 ![x.1 2, x.1 3])
    (θ, WithLp.toLp 2 ![s, w23 0, w23 1])
  have hinv_cont : Continuous invMap := by
    have hr_c : Continuous (fun x : Ω₀ => rFun x.1) := hrFun_cont.comp continuous_subtype_val
    have hr_ne : ∀ x : Ω₀, rFun x.1 ≠ 0 := fun x => (hrFun_pos x.1 x.2).ne'
    have hθ_c : Continuous (fun x : Ω₀ => (invMap x).1) := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).div hr_c hr_ne
      · exact (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).sub continuous_const).div hr_c hr_ne
    have hro_c : Continuous (fun x : Ω₀ => whitneyBigROut (invMap x).1) := continuous_whitneyBigROut.comp hθ_c
    have hden_ne : ∀ x : Ω₀, (whitneyBigROut (invMap x).1 - 127 / 1024) / 2 ≠ 0 := fun x => by
      linarith [(whitneyBigROut_bounds (invMap x).1).1]
    have hs_c : Continuous (fun x : Ω₀ =>
        slowMargin1DInv ((rFun x.1 - (127 / 1024 + whitneyBigROut (invMap x).1) / 2) /
          ((whitneyBigROut (invMap x).1 - 127 / 1024) / 2))) :=
      continuous_slowMargin1DInv.comp
        ((hr_c.sub ((continuous_const.add hro_c).div_const 2)).div
          ((hro_c.sub continuous_const).div_const 2) hden_ne)
    have hw_c : Continuous (fun x : Ω₀ => slowRadial2DInv (WithLp.toLp 2 ![x.1 2, x.1 3])) :=
      continuous_slowRadial2DInv.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
        · exact (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val))
    refine hθ_c.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact hs_c
    · exact (PiLp.continuous_apply 2 _ 0).comp hw_c
    · exact (PiLp.continuous_apply 2 _ 1).comp hw_c
  have hmem_Ω₀ : ∀ p : BoundaryS1 × Q3Open (1 + 1 / 64), whitneyBigCollarTubeParam (p.1, p.2.1) ∈ Ω₀ := by
    rintro ⟨θ, y⟩
    have hy0 : |y.1 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) y.2
    have hr_pos : 0 < whitneyBigCollarRad θ (y.1 0) := whitneyBigCollarRad_pos hy0
    have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    change 0 < (whitneyBigCollarRad θ (y.1 0) * θ.1 0) ^ 2 +
      (3 / 2 + whitneyBigCollarRad θ (y.1 0) * θ.1 1 - 3 / 2) ^ 2
    have : (whitneyBigCollarRad θ (y.1 0) * θ.1 0) ^ 2 +
        (3 / 2 + whitneyBigCollarRad θ (y.1 0) * θ.1 1 - 3 / 2) ^ 2 =
        whitneyBigCollarRad θ (y.1 0) ^ 2 := by nlinarith [hsqθ]
    rw [this]; positivity
  have hleft : ∀ p : BoundaryS1 × Q3Open (1 + 1 / 64),
      invMap ⟨whitneyBigCollarTubeParam (p.1, p.2.1), hmem_Ω₀ p⟩ = (p.1, p.2.1) := by
    rintro ⟨θ, y⟩
    have hy0 : |y.1 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) y.2
    have hr_pos : 0 < whitneyBigCollarRad θ (y.1 0) := whitneyBigCollarRad_pos hy0
    have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hr_eq : rFun (whitneyBigCollarTubeParam (θ, y.1)) = whitneyBigCollarRad θ (y.1 0) := by
      dsimp only [rFun, whitneyBigCollarTubeParam]
      have : (whitneyBigCollarRad θ (y.1 0) * θ.1 0) ^ 2 +
          (3 / 2 + whitneyBigCollarRad θ (y.1 0) * θ.1 1 - 3 / 2) ^ 2 =
          whitneyBigCollarRad θ (y.1 0) ^ 2 := by nlinarith [hsqθ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [this, Real.sqrt_sq hr_pos.le]
    have hθ_eq : (invMap ⟨whitneyBigCollarTubeParam (θ, y.1), hmem_Ω₀ (θ, y)⟩).1 = θ := by
      apply Subtype.ext; ext i; fin_cases i
      · change whitneyBigCollarRad θ (y.1 0) * θ.1 0 / rFun (whitneyBigCollarTubeParam (θ, y.1)) = θ.1 0
        rw [hr_eq]; field_simp [hr_pos.ne']
      · change (3 / 2 + whitneyBigCollarRad θ (y.1 0) * θ.1 1 - 3 / 2) / rFun (whitneyBigCollarTubeParam (θ, y.1)) = θ.1 1
        rw [hr_eq]; field_simp [hr_pos.ne']; ring
    refine Prod.ext hθ_eq ?_
    ext i; fin_cases i
    · change slowMargin1DInv ((rFun (whitneyBigCollarTubeParam (θ, y.1)) -
          (127 / 1024 + whitneyBigROut (invMap ⟨whitneyBigCollarTubeParam (θ, y.1), _⟩).1) / 2) /
          ((whitneyBigROut (invMap ⟨whitneyBigCollarTubeParam (θ, y.1), _⟩).1 - 127 / 1024) / 2)) = y.1 0
      rw [hθ_eq, hr_eq]
      unfold whitneyBigCollarRad
      have hden : (whitneyBigROut θ - 127 / 1024) / 2 ≠ 0 := by linarith [(whitneyBigROut_bounds θ).1]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hden, slowMargin1D_leftInv]
    · change (slowRadial2DInv (WithLp.toLp 2 ![(slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 0,
        (slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 1])) 0 = y.1 1
      have h2 : (WithLp.toLp 2 ![(slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 0,
          (slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 1] : Euc 2) =
          slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2]) := by ext j; fin_cases j <;> rfl
      rw [h2, slowRadial2D_leftInv]; rfl
    · change (slowRadial2DInv (WithLp.toLp 2 ![(slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 0,
        (slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 1])) 1 = y.1 2
      have h2 : (WithLp.toLp 2 ![(slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 0,
          (slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2])) 1] : Euc 2) =
          slowRadial2D (WithLp.toLp 2 ![y.1 1, y.1 2]) := by ext j; fin_cases j <;> rfl
      rw [h2, slowRadial2D_leftInv]; rfl
  have hright : ∀ x : Ω₀, (invMap x).2 ∈ Q3Open (1 + 1 / 64) →
      whitneyBigCollarTubeParam (invMap x) = x.1 := by
    intro x hx
    set r := rFun x.1
    have hrp : 0 < r := hrFun_pos x.1 x.2
    let θ := (invMap x).1
    have hden : (whitneyBigROut θ - 127 / 1024) / 2 ≠ 0 := by linarith [(whitneyBigROut_bounds θ).1]
    have hrad_eq : whitneyBigCollarRad θ ((invMap x).2 0) = r := by
      change (127 / 1024 + whitneyBigROut θ) / 2 +
        slowMargin1D (slowMargin1DInv ((r - (127 / 1024 + whitneyBigROut θ) / 2) /
          ((whitneyBigROut θ - 127 / 1024) / 2))) * ((whitneyBigROut θ - 127 / 1024) / 2) = r
      rw [slowMargin1D_rightInv, div_mul_cancel₀ _ hden]; ring
    have hw_eq : slowRadial2D (WithLp.toLp 2 ![(invMap x).2 1, (invMap x).2 2]) =
        WithLp.toLp 2 ![x.1 2, x.1 3] := by
      have : (WithLp.toLp 2 ![(invMap x).2 1, (invMap x).2 2] : Euc 2) =
          slowRadial2DInv (WithLp.toLp 2 ![x.1 2, x.1 3]) := by ext j; fin_cases j <;> rfl
      rw [this]; exact slowRadial2D_rightInv _
    ext i; fin_cases i
    · change whitneyBigCollarRad θ ((invMap x).2 0) * (x.1 0 / r) = x.1 0
      rw [hrad_eq]; field_simp [hrp.ne']
    · change 3 / 2 + whitneyBigCollarRad θ ((invMap x).2 0) * ((x.1 1 - 3 / 2) / r) = x.1 1
      rw [hrad_eq]; field_simp [hrp.ne']; ring
    · change (slowRadial2D (WithLp.toLp 2 ![(invMap x).2 1, (invMap x).2 2])) 0 = x.1 2
      rw [hw_eq]; rfl
    · change (slowRadial2D (WithLp.toLp 2 ![(invMap x).2 1, (invMap x).2 2])) 1 = x.1 3
      rw [hw_eq]; rfl
  let f : BoundaryS1 × Q3Open (1 + 1 / 64) → Euc4 := fun p => whitneyBigCollarTubeParam (p.1, p.2.1)
  have hf_cont : Continuous f :=
    continuous_whitneyBigCollarTubeParam.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hran : Set.range f = Subtype.val '' (invMap ⁻¹' (Set.univ ×ˢ Q3Open (1 + 1 / 64))) := by
    ext x; constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨f p, hmem_Ω₀ p⟩, ?_, rfl⟩
      change invMap ⟨f p, hmem_Ω₀ p⟩ ∈ Set.univ ×ˢ Q3Open (1 + 1 / 64)
      rw [hleft p]; exact ⟨trivial, p.2.2⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨((invMap x₀).1, ⟨(invMap x₀).2, hx₀.2⟩), ?_⟩
      exact hright x₀ hx₀.2
  have hopen_ran : IsOpen (Set.range f) := by
    rw [hran]
    exact hΩ₀_open.isOpenMap_subtype_val _
      ((isOpen_univ.prod (isOpen_Q3Open (1 + 1 / 64))).preimage hinv_cont)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont
    (fun p₁ p₂ hEq => by
      have h1 := hleft p₁
      have h2 := hleft p₂
      have hsub : (⟨f p₁, hmem_Ω₀ p₁⟩ : Ω₀) = ⟨f p₂, hmem_Ω₀ p₂⟩ := Subtype.ext hEq
      rw [hsub] at h1
      have h3 : (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1) := h1.symm.trans h2
      exact Prod.ext (congrArg (Prod.fst : BoundaryS1 × Euc 3 → BoundaryS1) h3)
        (Subtype.ext (congrArg (Prod.snd : BoundaryS1 × Euc 3 → Euc 3) h3))) ?_
  -- Open map via homeomorphism onto the open range `Set.range f`:
  intro U hU
  have hEqU : f '' U = Set.range f ∩ Subtype.val '' (invMap ⁻¹' ((fun p : BoundaryS1 × Q3Open (1 + 1 / 64) => (p.1, p.2.1)) '' U)) := by
    ext x; constructor
    · rintro ⟨p, hpU, rfl⟩
      refine ⟨⟨p, rfl⟩, ⟨f p, hmem_Ω₀ p⟩, ?_, rfl⟩
      rw [Set.mem_preimage, hleft p]; exact ⟨p, hpU, rfl⟩
    · rintro ⟨⟨p, rfl⟩, x₀, hx₀, hx_eq⟩
      have hx₀_eq : x₀ = ⟨f p, hmem_Ω₀ p⟩ := Subtype.ext hx_eq
      rw [hx₀_eq, Set.mem_preimage, hleft p] at hx₀
      rcases hx₀ with ⟨q, hqU, hqp⟩
      have hqp' : q = p := Prod.ext (congrArg (Prod.fst : BoundaryS1 × Euc 3 → BoundaryS1) hqp)
        (Subtype.ext (congrArg (Prod.snd : BoundaryS1 × Euc 3 → Euc 3) hqp))
      exact ⟨q, hqU, congrArg f hqp'⟩
  rw [hEqU]
  have hinc_oe : Topology.IsOpenEmbedding (fun p : BoundaryS1 × Q3Open (1 + 1 / 64) => (p.1, p.2.1)) :=
    Topology.IsOpenEmbedding.id.prodMap (isOpen_Q3Open (1 + 1 / 64)).isOpenEmbedding_subtypeVal
  exact hopen_ran.inter (hΩ₀_open.isOpenMap_subtype_val _ ((hinc_oe.isOpenMap U hU).preimage hinv_cont))

/-- Exact rectangle characterization of `whitneyModelBigCollar ∩ {x 1 = 2 - 2 x₀² ∧ x 3 = 0}`! -/
lemma whitneyModelBigCollar_inter_archSheet_iff (v : Euc 2) :
    archSheet4D v ∈ whitneyModelBigCollar ↔ |v 0| ≤ 3 / 2 + 1 / 1024 ∧ |v 1| ≤ 1 + 1 / 1024 := by
  constructor
  · rintro ⟨⟨hx0, _, hx23⟩, _⟩
    simp only [archSheet4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hx0 hx23
    refine ⟨hx0, ?_⟩
    rw [← sq_abs] at hx23
    nlinarith [abs_nonneg (v 1)]
  · rintro ⟨hv0, hv1⟩
    have hv0_sq : v 0 ^ 2 ≤ (3 / 2 + 1 / 1024 : ℝ) ^ 2 := by
      have h := abs_le.mp hv0; nlinarith
    have hv1_sq : v 1 ^ 2 ≤ (1 + 1 / 1024 : ℝ) ^ 2 := by
      have h := abs_le.mp hv1; nlinarith
    refine ⟨⟨hv0, ?_, ?_⟩, ?_⟩
    · change |2 - 2 * v 0 ^ 2| ≤ 3 + 1 / 1024
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0)]
    · simpa [archSheet4D] using hv1_sq
    · change (127 / 1024 : ℝ) ^ 2 ≤ v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2
      have hsq : (2 * v 0 ^ 2 - 1 / 4) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith

/-- Exact rectangle characterization of `whitneyModelBigCollar ∩ {x 1 = 1 ∧ x 2 = 0}`! -/
lemma whitneyModelBigCollar_inter_flatSheetB_iff (v : Euc 2) :
    flatSheetB4D v ∈ whitneyModelBigCollar ↔ |v 0| ≤ 3 / 2 + 1 / 1024 ∧ |v 1| ≤ 1 + 1 / 1024 := by
  constructor
  · rintro ⟨⟨hx0, _, hx23⟩, _⟩
    simp only [flatSheetB4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hx0 hx23
    refine ⟨hx0, ?_⟩
    rw [← sq_abs] at hx23
    nlinarith [abs_nonneg (v 1)]
  · rintro ⟨hv0, hv1⟩
    have hv1_sq : v 1 ^ 2 ≤ (1 + 1 / 1024 : ℝ) ^ 2 := by
      have h := abs_le.mp hv1; nlinarith
    refine ⟨⟨hv0, by change |(1 : ℝ)| ≤ 3 + 1 / 1024; norm_num, by simpa [flatSheetB4D] using hv1_sq⟩, ?_⟩
    change (127 / 1024 : ℝ) ^ 2 ≤ v 0 ^ 2 + (1 - 3 / 2) ^ 2
    nlinarith [sq_nonneg (v 0)]

/-- Exact rectangle characterization of `whitneyModelOuterCollar ∩ {x 1 = 2 - 2 x₀² ∧ x 3 = 0}`! -/
lemma whitneyModelOuterCollar_inter_archSheet_iff (v : Euc 2) :
    archSheet4D v ∈ whitneyModelOuterCollar ↔ |v 0| ≤ 3 / 2 ∧ |v 1| ≤ 1 := by
  constructor
  · rintro ⟨⟨hx0, _, hx23⟩, _⟩
    simp only [archSheet4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hx0 hx23
    refine ⟨hx0, ?_⟩
    rw [← sq_abs] at hx23
    nlinarith [abs_nonneg (v 1)]
  · rintro ⟨hv0, hv1⟩
    have hv0_sq : v 0 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      have h := abs_le.mp hv0; nlinarith
    have hv1_sq : v 1 ^ 2 ≤ 1 := by
      have h := abs_le.mp hv1; nlinarith
    refine ⟨⟨hv0, ?_, by simpa [archSheet4D] using hv1_sq⟩, ?_⟩
    · change |2 - 2 * v 0 ^ 2| ≤ 3
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v 0)]
    · change (1 / 8 : ℝ) ^ 2 ≤ v 0 ^ 2 + (2 - 2 * v 0 ^ 2 - 3 / 2) ^ 2
      have hsq : (2 * v 0 ^ 2 - 1 / 4) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith

/-- Exact rectangle characterization of `whitneyModelOuterCollar ∩ {x 1 = 1 ∧ x 2 = 0}`! -/
lemma whitneyModelOuterCollar_inter_flatSheetB_iff (v : Euc 2) :
    flatSheetB4D v ∈ whitneyModelOuterCollar ↔ |v 0| ≤ 3 / 2 ∧ |v 1| ≤ 1 := by
  constructor
  · rintro ⟨⟨hx0, _, hx23⟩, _⟩
    simp only [flatSheetB4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hx0 hx23
    refine ⟨hx0, ?_⟩
    rw [← sq_abs] at hx23
    nlinarith [abs_nonneg (v 1)]
  · rintro ⟨hv0, hv1⟩
    have hv1_sq : v 1 ^ 2 ≤ 1 := by
      have h := abs_le.mp hv1; nlinarith
    refine ⟨⟨hv0, by change |(1 : ℝ)| ≤ 3; norm_num, by simpa [flatSheetB4D] using hv1_sq⟩, ?_⟩
    change (1 / 8 : ℝ) ^ 2 ≤ v 0 ^ 2 + (1 - 3 / 2) ^ 2
    nlinarith [sq_nonneg (v 0)]

/-! ### Part 1C — Nullhomotopic Upgrade of `AnnularCInfFramedSphere` & `AnnularSphereCollarDualSystem` -/

lemma contDiff_sphereLocalParam4D' (s₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D s₀) := by
  unfold sphereLocalParam4D; split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp ?_
    have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

/-- **Unconditional Upgrade of ANY Nullhomotopic `AnnularCInfFramedSphere` to a Genuine
`CInfFramedSphere` (`toCInfFramedSphere_of_nullhomotopic`)**:
Given an annular `C^∞` framed 2-sphere `S : AnnularCInfFramedSphere M K` whose core extends
continuously to `H : C(Metric.closedBall (0 : Euc 3) 1, M)`, smooths `H` relative to the outer
collar `{3/4 ≤ ‖x‖}` via `exists_rel_smooth_approx_manifold (k := 3) (n := 4)` and damps the
normal fiber smoothly to `0` on `{‖x‖ ≤ 13/16}`, producing a **GENUINE `CInfFramedSphere M K`**
(`extMap` globally `ContMDiff ∞` on ALL of `Euc 3 × Euc 2`, including at `0 ∈ Euc 3`) with the
**EXACT SAME** `framing`, `core`, `sphereLocalCoreMap4D`, and `sphereLocalFramedMap4D`! -/
theorem AnnularCInfFramedSphere.toCInfFramedSphere_of_nullhomotopic
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (S : AnnularCInfFramedSphere M K)
    (H : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hH_bdy : ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = S.core w) :
    ∃ g : CInfFramedSphere M K,
      g.framing = S.framing ∧
      (∀ (s₀ : SphereS2) (u : Euc 2) (v : Euc 2),
        g.extMap (sphereLocalParam4D s₀ u, v) = S.extMap (sphereLocalParam4D s₀ u, v)) := by
  let f₀ : Euc 3 → M := fun x =>
    if h : ‖x‖ ≤ 1 / 2 then
      H ⟨(2 : ℝ) • x, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
    else S.extMap (‖x‖⁻¹ • x, 0)
  have hf₀_cont : Continuous f₀ := by
    let F₁ : Set (Euc 3) := {x | ‖x‖ ≤ 1 / 2}
    let F₂ : Set (Euc 3) := {x | 1 / 2 ≤ ‖x‖}
    have hcov : F₁ ∪ F₂ = Set.univ := by ext x; simp only [F₁, F₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₁.domRestrict f₀ = fun x : F₁ =>
          H ⟨(2 : ℝ) • x.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            have : ‖x.1‖ ≤ 1 / 2 := x.2; linarith⟩ := by
        funext x; exact dite_eq_left x.2
      rw [hEq]
      exact H.continuous.comp ((continuous_subtype_val.const_smul (2 : ℝ)).subtype_mk _)
    · have hne : ∀ x ∈ F₂, x ≠ (0 : Euc 3) := fun x hx h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖x‖ := hx; rw [h0, norm_zero] at h1; linarith
      have hc2 : ContinuousOn (fun x : Euc 3 => S.extMap (‖x‖⁻¹ • x, 0)) F₂ := by
        refine S.contMDiffOn_extMap.continuousOn.comp
          (((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (hne x hx)).smul
            continuous_id.continuousOn).prodMk continuousOn_const) ?_
        intro x hx
        refine ⟨?_, trivial⟩
        intro h0
        have hn := congrArg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (hne x hx)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x hx)), norm_zero] at hn
        exact one_ne_zero hn
      refine hc2.congr fun x hx => ?_
      dsimp only [f₀]
      by_cases h : ‖x‖ ≤ 1 / 2
      · rw [dite_eq_left h]
        have hhalf : ‖x‖ = 1 / 2 := le_antisymm h hx
        have h2x_eq : (2 : ℝ) • x = ‖x‖⁻¹ • x := by rw [hhalf]; norm_num
        let w : SphereS2 := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr (hne x hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x hx))]⟩
        have hsub : (⟨(2 : ℝ) • x, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩ :
            Metric.closedBall (0 : Euc 3) 1) =
            ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ :=
          Subtype.ext h2x_eq
        rw [hsub, hH_bdy w]
        exact (S.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩).symm
      · rw [dite_eq_right h]
  let V₀ : Set (Euc 3) := {x | 1 / 2 < ‖x‖}
  have hV₀_open : IsOpen V₀ := isOpen_lt continuous_const continuous_norm
  let A_out : Set (Euc 3) := {x | 3 / 4 ≤ ‖x‖}
  have hA_cl : IsClosed A_out := isClosed_le continuous_const continuous_norm
  have hA_sub : A_out ⊆ V₀ := fun x hx => lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) hx
  have hf₀_V₀ : ContMDiffOn (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ f₀ V₀ := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 => by have : (1 / 2 : ℝ) < ‖x‖ := hx; rw [h0, norm_zero] at this; linarith
    have hev : f₀ =ᶠ[𝓝 x] fun y : Euc 3 => S.extMap (‖y‖⁻¹ • y, 0) := by
      filter_upwards [hV₀_open.mem_nhds hx] with y hy
      exact dite_eq_right (not_le.mpr hy)
    have hunit_sm : ContDiffAt ℝ ∞ (fun y : Euc 3 => (‖y‖⁻¹ • y, (0 : Euc 2))) x :=
      ((contDiffAt_id.norm ℝ hx_ne).inv (norm_ne_zero_iff.mpr hx_ne) |>.smul contDiffAt_id).prodMk contDiffAt_const
    have hunit_ne : ‖x‖⁻¹ • x ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), norm_zero] at hn; exact one_ne_zero hn
    have hmd_at : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (fun y : Euc 3 => S.extMap (‖y‖⁻¹ • y, 0)) x :=
      (S.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds
        (show (‖x‖⁻¹ • x, (0 : Euc 2)) ∈ annularSphereDomain from ⟨hunit_ne, trivial⟩))).comp x hunit_sm.contMDiffAt
    exact (hmd_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨g₀, V, hV_open, hCB_V, hV₀_V, _, hg₀_V, hg₀_fix, _, _⟩ :=
    exists_rel_smooth_approx_manifold (k := 3) (n := 4) hf₀_cont (isCompact_closedBall (0 : Euc 3) 1)
      isOpen_univ (subset_univ _) hA_cl hV₀_open hA_sub hf₀_V₀ zero_lt_one
  have hV_univ : V = Set.univ := by
    ext x; simp only [mem_univ, iff_true]
    by_cases h : ‖x‖ ≤ 1
    · exact hCB_V (mem_closedBall_zero_iff.mpr h)
    · exact hV₀_V (by change (1 / 2 : ℝ) < ‖x‖; linarith)
  have hg₀_sm : ContMDiff (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ g₀ := by
    rw [← contMDiffOn_univ, ← hV_univ]; exact hg₀_V
  have hg₀_out : ∀ x : Euc 3, 3 / 4 ≤ ‖x‖ → g₀ x = S.extMap (‖x‖⁻¹ • x, 0) := fun x hx => by
    rw [hg₀_fix x hx]; exact dite_eq_right (by linarith)
  let bBump : ContDiffBump (0 : ℝ) := ⟨13 / 16, 15 / 16, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := fun r => 1 - bBump r
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_const.sub bBump.contDiff
  have hχ_zero : ∀ r : ℝ, 0 ≤ r → r ≤ 13 / 16 → χ r = 0 := fun r hr0 hr1 => by
    dsimp only [χ]
    have hb1 : bBump r = 1 := bBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr0]; exact hr1)
    rw [hb1, sub_self]
  have hχ_one : ∀ r : ℝ, 15 / 16 ≤ r → χ r = 1 := fun r hr => by
    dsimp only [χ]
    have hb0 : bBump r = 0 := bBump.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact hr)
    rw [hb0, sub_zero]
  let extM : Euc 3 × Euc 2 → M := fun p =>
    if 3 / 4 < ‖p.1‖ then S.extMap (‖p.1‖⁻¹ • p.1, χ ‖p.1‖ • p.2) else g₀ p.1
  have hextM_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM := by
    intro p
    by_cases h : 3 / 4 < ‖p.1‖
    · have hopen : IsOpen {q : Euc 3 × Euc 2 | 3 / 4 < ‖q.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      have hev : extM =ᶠ[𝓝 p] fun q => S.extMap (‖q.1‖⁻¹ • q.1, χ ‖q.1‖ • q.2) := by
        filter_upwards [hopen.mem_nhds h] with q hq
        exact ite_eq_left hq
      have hp_ne : p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have harg_sm : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (‖q.1‖⁻¹ • q.1, χ ‖q.1‖ • q.2)) p := by
        have hn : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖) p :=
          (contDiffAt_id.norm ℝ hp_ne).comp p contDiffAt_fst
        exact ((hn.inv (norm_ne_zero_iff.mpr hp_ne)).smul contDiffAt_fst).prodMk
          ((hχ_sm.contDiffAt.comp p hn).smul contDiffAt_snd)
      have hunit_ne : ‖p.1‖⁻¹ • p.1 ≠ 0 := by
        intro h0; have hn := congrArg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hp_ne),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne), norm_zero] at hn; exact one_ne_zero hn
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q : Euc 3 × Euc 2 => S.extMap (‖q.1‖⁻¹ • q.1, χ ‖q.1‖ • q.2)) p :=
        (S.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds
          (show (‖p.1‖⁻¹ • p.1, χ ‖p.1‖ • p.2) ∈ annularSphereDomain from ⟨hunit_ne, trivial⟩))).comp p harg_sm.contMDiffAt
      exact hmd.congr_of_eventuallyEq hev
    · push Not at h
      have hlt : ‖p.1‖ < 13 / 16 := by linarith
      have hopen : IsOpen {q : Euc 3 × Euc 2 | ‖q.1‖ < 13 / 16} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have hev : extM =ᶠ[𝓝 p] fun q => g₀ q.1 := by
        filter_upwards [hopen.mem_nhds hlt] with q hq
        dsimp only [extM]
        by_cases hq' : 3 / 4 < ‖q.1‖
        · rw [ite_eq_left hq', hχ_zero ‖q.1‖ (norm_nonneg _) (le_of_lt hq), zero_smul,
            hg₀_out q.1 (le_of_lt hq')]
        · rw [ite_eq_right hq']
      exact (hg₀_sm.contMDiffAt.comp p contDiffAt_fst.contMDiffAt).congr_of_eventuallyEq hev
  have hextM_unit : ∀ (x : Euc 3) (v : Euc 2), ‖x‖ = 1 → extM (x, v) = S.extMap (x, v) := fun x v hx => by
    dsimp only [extM]
    rw [ite_eq_left (by linarith : (3 / 4 : ℝ) < ‖x‖), hx, inv_one, one_smul, hχ_one 1 (by norm_num), one_smul]
  refine ⟨{ toFramedImmersedSphere := S.toFramedImmersedSphere
            extMap := extM
            contMDiff_extMap := hextM_sm
            extMap_eq := fun x v => by
              rw [hextM_unit x.1 v.1 (mem_sphere_zero_iff_norm.mp x.2)]
              exact S.extMap_eq x v }, rfl, fun s₀ u v => ?_⟩
  exact hextM_unit (sphereLocalParam4D s₀ u) v (mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere s₀ u))

private lemma continuous_euc4ToEuc2Prod_b5d : Continuous euc4ToEuc2Prod := by
  have h1 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have h2 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  exact h1.prodMk h2

private lemma four_step_proximity_lt_delta_b5d {δ : ControlRadius}
    {x₀ x₁ x₂ x₃ x₄ : HalfLine}
    (h01 : dist x₀ x₁ < chainControlRadius δ 4 (by omega) x₀)
    (h12 : dist x₁ x₂ < chainControlRadius δ 4 (by omega) x₁)
    (h23 : dist x₂ x₃ < chainControlRadius δ 4 (by omega) x₂)
    (h34 : dist x₃ x₄ < chainControlRadius δ 4 (by omega) x₃) :
    dist x₀ x₄ < δ x₀ := by
  let δ₄ : ControlRadius := chainControlRadius δ 4 (by omega)
  have hlip : ∀ a b : HalfLine, |δ₄ a - δ₄ b| ≤ (1 / 16 : ℝ) * dist a b := fun a b => by
    have h := chainControlRadius_lipschitz δ (N := 4) (by omega) a b; norm_num at h; exact h
  have hδ₄_le : δ₄ x₀ ≤ δ x₀ / 16 := by
    have h := chainControlRadius_le δ (N := 4) (by omega) x₀; norm_num at h; exact h
  have hδ₀_pos : 0 < δ₄ x₀ := δ₄.pos x₀
  have h1 : δ₄ x₁ < (17 / 16 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₁ x₀)).2; rw [dist_comm x₁ x₀] at hl; linarith
  have hd02 : dist x₀ x₂ < (33 / 16 : ℝ) * δ₄ x₀ := by
    have ht := dist_triangle x₀ x₁ x₂; linarith
  have h2 : δ₄ x₂ < (289 / 256 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₂ x₀)).2; rw [dist_comm x₂ x₀] at hl; linarith
  have hd03 : dist x₀ x₃ < (817 / 256 : ℝ) * δ₄ x₀ := by
    have ht := dist_triangle x₀ x₂ x₃; linarith
  have h3 : δ₄ x₃ < (4913 / 4096 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₃ x₀)).2; rw [dist_comm x₃ x₀] at hl; linarith
  have hd04 : dist x₀ x₄ ≤ dist x₀ x₃ + dist x₃ x₄ := dist_triangle x₀ x₃ x₄
  linarith

/-- Meridional null-homotopy using ANY continuous dual 2-sphere core `g_core : C(SphereS2, M)`
(works unconditionally for non-nullhomotopic dual 2-spheres!). -/
theorem pi1_negligible_meridian_of_core_dual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_c : ControlRadius} {Obs A_set B_set : Set M}
    (g_core : C(SphereS2, M))
    (x₀ : SphereS2) {p : M}
    (T : SmoothTransverseChart r δ_c ∅ A_set B_set p)
    (hchart_excl : Obs ∩ (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (hunique : ∀ x : SphereS2, g_core x ∈ Obs → x = x₀)
    {R : ℝ} (hR : 0 < R) (a : Euc 2) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (har₀ : ‖a‖ ^ 2 + r₀ ^ 2 ≤ 1)
    (hmeridian : ∀ z : BoundaryS1,
      g_core (puncturedSphereCap x₀ hR (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 (a, r₀ • (z : Euc 2))))
    (γ : C(BoundaryS1, M))
    (hγ_in : ∀ z : BoundaryS1,
      γ z ∈ T.chart.scaledEmbed '' {x : Euc4 | x ∈ Metric.closedBall (0 : Euc4) 1 ∧ x ∉ DiffTop.PlaneA}) :
    ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ z) ∧
      Set.range H ⊆ T.chart.imgBall ∪ Set.range g_core ∧
      Disjoint (Set.range H) Obs := by
  have h1le : 1 * T.chart.scale ≤ T.chart.radius := by linarith [T.scale_four, T.chart.scale_pos]
  let fEmb : Metric.closedBall (0 : Euc4) 1 → (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    fun x => ⟨T.chart.scaledEmbed x.1, ⟨x.1, x.2, rfl⟩⟩
  have hfEmb_isEmb : Topology.IsEmbedding fEmb := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]; exact T.chart.scaledEmbed_isEmbedding h1le
  have hfEmb_surj : Function.Surjective fEmb := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eChart : Metric.closedBall (0 : Euc4) 1 ≃ₜ (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    hfEmb_isEmb.toHomeomorphOfSurjective hfEmb_surj
  have hγ_ball : ∀ z : BoundaryS1, γ z ∈ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 := fun z => by
    rcases hγ_in z with ⟨x, hx, hxz⟩; exact ⟨x, hx.1, hxz⟩
  let γChart : C(BoundaryS1, Euc4) :=
    ⟨fun z => (eChart.symm ⟨γ z, hγ_ball z⟩).1,
      continuous_subtype_val.comp (eChart.symm.continuous.comp (γ.continuous.subtype_mk hγ_ball))⟩
  have hγChart_ball : ∀ z : BoundaryS1, γChart z ∈ Metric.closedBall (0 : Euc4) 1 := fun z =>
    (eChart.symm ⟨γ z, hγ_ball z⟩).2
  have hγChart_eq : ∀ z : BoundaryS1, T.chart.scaledEmbed (γChart z) = γ z := fun z =>
    congrArg Subtype.val (eChart.apply_symm_apply ⟨γ z, hγ_ball z⟩)
  have hγChart_notA : ∀ z : BoundaryS1, γChart z ∉ DiffTop.PlaneA := fun z hA => by
    rcases hγ_in z with ⟨x, ⟨hxB, hxnotA⟩, hxz⟩
    exact hxnotA ((T.chart.scaledEmbed_injOn h1le (hγChart_ball z) hxB ((hγChart_eq z).trans hxz.symm)) ▸ hA)
  have hv_ne : ∀ z : BoundaryS1, (euc4ToEuc2Prod (γChart z)).2 ≠ 0 := fun z h0 =>
    hγChart_notA z ⟨congrArg (fun v : Euc 2 => v 0) h0, congrArg (fun v : Euc 2 => v 1) h0⟩
  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z => ⟨‖(euc4ToEuc2Prod (γChart z)).2‖⁻¹ • (euc4ToEuc2Prod (γChart z)).2, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr (hv_ne z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne z))]⟩,
      by
        have hv_cont : Continuous (fun z : BoundaryS1 => (euc4ToEuc2Prod (γChart z)).2) :=
          continuous_snd.comp (continuous_euc4ToEuc2Prod_b5d.comp γChart.continuous)
        exact ((hv_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hv_ne z)).smul hv_cont).subtype_mk _⟩
  let A_in : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖}
  have hA_in_cl : IsClosed A_in := isClosed_le continuous_subtype_val.norm continuous_const
  have hA_out_cl : IsClosed A_out := isClosed_le continuous_const continuous_subtype_val.norm
  have hcov : A_in ∪ A_out = Set.univ := by
    ext x; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let uDir : ClosedD2 → BoundaryS1 := fun x =>
    ⟨if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2), by
      by_cases h : (x : Euc 2) = 0
      · simp [dite_eq_left h]
      · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let doubleIn : ClosedD2 → ClosedD2 := fun x =>
    ⟨if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0, by
      by_cases h : ‖(x : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H_in : ClosedD2 → M := fun x => g_core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x)))
  let homotPt : ClosedD2 → Euc4 := fun x =>
    let t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    (1 - t) • γChart (uDir x) + t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))
  let H_out : ClosedD2 → M := fun x => T.chart.scaledEmbed (homotPt x)
  let Hfun : ClosedD2 → M := fun x => if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x
  have hhomot_ball : ∀ x ∈ A_out, homotPt x ∈ Metric.closedBall (0 : Euc4) 1 := fun x hx => by
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have hnorm1 : ‖γChart (uDir x)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hγChart_ball (uDir x))
    have hnorm2 : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ≤ 1 := by
      have hsq : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ^ 2 ≤ 1 := by
        have hsum : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ^ 2 =
            ‖a‖ ^ 2 + ‖r₀ • (φ (uDir x) : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, norm_eq_one_of_boundaryS1, mul_one]; exact har₀
      nlinarith [norm_nonneg (euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2)))]
    rw [mem_closedBall_zero_iff]
    calc ‖homotPt x‖
        ≤ ‖(1 - t) • γChart (uDir x)‖ + ‖t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ := norm_add_le _ _
      _ = (1 - t) * ‖γChart (uDir x)‖ + t * ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith [sub_nonneg.mpr ht1]
      _ = 1 := by ring
  have hhomot_notA : ∀ x ∈ A_out, homotPt x ∉ DiffTop.PlaneA := fun x hx hA => by
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    set v₀ : Euc 2 := (euc4ToEuc2Prod (γChart (uDir x))).2
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (hv_ne (uDir x))
    have hproj2 : (euc4ToEuc2Prod (homotPt x)).2 = 0 := by ext i; fin_cases i; exact hA.1; exact hA.2
    have hcoef_pos : 0 < (1 - t) * ‖v₀‖ + t * r₀ := by
      by_cases ht_eq : t = 0
      · rw [ht_eq]; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hv₀_pos.le]
    have hEq2 : (euc4ToEuc2Prod (homotPt x)).2 = ((1 - t) * ‖v₀‖ + t * r₀) • (φ (uDir x) : Euc 2) := by
      ext i
      have hv₀_eq : v₀ = ‖v₀‖ • (φ (uDir x) : Euc 2) := by
        change v₀ = ‖v₀‖ • (‖v₀‖⁻¹ • v₀); rw [smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
      fin_cases i
      · change (1 - t) * (γChart (uDir x)) 2 + t * (r₀ * (φ (uDir x) : Euc 2) 0) =
          ((1 - t) * ‖v₀‖ + t * r₀) * (φ (uDir x) : Euc 2) 0
        have hv2 : (γChart (uDir x)) 2 = ‖v₀‖ * (φ (uDir x) : Euc 2) 0 := congrArg (fun u : Euc 2 => u 0) hv₀_eq
        rw [hv2]; ring
      · change (1 - t) * (γChart (uDir x)) 3 + t * (r₀ * (φ (uDir x) : Euc 2) 1) =
          ((1 - t) * ‖v₀‖ + t * r₀) * (φ (uDir x) : Euc 2) 1
        have hv3 : (γChart (uDir x)) 3 = ‖v₀‖ * (φ (uDir x) : Euc 2) 1 := congrArg (fun u : Euc 2 => u 1) hv₀_eq
        rw [hv3]; ring
    have hnorm0 : ‖((1 - t) * ‖v₀‖ + t * r₀) • (φ (uDir x) : Euc 2)‖ = 0 := by rw [← hEq2, hproj2, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef_pos, norm_eq_one_of_boundaryS1, mul_one] at hnorm0; linarith
  have hH_in_cont : ContinuousOn H_in A_in := by
    have hd_cont : ContinuousOn doubleIn A_in := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun x hx => by
        have hx' : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx
        change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) = (2 : ℝ) • (x : Euc 2)
        rw [dite_eq_left hx']
    exact (g_core.continuous.comp ((puncturedSphereCap x₀ hR).continuous.comp
      (coneExtensionD2 φ).continuous)).comp_continuousOn hd_cont
  have hH_out_cont : ContinuousOn H_out A_out := by
    have huDir_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ x ∈ A_out, (x : Euc 2) ≠ 0 := fun x hx h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx; rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hne x hx)).smul continuous_subtype_val.continuousOn).congr fun x hx => by
          change (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)) =
            ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)
          rw [dite_eq_right (hne x hx)]
    have ht_cont : ContinuousOn (fun x : ClosedD2 => (2 : ℝ) - 2 * ‖(x : Euc 2)‖) A_out :=
      (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)).continuousOn
    have hpt_cont : ContinuousOn homotPt A_out := by
      have h24 : Continuous euc2ProdToEuc4 := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
        · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
        · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
      exact ((continuousOn_const.sub ht_cont).smul (γChart.continuous.comp_continuousOn huDir_cont)).add
        (ht_cont.smul (h24.comp_continuousOn (continuousOn_const.prodMk
          (((continuous_subtype_val.comp φ.continuous).comp_continuousOn huDir_cont).const_smul r₀))))
    exact (continuousOn_iff_continuous_domRestrict.mpr (T.chart.scaledEmbed_isEmbedding h1le).continuous).comp
      hpt_cont hhomot_ball
  have hseam : ∀ x : ClosedD2, ‖(x : Euc 2)‖ = 1 / 2 → H_in x = H_out x := fun x hx => by
    have hx_ne : (x : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; norm_num at hx
    have hd_eq : doubleIn x = boundaryS1ToD2 (uDir x) := Subtype.ext (by
      change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) =
        (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2))
      rw [dite_eq_left hx.le, dite_eq_right hx_ne, hx]; norm_num)
    have ht_eq : (2 : ℝ) - 2 * ‖(x : Euc 2)‖ = 1 := by rw [hx]; norm_num
    change g_core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x))) = T.chart.scaledEmbed (homotPt x)
    rw [hd_eq, coneExtensionD2_boundary φ (uDir x), hmeridian (φ (uDir x))]
    congr 1; dsimp only [homotPt]; rw [ht_eq, sub_self, zero_smul, zero_add, one_smul]
  have hH_cont : Continuous Hfun := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA_in_cl hA_out_cl
    · exact hH_in_cont.congr fun x hx => by have h1 : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx; dsimp only [Hfun]; rw [ite_eq_left h1]
    · exact hH_out_cont.congr fun x hx => by
        by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
        · dsimp only [Hfun]; rw [ite_eq_left h1]; exact hseam x (le_antisymm h1 hx)
        · dsimp only [Hfun]; rw [ite_eq_right h1]
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; norm_num at hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change (if ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 then H_in _ else H_out _) = γ z
    rw [ite_eq_right hnot]
    have hu : uDir (boundaryS1ToD2 z) = z := Subtype.ext (by
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right (show ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 from hz_ne)]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); rw [hz1, inv_one, one_smul])
    have ht0 : (2 : ℝ) - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖ = 0 := by change (2 : ℝ) - 2 * ‖(z : Euc 2)‖ = 0; rw [hz1]; norm_num
    dsimp only [H_out, homotPt]; rw [ht0, hu, sub_zero, one_smul, zero_smul, add_zero, hγChart_eq z]
  · rintro _ ⟨x, rfl⟩
    change Hfun x ∈ T.chart.imgBall ∪ Set.range g_core; dsimp only [Hfun]
    by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1]; exact Or.inr ⟨_, rfl⟩
    · rw [ite_eq_right h1]; left
      exact T.chart.scaledEmbed_subset_imgBall h1le ⟨homotPt x, hhomot_ball x (le_of_not_ge h1), rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hmObs
    change Hfun x ∈ Obs at hmObs; dsimp only [Hfun] at hmObs
    by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1] at hmObs; exact puncturedSphereCap_avoids_pole x₀ hR _ (hunique _ hmObs)
    · rw [ite_eq_right h1] at hmObs
      have hxAout : x ∈ A_out := le_of_not_ge h1
      rcases hchart_excl ⟨hmObs, ⟨homotPt x, hhomot_ball x hxAout, rfl⟩⟩ with ⟨w, ⟨hwA, hwB⟩, hwEq⟩
      exact hhomot_notA x hxAout ((T.chart.scaledEmbed_injOn h1le (hhomot_ball x hxAout) hwB hwEq.symm) ▸ hwA)

/-- Local meridional cap around an isolated crossing of an **`AnnularCInfFramedSphere`** `S_sph`
using an annular geometric dual `S_dual` (works unconditionally for non-nullhomotopic spheres!). -/
theorem exists_meridional_cap_for_annularSphere_crossing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_c : ControlRadius}
    (S_sph S_dual : AnnularCInfFramedSphere M ∅)
    (hS_inj : Function.Injective S_sph.core)
    (hS_bij : ∀ (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S_sph.framing (s, v)) ∘ annularSphereLocalFramedMap4D S_sph s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    {Obs_other : Set M} (hObs_closed : IsClosed Obs_other)
    (s₀ s_dual pole : SphereS2)
    (_hEq_dual : S_sph.core s_dual = S_dual.core pole)
    (T : SmoothTransverseChart r δ_c ∅ (Set.range S_sph.core) (Set.range S_dual.core) (S_sph.core s_dual))
    (hchart_excl : (Obs_other ∪ Set.range S_sph.core) ∩
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (hunique : ∀ x : SphereS2, S_dual.core x ∈ (Obs_other ∪ Set.range S_sph.core) → x = pole)
    {latR : ℝ} (hlatR : 0 < latR) (merCenter : Euc 2) {merRad : ℝ} (hmerRad : 0 < merRad)
    (hmer_in : ‖merCenter‖ ^ 2 + merRad ^ 2 ≤ 1)
    (hmeridian : ∀ z : BoundaryS1,
      S_dual.core (puncturedSphereCap pole hlatR (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 (merCenter, merRad • (z : Euc 2))))
    (α : C(unitInterval, SphereS2))
    (hα0 : α 0 = s₀) (hα1 : α 1 = s_dual)
    (hα_avoid : ∀ t : unitInterval, S_sph.core (α t) ∉ Obs_other) :
    ∃ W_nbhd : Set M,
      IsOpen W_nbhd ∧ S_sph.core s₀ ∈ W_nbhd ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_nbhd) →
        (∀ z : BoundaryS1, γ_loc z ∉ Obs_other ∪ Set.range S_sph.core) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range S_sph.framing ∪ T.chart.imgBall ∪ Set.range S_dual.core ∧
          Disjoint (Set.range H) (Obs_other ∪ Set.range S_sph.core) := by
  classical
  let Obs : Set M := Obs_other ∪ Set.range S_sph.core
  have hε1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 ∧
      ∀ (t : unitInterval) (v : ClosedD2),
        0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε₁ → S_sph.framing (α t, v) ∉ Obs := by
    by_contra hno; push Not at hno
    choose t v hv_pos hv_le hv_hit using fun n : ℕ =>
      hno (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨t₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := t) (fun _ => mem_univ _)
    have hv_tend : Tendsto (fun k => v (φ k)) atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      refine squeeze_zero_norm (fun k => hv_le (φ k)) ?_
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa [Function.comp_def] using h1.comp hφ_mono.tendsto_atTop
    have hfr_tend : Tendsto (fun k => S_sph.framing (α (t (φ k)), v (φ k))) atTop (𝓝 (S_sph.core (α t₀))) :=
      S_sph.framing.continuous.continuousAt.tendsto.comp
        ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend)
    have hev_core : ∀ᶠ k in atTop, ∃ s : SphereS2, S_sph.framing (α (t (φ k)), v (φ k)) = S_sph.core s := by
      filter_upwards [hfr_tend.eventually (hObs_closed.isOpen_compl.mem_nhds (hα_avoid t₀))] with k hk
      rcases hv_hit (φ k) with hO | ⟨s, hs⟩
      · exact False.elim (hk hO)
      · exact ⟨s, hs.symm⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_core
    choose s_seq hs_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨s_lim, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := s_seq) (fun _ => mem_univ _)
    have hcore_lim : Tendsto (fun m => S_sph.core (s_seq (ψ m))) atTop (𝓝 (S_sph.core s_lim)) :=
      S_sph.core.continuous.continuousAt.tendsto.comp hψ_tend
    have hfr_lim2 : Tendsto (fun m => S_sph.core (s_seq (ψ m))) atTop (𝓝 (S_sph.core (α t₀))) :=
      (hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr fun m => hs_eq (ψ m)
    have hs_eq_lim : s_lim = α t₀ := hS_inj (tendsto_nhds_unique hcore_lim hfr_lim2)
    subst hs_eq_lim
    obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := S_sph.locally_injective (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpair1 : Tendsto (fun m => (α (t (φ (ψ m + N₀))), v (φ (ψ m + N₀)))) atTop
        (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend).comp
        ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    have hpair2 : Tendsto (fun m => (s_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
        atTop (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      hψ_tend.prodMk_nhds tendsto_const_nhds
    obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
    have hv0 : v (φ (ψ m + N₀)) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      congrArg Prod.snd (hUinj hm1 hm2 (hs_eq (ψ m)))
    have hpos := hv_pos (φ (ψ m + N₀)); rw [hv0] at hpos; simp at hpos
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := hε1
  let Cj := T.chart
  have h1le : 1 * Cj.scale ≤ Cj.radius := by linarith [T.scale_four, Cj.scale_pos]
  have hUchart_open : IsOpen (Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1) := by
    have hEq : Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 =
        Cj.e.source ∩ Cj.e ⁻¹' Metric.ball Cj.center Cj.scale := by
      ext q; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_s : Cj.scaledAffine w ∈ Metric.ball Cj.center Cj.scale := by
          rw [SmoothChart4D.scaledAffine, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos Cj.scale_pos]
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw; nlinarith [Cj.scale_pos]
        have hw_t : Cj.scaledAffine w ∈ Cj.e.target :=
          Cj.closedBall_subset_target (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw_s))
        exact ⟨Cj.e.map_target hw_t, by
          change Cj.e (Cj.e.symm (Cj.scaledAffine w)) ∈ Metric.ball Cj.center Cj.scale
          rwa [Cj.e.right_inv hw_t]⟩
      · rintro ⟨hq_src, hq_ball⟩
        let w : Euc4 := Cj.scale⁻¹ • (Cj.e q - Cj.center)
        refine ⟨w, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Cj.scale_pos,
            inv_mul_lt_iff₀ Cj.scale_pos, mul_one]
          simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
        · change Cj.e.symm (Cj.center + Cj.scale • w) = q; dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ Cj.scale_pos.ne', one_smul, add_sub_cancel, Cj.e.left_inv hq_src]
    rw [hEq]; exact Cj.e.continuousOn.isOpen_inter_preimage Cj.e.open_source Metric.isOpen_ball
  have hsd_in : S_sph.framing (s_dual, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
      Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 := ⟨0, Metric.mem_ball_self zero_lt_one, T.center_eq⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp
    (hUchart_open.preimage (S_sph.framing.continuous.comp (continuous_const.prodMk continuous_id)))
    ⟨0, mem_closedBall_self zero_le_one⟩ hsd_in
  let ε_tube := min ε₁ (ε₂ / 2)
  have hεtube_pos : 0 < ε_tube := lt_min hε₁_pos (half_pos hε₂_pos)
  have hεtube_lt : ε_tube < 1 := lt_of_le_of_lt (min_le_left _ _) hε₁_lt
  have htube_avoid : ∀ (t : unitInterval) (v : ClosedD2),
      0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube → S_sph.framing (α t, v) ∉ Obs := fun t v h0 hle =>
    hε₁ t v h0 (hle.trans (min_le_left _ _))
  have htube_chart : ∀ (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube →
      S_sph.framing (s_dual, v) ∈ Cj.scaledEmbed '' {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA} := by
    intro v hv0 hvle
    have hv_in : v ∈ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) ε₂ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt (hvle.trans (min_le_right _ _)) (half_lt_self hε₂_pos)
    rcases hε₂_sub hv_in with ⟨w, hw_ball, hw_eq⟩
    refine ⟨w, ⟨Metric.ball_subset_closedBall hw_ball, fun hwA => ?_⟩, hw_eq⟩
    have hmem : S_sph.framing (s_dual, v) ∈ Set.range S_sph.core := by
      rw [← show Cj.scaledEmbed w = S_sph.framing (s_dual, v) from hw_eq]
      exact T.planeA_subset ⟨w, ⟨hwA, Metric.ball_subset_closedBall hw_ball⟩, rfl⟩
    exact htube_avoid 1 v hv0 hvle (Or.inr (hα1.symm ▸ hmem))
  let u₀ : Euc 2 := sphereLocalCoord4D s₀
  let z_s : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let F_loc : Euc4 → M := annularSphereLocalFramedMap4D S_sph s₀
  have hparam_coord : sphereLocalParam4D s₀ u₀ = s₀.1 := by
    have hsq : s₀.1 0 ^ 2 + s₀.1 1 ^ 2 + s₀.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s₀.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    unfold sphereLocalParam4D u₀ sphereLocalCoord4D
    split_ifs with h2
    · have hden_pos : 0 < 1 + s₀.1 2 := by linarith
      let u : Euc 2 := WithLp.toLp 2 ![s₀.1 0 / (1 + s₀.1 2), s₀.1 1 / (1 + s₀.1 2)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 - s₀.1 2) / (1 + s₀.1 2) := by
        dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsq]
      have hst : stereoDenom u = 2 / (1 + s₀.1 2) := by
        unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden_pos.ne']; ring
      ext i; fin_cases i
      · change 2 * u 0 / stereoDenom u = s₀.1 0
        rw [hst]; change 2 * (s₀.1 0 / (1 + s₀.1 2)) / (2 / (1 + s₀.1 2)) = s₀.1 0; field_simp [hden_pos.ne']
      · change 2 * u 1 / stereoDenom u = s₀.1 1
        rw [hst]; change 2 * (s₀.1 1 / (1 + s₀.1 2)) / (2 / (1 + s₀.1 2)) = s₀.1 1; field_simp [hden_pos.ne']
      · change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = s₀.1 2
        have hnum : 1 - u 0 ^ 2 - u 1 ^ 2 = 2 * s₀.1 2 / (1 + s₀.1 2) := by
          have : 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) := by ring
          rw [this, hu_sq]; field_simp [hden_pos.ne']; ring
        rw [hnum, hst]; field_simp [hden_pos.ne']
    · push Not at h2
      have hden_pos : 0 < 1 - s₀.1 2 := by linarith
      let u : Euc 2 := WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), s₀.1 1 / (1 - s₀.1 2)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 + s₀.1 2) / (1 - s₀.1 2) := by
        dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsq]
      have hst : stereoDenom u = 2 / (1 - s₀.1 2) := by
        unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden_pos.ne']; ring
      have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), -(s₀.1 1 / (1 - s₀.1 2))] : Euc 2) 0,
          -((WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), -(s₀.1 1 / (1 - s₀.1 2))] : Euc 2) 1)] : Euc 2) = u := by
        ext i; fin_cases i <;> simp [u]
      change sphereS2HemisphereMinus _ = s₀.1; rw [harg]
      ext i; fin_cases i
      · change 2 * u 0 / stereoDenom u = s₀.1 0
        rw [hst]; change 2 * (s₀.1 0 / (1 - s₀.1 2)) / (2 / (1 - s₀.1 2)) = s₀.1 0; field_simp [hden_pos.ne']
      · change 2 * u 1 / stereoDenom u = s₀.1 1
        rw [hst]; change 2 * (s₀.1 1 / (1 - s₀.1 2)) / (2 / (1 - s₀.1 2)) = s₀.1 1; field_simp [hden_pos.ne']
      · change (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u = s₀.1 2
        have hnum : u 0 ^ 2 + u 1 ^ 2 - 1 = 2 * s₀.1 2 / (1 - s₀.1 2) := by
          rw [hu_sq]; field_simp [hden_pos.ne']; ring
        rw [hnum, hst]; field_simp [hden_pos.ne']
  let sParam : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D s₀ u, sphereLocalParam4D_mem_sphere s₀ u⟩
  have hsParam_cont : Continuous sParam := (contDiff_sphereLocalParam4D' s₀).continuous.subtype_mk _
  have hFloc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc := contMDiff_annularSphereLocalFramedMap4D S_sph s₀
  have hFloc_eq_fr : ∀ (u : Euc 2) (v : ClosedD2), F_loc (euc2ProdToEuc4 (u, v.1)) = S_sph.framing (sParam u, v) :=
    fun u v => by
      change S_sph.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2) = S_sph.framing (sParam u, v)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact S_sph.extMap_eq (sParam u) v
  have hFloc_zs : F_loc z_s = S_sph.core s₀ := by
    rw [hFloc_eq_fr u₀ ⟨0, mem_closedBall_self zero_le_one⟩]
    rw [show sParam u₀ = s₀ from Subtype.ext hparam_coord]; rfl
  have hclear_s₀ : ∃ r_clear : ℝ, 0 < r_clear ∧ r_clear < 1 ∧
      ∀ (u : Euc 2) (v : ClosedD2),
        u ∈ Metric.closedBall u₀ r_clear → 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ r_clear →
        S_sph.framing (sParam u, v) ∉ Obs := by
    by_contra hno; push Not at hno
    choose u v hu_cb hv_pos hv_le hv_hit using fun n : ℕ =>
      hno (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_tend : Tendsto u atTop (𝓝 u₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => lt_of_le_of_lt (Metric.mem_closedBall.mp (hu_cb n)) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt : 1 / ε < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hε, mul_comm] at hlt; exact hlt
    have hv_tend : Tendsto v atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [tendsto_subtype_rng]; refine squeeze_zero_norm hv_le ?_
      exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hs_tend : Tendsto (fun n => sParam (u n)) atTop (𝓝 s₀) := by
      rw [← show sParam u₀ = s₀ from Subtype.ext hparam_coord]
      exact hsParam_cont.continuousAt.tendsto.comp hu_tend
    have hfr_tend : Tendsto (fun n => S_sph.framing (sParam (u n), v n)) atTop (𝓝 (S_sph.core s₀)) :=
      S_sph.framing.continuous.continuousAt.tendsto.comp (hs_tend.prodMk_nhds hv_tend)
    have hev_core : ∀ᶠ n in atTop, ∃ s : SphereS2, S_sph.framing (sParam (u n), v n) = S_sph.core s := by
      filter_upwards [hfr_tend.eventually (hObs_closed.isOpen_compl.mem_nhds (hα0 ▸ hα_avoid 0))] with n hn
      rcases hv_hit n with hO | ⟨s, hs⟩
      · exact False.elim (hn hO)
      · exact ⟨s, hs.symm⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_core
    choose s_seq hs_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨s_lim, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := s_seq) (fun _ => mem_univ _)
    have hs_eq_lim : s_lim = s₀ :=
      hS_inj (tendsto_nhds_unique (S_sph.core.continuous.continuousAt.tendsto.comp hψ_tend)
        ((hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr fun m => hs_eq (ψ m)))
    rw [hs_eq_lim] at hψ_tend
    obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := S_sph.locally_injective (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpair1 : Tendsto (fun m => (sParam (u (ψ m + N₀)), v (ψ m + N₀))) atTop
        (𝓝 (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      (hs_tend.prodMk_nhds hv_tend).comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    have hpair2 : Tendsto (fun m => (s_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
        atTop (𝓝 (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      hψ_tend.prodMk_nhds tendsto_const_nhds
    obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
    have hv0 : v (ψ m + N₀) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      congrArg Prod.snd (hUinj hm1 hm2 (hs_eq (ψ m)))
    have hpos := hv_pos (ψ m + N₀); rw [hv0] at hpos; simp at hpos
  obtain ⟨r_clear, hrclear_pos, hrclear_lt, hrclear_avoid⟩ := hclear_s₀
  let e := chartAt Euc4 (S_sph.core s₀)
  have he_src : F_loc z_s ∈ e.source := by rw [hFloc_zs]; exact mem_chart_source Euc4 (S_sph.core s₀)
  have hcd_zs : ContDiffAt ℝ ∞ (e ∘ F_loc) z_s :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (S_sph.core s₀))).contMDiffAt
        (e.open_source.mem_nhds he_src)).comp z_s hFloc_sm.contMDiffAt)
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F_loc) z_s).toLinearMap
      (hS_bij s₀ ⟨0, mem_closedBall_self zero_le_one⟩)).toContinuousLinearEquiv
  have hfd_L : HasFDerivAt (e ∘ F_loc) (L_eq : Euc4 →L[ℝ] Euc4) z_s := by
    have hEq : (L_eq : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F_loc) z_s := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hcd_zs.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd_zs.toOpenPartialHomeomorph (e ∘ F_loc) hfd_L (by simp)
  have hzs_ph : z_s ∈ ph.source := hcd_zs.mem_toOpenPartialHomeomorph_source hfd_L (by simp)
  obtain ⟨r_ift, hrift_pos, hrift_sub⟩ := Metric.isOpen_iff.mp
    (ph.open_source.inter (e.open_source.preimage hFloc_sm.continuous)) z_s ⟨hzs_ph, he_src⟩
  let r_loc : ℝ := min (min r_clear ε_tube) (r_ift / 3)
  have hrloc_pos : 0 < r_loc := lt_min (lt_min hrclear_pos hεtube_pos) (by positivity)
  have hrloc_rclear : r_loc ≤ r_clear := (min_le_left _ _).trans (min_le_left _ _)
  have hrloc_etube : r_loc ≤ ε_tube := (min_le_left _ _).trans (min_le_right _ _)
  have hrloc_lt1 : r_loc < 1 := lt_of_le_of_lt hrloc_rclear hrclear_lt
  let B_euc : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ Metric.ball u₀ r_loc ∧ (euc4ToEuc2Prod w).2 ∈ Metric.ball (0 : Euc 2) r_loc}
  have hBeuc_open : IsOpen B_euc :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod_b5d)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_euc4ToEuc2Prod_b5d))
  have hBeuc_sub : B_euc ⊆ ph.source ∩ F_loc ⁻¹' e.source := fun w ⟨hw1, hw2⟩ => by
    apply hrift_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ‖w - z_s‖ ^ 2 = ‖(euc4ToEuc2Prod w).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [z_s, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖(euc4ToEuc2Prod w).1 - u₀‖ < r_loc := by simpa [Metric.mem_ball, dist_eq_norm] using hw1
    have h2 : ‖(euc4ToEuc2Prod w).2‖ < r_loc := by simpa [Metric.mem_ball, dist_zero_right] using hw2
    have hle_rift : r_loc ≤ r_ift / 3 := min_le_right _ _
    have hsq_lt : ‖w - z_s‖ ^ 2 < r_ift ^ 2 := by
      rw [hsub]; nlinarith [norm_nonneg ((euc4ToEuc2Prod w).1 - u₀), norm_nonneg (euc4ToEuc2Prod w).2, hrift_pos]
    nlinarith [norm_nonneg (w - z_s), hrift_pos]
  let W_nbhd : Set M := e.source ∩ e ⁻¹' (ph.target ∩ ph.symm ⁻¹' B_euc)
  have hW_open : IsOpen W_nbhd :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hBeuc_open)
  have hW_mem : S_sph.core s₀ ∈ W_nbhd := by
    refine ⟨mem_chart_source Euc4 (S_sph.core s₀), ?_, ?_⟩
    · rw [← hFloc_zs]; exact ph.map_source hzs_ph
    · change ph.symm (e (S_sph.core s₀)) ∈ B_euc
      have hph_zs : ph z_s = e (F_loc z_s) := rfl
      rw [← hFloc_zs, ← hph_zs, ph.left_inv hzs_ph]
      exact ⟨by change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 ∈ Metric.ball u₀ r_loc
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos,
             by change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 ∈ Metric.ball (0 : Euc 2) r_loc
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos⟩
  refine ⟨W_nbhd, hW_open, hW_mem, fun γ_loc hγ_W hγ_avoid => ?_⟩
  let lift4 : BoundaryS1 → Euc4 := fun z => ph.symm (e (γ_loc z))
  have hlift4_cont : Continuous lift4 :=
    ph.continuousOn_symm.comp_continuous (e.continuousOn.comp_continuous γ_loc.continuous fun z => (hγ_W z).1)
      fun z => (hγ_W z).2.1
  have hlift4_B : ∀ z : BoundaryS1, lift4 z ∈ B_euc := fun z => (hγ_W z).2.2
  let aLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).1
  let bLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).2
  have haLift_cont : Continuous aLift := continuous_fst.comp (continuous_euc4ToEuc2Prod_b5d.comp hlift4_cont)
  have hbLift_cont : Continuous bLift := continuous_snd.comp (continuous_euc4ToEuc2Prod_b5d.comp hlift4_cont)
  have hlift_eq : ∀ z : BoundaryS1, F_loc (euc2ProdToEuc4 (aLift z, bLift z)) = γ_loc z := fun z => by
    rw [euc2ProdToEuc4_euc4ToEuc2Prod (lift4 z)]
    have hsrc_l : F_loc (lift4 z) ∈ e.source := (hBeuc_sub (hlift4_B z)).2
    have hri : e (F_loc (lift4 z)) = e (γ_loc z) := ph.right_inv (hγ_W z).2.1
    rw [← e.left_inv hsrc_l, hri, e.left_inv (hγ_W z).1]
  have hbLift_ne : ∀ z : BoundaryS1, bLift z ≠ 0 := fun z h0 => by
    have hmem : γ_loc z ∈ Set.range S_sph.core := by
      refine ⟨sParam (aLift z), ?_⟩
      change S_sph.framing (sParam (aLift z), ⟨0, mem_closedBall_self zero_le_one⟩) = γ_loc z
      rw [← hFloc_eq_fr (aLift z) ⟨0, mem_closedBall_self zero_le_one⟩]
      simpa [show (0 : Euc 2) = bLift z from h0.symm] using hlift_eq z
    exact hγ_avoid z (Or.inr hmem)
  have hφ_mem : ∀ z : BoundaryS1, ‖bLift z‖⁻¹ • bLift z ∈ BoundaryS1 := fun z => by
    rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr (hbLift_ne z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne z))]
  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z => ⟨‖bLift z‖⁻¹ • bLift z, hφ_mem z⟩,
      ((hbLift_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hbLift_ne z)).smul hbLift_cont).subtype_mk hφ_mem⟩
  let ε_p : ℝ := r_loc / 2
  have hεp_pos : 0 < ε_p := half_pos hrloc_pos
  have hεp_rloc : ε_p ≤ r_loc := by dsimp only [ε_p]; linarith
  have hεp_etube : ε_p ≤ ε_tube := hεp_rloc.trans hrloc_etube
  have hεp_le1 : ε_p ≤ 1 := hεp_rloc.trans hrloc_lt1.le
  have hγin_mem : ∀ z : BoundaryS1, ε_p • (φ z : Euc 2) ∈ ClosedD2 := fun z => by
    rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
      norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun z => S_sph.framing (s_dual, ⟨ε_p • (φ z : Euc 2), hγin_mem z⟩),
      S_sph.framing.continuous.comp (continuous_const.prodMk
        (((continuous_subtype_val.comp φ.continuous).const_smul ε_p).subtype_mk hγin_mem))⟩
  have hγin_chart : ∀ z : BoundaryS1,
      γ_in z ∈ Cj.scaledEmbed '' {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA} :=
    fun z => htube_chart _
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_pos)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_etube)
  obtain ⟨H_in, hHin_bdy, hHin_ran, hHin_disj⟩ :=
    pi1_negligible_meridian_of_core_dual S_dual.core pole T hchart_excl hunique
      hlatR merCenter hmerRad hmer_in hmeridian γ_in hγin_chart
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
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H1 : ClosedD2 → M := fun w => H_in (scale3 w)
  let tMid : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let H2 : ClosedD2 → M := fun w =>
    S_sph.framing (α (tMid w), ⟨ε_p • (φ (uDir w) : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
        norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩)
  let sOut : ClosedD2 → ℝ := fun w => max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖))
  have hsOut_01 : ∀ w : ClosedD2, 0 ≤ sOut w ∧ sOut w ≤ 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have haOut_mem : ∀ w : ClosedD2, (1 - sOut w) • aLift (uDir w) + sOut w • u₀ ∈ Metric.ball u₀ r_loc := fun w =>
    convex_ball u₀ r_loc (hlift4_B (uDir w)).1 (Metric.mem_ball_self hrloc_pos)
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
    have hb_lt : ‖bLift (uDir w)‖ < r_loc := by simpa [Metric.mem_ball, dist_zero_right] using (hlift4_B (uDir w)).2
    have h0 := (hsOut_01 w).1; have h1 := (hsOut_01 w).2
    constructor
    · by_cases hs0 : sOut w = 0
      · rw [hs0]; linarith
      · have hs_pos : 0 < sOut w := lt_of_le_of_ne h0 (Ne.symm hs0)
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb_pos.le]
    · nlinarith [sub_nonneg.mpr h1]
  let a3Pt : ClosedD2 → Euc 2 := fun w => (1 - sOut w) • aLift (uDir w) + sOut w • u₀
  let b3Pt : ClosedD2 → ClosedD2 := fun w =>
    ⟨(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2)),
      mem_closedBall_zero_iff.mpr ((hbOut_bounds w).2.trans hrloc_lt1.le)⟩
  let H3 : ClosedD2 → M := fun w => S_sph.framing (sParam (a3Pt w), b3Pt w)
  let Hfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 3 then H1 w else if ‖(w : Euc 2)‖ ≤ 2 / 3 then H2 w else H3 w
  have huDir_cont : ContinuousOn uDir {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖} := by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    have hne : ∀ w ∈ {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖}, (w : Euc 2) ≠ 0 := fun w hw h0 => by
      have : (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at this; linarith
    exact ((continuous_subtype_val.norm.continuousOn.inv₀
      fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr fun w hw => by
        change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) = ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
        rw [dite_eq_right (hne w hw)]
  have hH1_cont : ContinuousOn H1 A1 := H_in.continuous.comp_continuousOn (by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact (continuous_subtype_val.const_smul (3 : ℝ)).continuousOn.congr fun w hw => by
      have hw' : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) = (3 : ℝ) • (w : Euc 2)
      rw [dite_eq_left hw'])
  have hH2_cont : ContinuousOn H2 A2 := by
    have hu2 : ContinuousOn uDir A2 := huDir_cont.mono (by exact fun _ hw => hw.1)
    have ht_cont : Continuous tMid :=
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))).subtype_mk _
    refine S_sph.framing.continuous.comp_continuousOn ((α.continuous.comp ht_cont).continuousOn.prodMk ?_)
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact ((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu2).const_smul ε_p
  have hH3_cont : ContinuousOn H3 A3 := by
    have hu3 : ContinuousOn uDir A3 := huDir_cont.mono fun w hw => by
      have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; change (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖; linarith
    have hs_cont : Continuous sOut :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))
    refine S_sph.framing.continuous.comp_continuousOn
      ((hsParam_cont.comp_continuousOn
        (((continuous_const.sub hs_cont).continuousOn.smul (haLift_cont.comp_continuousOn hu3)).add
          (hs_cont.continuousOn.smul continuousOn_const))).prodMk ?_)
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact (((continuous_const.sub hs_cont).continuousOn.smul (hbLift_cont.comp_continuousOn hu3)).add
      (hs_cont.continuousOn.smul (((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu3).const_smul ε_p)))
  have hseam12 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 3 → H1 w = H2 w := fun w hw => by
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hsc : scale3 w = boundaryS1ToD2 (uDir w) := Subtype.ext (by
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num)
    have ht1 : tMid w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num)
    change H_in (scale3 w) = H2 w; rw [hsc, hHin_bdy (uDir w)]
    dsimp only [γ_in, ContinuousMap.coe_mk, H2]; rw [ht1, hα1]
  have hseam23 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 2 / 3 → H2 w = H3 w := fun w hw => by
    have ht0 : tMid w = 0 := Subtype.ext (by change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 0; rw [hw]; norm_num)
    have hs1 : sOut w = 1 := by change max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num
    dsimp only [H2, H3]; congr 1
    refine Prod.ext ?_ (Subtype.ext (by
      change ε_p • (φ (uDir w) : Euc 2) = (1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))
      rw [hs1]; simp))
    rw [ht0, hα0, show a3Pt w = u₀ by dsimp only [a3Pt]; rw [hs1]; simp]
    exact (Subtype.ext hparam_coord).symm
  have hHfun_cont : Continuous Hfun := by
    have hcov : (A1 ∪ A2) ∪ A3 = Set.univ := by
      ext w; simp only [A1, A2, A3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA1_cl.union hA2_cl) hA3_cl
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hA1_cl hA2_cl
      · exact hH1_cont.congr fun w hw => by have h1 : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw; dsimp only [Hfun]; rw [ite_eq_left h1]
      · exact hH2_cont.congr fun w hw => by
          by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
          · dsimp only [Hfun]; rw [ite_eq_left h1]; exact hseam12 w (le_antisymm h1 hw.1)
          · dsimp only [Hfun]; rw [ite_eq_right h1, ite_eq_left hw.2]
    · exact hH3_cont.congr fun w hw => by
        have hnot1 : ¬ ‖(w : Euc 2)‖ ≤ 1 / 3 := by have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; linarith
        by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_left h2]; exact hseam23 w (le_antisymm h2 hw)
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_right h2]
  refine ⟨⟨Hfun, hHfun_cont⟩, ?_, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz0 : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot1 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 3; linarith
    have hnot2 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 2 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 2 / 3; linarith
    change Hfun (boundaryS1ToD2 z) = γ_loc z
    dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hu : uDir (boundaryS1ToD2 z) = z := Subtype.ext (by
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right (show ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 from hz0)]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); rw [hz1, inv_one, one_smul])
    have hs0 : sOut (boundaryS1ToD2 z) = 0 := by change max 0 (min 1 (3 - 3 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num
    dsimp only [H3]; rw [← hFloc_eq_fr]
    have harg : euc2ProdToEuc4 (a3Pt (boundaryS1ToD2 z), (b3Pt (boundaryS1ToD2 z)).1) =
        euc2ProdToEuc4 (aLift z, bLift z) := by
      congr 1; apply Prod.ext
      · change (1 - sOut (boundaryS1ToD2 z)) • aLift (uDir (boundaryS1ToD2 z)) + sOut (boundaryS1ToD2 z) • u₀ = aLift z
        rw [hs0, hu]; simp
      · change (1 - sOut (boundaryS1ToD2 z)) • bLift (uDir (boundaryS1ToD2 z)) +
          sOut (boundaryS1ToD2 z) • (ε_p • (φ (uDir (boundaryS1ToD2 z)) : Euc 2)) = bLift z
        rw [hs0, hu]; simp
    rw [harg, hlift_eq z]
  · rintro _ ⟨w, rfl⟩
    change Hfun w ∈ _; dsimp only [Hfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1]
      rcases hHin_ran ⟨scale3 w, rfl⟩ with hC | hG
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hG
    · rw [ite_eq_right h1]
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [ite_eq_right h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hmem
    change Hfun w ∈ Obs at hmem; dsimp only [Hfun] at hmem
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1] at hmem; exact Set.disjoint_left.mp hHin_disj ⟨scale3 w, rfl⟩ hmem
    · rw [ite_eq_right h1] at hmem
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2] at hmem
        exact htube_avoid (tMid w) _
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_pos)
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_etube)
          hmem
      · rw [ite_eq_right h2] at hmem
        exact hrclear_avoid (a3Pt w) (b3Pt w)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrloc_rclear (haOut_mem w)))
          (hbOut_bounds w).1 ((hbOut_bounds w).2.trans hrloc_rclear) hmem

private lemma continuous_of_closed_fin_cover_b5d
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {A_out : Set X} {A_k : Fin m → Set X}
    (hA_out : IsClosed A_out) (hA_k : ∀ k, IsClosed (A_k k))
    (hcov : ∀ x : X, x ∈ A_out ∨ ∃ k : Fin m, x ∈ A_k k)
    {F D : X → Y} {g_k : Fin m → X → Y}
    (hD : Continuous D) (hg_k : ∀ k, ContinuousOn (g_k k) (A_k k))
    (hF_out : ∀ x ∈ A_out, F x = D x)
    (hF_k : ∀ k, ∀ x ∈ A_k k, F x = g_k k x) :
    Continuous F := by
  rw [continuous_iff_isClosed]; intro C hC
  have hpre : F ⁻¹' C = (A_out ∩ D ⁻¹' C) ∪ ⋃ k : Fin m, (A_k k ∩ g_k k ⁻¹' C) := by
    ext x; constructor
    · intro hxC
      rcases hcov x with hxout | ⟨k, hxk⟩
      · exact Or.inl ⟨hxout, by change D x ∈ C; rw [← hF_out x hxout]; exact hxC⟩
      · exact Or.inr (mem_iUnion.mpr ⟨k, hxk, by change g_k k x ∈ C; rw [← hF_k k x hxk]; exact hxC⟩)
    · rintro (⟨hxout, hxC⟩ | hxU)
      · change F x ∈ C; rw [hF_out x hxout]; exact hxC
      · rcases mem_iUnion.mp hxU with ⟨k, hxk, hxC⟩
        change F x ∈ C; rw [hF_k k x hxk]; exact hxC
  rw [hpre]
  exact (hA_out.inter (hC.preimage hD)).union
    (isClosed_iUnion_of_finite fun k => (hg_k k).preimage_isClosed_of_isClosed (hA_k k) hC)

private theorem paste_disc_meridional_caps_b5d
    {M : Type*} [TopologicalSpace M]
    (D : C(ClosedD2, M))
    {m : ℕ} (u : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2)
    (hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))))
    (H : Fin m → C(ClosedD2, M))
    (hH_bdy : ∀ (k : Fin m) (z : BoundaryS1),
      H k (boundaryS1ToD2 z) =
        D ⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ x : ClosedD2, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) → D' x = D x) ∧
      (∀ (k : Fin m) (x : ClosedD2), (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) →
        D' x ∈ Set.range (H k)) := by
  classical
  let A_k : Fin m → Set ClosedD2 := fun k => {x : ClosedD2 | (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k)}
  let A_out : Set ClosedD2 := {x : ClosedD2 | ∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)}
  have hA_k_cl : ∀ k : Fin m, IsClosed (A_k k) := fun k => Metric.isClosed_closedBall.preimage continuous_subtype_val
  have hA_out_cl : IsClosed A_out := by
    have hEq : A_out = (Subtype.val ⁻¹' (⋃ k : Fin m, Metric.ball (u k) (ρ k)))ᶜ := by
      ext x
      simp only [A_out, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, not_exists]
    rw [hEq]; exact ((isOpen_iUnion fun k => Metric.isOpen_ball).preimage continuous_subtype_val).isClosed_compl
  have hcov : ∀ x : ClosedD2, x ∈ A_out ∨ ∃ k : Fin m, x ∈ A_k k := fun x => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · exact Or.inr hex
    · left; intro k hbk
      have hcl : (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) := Metric.ball_subset_closedBall hbk
      exact hex ⟨k, hcl⟩
  let rescalePt (k : Fin m) (x : ClosedD2) : ClosedD2 :=
    ⟨if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0, by
      by_cases h : x ∈ A_k k
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), inv_mul_le_iff₀ (hρ k), mul_one]
        exact dist_eq_norm (x : Euc 2) (u k) ▸ Metric.mem_closedBall.mp h
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  have hrescale_cont : ∀ k : Fin m, ContinuousOn (rescalePt k) (A_k k) := fun k => by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact ((continuous_subtype_val.sub (continuous_const (y := u k))).const_smul (ρ k)⁻¹).continuousOn.congr fun x hx => by
      change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
      rw [dite_eq_left hx]
  let g_k (k : Fin m) (x : ClosedD2) : M := H k (rescalePt k x)
  have hg_k_cont : ∀ k : Fin m, ContinuousOn (g_k k) (A_k k) := fun k => (H k).continuous.comp_continuousOn (hrescale_cont k)
  let D'fun : ClosedD2 → M := fun x => if h : ∃ k : Fin m, x ∈ A_k k then g_k (Classical.choose h) x else D x
  have hD'_on_Ak : ∀ (k : Fin m) (x : ClosedD2), x ∈ A_k k → D'fun x = g_k k x := fun k x hxk => by
    have hex : ∃ j : Fin m, x ∈ A_k j := ⟨k, hxk⟩
    dsimp only [D'fun]; rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = k := by
      by_contra hne; exact Set.disjoint_left.mp (hB_pw hne) (Classical.choose_spec hex) hxk
    rw [hch_eq]
  have hD'_on_out : ∀ x ∈ A_out, D'fun x = D x := fun x hx => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hnot_ball : (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := hx k
      have hdist_le : ‖(x : Euc 2) - u k‖ ≤ ρ k := dist_eq_norm (x : Euc 2) (u k) ▸ Metric.mem_closedBall.mp hxk
      have hdist_ge : ρ k ≤ ‖(x : Euc 2) - u k‖ :=
        not_lt.mp (fun hlt => hnot_ball (Metric.mem_ball.mpr ((dist_eq_norm (x : Euc 2) (u k)).symm ▸ hlt)))
      have hdist_eq : ‖(x : Euc 2) - u k‖ = ρ k := le_antisymm hdist_le hdist_ge
      let z : BoundaryS1 := ⟨(ρ k)⁻¹ • ((x : Euc 2) - u k), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), hdist_eq, inv_mul_cancel₀ (hρ k).ne']⟩
      have hres : rescalePt k x = boundaryS1ToD2 z := Subtype.ext (by
        change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
        rw [dite_eq_left hxk])
      have hpt : (⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩ : ClosedD2) = x :=
        Subtype.ext (by
          change u k + ρ k • ((ρ k)⁻¹ • ((x : Euc 2) - u k)) = (x : Euc 2)
          rw [smul_smul, mul_inv_cancel₀ (hρ k).ne', one_smul, add_sub_cancel])
      change H k (rescalePt k x) = D x; rw [hres, hH_bdy k z, hpt]
    · dsimp only [D'fun]; rw [dite_eq_right hex]
  have hD'_cont : Continuous D'fun :=
    continuous_of_closed_fin_cover_b5d hA_out_cl hA_k_cl hcov D.continuous hg_k_cont hD'_on_out hD'_on_Ak
  refine ⟨⟨D'fun, hD'_cont⟩, ?_, ?_, ?_⟩
  · intro z
    exact hD'_on_out (boundaryS1ToD2 z) fun k hbk => by
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp (hB_in_open k (Metric.ball_subset_closedBall hbk))
      linarith [norm_eq_one_of_boundaryS1 z]
  · intro x hx; exact hD'_on_out x hx
  · intro k x hxk; change D'fun x ∈ Set.range (H k); rw [hD'_on_Ak k x hxk]; exact ⟨rescalePt k x, rfl⟩

private theorem glue_disc_and_boundary_homotopy_b5d
    {M : Type*} [TopologicalSpace M]
    (D_in : C(ClosedD2, M)) (γ : C(BoundaryS1, M))
    (H_hom : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ z)
    (hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_in (boundaryS1ToD2 z)) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = γ z) ∧
      (∀ w : ClosedD2, D_out w ∈ Set.range D_in ∨ D_out w ∈ Set.range H_hom) := by
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let A_in : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}
  let doubleIn : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · rw [dite_eq_left h]; exact z_ref.2
      · rw [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let sRad : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Dfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 2 then D_in (doubleIn w) else H_hom (sRad w, uDir w)
  have h1_cont : ContinuousOn (fun w : ClosedD2 => D_in (doubleIn w)) A_in :=
    D_in.continuous.comp_continuousOn (by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun w hw => by
        have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) = (2 : ℝ) • (w : Euc 2)
        rw [dite_eq_left h1])
  have h2_cont : ContinuousOn (fun w : ClosedD2 => H_hom (sRad w, uDir w)) A_out := by
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ w ∈ A_out, (w : Euc 2) ≠ 0 := fun w hw h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr fun w hw => by
          change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) = ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
          rw [dite_eq_right (hne w hw)]
    exact H_hom.continuous.comp_continuousOn
      ((Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))) _).continuousOn.prodMk hu_cont)
  have hseam : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 2 → D_in (doubleIn w) = H_hom (sRad w, uDir w) := fun w hw => by
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hd_eq : doubleIn w = boundaryS1ToD2 (uDir w) := Subtype.ext (by
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num)
    have hs1 : sRad w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num)
    rw [hd_eq, hs1, hH1 (uDir w)]
  have hDfun_cont : Continuous Dfun := by
    have hcov : A_in ∪ A_out = Set.univ := by
      ext w; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm)
    · exact h1_cont.congr fun w hw => by have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw; dsimp only [Dfun]; rw [ite_eq_left h1]
    · exact h2_cont.congr fun w hw => by
        by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
        · dsimp only [Dfun]; rw [ite_eq_left h1]; exact hseam w (le_antisymm h1 hw)
        · dsimp only [Dfun]; rw [ite_eq_right h1]
  refine ⟨⟨Dfun, hDfun_cont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change Dfun (boundaryS1ToD2 z) = γ z; dsimp only [Dfun]; rw [ite_eq_right hnot]
    have hs0 : sRad (boundaryS1ToD2 z) = 0 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num)
    have hu : uDir (boundaryS1ToD2 z) = z := Subtype.ext (by
      change (if h : (z : Euc 2) = 0 then z_ref.1 else ‖(z : Euc 2)‖⁻¹ • (z : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right hz_ne, hz1, inv_one, one_smul])
    rw [hs0, hu, hH0 z]
  · intro w; change Dfun w ∈ Set.range D_in ∨ Dfun w ∈ Set.range H_hom; dsimp only [Dfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1]; exact Or.inl ⟨doubleIn w, rfl⟩
    · rw [ite_eq_right h1]; exact Or.inr ⟨(sRad w, uDir w), rfl⟩

/-- **Annular Geometric Input Package (`AnnularSphereCollarDualSystem`)**:
Exact non-vacuous generalization of `SphereCollarDualSystem` replacing `CInfFramedSphere M ∅`
with `AnnularCInfFramedSphere M ∅`, inhabited unconditionally even by homologically nontrivial
belt and attaching 2-spheres (`B_i · A_j = δ_{ij}`)! -/
structure AnnularSphereCollarDualSystem
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ιs κ : Type) where
  sph : ιs → AnnularCInfFramedSphere M ∅
  sph_inj : ∀ i, Function.Injective (sph i).core
  sph_bij : ∀ (i : ιs) (s : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((sph i).framing (s, v)) ∘ annularSphereLocalFramedMap4D (sph i) s)
        (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1)))
  sph_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (sph i).framing)
  sph_lf : LocallyFinite (fun i => Set.range (sph i).core)
  sph_inter_finite : ∀ i j, i ≠ j → (Set.range (sph i).core ∩ Set.range (sph j).core).Finite
  colTube : κ → BoundaryS1 × Q3Open (1 + 1 / 64) → M
  colTube_open : ∀ k, Topology.IsOpenEmbedding (colTube k)
  colTube_pw : Pairwise (Disjoint on fun k => Set.range (colTube k))
  colTube_lf : LocallyFinite (fun k => Set.range (colTube k))
  colTube_small : ∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (colTube k))
  dual : ιs → AnnularCInfFramedSphere M ∅
  dual_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (dual i).framing)
  s_dual : ιs → SphereS2
  pole : ιs → SphereS2
  dual_hit : ∀ i, (sph i).core (s_dual i) = (dual i).core (pole i)
  chart : ∀ i, SmoothTransverseChart r (chainControlRadius δ_det 4 (by omega)) ∅
    (Set.range (sph i).core) (Set.range (dual i).core) ((sph i).core (s_dual i))
  chart_excl : ∀ i,
    ((⋃ j, Set.range (sph j).core) ∪
      (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) ∩
      (chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
      (chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1)
  dual_unique : ∀ (i : ιs) (x : SphereS2),
    (dual i).core x ∈
      ((⋃ j, Set.range (sph j).core) ∪
        (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) →
    x = pole i
  latR : ιs → ℝ
  latR_pos : ∀ i, 0 < latR i
  merCenter : ιs → Euc 2
  merRad : ιs → ℝ
  merRad_pos : ∀ i, 0 < merRad i
  mer_in : ∀ i, ‖merCenter i‖ ^ 2 + (merRad i) ^ 2 ≤ 1
  meridian : ∀ (i : ιs) (z : BoundaryS1),
    (dual i).core (puncturedSphereCap (pole i) (latR_pos i) (boundaryS1ToD2 z)) =
      (chart i).chart.scaledEmbed (euc2ProdToEuc4 (merCenter i, merRad i • (z : Euc 2)))
  path_to_dual : ∀ (i : ιs) (s₀ : SphereS2),
    (sph i).core s₀ ∉
      ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j).core) ∪
        (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) →
    ∃ α : C(unitInterval, SphereS2),
      α 0 = s₀ ∧ α 1 = s_dual i ∧
      ∀ t : unitInterval, (sph i).core (α t) ∉
        ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j).core) ∪
          (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}))

namespace AnnularSphereCollarDualSystem

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}

def colCore (S : AnnularSphereCollarDualSystem r δ_det ιs κ) (k : κ) : Set M :=
  S.colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}

def ObsCol (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : Set M := ⋃ k : κ, S.colCore k
def ObsSph (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : Set M := ⋃ i : ιs, Set.range (S.sph i).core
def ObsAll (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : Set M := S.ObsSph ∪ S.ObsCol

lemma isCompact_colCore (S : AnnularSphereCollarDualSystem r δ_det ιs κ) (k : κ) :
    IsCompact (S.colCore k) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace (Q3Closed 1) := isCompact_iff_compactSpace.mp (isCompact_Q3Closed 1)
  let inc : BoundaryS1 × Q3Closed 1 → BoundaryS1 × Q3Open (1 + 1 / 64) :=
    fun p => (p.1, ⟨p.2.1, lt_of_le_of_lt (show q3Gauge p.2.1 ≤ 1 from p.2.2) (by norm_num)⟩)
  have hinc : Continuous inc := continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
  have hEq : S.colCore k = Set.range (S.colTube k ∘ inc) := by
    ext y; constructor
    · rintro ⟨⟨θ, z⟩, hz, rfl⟩; exact ⟨(θ, ⟨z.1, hz⟩), rfl⟩
    · rintro ⟨⟨θ, z⟩, rfl⟩; exact ⟨inc (θ, z), z.2, rfl⟩
  rw [hEq]; exact isCompact_range ((S.colTube_open k).continuous.comp hinc)

lemma isClosed_ObsCol (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : IsClosed S.ObsCol :=
  (S.colTube_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion fun k => (S.isCompact_colCore k).isClosed

lemma isClosed_ObsSph (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : IsClosed S.ObsSph := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  exact S.sph_lf.isClosed_iUnion fun i => (isCompact_range (S.sph i).core.continuous).isClosed

lemma isClosed_ObsAll (S : AnnularSphereCollarDualSystem r δ_det ιs κ) : IsClosed S.ObsAll :=
  S.isClosed_ObsSph.union S.isClosed_ObsCol

end AnnularSphereCollarDualSystem

/-- **UNIVERSAL TWO-SCALE `1`-CONNECTEDNESS ON `M \ (Annular S ∪ T ∪ ⋃_k col_k)`
(`isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d`)**:
Non-vacuous annular generalization of `isDeltaEtaOneConnected_compl_spheres_and_collars_4d` —
holds unconditionally for ANY locally finite family of smooth framed 2-spheres (including
non-nullhomotopic belt/attaching 2-spheres `B_i · A_j = δ_{ij}`)! -/
theorem isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius} {ιs κ : Type}
    (S : AnnularSphereCollarDualSystem r δ_det ιs κ)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) < chainControlRadius δ_det 4 (by omega) (r (G u))) :
    ∀ ρ : ControlRadius,
      (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
      IsDeltaEtaOneConnected
        (fun x : {y : M // y ∉ S.ObsAll} => r x.1)
        (chainControlRadius ρ 2 (by omega)) ρ := by
  classical
  let δ_tiny : ControlRadius := chainControlRadius δ_det 4 (by omega)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  intro ρ hδρ γ_sub hγ_small
  let γ : C(BoundaryS1, M) := ⟨fun z => (γ_sub z).1, continuous_subtype_val.comp γ_sub.continuous⟩
  have hγ_avoid : ∀ z : BoundaryS1, γ z ∉ S.ObsAll := fun z => (γ_sub z).2
  obtain ⟨D₀, hD₀_bdy, hD₀_near⟩ := hfill_M γ
  have hD₀_bdy_col : Disjoint (Set.range (fun z : BoundaryS1 => D₀ (boundaryS1ToD2 z))) S.ObsCol := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hmem
    change D₀ (boundaryS1ToD2 z) ∈ S.ObsCol at hmem
    rw [hD₀_bdy z] at hmem; exact hγ_avoid z (Or.inr hmem)
  obtain ⟨D₁, hD₁_noCol, hD₁_bdy_0, hD₁_move⟩ :=
    exists_disc_avoid_codim3_circleTubes_4d S.colTube S.colTube_open S.colTube_pw S.colTube_lf D₀ hD₀_bdy_col
  have hD₁_bdy : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ z := fun z => (hD₁_bdy_0 z).trans (hD₀_bdy z)
  let W_2hop : Set M := {x : M | ∃ (y₀ : M) (z : BoundaryS1),
    dist (r x) (r y₀) < δ_tiny (r x) ∧ dist (r y₀) (r (γ z)) < δ_tiny (r y₀)}
  have hW2hop_open : IsOpen W_2hop := by
    have hEq : W_2hop = ⋃ (y₀ : M), ⋃ (z : BoundaryS1),
        if dist (r y₀) (r (γ z)) < δ_tiny (r y₀) then {x : M | dist (r x) (r y₀) < δ_tiny (r x)} else ∅ := by
      ext x; simp only [W_2hop, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨y₀, z, h1, h2⟩; exact ⟨y₀, z, by rw [ite_eq_left h2]; exact h1⟩
      · rintro ⟨y₀, z, hx⟩; by_cases h2 : dist (r y₀) (r (γ z)) < δ_tiny (r y₀)
        · rw [ite_eq_left h2] at hx; exact ⟨y₀, z, hx, h2⟩
        · rw [ite_eq_right h2] at hx; exact False.elim hx
    rw [hEq]
    refine isOpen_iUnion fun y₀ => isOpen_iUnion fun z => ?_
    split_ifs
    · exact isOpen_lt (hr.dist continuous_const) (δ_tiny.continuous_toFun.comp hr)
    · exact isOpen_empty
  have hD₁_W2 : ∀ u : ClosedD2, D₁ u ∈ W_2hop := fun u => by
    obtain ⟨z, hz⟩ := hD₀_near u
    rcases hD₁_move u with hEq | ⟨k, h0k, h1k⟩
    · refine ⟨D₀ u, z, ?_, hz⟩; rw [hEq, dist_self]; exact δ_tiny.pos _
    · exact ⟨D₀ u, z, S.colTube_small k (D₁ u) h1k (D₀ u) h0k, hz⟩
  obtain ⟨ε_hom, hεhom_pos, hHom_of_close⟩ :=
    exists_close_loop_homotopy_manifold hr (δ := δ_tiny) S.isClosed_ObsAll.isOpen_compl γ hγ_avoid
  let retr : Euc 2 → ClosedD2 := fun x =>
    ⟨(1 / max 1 ‖x‖) • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have hd : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (div_pos zero_lt_one hd), one_div, inv_mul_le_iff₀ hd, mul_one]; exact le_max_right _ _⟩
  have hretr_cont : Continuous retr :=
    ((continuous_const.div (continuous_const.max continuous_norm)
      fun x => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul continuous_id).subtype_mk _
  have hretr_id : ∀ x (hx : x ∈ Metric.closedBall (0 : Euc 2) 1), retr x = ⟨x, hx⟩ := fun x hx =>
    Subtype.ext (by change (1 / max (1 : ℝ) ‖x‖) • x = x; rw [max_eq_left (mem_closedBall_zero_iff.mp hx), div_one, one_smul])
  let D₁_ext : Euc 2 → M := fun x => D₁ (retr x)
  have hD₁ext_cont : Continuous D₁_ext := D₁.continuous.comp hretr_cont
  have hD₁ext_W : D₁_ext '' Metric.closedBall (0 : Euc 2) 1 ⊆ W_2hop ∩ S.ObsColᶜ := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨hD₁_W2 (retr x), Set.disjoint_left.mp hD₁_noCol ⟨retr x, rfl⟩⟩
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy⟩ := lebesgue_number_lemma_of_metric (isCompact_range γ.continuous)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl)
    (fun _ ⟨z, hz⟩ => mem_iUnion.mpr ⟨(), hz ▸ hγ_avoid z⟩)
  let ε_sm : ℝ := min (ε_hom / 2) (ε_bdy / 2)
  have hεsm_pos : 0 < ε_sm := lt_min (half_pos hεhom_pos) (half_pos hεbdy_pos)
  obtain ⟨D_sm, V, hV_open, hCB_V, _, hDsm_cont, hDsm_sm, _, hDsm_W, hDsm_close⟩ :=
    exists_rel_smooth_approx_manifold (k := 2) (n := 4) hD₁ext_cont (isCompact_closedBall (0 : Euc 2) 1)
      (hW2hop_open.inter S.isClosed_ObsCol.isOpen_compl) hD₁ext_W
      isClosed_empty isOpen_empty Subset.rfl (fun _ h => False.elim h) hεsm_pos
  have hDsm_bdy_dist : ∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε_sm := fun z => by
    have hz1 : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (le_of_eq (norm_eq_one_of_boundaryS1 z))
    have heq : D₁_ext z.1 = γ z := by change D₁ (retr z.1) = γ z; rw [hretr_id z.1 hz1]; exact hD₁_bdy z
    rw [← heq]; exact hDsm_close z.1 hz1
  have hDsm_bdy_avoid : ∀ z : BoundaryS1, D_sm z.1 ∈ S.ObsAllᶜ := fun z => by
    obtain ⟨_, hball⟩ := hεbdy (γ z) ⟨z, rfl⟩
    exact hball (lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_right _ _).trans (by linarith)))
  obtain ⟨δ_an, hδan_pos, hδan⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Euc 2) 1)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl.preimage hDsm_cont)
    (fun x hx => mem_iUnion.mpr ⟨(), hDsm_bdy_avoid ⟨x, hx⟩⟩)
  let r_in : ℝ := max (3 / 4) (1 - δ_an / 2)
  have hrin_gt : 1 / 2 < r_in := lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) (le_max_left _ _)
  have hrin_lt1 : r_in < 1 := max_lt (by norm_num) (by linarith)
  let A_ring : Set (Euc 2) := {x : Euc 2 | r_in ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAring_cpt : IsCompact A_ring :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hDsm_ring : D_sm '' A_ring ⊆ S.ObsAllᶜ := by
    rintro _ ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hxlo; linarith
    let z : Euc 2 := ‖x‖⁻¹ • x
    have hz_sph : z ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    obtain ⟨_, hball⟩ := hδan z hz_sph; apply hball
    rw [Metric.mem_ball, dist_eq_norm, show x - z = (1 - ‖x‖⁻¹) • x by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs]
    have h1le : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hx_ne)).mpr hxhi
    rw [abs_of_nonpos (sub_nonpos.mpr h1le), neg_sub, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_mul]
    have h2 : 1 - δ_an / 2 ≤ r_in := le_max_right _ _; linarith
  have hDsm_cpt : IsCompact (D_sm '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).image hDsm_cont
  have hlf_open : ∀ m : M, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      {i : ιs | (Set.range (S.sph i).core ∩ U).Nonempty}.Finite := fun m => by
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := S.sph_lf m
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    exact ⟨U, hU_open, hmU, hU₀_fin.subset fun i ⟨y, hy1, hy2⟩ => ⟨y, hy1, hU_sub hy2⟩⟩
  choose U_lf hUlf_open hUlf_mem hUlf_fin using hlf_open
  obtain ⟨F_cov, _, hFcov_fin, hFcov_sub⟩ := hDsm_cpt.elim_finite_subcover_image
    (fun m _ => hUlf_open m) (fun m hm => mem_iUnion₂.mpr ⟨m, hm, hUlf_mem m⟩)
  let V_cov : Set M := ⋃ m ∈ F_cov, U_lf m
  have hVcov_open : IsOpen V_cov := isOpen_biUnion fun m _ => hUlf_open m
  have hS_hit_fin : {i : ιs | (Set.range (S.sph i).core ∩ V_cov).Nonempty}.Finite := by
    refine (hFcov_fin.biUnion fun m _ => hUlf_fin m).subset ?_
    rintro i ⟨y, hy1, hy2⟩; rcases mem_iUnion₂.mp hy2 with ⟨m, hmF, hym⟩
    exact mem_iUnion₂.mpr ⟨m, hmF, y, hy1, hym⟩
  let S_hit : Finset ιs := hS_hit_fin.toFinset
  let r₁ : ℝ := (2 * r_in + 1) / 3
  let r₂ : ℝ := (r_in + 2) / 3
  have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr2_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  have hV_r2 : Metric.closedBall (0 : Euc 2) r₂ ⊆ V := (Metric.closedBall_subset_closedBall hr2_lt1.le).trans hCB_V
  obtain ⟨ε_open, hεopen_pos, hεopen⟩ := lebesgue_number_lemma_of_metric hDsm_cpt
    (fun _ : Unit => (hW2hop_open.inter S.isClosed_ObsCol.isOpen_compl).inter hVcov_open)
    (fun y hy => mem_iUnion.mpr ⟨(), ⟨by rcases hy with ⟨x, hx, rfl⟩; exact hDsm_W x hx, hFcov_sub hy⟩⟩)
  obtain ⟨ε_ring, hεring_pos, hεring⟩ := lebesgue_number_lemma_of_metric (hAring_cpt.image hDsm_cont)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl) (fun y hy => mem_iUnion.mpr ⟨(), hDsm_ring hy⟩)
  let ε_pert : ℝ := min ε_open ε_ring
  have hεpert_pos : 0 < ε_pert := lt_min hεopen_pos hεring_pos
  let nS : ℕ := S_hit.card
  let eS : Fin nS ≃ S_hit := (Fintype.equivFinOfCardEq (Fintype.card_coe S_hit)).symm
  let B : ℕ := 2 * nS
  let surf : Fin B → Euc 2 → M := fun j u =>
    if j.1 % 2 = 0 then (S.sph (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemispherePlus u, (0 : Euc 2))
    else (S.sph (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))
  have hsurf_sm : ∀ j : Fin B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) := fun j => by
    dsimp only [surf]; split_ifs
    · exact (S.sph _).contMDiffOn_extMap.comp_contMDiff
        (contDiff_sphereS2HemispherePlus.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        ⟨fun h0 => by
          dsimp only at h0
          have h1 := mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
          rw [h0, norm_zero] at h1; norm_num at h1, trivial⟩
    · have hminus_sm : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented := by
        unfold sphereS2HemisphereMinusOriented
        refine contDiff_sphereS2HemisphereMinus.comp ?_
        have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
          refine contDiff_pi.mpr fun i => ?_
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
      exact (S.sph _).contMDiffOn_extMap.comp_contMDiff
        (hminus_sm.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        ⟨fun h0 => by
          dsimp only at h0
          unfold sphereS2HemisphereMinusOriented at h0
          have h1 := mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere (WithLp.toLp 2 ![u 0, -u 1]))
          rw [h0, norm_zero] at h1; norm_num at h1, trivial⟩
  let P_pts : Set M := ⋃ i ∈ S_hit, ⋃ j ∈ S_hit,
    if i = j then (∅ : Set M) else Set.range (S.sph i).core ∩ Set.range (S.sph j).core
  have hP_fin : P_pts.Finite := S_hit.finite_toSet.biUnion fun i _ => S_hit.finite_toSet.biUnion fun j _ => by
    split_ifs with hij; exact Set.finite_empty; exact S.sph_inter_finite i j hij
  obtain ⟨D_tr, hDtr_sm, hDtr_fix, hDtr_close, hDtr_trans, hDtr_noP, _⟩ :=
    exists_rel_transverse_smooth_pert_2_4 hr1_lt_r2 hV_open hV_r2 hDsm_sm hsurf_sm hP_fin
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c) hεpert_pos
  have hDtr_W : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ (W_2hop ∩ S.ObsColᶜ) ∩ V_cov := fun x hx => by
    obtain ⟨_, hball⟩ := hεopen (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_left _ _))
  have hDtr_ring : ∀ x ∈ A_ring, D_tr x ∈ S.ObsAllᶜ := fun x hx => by
    obtain ⟨_, hball⟩ := hεring (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_right _ _))
  have hDtr_bdy_eq : ∀ z : BoundaryS1, D_tr z.1 = D_sm z.1 := fun z =>
    hDtr_fix z.1 fun hb => by
      have hlt : ‖(z : Euc 2)‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb
      linarith [norm_eq_one_of_boundaryS1 z]
  have hX_sub_r1 : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ S.ObsSph →
      x ∈ Metric.ball (0 : Euc 2) r₁ := fun x hx hhit => by
    rw [Metric.mem_ball, dist_zero_right]; by_contra hge; push Not at hge
    exact hDtr_ring x ⟨by dsimp only [r₁] at hge; linarith, mem_closedBall_zero_iff.mp hx⟩ (Or.inl hhit)
  have hX_fin : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ S.ObsSph}.Finite := by
    have hsub : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ S.ObsSph} ⊆
        ⋃ j : Fin B, Prod.fst '' {p : Euc 2 × Euc 2 |
          p.1 ∈ Metric.closedBall (0 : Euc 2) r₁ ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr p.1 = surf j p.2} := by
      rintro x ⟨hx1, hsph⟩
      have hxr1 : x ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.ball_subset_closedBall (hX_sub_r1 x hx1 hsph)
      rcases mem_iUnion.mp hsph with ⟨i, s, hsi⟩
      have hi_hit : i ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr x, ⟨s, hsi⟩, (hDtr_W x hx1).2⟩
      let idx : Fin nS := eS.symm ⟨i, hi_hit⟩
      have hidx_eq : (eS idx).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi_hit⟩)
      have hhem : ∃ u ∈ Metric.closedBall (0 : Euc 2) 1,
          sphereS2HemispherePlus u = s.1 ∨ sphereS2HemisphereMinusOriented u = s.1 := by
        have hsq : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hcov := sphereLocalParam4D_apply_coord s
        refine ⟨sphereLocalCoord4D s, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          by_cases hz : 0 ≤ s.1 2
          · have hpos : 0 < 1 + s.1 2 := by linarith
            have hn2 : ‖sphereLocalCoord4D s‖ ^ 2 = (1 - s.1 2) / (1 + s.1 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [sphereLocalCoord4D, hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              field_simp [hpos.ne']; nlinarith
            have hle1 : ‖sphereLocalCoord4D s‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
            nlinarith [norm_nonneg (sphereLocalCoord4D s)]
          · push Not at hz
            have hpos : 0 < 1 - s.1 2 := by linarith
            have hn2 : ‖sphereLocalCoord4D s‖ ^ 2 = (1 + s.1 2) / (1 - s.1 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [sphereLocalCoord4D, not_le.mpr hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
              field_simp [hpos.ne']; nlinarith
            have hle1 : ‖sphereLocalCoord4D s‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
            nlinarith [norm_nonneg (sphereLocalCoord4D s)]
        · unfold sphereLocalParam4D at hcov
          split_ifs at hcov
          · exact Or.inl hcov
          · exact Or.inr hcov
      obtain ⟨u, hu1, hpm⟩ := hhem
      rcases hpm with hplus | hminus
      · let j : Fin B := ⟨2 * idx.1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : j.1 % 2 = 0 := Nat.mul_mod_right 2 idx.1
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change 2 * idx.1 / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_left hmod, hdiv, hidx_eq, hplus, ← hsi]
        exact ((S.sph i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
      · let j : Fin B := ⟨2 * idx.1 + 1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : ¬ (j.1 % 2 = 0) := by change ¬ ((2 * idx.1 + 1) % 2 = 0); omega
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change (2 * idx.1 + 1) / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_right hmod, hdiv, hidx_eq, hminus, ← hsi]
        exact ((S.sph i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
    refine (Set.finite_iUnion fun j : Fin B => Set.Finite.image Prod.fst ?_).subset hsub
    exact finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
      (isCompact_closedBall (0 : Euc 2) r₁) hV_open
      ((Metric.closedBall_subset_closedBall hr1_lt_r2.le).trans hV_r2) hDtr_sm
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (fun _ _ => mem_univ _) (hsurf_sm j).contMDiffOn
      (hDtr_trans j)
  let Xfin : Finset (Euc 2) := hX_fin.toFinset
  let m : ℕ := Xfin.card
  let eX : Fin m ≃ Xfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Xfin)).symm
  let x_hit : Fin m → Euc 2 := fun k => (eX k).1
  have hx_hit_inj : Function.Injective x_hit := fun k₁ k₂ h => eX.injective (Subtype.ext h)
  have hx_hit_mem : ∀ k : Fin m, x_hit k ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr (x_hit k) ∈ S.ObsSph :=
    fun k => hX_fin.mem_toFinset.mp (eX k).2
  have hx_hit_ball : ∀ k : Fin m, x_hit k ∈ Metric.ball (0 : Euc 2) r₁ :=
    fun k => hX_sub_r1 (x_hit k) (hx_hit_mem k).1 (hx_hit_mem k).2
  have hhit_data : ∀ k : Fin m, ∃ (i : ιs) (s₀ : SphereS2),
      D_tr (x_hit k) = (S.sph i).core s₀ ∧
      (S.sph i).core s₀ ∉ ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) ∪ S.ObsCol) := fun k => by
    rcases mem_iUnion.mp (hx_hit_mem k).2 with ⟨i, s₀, hs₀⟩
    refine ⟨i, s₀, hs₀.symm, ?_⟩
    rintro (hother | hcol)
    · rcases mem_iUnion₂.mp hother with ⟨j, hji, s₁, hs₁⟩
      have hi_hit : i ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr (x_hit k), ⟨s₀, hs₀⟩, (hDtr_W (x_hit k) (hx_hit_mem k).1).2⟩
      have hj_hit : j ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr (x_hit k), ⟨s₁, hs₁.trans hs₀⟩, (hDtr_W (x_hit k) (hx_hit_mem k).1).2⟩
      have hP_mem : D_tr (x_hit k) ∈ P_pts :=
        mem_iUnion₂.mpr ⟨i, hi_hit, mem_iUnion₂.mpr ⟨j, hj_hit, by rw [ite_eq_right (Ne.symm hji)]; exact ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁.trans hs₀⟩⟩⟩⟩
      exact hDtr_noP (x_hit k) (Metric.ball_subset_closedBall (hx_hit_ball k)) hP_mem
    · exact (hDtr_W (x_hit k) (hx_hit_mem k).1).1.2 (hs₀ ▸ hcol)
  choose hit_i hit_s hhit_eq hhit_notOther using hhit_data
  have hnbhd_each : ∀ k : Fin m, ∃ W_k : Set M, IsOpen W_k ∧ D_tr (x_hit k) ∈ W_k ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_k) → (∀ z : BoundaryS1, γ_loc z ∉ S.ObsAll) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range (S.sph (hit_i k)).framing ∪ (S.chart (hit_i k)).chart.imgBall ∪
            Set.range (S.dual (hit_i k)).core ∧
          Disjoint (Set.range H) S.ObsAll := fun k => by
    let i := hit_i k
    let Obs_other_i : Set M := (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) ∪ S.ObsCol
    have hObs_eq : Obs_other_i ∪ Set.range (S.sph i).core = S.ObsAll := by
      ext y; simp only [Obs_other_i, AnnularSphereCollarDualSystem.ObsAll, AnnularSphereCollarDualSystem.ObsSph,
        mem_union, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ((⟨j, _, hj⟩ | hc) | hi); exact Or.inl ⟨j, hj⟩; exact Or.inr hc; exact Or.inl ⟨i, hi⟩
      · rintro (⟨j, hj⟩ | hc)
        · by_cases hji : j = i; exact Or.inr (hji ▸ hj); exact Or.inl (Or.inl ⟨j, hji, hj⟩)
        · exact Or.inl (Or.inr hc)
    have hObs_other_cl : IsClosed Obs_other_i := by
      have hlf_o : LocallyFinite (fun j : ιs => if j ≠ i then Set.range (S.sph j).core else ∅) :=
        S.sph_lf.subset fun j => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
      have hEq_u : (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) =
          ⋃ j : ιs, if j ≠ i then Set.range (S.sph j).core else ∅ := by
        ext y; simp only [mem_iUnion, mem_ofPred_eq]; constructor
        · rintro ⟨j, hj, hy⟩; exact ⟨j, by rw [ite_eq_left hj]; exact hy⟩
        · rintro ⟨j, hy⟩; by_cases hj : j ≠ i
          · rw [ite_eq_left hj] at hy; exact ⟨j, hj, hy⟩
          · rw [ite_eq_right hj] at hy; exact False.elim hy
      dsimp only [Obs_other_i]; rw [hEq_u]
      exact (hlf_o.isClosed_iUnion fun j => by
        split_ifs; exact (isCompact_range (S.sph j).core.continuous).isClosed; exact isClosed_empty).union S.isClosed_ObsCol
    obtain ⟨α, hα0, hα1, hα_avoid⟩ := S.path_to_dual i (hit_s k) (hhit_notOther k)
    obtain ⟨W_k, hWk_open, hWk_mem, hWk_cap⟩ :=
      exists_meridional_cap_for_annularSphere_crossing (S.sph i) (S.dual i) (S.sph_inj i) (S.sph_bij i)
        hObs_other_cl (hit_s k) (S.s_dual i) (S.pole i) (S.dual_hit i) (S.chart i)
        (by rw [hObs_eq]; exact S.chart_excl i)
        (fun x hx => S.dual_unique i x (by change (S.dual i).core x ∈ S.ObsAll; rw [← hObs_eq]; exact hx))
        (S.latR_pos i) (S.merCenter i) (S.merRad_pos i) (S.mer_in i) (S.meridian i) α hα0 hα1 hα_avoid
    refine ⟨W_k, hWk_open, (hhit_eq k).symm ▸ hWk_mem, fun γ_loc hγW hγav => ?_⟩
    obtain ⟨H, hHb, hHran, hHdisj⟩ := hWk_cap γ_loc hγW (fun z hmem => hγav z (hObs_eq ▸ hmem))
    exact ⟨H, hHb, hHran, hObs_eq ▸ hHdisj⟩
  choose W_k hWk_open hWk_mem hWk_cap using hnbhd_each
  let D_tr_disc : C(ClosedD2, M) :=
    ⟨fun w => D_tr w.1, continuousOn_iff_continuous_domRestrict.mp (hDtr_sm.continuousOn.mono hCB_V)⟩
  have hrad_each : ∀ k : Fin m, ∃ ρk : ℝ, 0 < ρk ∧
      Metric.closedBall (x_hit k) ρk ⊆ Metric.ball (0 : Euc 2) r₁ ∧
      (∀ k' : Fin m, k' ≠ k → 2 * ρk < dist (x_hit k) (x_hit k')) ∧
      D_tr '' Metric.closedBall (x_hit k) ρk ⊆ W_k k := fun k => by
    have hDtr_at : ContinuousAt D_tr (x_hit k) :=
      hDtr_sm.continuousOn.continuousAt (hV_open.mem_nhds (hCB_V (hx_hit_mem k).1))
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (x_hit k) (hx_hit_ball k)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp (hWk_open k) (D_tr (x_hit k)) (hWk_mem k)
    obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := Metric.continuousAt_iff.mp hDtr_at ρ₂ hρ₂_pos
    let S_ne : Finset (Fin m) := Finset.univ.filter (fun k' => k' ≠ k)
    have hsep : ∃ d_sep > 0, ∀ k' : Fin m, k' ≠ k → d_sep ≤ dist (x_hit k) (x_hit k') := by
      by_cases hne : S_ne.Nonempty
      · refine ⟨S_ne.inf' hne (fun k' => dist (x_hit k) (x_hit k')), ?_, fun k' hk' =>
            Finset.inf'_le (fun j => dist (x_hit k) (x_hit j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)⟩
        exact (Finset.lt_inf'_iff hne).mpr fun k' hk' =>
          dist_pos.mpr fun hEq => (Finset.mem_filter.mp hk').2 (hx_hit_inj hEq.symm)
      · exact ⟨1, zero_lt_one, fun k' hk' => False.elim (hne ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩⟩)⟩
    obtain ⟨d_sep, hdsep_pos, hdsep⟩ := hsep
    let ρk : ℝ := min (min (ρ₁ / 2) (ρ₃ / 2)) (d_sep / 3)
    have hρk_pos : 0 < ρk := lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₃_pos)) (by positivity)
    refine ⟨ρk, hρk_pos, (Metric.closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (by linarith))).trans hρ₁,
      fun k' hk' => by have h1 : ρk ≤ d_sep / 3 := min_le_right _ _; have h2 := hdsep k' hk'; linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; apply hρ₂; apply hρ₃
    have h1 : dist y (x_hit k) ≤ ρk := Metric.mem_closedBall.mp hy
    have h2 : ρk ≤ ρ₃ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  choose ρ_k hρk_pos hρk_in hρk_sep hρk_W using hrad_each
  have hB_in_open : ∀ k : Fin m, Metric.closedBall (x_hit k) (ρ_k k) ⊆ OpenD2 := fun k =>
    (hρk_in k).trans (Metric.ball_subset_ball (hr1_lt_r2.trans hr2_lt1).le)
  have hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (x_hit k₁) (ρ_k k₁)) (Metric.closedBall (x_hit k₂) (ρ_k k₂))) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 : dist y (x_hit k₁) ≤ ρ_k k₁ := Metric.mem_closedBall.mp hy1
    have h2 : dist y (x_hit k₂) ≤ ρ_k k₂ := Metric.mem_closedBall.mp hy2
    have htri : dist (x_hit k₁) (x_hit k₂) ≤ dist (x_hit k₁) y + dist y (x_hit k₂) := dist_triangle _ _ _
    rw [dist_comm (x_hit k₁) y] at htri
    have hs1 := hρk_sep k₁ k₂ hne.symm; have hs2 := hρk_sep k₂ k₁ hne; rw [dist_comm] at hs2; linarith
  have hcap_each : ∀ k : Fin m, ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) =
        D_tr_disc ⟨x_hit k + ρ_k k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩) ∧
      Set.range H ⊆ Set.range (S.sph (hit_i k)).framing ∪ (S.chart (hit_i k)).chart.imgBall ∪
        Set.range (S.dual (hit_i k)).core ∧
      Disjoint (Set.range H) S.ObsAll := fun k => by
    let ptFn : BoundaryS1 → ClosedD2 := fun z =>
      ⟨x_hit k + ρ_k k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩
    let γ_loc : C(BoundaryS1, M) :=
      ⟨fun z => D_tr_disc (ptFn z),
        D_tr_disc.continuous.comp (Continuous.subtype_mk
          (continuous_const.add (continuous_subtype_val.const_smul (ρ_k k))) _)⟩
    refine hWk_cap k γ_loc (fun z => hρk_W k ⟨(ptFn z).1, by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
          norm_eq_one_of_boundaryS1, mul_one], rfl⟩) (fun z hmem => ?_)
    rcases hmem with hsph | hcol
    · have hxmem : (ptFn z).1 ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨(ptFn z).2, hsph⟩
      let k' : Fin m := eX.symm ⟨(ptFn z).1, hxmem⟩
      have hk'_eq : x_hit k' = (ptFn z).1 := congrArg Subtype.val (eX.apply_symm_apply ⟨(ptFn z).1, hxmem⟩)
      by_cases hkk : k' = k
      · rw [hkk] at hk'_eq
        have h0 : ρ_k k • (z : Euc 2) = 0 := by simpa [ptFn] using congrArg (fun v : Euc 2 => v - x_hit k) hk'_eq.symm
        have hnorm : ρ_k k = 0 := by
          have := congrArg norm h0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one, norm_zero] at this
          exact this
        linarith [hρk_pos k]
      · have h1 : (ptFn z).1 ∈ Metric.closedBall (x_hit k') (ρ_k k') := by
          rw [← hk'_eq]; exact Metric.mem_closedBall_self (hρk_pos k').le
        have h2 : (ptFn z).1 ∈ Metric.closedBall (x_hit k) (ρ_k k) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
            norm_eq_one_of_boundaryS1, mul_one]
        exact Set.disjoint_left.mp (hB_pw hkk) h1 h2
    · exact (hDtr_W (ptFn z).1 (ptFn z).2).1.2 hcol
  choose H_k hHk_bdy hHk_ran hHk_disj using hcap_each
  obtain ⟨D_cap, hDcap_bdy, hDcap_out, hDcap_in⟩ :=
    paste_disc_meridional_caps_b5d D_tr_disc x_hit ρ_k hρk_pos hB_in_open hB_pw H_k hHk_bdy
  let γ_tr : C(BoundaryS1, M) := ⟨fun z => D_cap (boundaryS1ToD2 z), D_cap.continuous.comp continuous_boundaryS1ToD2⟩
  have hγtr_close : ∀ z : BoundaryS1, dist (γ_tr z) (γ z) < ε_hom := fun z => by
    change dist (D_cap (boundaryS1ToD2 z)) (γ z) < ε_hom
    rw [hDcap_bdy z]; change dist (D_tr z.1) (γ z) < ε_hom; rw [hDtr_bdy_eq z]
    exact lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_left _ _).trans (by linarith))
  obtain ⟨H_hom, hH0, hH1, hH_avoid, hH_near⟩ := hHom_of_close γ_tr hγtr_close
  obtain ⟨D_final, hDfin_bdy, hDfin_cases⟩ := glue_disc_and_boundary_homotopy_b5d D_cap γ H_hom hH0 hH1
  have hDcap_avoid : ∀ w : ClosedD2, D_cap w ∉ S.ObsAll := fun w hmem => by
    by_cases hex : ∃ k : Fin m, (w : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
    · rcases hex with ⟨k, hwk⟩
      exact Set.disjoint_left.mp (hHk_disj k) (hDcap_in k w (Metric.ball_subset_closedBall hwk)) hmem
    · push Not at hex; rw [hDcap_out w hex] at hmem
      rcases hmem with hsph | hcol
      · have hwX : (w : Euc 2) ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨w.2, hsph⟩
        let k : Fin m := eX.symm ⟨(w : Euc 2), hwX⟩
        exact hex k ((congrArg Subtype.val (eX.apply_symm_apply ⟨(w : Euc 2), hwX⟩)) ▸ Metric.mem_ball_self (hρk_pos k))
      · exact (hDtr_W w.1 w.2).1.2 hcol
  have hDfin_avoid : ∀ w : ClosedD2, D_final w ∉ S.ObsAll := fun w => by
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]; exact hDcap_avoid u
    · rw [← hsz]; exact hH_avoid s z
  have hDfin_near : ∀ w : ClosedD2, ∃ z : BoundaryS1,
      dist (r (D_final w)) (r (γ z)) < chainControlRadius ρ 2 (by omega) (r (D_final w)) := fun w => by
    have h4step : ∀ (x₀ x₁ x₂ x₃ x₄ : HalfLine),
        dist x₀ x₁ < δ_tiny x₀ → dist x₁ x₂ < δ_tiny x₁ →
        dist x₂ x₃ < δ_tiny x₂ → dist x₃ x₄ < δ_tiny x₃ →
        dist x₀ x₄ < chainControlRadius ρ 2 (by omega) x₀ := fun x₀ x₁ x₂ x₃ x₄ h1 h2 h3 h4 =>
      lt_of_lt_of_le (four_step_proximity_lt_delta_b5d h1 h2 h3 h4) (hδρ x₀)
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]
      by_cases hex : ∃ k : Fin m, (u : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
      · rcases hex with ⟨k, huk⟩
        let y := D_cap u; let i := hit_i k; let q_k := D_tr (x_hit k); let p_dual := (S.sph i).core (S.s_dual i)
        obtain ⟨y₀, z, hy1, hy2⟩ := (hDtr_W (x_hit k) (hx_hit_mem k).1).1.1
        have hqk_fr : q_k ∈ Set.range (S.sph i).framing := by
          rw [show q_k = (S.sph i).core (hit_s k) from hhit_eq k]
          exact ⟨(hit_s k, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_fr : p_dual ∈ Set.range (S.sph i).framing := ⟨(S.s_dual i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_chart : p_dual ∈ (S.chart i).chart.imgBall :=
          (S.chart i).chart.scaledEmbed_subset_imgBall
            (by linarith [(S.chart i).scale_four, (S.chart i).chart.scale_pos])
            ⟨0, mem_closedBall_self zero_le_one, (S.chart i).center_eq⟩
        have hpd_dual : p_dual ∈ Set.range (S.dual i).framing := by
          change (S.sph i).core (S.s_dual i) ∈ Set.range (S.dual i).framing
          rw [S.dual_hit i]; exact ⟨(S.pole i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        rcases hHk_ran k (hDcap_in k u (Metric.ball_subset_closedBall huk)) with (hyS | hyC) | hyD
        · exact ⟨z, h4step (r y) (r q_k) (r y₀) (r (γ z)) (r (γ z))
            (S.sph_small i y hyS q_k hqk_fr) hy1 hy2 (by rw [dist_self]; exact δ_tiny.pos _)⟩
        · exact ⟨z, h4step (r y) (r p_dual) (r q_k) (r y₀) (r (γ z))
            ((S.chart i).imgBall_small y hyC p_dual hpd_chart) (S.sph_small i p_dual hpd_fr q_k hqk_fr) hy1 hy2⟩
        · exact ⟨z, h4step (r y) (r p_dual) (r q_k) (r y₀) (r (γ z))
            (S.dual_small i y ((S.dual i).range_core_subset hyD) p_dual hpd_dual)
            (S.sph_small i p_dual hpd_fr q_k hqk_fr) hy1 hy2⟩
      · push Not at hex; rw [hDcap_out u hex]
        obtain ⟨y₀, z, hy1, hy2⟩ := (hDtr_W u.1 u.2).1.1
        exact ⟨z, h4step (r (D_tr u.1)) (r y₀) (r (γ z)) (r (γ z)) (r (γ z))
          hy1 hy2 (by rw [dist_self]; exact δ_tiny.pos _) (by rw [dist_self]; exact δ_tiny.pos _)⟩
    · rw [← hsz]; obtain ⟨z₀, hz₀⟩ := hH_near s z
      exact ⟨z₀, lt_of_lt_of_le hz₀ ((chainControlRadius_le_self δ_det (by omega) _).trans (hδρ _))⟩
  refine ⟨⟨fun w => ⟨D_final w, hDfin_avoid w⟩, Continuous.subtype_mk D_final.continuous hDfin_avoid⟩,
    fun z => Subtype.ext (hDfin_bdy z), hasControlDiameter_of_three_step_loopFill hγ_small hDfin_near⟩

/-- Unconditional controlled continuous inner Whitney disc in `M \ S_sys.ObsAll` for an
`AnnularSphereCollarDualSystem` agreeing identically with `φ ∘ whitneyInnerCoreEuc4` on `{ρ₀ ≤ ‖u‖ ≤ 1}`! -/
theorem exists_controlled_inner_disc_in_compl_annularObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius} {ιs κ : Type}
    (S_sys : AnnularSphereCollarDualSystem r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) ιs κ)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius
              (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega))
              4 (by omega) (r (G u)))
    {Ω : Set Euc4} {φ : Euc4 → M} (hφ_cont : ContinuousOn φ Ω)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_lt1 : ρ₀ < 1)
    (hcollar_in_Ω : ∀ u : ClosedD2, ρ₀ ≤ ‖(u : Euc 2)‖ → whitneyInnerCoreEuc4 u.1 ∈ Ω)
    (hcollar_avoid : ∀ u : ClosedD2, ρ₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 →
      φ (whitneyInnerCoreEuc4 u.1) ∉ S_sys.ObsAll)
    (hcollar_small : HasControlDiameter r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega))
      (φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}))) :
    ∃ D_tot : C(ClosedD2, M),
      (∀ u : ClosedD2, ρ₀ ≤ ‖(u : Euc 2)‖ → D_tot u = φ (whitneyInnerCoreEuc4 u.1)) ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → D_tot u ∉ S_sys.ObsAll) ∧
      HasControlDiameter r δ_det (Set.range D_tot) := by
  let δ_half : ControlRadius := chainControlRadius δ_det 2 (by omega)
  let δ_circ : ControlRadius := chainControlRadius δ_half 2 (by omega)
  have hcirc_le_half : ∀ x : HalfLine, δ_circ x ≤ δ_half x := fun x => by
    have h1 := chainControlRadius_le δ_half (N := 2) (by omega) x
    have hpos := δ_half.pos x
    dsimp only [δ_circ]; linarith
  have h1c_compl : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S_sys.ObsAll} => r x.1) δ_circ δ_half :=
    isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d hr S_sys hfill_M δ_half (fun _ => le_rfl)
  let scaleZ : BoundaryS1 → ClosedD2 := fun z =>
    ⟨ρ₀ • (z : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        norm_eq_one_of_boundaryS1 z, mul_one]; exact hρ₀_lt1.le⟩
  have hscaleZ_norm : ∀ z : BoundaryS1, ‖(scaleZ z : Euc 2)‖ = ρ₀ := fun z => by
    change ‖ρ₀ • (z : Euc 2)‖ = ρ₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, norm_eq_one_of_boundaryS1 z, mul_one]
  let γ_in : C(BoundaryS1, {y : M // y ∉ S_sys.ObsAll}) :=
    ⟨fun z => ⟨φ (whitneyInnerCoreEuc4 (scaleZ z).1),
        hcollar_avoid (scaleZ z) (le_of_eq (hscaleZ_norm z).symm) ((hscaleZ_norm z).symm ▸ hρ₀_lt1)⟩,
      Continuous.subtype_mk
        (hφ_cont.comp_continuous
          (contDiff_whitneyInnerCoreEuc4.continuous.comp
            ((continuous_const_smul ρ₀).comp continuous_subtype_val))
          (fun z => hcollar_in_Ω (scaleZ z) (le_of_eq (hscaleZ_norm z).symm))) _⟩
  have hγ_small : HasControlDiameter (fun x : {y : M // y ∉ S_sys.ObsAll} => r x.1) δ_circ (Set.range γ_in) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hcollar_small _ ⟨whitneyInnerCoreEuc4 (scaleZ z₁).1,
        ⟨(scaleZ z₁).1, ⟨le_of_eq (hscaleZ_norm z₁).symm, (hscaleZ_norm z₁).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
      _ ⟨whitneyInnerCoreEuc4 (scaleZ z₂).1,
        ⟨(scaleZ z₂).1, ⟨le_of_eq (hscaleZ_norm z₂).symm, (hscaleZ_norm z₂).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
  obtain ⟨D_in, hDin_bdy, hDin_small⟩ := h1c_compl γ_in hγ_small
  let D_fun : ClosedD2 → M := fun u =>
    if hu : ‖(u : Euc 2)‖ ≤ ρ₀ then
      (D_in ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩).1
    else φ (whitneyInnerCoreEuc4 u.1)
  have hD_cont : Continuous D_fun := by
    let F₁ : Set ClosedD2 := {u | ‖(u : Euc 2)‖ ≤ ρ₀}
    let F₂ : Set ClosedD2 := {u | ρ₀ ≤ ‖(u : Euc 2)‖}
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext u; simp only [mem_union, mem_univ, iff_true, F₁, F₂, mem_ofPred_eq]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)
      (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₁.domRestrict D_fun = fun u : F₁ =>
          (D_in ⟨(1 / ρ₀) • (u.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
              one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact u.2⟩).1 := funext fun u => dite_eq_left u.2
      rw [hEq]
      exact continuous_subtype_val.comp (D_in.continuous.comp
        (Continuous.subtype_mk ((continuous_const_smul (1 / ρ₀)).comp
          (continuous_subtype_val.comp continuous_subtype_val)) _))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₂.domRestrict D_fun = fun u : F₂ => φ (whitneyInnerCoreEuc4 u.1.1) := by
        funext u; change D_fun u.1 = φ (whitneyInnerCoreEuc4 u.1.1); unfold D_fun
        by_cases hle : ‖(u.1 : Euc 2)‖ ≤ ρ₀
        · rw [dite_eq_left hle]
          have hnorm_eq : ‖(u.1 : Euc 2)‖ = ρ₀ := le_antisymm hle u.2
          let z : BoundaryS1 := ⟨(1 / ρ₀) • (u.1 : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
              hnorm_eq, one_div, inv_mul_cancel₀ hρ₀_pos.ne']⟩
          rw [show (⟨(1 / ρ₀) • (u.1 : Euc 2), _⟩ : ClosedD2) = boundaryS1ToD2 z from Subtype.ext rfl, hDin_bdy z]
          change φ (whitneyInnerCoreEuc4 (ρ₀ • ((1 / ρ₀) • (u.1 : Euc 2)))) = _
          rw [smul_smul, one_div, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
        · rw [dite_eq_right hle]
      rw [hEq]
      exact hφ_cont.comp_continuous
        (contDiff_whitneyInnerCoreEuc4.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun u => hcollar_in_Ω u.1 u.2)
  have hD_col : ∀ u : ClosedD2, ρ₀ ≤ ‖(u : Euc 2)‖ → D_fun u = φ (whitneyInnerCoreEuc4 u.1) := fun u hu => by
    unfold D_fun
    by_cases hle : ‖(u : Euc 2)‖ ≤ ρ₀
    · rw [dite_eq_left hle]
      have hnorm_eq : ‖(u : Euc 2)‖ = ρ₀ := le_antisymm hle hu
      let z : BoundaryS1 := ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          hnorm_eq, one_div, inv_mul_cancel₀ hρ₀_pos.ne']⟩
      rw [show (⟨(1 / ρ₀) • (u : Euc 2), _⟩ : ClosedD2) = boundaryS1ToD2 z from Subtype.ext rfl, hDin_bdy z]
      change φ (whitneyInnerCoreEuc4 (ρ₀ • ((1 / ρ₀) • (u : Euc 2)))) = _
      rw [smul_smul, one_div, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    · rw [dite_eq_right hle]
  have hD_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → D_fun u ∉ S_sys.ObsAll := fun u hu => by
    by_cases hle : ‖(u : Euc 2)‖ ≤ ρ₀
    · unfold D_fun; rw [dite_eq_left hle]; exact (D_in _).2
    · rw [hD_col u (le_of_not_ge hle)]; exact hcollar_avoid u (le_of_not_ge hle) (mem_ball_zero_iff.mp hu)
  let e₀ : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  let p_star : M := (γ_in e₀).1
  have hp_in_Din : γ_in e₀ ∈ Set.range D_in := ⟨boundaryS1ToD2 e₀, hDin_bdy e₀⟩
  have hp_in_col : p_star ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    ⟨whitneyInnerCoreEuc4 (scaleZ e₀).1,
      ⟨(scaleZ e₀).1, ⟨le_of_eq (hscaleZ_norm e₀).symm, (hscaleZ_norm e₀).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
  have hhalf_lt_det : ∀ x : HalfLine, δ_half x < δ_det x := fun x => by
    have h1 := chainControlRadius_le δ_det (N := 2) (by omega) x
    have hpos := δ_det.pos x; dsimp only [δ_half]; linarith
  have htwo_step : ∀ {x z y : HalfLine}, dist x z < δ_half x → dist z y < δ_half z → dist x y < δ_det x := by
    intro x z y hxz hzy
    have hnear : δ_half z ≤ (3 / 2 : ℝ) * δ_half x :=
      chainControlRadius_near_le δ_det (N := 2) (by omega)
        (by dsimp only [δ_half] at hxz ⊢; have hpos0 := (chainControlRadius δ_det 2 (by omega)).pos x; push_cast; linarith)
    have hmul : (2 * (2 : ℝ)) * δ_half x < δ_det x := chainControlRadius_mul_lt δ_det (N := 2) (by omega) x
    have hpos := δ_half.pos x
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < δ_half x + δ_half z := add_lt_add hxz hzy
      _ ≤ δ_half x + (3 / 2 : ℝ) * δ_half x := by linarith
      _ < δ_det x := by linarith
  have hD_small : HasControlDiameter r δ_det (Set.range (⟨D_fun, hD_cont⟩ : C(ClosedD2, M))) := by
    have hmem_Din : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ ρ₀),
        ∃ hnot : D_fun u ∉ S_sys.ObsAll, (⟨D_fun u, hnot⟩ : {y : M // y ∉ S_sys.ObsAll}) ∈ Set.range D_in := by
      intro u hu
      let w : ClosedD2 := ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩
      have hEq : D_fun u = (D_in w).1 := by unfold D_fun; rw [dite_eq_left hu]
      exact ⟨hEq ▸ (D_in w).2, w, Subtype.ext hEq.symm⟩
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ ρ₀
    · obtain ⟨_, hu1_mem⟩ := hmem_Din u₁ h1
      by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ ρ₀
      · obtain ⟨_, hu2_mem⟩ := hmem_Din u₂ h2
        exact lt_trans (hDin_small _ hu1_mem _ hu2_mem) (hhalf_lt_det _)
      · have h2ge : ρ₀ ≤ ‖(u₂ : Euc 2)‖ := le_of_not_ge h2
        have hu2_col : D_fun u₂ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
          rw [hD_col u₂ h2ge]
          exact ⟨whitneyInnerCoreEuc4 u₂.1, ⟨u₂.1, ⟨h2ge, mem_closedBall_zero_iff.mp u₂.2⟩, rfl⟩, rfl⟩
        exact htwo_step (hDin_small _ hu1_mem (γ_in e₀) hp_in_Din)
          (lt_of_lt_of_le (hcollar_small p_star hp_in_col (D_fun u₂) hu2_col) (hcirc_le_half _))
    · have h1ge : ρ₀ ≤ ‖(u₁ : Euc 2)‖ := le_of_not_ge h1
      have hu1_col : D_fun u₁ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
        rw [hD_col u₁ h1ge]
        exact ⟨whitneyInnerCoreEuc4 u₁.1, ⟨u₁.1, ⟨h1ge, mem_closedBall_zero_iff.mp u₁.2⟩, rfl⟩, rfl⟩
      by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ ρ₀
      · obtain ⟨_, hu2_mem⟩ := hmem_Din u₂ h2
        exact htwo_step (lt_of_lt_of_le (hcollar_small (D_fun u₁) hu1_col p_star hp_in_col) (hcirc_le_half _))
          (hDin_small (γ_in e₀) hp_in_Din _ hu2_mem)
      · have h2ge : ρ₀ ≤ ‖(u₂ : Euc 2)‖ := le_of_not_ge h2
        have hu2_col : D_fun u₂ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
          rw [hD_col u₂ h2ge]
          exact ⟨whitneyInnerCoreEuc4 u₂.1, ⟨u₂.1, ⟨h2ge, mem_closedBall_zero_iff.mp u₂.2⟩, rfl⟩, rfl⟩
        exact lt_trans (lt_of_lt_of_le (hcollar_small (D_fun u₁) hu1_col (D_fun u₂) hu2_col) (hcirc_le_half _))
          (hhalf_lt_det _)
  exact ⟨⟨D_fun, hD_cont⟩, hD_col, hD_open, hD_small⟩

/-! ### Part 1D — Automatic Collared Disc Charts on `SphereS2` & `SmoothOuterCollarSystem` -/

/-- Piecewise-linear 1D homeomorphism `(-2 a, 2 a) ≃ₜ (-B, B)` fixing `[-a, a]` pointwise
(for `0 < a < B`)! -/
private def plRectScale1D (a B t : ℝ) : ℝ :=
  if t < -a then -a + ((B - a) / a) * (t + a)
  else if t ≤ a then t
  else a + ((B - a) / a) * (t - a)

private def plRectScale1DInv (a B s : ℝ) : ℝ :=
  if s < -a then -a + (a / (B - a)) * (s + a)
  else if s ≤ a then s
  else a + (a / (B - a)) * (s - a)

private lemma continuous_plRectScale1D {a B : ℝ} (ha : 0 < a) :
    Continuous (plRectScale1D a B) := by
  have h1 : ContinuousOn (plRectScale1D a B) (Iic (-a)) := by
    have hc : Continuous (fun t : ℝ => -a + ((B - a) / a) * (t + a)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold plRectScale1D
    by_cases h : t < -a
    · simp only [h, ↓reduceIte]
    · have hEq : t = -a := le_antisymm ht (not_lt.mp h)
      subst hEq; have h2 : -a ≤ a := by linarith
      simp only [lt_irrefl, h2, ↓reduceIte]; ring
  have h2 : ContinuousOn (plRectScale1D a B) (Icc (-a) a) :=
    (continuous_id : Continuous fun t : ℝ => t).continuousOn.congr fun t ht => by
      unfold plRectScale1D; simp only [not_lt.mpr ht.1, ht.2, ↓reduceIte]; rfl
  have h3 : ContinuousOn (plRectScale1D a B) (Ici a) := by
    have hc : Continuous (fun t : ℝ => a + ((B - a) / a) * (t - a)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold plRectScale1D
    by_cases h : t ≤ a
    · have hEq : t = a := le_antisymm h ht
      rw [hEq]; have hnl : ¬ a < -a := by linarith
      simp only [hnl, le_rfl, ↓reduceIte]; ring
    · have hnl : ¬ t < -a := by linarith
      simp only [hnl, h, ↓reduceIte]
  have hall : (Iic (-a) ∪ Icc (-a) a) ∪ Ici a = Set.univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases ha1 : t ≤ -a
    · exact Or.inl (Or.inl ha1)
    · by_cases hb1 : t ≤ a
      · exact Or.inl (Or.inr ⟨by linarith, hb1⟩)
      · exact Or.inr (by linarith)
  rw [← continuousOn_univ, ← hall]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma continuous_plRectScale1DInv {a B : ℝ} (ha : 0 < a) :
    Continuous (plRectScale1DInv a B) := by
  have h1 : ContinuousOn (plRectScale1DInv a B) (Iic (-a)) := by
    have hc : Continuous (fun t : ℝ => -a + (a / (B - a)) * (t + a)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold plRectScale1DInv
    by_cases h : t < -a
    · simp only [h, ↓reduceIte]
    · have hEq : t = -a := le_antisymm ht (not_lt.mp h)
      subst hEq; have h2 : -a ≤ a := by linarith
      simp only [lt_irrefl, h2, ↓reduceIte]; ring
  have h2 : ContinuousOn (plRectScale1DInv a B) (Icc (-a) a) :=
    (continuous_id : Continuous fun t : ℝ => t).continuousOn.congr fun t ht => by
      unfold plRectScale1DInv; simp only [not_lt.mpr ht.1, ht.2, ↓reduceIte]; rfl
  have h3 : ContinuousOn (plRectScale1DInv a B) (Ici a) := by
    have hc : Continuous (fun t : ℝ => a + (a / (B - a)) * (t - a)) := by fun_prop
    refine hc.continuousOn.congr fun t ht => ?_
    unfold plRectScale1DInv
    by_cases h : t ≤ a
    · have hEq : t = a := le_antisymm h ht
      rw [hEq]; have hnl : ¬ a < -a := by linarith
      simp only [hnl, le_rfl, ↓reduceIte]; ring
    · have hnl : ¬ t < -a := by linarith
      simp only [hnl, h, ↓reduceIte]
  have hall : (Iic (-a) ∪ Icc (-a) a) ∪ Ici a = Set.univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases ha1 : t ≤ -a
    · exact Or.inl (Or.inl ha1)
    · by_cases hb1 : t ≤ a
      · exact Or.inl (Or.inr ⟨by linarith, hb1⟩)
      · exact Or.inr (by linarith)
  rw [← continuousOn_univ, ← hall]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma plRectScale1D_leftInv {a B : ℝ} (ha : 0 < a) (hB : a < B) (t : ℝ) :
    plRectScale1DInv a B (plRectScale1D a B t) = t := by
  have hBa : 0 < B - a := sub_pos.mpr hB
  have hratio : 0 < (B - a) / a := div_pos hBa ha
  unfold plRectScale1D plRectScale1DInv
  by_cases h1 : t < -a
  · have hlt : -a + (B - a) / a * (t + a) < -a := by
      have : (B - a) / a * (t + a) < 0 := mul_neg_of_pos_of_neg hratio (by linarith)
      linarith
    simp only [h1, hlt, ↓reduceIte]; field_simp [ha.ne', hBa.ne']; ring
  · by_cases h2 : t ≤ a
    · simp only [h1, h2, ↓reduceIte]
    · have hgt : a < a + (B - a) / a * (t - a) := by
        have : 0 < (B - a) / a * (t - a) := mul_pos hratio (by linarith)
        linarith
      have hnl : ¬ a + (B - a) / a * (t - a) < -a := by linarith
      have hnle : ¬ a + (B - a) / a * (t - a) ≤ a := not_le.mpr hgt
      simp only [h1, h2, hnl, hnle, ↓reduceIte]; field_simp [ha.ne', hBa.ne']; ring

private lemma plRectScale1D_rightInv {a B : ℝ} (ha : 0 < a) (hB : a < B) (s : ℝ) :
    plRectScale1D a B (plRectScale1DInv a B s) = s := by
  have hBa : 0 < B - a := sub_pos.mpr hB
  have hratio : 0 < a / (B - a) := div_pos ha hBa
  unfold plRectScale1D plRectScale1DInv
  by_cases h1 : s < -a
  · have hlt : -a + a / (B - a) * (s + a) < -a := by
      have : a / (B - a) * (s + a) < 0 := mul_neg_of_pos_of_neg hratio (by linarith)
      linarith
    simp only [h1, hlt, ↓reduceIte]; field_simp [ha.ne', hBa.ne']; ring
  · by_cases h2 : s ≤ a
    · simp only [h1, h2, ↓reduceIte]
    · have hgt : a < a + a / (B - a) * (s - a) := by
        have : 0 < a / (B - a) * (s - a) := mul_pos hratio (by linarith)
        linarith
      have hnl : ¬ a + a / (B - a) * (s - a) < -a := by linarith
      have hnle : ¬ a + a / (B - a) * (s - a) ≤ a := not_le.mpr hgt
      simp only [h1, h2, hnl, hnle, ↓reduceIte]; field_simp [ha.ne', hBa.ne']; ring

private lemma plRectScale1D_lt_B {a B t : ℝ} (ha : 0 < a) (hB : a < B) (ht : |t| < 2 * a) :
    |plRectScale1D a B t| < B := by
  have h := abs_lt.mp ht
  have hBa : 0 < B - a := sub_pos.mpr hB
  unfold plRectScale1D
  split_ifs with h1 h2
  · rw [abs_lt]; constructor
    · have : ((B - a) / a) * (-a) < ((B - a) / a) * (t + a) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hBa ha)
      have hsimp : ((B - a) / a) * (-a) = -(B - a) := by field_simp [ha.ne']
      linarith
    · have : ((B - a) / a) * (t + a) < 0 := mul_neg_of_pos_of_neg (div_pos hBa ha) (by linarith)
      linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor
    · have : 0 < ((B - a) / a) * (t - a) := mul_pos (div_pos hBa ha) (by linarith)
      linarith
    · have : ((B - a) / a) * (t - a) < ((B - a) / a) * a :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hBa ha)
      have hsimp : ((B - a) / a) * a = B - a := by field_simp [ha.ne']
      linarith

private lemma plRectScale1D_le_a_iff {a B t : ℝ} (ha : 0 < a) (hB : a < B) :
    |plRectScale1D a B t| ≤ a ↔ |t| ≤ a := by
  have hBa : 0 < B - a := sub_pos.mpr hB
  have hpos : 0 < (B - a) / a := div_pos hBa ha
  unfold plRectScale1D
  split_ifs with h1 h2
  · have hneg : ((B - a) / a) * (t + a) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
    rw [abs_le, abs_le]; constructor <;> intro h <;> linarith
  · rfl
  · have hp : 0 < ((B - a) / a) * (t - a) := mul_pos hpos (by linarith)
    rw [abs_le, abs_le]; constructor <;> intro h <;> linarith

/-- **Automatic Collared Disc Builder on `SphereS2` (ZERO Invariance of Domain!)**:
Given an injective continuous sphere core `f : SphereS2 → M`, an open embedding
`φ : whitneyModelOuterThickOpen → M`, and a sheet map `sheet : Euc 2 → Euc 4` (either `archSheet4D`
or `flatSheetB4D`) matching `Set.range f ∩ Set.range φ` on an open rectangle `(-B₀, B₀) × (-B₁, B₁)`
with `a₀ < B₀` and `a₁ < B₁`, AUTOMATICALLY constructs a collared open 2-disc embedding
`e : Metric.ball (0 : Euc 2) 2 → SphereS2` sending `closedBall 0 1` onto `f ⁻¹' (φ '' K_col)`! -/
theorem exists_collaredDisc_on_sphereS2_of_sheet_rect
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (f : SphereS2 → M) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (φ : Euc4 → M)
    (hφ_oe : Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1))
    (sheet : Euc 2 → Euc4) (hsheet_cont : Continuous sheet)
    (proj : Euc4 → Euc 2) (hproj_cont : Continuous proj)
    (hproj_left : ∀ v : Euc 2, proj (sheet v) = v)
    {a₀ a₁ B₀ B₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hB₀ : a₀ < B₀) (hB₁ : a₁ < B₁)
    (hsheet_open : ∀ v : Euc 2, |v 0| < B₀ → |v 1| < B₁ → sheet v ∈ whitneyModelOuterThickOpen)
    (K_col : Set Euc4) (hK_sub : K_col ⊆ whitneyModelOuterThickOpen)
    (hinter_thick : Set.range f ∩ (φ '' whitneyModelOuterThickOpen) =
      φ '' {x ∈ whitneyModelOuterThickOpen | ∃ v : Euc 2, x = sheet v})
    (hK_iff : ∀ v : Euc 2, sheet v ∈ K_col ↔ |v 0| ≤ a₀ ∧ |v 1| ≤ a₁) :
    ∃ e : Metric.ball (0 : Euc 2) 2 → SphereS2,
      Topology.IsOpenEmbedding e ∧
      f ⁻¹' (φ '' K_col) = e '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hf_ce : Topology.IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  let R : Set (Euc 2) := {v : Euc 2 | |v 0| < B₀ ∧ |v 1| < B₁}
  have hR_open : IsOpen R :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)
  let U_box : Set whitneyModelOuterThickOpen := {x | proj x.1 ∈ R}
  have hUbox_open : IsOpen U_box :=
    hR_open.preimage (hproj_cont.comp continuous_subtype_val)
  let V_M : Set M := (fun x : whitneyModelOuterThickOpen => φ x.1) '' U_box
  have hVM_open : IsOpen V_M := hφ_oe.isOpenMap U_box hUbox_open
  let V_S : Set SphereS2 := f ⁻¹' V_M
  have hVS_open : IsOpen V_S := hVM_open.preimage hf_cont
  -- Every `v ∈ R` has `φ (sheet v) ∈ Set.range f`, giving a unique `g_raw v ∈ SphereS2`!
  have hsheet_in_ran : ∀ v ∈ R, φ (sheet v) ∈ Set.range f := fun v hv => by
    have hmem : φ (sheet v) ∈ φ '' {x ∈ whitneyModelOuterThickOpen | ∃ w : Euc 2, x = sheet w} :=
      ⟨sheet v, ⟨hsheet_open v hv.1 hv.2, ⟨v, rfl⟩⟩, rfl⟩
    rw [← hinter_thick] at hmem
    exact hmem.1
  let g_raw : R → SphereS2 := fun v => (hsheet_in_ran v.1 v.2).choose
  have hg_spec : ∀ v : R, f (g_raw v) = φ (sheet v.1) := fun v => (hsheet_in_ran v.1 v.2).choose_spec
  have hg_cont : Continuous g_raw := by
    rw [hf_ce.isEmbedding.continuous_iff]
    have hEq : f ∘ g_raw = fun v : R => φ (sheet v.1) := funext hg_spec
    rw [hEq]
    have hcomp : (fun v : R => φ (sheet v.1)) =
        (fun x : whitneyModelOuterThickOpen => φ x.1) ∘
          (fun v : R => ⟨sheet v.1, hsheet_open v.1 v.2.1 v.2.2⟩) := rfl
    rw [hcomp]
    exact hφ_oe.continuous.comp (Continuous.subtype_mk (hsheet_cont.comp continuous_subtype_val) _)
  have hg_inj : Function.Injective g_raw := fun v₁ v₂ hEq => by
    have h1 : φ (sheet v₁.1) = φ (sheet v₂.1) := (hg_spec v₁).symm.trans ((congrArg f hEq).trans (hg_spec v₂))
    have h2 : (⟨sheet v₁.1, hsheet_open v₁.1 v₁.2.1 v₁.2.2⟩ : whitneyModelOuterThickOpen) =
        ⟨sheet v₂.1, hsheet_open v₂.1 v₂.2.1 v₂.2.2⟩ := hφ_oe.injective h1
    have h2' : sheet v₁.1 = sheet v₂.1 := congrArg Subtype.val h2
    exact Subtype.ext (by rw [← hproj_left v₁.1, ← hproj_left v₂.1, h2'])
  have hg_ran : Set.range g_raw = V_S := by
    ext s; constructor
    · rintro ⟨v, rfl⟩
      rw [Set.mem_preimage, hg_spec v]
      refine ⟨⟨sheet v.1, hsheet_open v.1 v.2.1 v.2.2⟩, ?_, rfl⟩
      change proj (sheet v.1) ∈ R; rw [hproj_left]; exact v.2
    · intro hs
      rcases hs with ⟨x, hxR, hfx⟩
      have hmem : f s ∈ Set.range f ∩ (φ '' whitneyModelOuterThickOpen) :=
        ⟨⟨s, rfl⟩, x.1, x.2, hfx⟩
      rw [hinter_thick] at hmem
      rcases hmem with ⟨x', ⟨hx'_open, v, rfl⟩, hfx'⟩
      have hx_eq : x.1 = sheet v := congrArg Subtype.val
        (hφ_oe.injective (show (fun z : whitneyModelOuterThickOpen => φ z.1) x =
          (fun z : whitneyModelOuterThickOpen => φ z.1) ⟨sheet v, hx'_open⟩ from hfx.trans hfx'.symm))
      have hvR : v ∈ R := by
        have h1 : proj x.1 ∈ R := hxR
        rwa [hx_eq, hproj_left] at h1
      refine ⟨⟨v, hvR⟩, hf_inj ?_⟩
      rw [hg_spec ⟨v, hvR⟩, hfx']
  -- Explicit continuous inverse on `V_S` via `hφ_oe.isEmbedding`!
  have hg_oe : Topology.IsOpenEmbedding g_raw := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj ?_
    -- Show `g_raw` is an open map: `g_raw '' W = f ⁻¹' (φ '' {x | proj x ∈ Subtype.val '' W})`!
    intro W hW
    have hW_euc : IsOpen ((Subtype.val : R → Euc 2) '' W) := hR_open.isOpenMap_subtype_val W hW
    let U_W : Set whitneyModelOuterThickOpen := {x | proj x.1 ∈ (Subtype.val : R → Euc 2) '' W}
    have hUW_open : IsOpen U_W := hW_euc.preimage (hproj_cont.comp continuous_subtype_val)
    have hEqW : g_raw '' W = f ⁻¹' ((fun x : whitneyModelOuterThickOpen => φ x.1) '' U_W) := by
      ext s; constructor
      · rintro ⟨v, hvW, rfl⟩
        rw [Set.mem_preimage, hg_spec v]
        refine ⟨⟨sheet v.1, hsheet_open v.1 v.2.1 v.2.2⟩, ?_, rfl⟩
        change proj (sheet v.1) ∈ (Subtype.val : R → Euc 2) '' W
        rw [hproj_left]; exact ⟨v, hvW, rfl⟩
      · rintro ⟨x, hxW, hfx⟩
        have hmem : f s ∈ Set.range f ∩ (φ '' whitneyModelOuterThickOpen) :=
          ⟨⟨s, rfl⟩, x.1, x.2, hfx⟩
        rw [hinter_thick] at hmem
        rcases hmem with ⟨x', ⟨hx'_open, v, rfl⟩, hfx'⟩
        have hx_eq : x.1 = sheet v := congrArg Subtype.val
          (hφ_oe.injective (show (fun z : whitneyModelOuterThickOpen => φ z.1) x =
            (fun z : whitneyModelOuterThickOpen => φ z.1) ⟨sheet v, hx'_open⟩ from hfx.trans hfx'.symm))
        have hvW' : v ∈ (Subtype.val : R → Euc 2) '' W := by
          have h1 : proj x.1 ∈ (Subtype.val : R → Euc 2) '' W := hxW
          rwa [hx_eq, hproj_left] at h1
        rcases hvW' with ⟨v', hv'W, hv'_eq⟩
        refine ⟨v', hv'W, hf_inj ?_⟩
        rw [hg_spec v', hv'_eq, hfx']
    rw [hEqW]
    exact (hφ_oe.isOpenMap U_W hUW_open).preimage hf_cont
  -- Compose `g_raw` with the explicit homeomorphism `ball 0 2 → (-2 a₀, 2 a₀) × (-2 a₁, 2 a₁) → R`!
  have hrm := isOpenEmbedding_rectCollaredDiscMap ha₀ ha₁
  let mapR : Metric.ball (0 : Euc 2) 2 → R := fun u =>
    let w := rectCollaredDiscMap a₀ a₁ u
    ⟨WithLp.toLp 2 ![plRectScale1D a₀ B₀ (w 0), plRectScale1D a₁ B₁ (w 1)], by
      have hw : w ∈ Set.range (rectCollaredDiscMap a₀ a₁) := ⟨u, rfl⟩
      rw [hrm.2.1] at hw
      exact ⟨plRectScale1D_lt_B ha₀ hB₀ hw.1, plRectScale1D_lt_B ha₁ hB₁ hw.2⟩⟩
  have hmapR_oe : Topology.IsOpenEmbedding mapR := by
    let S2 : Euc 2 ≃ₜ Euc 2 :=
      { toFun := fun w => WithLp.toLp 2 ![plRectScale1D a₀ B₀ (w 0), plRectScale1D a₁ B₁ (w 1)]
        invFun := fun z => WithLp.toLp 2 ![plRectScale1DInv a₀ B₀ (z 0), plRectScale1DInv a₁ B₁ (z 1)]
        left_inv := fun w => by
          ext i; fin_cases i
          · exact plRectScale1D_leftInv ha₀ hB₀ (w 0)
          · exact plRectScale1D_leftInv ha₁ hB₁ (w 1)
        right_inv := fun z => by
          ext i; fin_cases i
          · exact plRectScale1D_rightInv ha₀ hB₀ (z 0)
          · exact plRectScale1D_rightInv ha₁ hB₁ (z 1)
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact (continuous_plRectScale1D ha₀).comp (PiLp.continuous_apply 2 _ 0)
          · exact (continuous_plRectScale1D ha₁).comp (PiLp.continuous_apply 2 _ 1))
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact (continuous_plRectScale1DInv ha₀).comp (PiLp.continuous_apply 2 _ 0)
          · exact (continuous_plRectScale1DInv ha₁).comp (PiLp.continuous_apply 2 _ 1)) }
    have hcomp_oe : Topology.IsOpenEmbedding (S2 ∘ rectCollaredDiscMap a₀ a₁) :=
      S2.isOpenEmbedding.comp hrm.1
    refine ⟨Topology.IsEmbedding.codRestrict hcomp_oe.isEmbedding R _, ?_⟩
    have hsub : Subtype.val '' Set.range mapR = Set.range (S2 ∘ rectCollaredDiscMap a₀ a₁) := by
      ext z; constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨mapR u, ⟨u, rfl⟩, rfl⟩
    have hopen : IsOpen (Subtype.val '' Set.range mapR) := by rw [hsub]; exact hcomp_oe.isOpen_range
    exact hR_open.isOpenEmbedding_subtypeVal.isEmbedding.isOpen_iff.mpr
      ⟨Subtype.val '' Set.range mapR, hopen, by
        ext v; simp only [mem_preimage, mem_image, Subtype.val_inj, exists_eq_right]⟩
  refine ⟨g_raw ∘ mapR, hg_oe.comp hmapR_oe, ?_⟩
  ext s; constructor
  · intro hs
    have hmem_thick : f s ∈ Set.range f ∩ (φ '' whitneyModelOuterThickOpen) :=
      ⟨⟨s, rfl⟩, Set.image_mono hK_sub hs⟩
    rw [hinter_thick] at hmem_thick
    rcases hs with ⟨x, hxK, hfx⟩
    rcases hmem_thick with ⟨x', ⟨hx'_open, v, rfl⟩, hfx'⟩
    have hx_eq : x = sheet v := congrArg Subtype.val
      (hφ_oe.injective (show (fun z : whitneyModelOuterThickOpen => φ z.1) ⟨x, hK_sub hxK⟩ =
        (fun z : whitneyModelOuterThickOpen => φ z.1) ⟨sheet v, hx'_open⟩ from hfx.trans hfx'.symm))
    have hv_le : |v 0| ≤ a₀ ∧ |v 1| ≤ a₁ := (hK_iff v).mp (hx_eq ▸ hxK)
    have hv_in_rect : v ∈ rectCollaredDiscMap a₀ a₁ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} := by
      rw [hrm.2.2]; exact hv_le
    rcases hv_in_rect with ⟨u, hu1, huv⟩
    refine ⟨u, hu1, hf_inj ?_⟩
    change f (g_raw (mapR u)) = f s
    rw [hg_spec (mapR u), ← hfx']
    congr 2
    ext i; fin_cases i
    · change plRectScale1D a₀ B₀ (rectCollaredDiscMap a₀ a₁ u 0) = v 0
      rw [huv]; unfold plRectScale1D
      have hnl : ¬ v 0 < -a₀ := by linarith [(abs_le.mp hv_le.1).1]
      simp only [hnl, (abs_le.mp hv_le.1).2, ↓reduceIte]
    · change plRectScale1D a₁ B₁ (rectCollaredDiscMap a₀ a₁ u 1) = v 1
      rw [huv]; unfold plRectScale1D
      have hnl : ¬ v 1 < -a₁ := by linarith [(abs_le.mp hv_le.2).1]
      simp only [hnl, (abs_le.mp hv_le.2).2, ↓reduceIte]
  · rintro ⟨u, hu1, rfl⟩
    change f (g_raw (mapR u)) ∈ φ '' K_col
    rw [hg_spec (mapR u)]
    have hw_mem : rectCollaredDiscMap a₀ a₁ u ∈ {v : Euc 2 | |v 0| ≤ a₀ ∧ |v 1| ≤ a₁} := by
      rw [← hrm.2.2]; exact ⟨u, hu1, rfl⟩
    refine ⟨sheet (mapR u).1, (hK_iff (mapR u).1).mpr ?_, rfl⟩
    exact ⟨(plRectScale1D_le_a_iff ha₀ hB₀).mpr hw_mem.1, (plRectScale1D_le_a_iff ha₁ hB₁).mpr hw_mem.2⟩

/-- **Smooth Outer Whitney Collar System (`SmoothOuterCollarSystem`)**:
Clean geometric data of pairwise-disjoint locally finite `C^∞` open collar embeddings
`φ : χ → Euc4 → M` around the excess intersection pairs of `beltCInf` and `attCInf`.
From this alone, we automatically build:
- `colTube`, `colTubeBig`, `K_W`, `b_int`, `col : WhitneyOuterCollarData (b_int k)`,
- `K_W_eq`, `col_range_eq`, `col_A`, `col_B`, `col_otherA`, `col_otherB`,
- **BOTH** `S_sys` AND `S_sys_big : SphereCollarDualSystem` (with `path_to_dual` discharged
  completely automatically via `exists_collaredDisc_on_sphereS2_of_sheet_rect` +
  `exists_path_to_dual_on_sphereS2_4d`)! -/
structure SmoothOuterCollarSystem
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ι₁ ι₂ χ : Type)
    (belt : ι₁ → AnnularCInfFramedSphere M ∅)
    (att : ι₂ → AnnularCInfFramedSphere M ∅)
    (perm : ι₁ ≃ ι₂) (p : ι₁ → M)
    (pairX : χ → ι₁) (pairY : χ → ι₂) where
  φ : χ → Euc4 → M
  φ_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ k) whitneyModelOuterThickOpen
  φ_open : ∀ k, Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ k x.1)
  φ_bij : ∀ k, ∀ x ∈ whitneyModelOuterThickOpen,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (φ k x) ∘ φ k) x)
  φ_pw : Pairwise (Disjoint on fun k => φ k '' whitneyModelOuterThickOpen)
  φ_lf : LocallyFinite (fun k => φ k '' whitneyModelOuterThickOpen)
  φ_small : ∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
    (φ k '' whitneyModelOuterThickOpen)
  φ_disj_p : ∀ k, Disjoint (φ k '' whitneyModelOuterCollar) (Set.range p)
  φ_A_thick : ∀ k,
    Set.range (att (pairY k)).core ∩ (φ k '' whitneyModelOuterThickOpen) =
      φ k '' {x ∈ whitneyModelOuterThickOpen | x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0}
  φ_B_thick : ∀ k,
    Set.range (belt (pairX k)).core ∩ (φ k '' whitneyModelOuterThickOpen) =
      φ k '' {x ∈ whitneyModelOuterThickOpen | x 1 = 1 ∧ x 2 = 0}
  φ_otherA_thick : ∀ k y, y ≠ pairY k →
    Disjoint (Set.range (att y).core) (φ k '' whitneyModelOuterThickOpen)
  φ_otherB_thick : ∀ k x, x ≠ pairX k →
    Disjoint (Set.range (belt x).core) (φ k '' whitneyModelOuterThickOpen)
  excess_cover : ∀ x y m,
    m ∈ Set.range (att y).core ∩ Set.range (belt x).core →
    ¬ (perm x = y ∧ m = p x) →
    ∃ k : χ, pairX k = x ∧ pairY k = y ∧ m ∈ φ k '' whitneyModelOuterCollar

namespace SmoothOuterCollarSystem

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
variable {belt : ι₁ → AnnularCInfFramedSphere M ∅} {att : ι₂ → AnnularCInfFramedSphere M ∅}
variable {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}

/-- Combined annular sphere family `ι₁ ⊕ ι₂ → AnnularCInfFramedSphere M ∅` (`inl ↦ belt`, `inr ↦ att`). -/
def sph (belt : ι₁ → AnnularCInfFramedSphere M ∅) (att : ι₂ → AnnularCInfFramedSphere M ∅) :
    ι₁ ⊕ ι₂ → AnnularCInfFramedSphere M ∅ :=
  Sum.elim belt att

def colTube (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ)
    (q : BoundaryS1 × Q3Open (1 + 1 / 64)) : M :=
  C.φ k (whitneyCollarTubeParam (q.1, q.2.1))

def colTubeBig (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ)
    (q : BoundaryS1 × Q3Open (1 + 1 / 64)) : M :=
  C.φ k (whitneyBigCollarTubeParam (q.1, q.2.1))

lemma colTube_open (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Topology.IsOpenEmbedding (C.colTube k) := by
  let g : BoundaryS1 × Q3Open (1 + 1 / 64) → whitneyModelOuterThickOpen :=
    Set.codRestrict (fun q : BoundaryS1 × Q3Open (1 + 1 / 64) => whitneyCollarTubeParam (q.1, q.2.1))
      whitneyModelOuterThickOpen (fun q => ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩, rfl⟩)
  have hg_oe : Topology.IsOpenEmbedding g := by
    refine ⟨isOpenEmbedding_whitneyCollarTubeParam.isEmbedding.codRestrict whitneyModelOuterThickOpen _, ?_⟩
    have hran : Set.range g = Set.univ := by
      ext ⟨x, ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩⟩
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨(θ, ⟨y, hy⟩), rfl⟩
    rw [hran]; exact isOpen_univ
  exact (C.φ_open k).comp hg_oe

lemma colTubeBig_open (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Topology.IsOpenEmbedding (C.colTubeBig k) := by
  let g : BoundaryS1 × Q3Open (1 + 1 / 64) → whitneyModelOuterThickOpen :=
    Set.codRestrict (fun q : BoundaryS1 × Q3Open (1 + 1 / 64) => whitneyBigCollarTubeParam (q.1, q.2.1))
      whitneyModelOuterThickOpen
      (fun q => whitneyBigCollarTubeParam_image_open_subset_outerThickOpen ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩, rfl⟩)
  have hg_oe : Topology.IsOpenEmbedding g := by
    refine ⟨isOpenEmbedding_whitneyBigCollarTubeParam.isEmbedding.codRestrict whitneyModelOuterThickOpen _, ?_⟩
    have hsub : Subtype.val '' Set.range g =
        Set.range (fun q : BoundaryS1 × Q3Open (1 + 1 / 64) => whitneyBigCollarTubeParam (q.1, q.2.1)) := by
      ext x; constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨g q, ⟨q, rfl⟩, rfl⟩
    exact isOpen_whitneyModelOuterThickOpen.isOpenEmbedding_subtypeVal.isEmbedding.isOpen_iff.mpr
      ⟨Subtype.val '' Set.range g, hsub ▸ isOpenEmbedding_whitneyBigCollarTubeParam.isOpen_range,
        by ext x; simp only [mem_preimage, mem_image, Subtype.val_inj, exists_eq_right]⟩
  exact (C.φ_open k).comp hg_oe

lemma range_colTube_eq (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Set.range (C.colTube k) = C.φ k '' whitneyModelOuterThickOpen := by
  ext m; constructor
  · rintro ⟨q, rfl⟩; exact ⟨whitneyCollarTubeParam (q.1, q.2.1), ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩, rfl⟩; exact ⟨(θ, ⟨y, hy⟩), rfl⟩

lemma range_colTubeBig_subset (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Set.range (C.colTubeBig k) ⊆ C.φ k '' whitneyModelOuterThickOpen := by
  rintro _ ⟨q, rfl⟩
  exact ⟨whitneyBigCollarTubeParam (q.1, q.2.1),
    whitneyBigCollarTubeParam_image_open_subset_outerThickOpen ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩, rfl⟩, rfl⟩

lemma colTube_core_eq (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    C.colTube k '' {q : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge q.2.1 ≤ 1} =
      C.φ k '' whitneyModelOuterCollar := by
  rw [← whitneyCollarTubeParam_image_Q3Closed_one]
  ext m; constructor
  · rintro ⟨⟨θ, y⟩, hy, rfl⟩
    exact ⟨whitneyCollarTubeParam (θ, y.1), ⟨(θ, y.1), ⟨trivial, hy⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩, rfl⟩
    exact ⟨(θ, ⟨y, lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num)⟩), hy, rfl⟩

lemma colTubeBig_core_eq (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    C.colTubeBig k '' {q : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge q.2.1 ≤ 1} =
      C.φ k '' whitneyModelBigCollar := by
  rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
  ext m; constructor
  · rintro ⟨⟨θ, y⟩, hy, rfl⟩
    exact ⟨whitneyBigCollarTubeParam (θ, y.1), ⟨(θ, y.1), ⟨trivial, hy⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩, rfl⟩
    exact ⟨(θ, ⟨y, lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num)⟩), hy, rfl⟩

lemma col_A (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Set.range (att (pairY k)).core ∩ (C.φ k '' whitneyModelOuterCollar) =
      C.φ k '' whitneyModelSheetA := by
  ext m; constructor
  · rintro ⟨hmA, x, hxCol, rfl⟩
    have hthick : C.φ k x ∈ Set.range (att (pairY k)).core ∩ (C.φ k '' whitneyModelOuterThickOpen) :=
      ⟨hmA, x, whitneyModelOuterCollar_subset_outerThickOpen' hxCol, rfl⟩
    rw [C.φ_A_thick k] at hthick
    rcases hthick with ⟨x', ⟨hx'_open, hx1, hx3⟩, hEq⟩
    have hx_eq : x' = x := congrArg Subtype.val
      ((C.φ_open k).injective (show C.φ k (⟨x', hx'_open⟩ : whitneyModelOuterThickOpen).1 =
        C.φ k (⟨x, whitneyModelOuterCollar_subset_outerThickOpen' hxCol⟩ : whitneyModelOuterThickOpen).1 from hEq))
    subst hx_eq
    exact ⟨x', ⟨hxCol.1, hx1, hx3⟩, rfl⟩
  · rintro ⟨x, hxA, rfl⟩
    have hxCol : x ∈ whitneyModelOuterCollar := whitneyModelSheetA_subset_outerCollar hxA
    have hthick : C.φ k x ∈ C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} :=
      ⟨x, ⟨whitneyModelOuterCollar_subset_outerThickOpen' hxCol, hxA.2.1, hxA.2.2⟩, rfl⟩
    rw [← C.φ_A_thick k] at hthick
    exact ⟨hthick.1, x, hxCol, rfl⟩

lemma col_B (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Set.range (belt (pairX k)).core ∩ (C.φ k '' whitneyModelOuterCollar) =
      C.φ k '' whitneyModelSheetB := by
  ext m; constructor
  · rintro ⟨hmB, x, hxCol, rfl⟩
    have hthick : C.φ k x ∈ Set.range (belt (pairX k)).core ∩ (C.φ k '' whitneyModelOuterThickOpen) :=
      ⟨hmB, x, whitneyModelOuterCollar_subset_outerThickOpen' hxCol, rfl⟩
    rw [C.φ_B_thick k] at hthick
    rcases hthick with ⟨x', ⟨hx'_open, hx1, hx2⟩, hEq⟩
    have hx_eq : x' = x := congrArg Subtype.val
      ((C.φ_open k).injective (show C.φ k (⟨x', hx'_open⟩ : whitneyModelOuterThickOpen).1 =
        C.φ k (⟨x, whitneyModelOuterCollar_subset_outerThickOpen' hxCol⟩ : whitneyModelOuterThickOpen).1 from hEq))
    subst hx_eq
    exact ⟨x', ⟨hxCol.1, hx1, hx2⟩, rfl⟩
  · rintro ⟨x, hxB, rfl⟩
    have hxCol : x ∈ whitneyModelOuterCollar := whitneyModelSheetB_subset_outerCollar hxB
    have hthick : C.φ k x ∈ C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} :=
      ⟨x, ⟨whitneyModelOuterCollar_subset_outerThickOpen' hxCol, hxB.2.1, hxB.2.2⟩, rfl⟩
    rw [← C.φ_B_thick k] at hthick
    exact ⟨hthick.1, x, hxCol, rfl⟩

def K_W (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) : Set M :=
  (⋃ i : ι₁ ⊕ ι₂, Set.range (sph belt att i).core) ∪
    ⋃ k : χ, C.φ k '' whitneyModelOuterOpen

def b_int (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    FramedDiskBoundary M C.K_W where
  map := fun q => C.φ k (whitneyInnerParam q.1)
  isEmbedding := by
    have h1 : Topology.IsEmbedding
        (fun q : attachingRegion =>
          (⟨whitneyInnerParam q.1,
            whitneyModelOuterCollar_subset_outerThickOpen'
              (whitneyInnerParam_mem_outerCollar_of_attaching q)⟩ : whitneyModelOuterThickOpen)) := by
      have : CompactSpace attachingRegion := by
        have hcl : IsClosed attachingRegion :=
          (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
        exact isCompact_iff_compactSpace.mp hcl.isCompact
      exact ((Continuous.subtype_mk (continuous_whitneyInnerParam.comp continuous_subtype_val) _).isClosedEmbedding
        fun q₁ q₂ h => Subtype.ext (whitneyInnerParam_injective (congrArg Subtype.val h))).isEmbedding
    exact (C.φ_open k).isEmbedding.comp h1
  disjoint_obstacle := by
    rw [Set.disjoint_left]
    rintro m ⟨q, rfl⟩ (hS | hO)
    · rcases mem_iUnion.mp hS with ⟨i, hi⟩
      have hcol_q : C.φ k (whitneyInnerParam q.1) ∈ C.φ k '' whitneyModelOuterCollar :=
        ⟨whitneyInnerParam q.1, whitneyInnerParam_mem_outerCollar_of_attaching q, rfl⟩
      have hthick_q : C.φ k (whitneyInnerParam q.1) ∈ C.φ k '' whitneyModelOuterThickOpen :=
        ⟨whitneyInnerParam q.1,
          whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩
      cases i with
      | inl x =>
        by_cases hx : x = pairX k
        · subst hx
          have hmem : C.φ k (whitneyInnerParam q.1) ∈ C.φ k '' whitneyModelSheetB := by
            rw [← C.col_B k]; exact ⟨hi, hcol_q⟩
          rcases hmem with ⟨z, hzB, hEq⟩
          have hz_eq : z = whitneyInnerParam q.1 := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, whitneyModelOuterCollar_subset_outerThickOpen'
              (whitneyModelSheetB_subset_outerCollar hzB)⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨whitneyInnerParam q.1, whitneyModelOuterCollar_subset_outerThickOpen'
                (whitneyInnerParam_mem_outerCollar_of_attaching q)⟩ : whitneyModelOuterThickOpen).1 from hEq))
          have hB_open : z ∈ whitneyModelOuterOpen :=
            ⟨(whitneyModelSheetB_subset_outerCollar hzB).1, by rw [hzB.2.1]; nlinarith [sq_nonneg (z 0)]⟩
          rw [hz_eq] at hB_open
          exact whitneyInnerParam_not_mem_outerOpen_of_attaching' q hB_open
        · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi hthick_q
      | inr y =>
        by_cases hy : y = pairY k
        · subst hy
          have hmem : C.φ k (whitneyInnerParam q.1) ∈ C.φ k '' whitneyModelSheetA := by
            rw [← C.col_A k]; exact ⟨hi, hcol_q⟩
          rcases hmem with ⟨z, hzA, hEq⟩
          have hz_eq : z = whitneyInnerParam q.1 := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, whitneyModelOuterCollar_subset_outerThickOpen'
              (whitneyModelSheetA_subset_outerCollar hzA)⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨whitneyInnerParam q.1, whitneyModelOuterCollar_subset_outerThickOpen'
                (whitneyInnerParam_mem_outerCollar_of_attaching q)⟩ : whitneyModelOuterThickOpen).1 from hEq))
          have hA_open : z ∈ whitneyModelOuterOpen :=
            ⟨hzA.1, by rw [hzA.2.1]; have hsq : (2 * z 0 ^ 2 - 1 / 4) ^ 2 ≥ 0 := sq_nonneg _; nlinarith⟩
          rw [hz_eq] at hA_open
          exact whitneyInnerParam_not_mem_outerOpen_of_attaching' q hA_open
        · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi hthick_q
    · rcases mem_iUnion.mp hO with ⟨l, z, hz_open, hEq⟩
      have hz_thick : z ∈ whitneyModelOuterThickOpen :=
        whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz_open.1, hz_open.2.le⟩
      by_cases hkl : l = k
      · subst hkl
        have hz_eq : z = whitneyInnerParam q.1 := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_thick⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨whitneyInnerParam q.1, whitneyModelOuterCollar_subset_outerThickOpen'
              (whitneyInnerParam_mem_outerCollar_of_attaching q)⟩ : whitneyModelOuterThickOpen).1 from hEq))
        rw [hz_eq] at hz_open
        exact whitneyInnerParam_not_mem_outerOpen_of_attaching' q hz_open
      · exact Set.disjoint_left.mp (C.φ_pw hkl) ⟨z, hz_thick, hEq⟩
          ⟨whitneyInnerParam q.1,
            whitneyModelOuterCollar_subset_outerThickOpen' (whitneyInnerParam_mem_outerCollar_of_attaching q), rfl⟩

def col (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    WhitneyOuterCollarData (C.b_int k) where
  collarMap := fun z => C.φ k z.1
  continuous_collarMap := (C.φ_open k).continuous.comp
    (Continuous.subtype_mk continuous_subtype_val (fun z => whitneyModelOuterCollar_subset_outerThickOpen' z.2))
  injective_collarMap := fun z₁ z₂ h => Subtype.ext (congrArg (Subtype.val : whitneyModelOuterThickOpen → Euc4)
    ((C.φ_open k).injective (show (fun x : whitneyModelOuterThickOpen => C.φ k x.1)
      ⟨z₁.1, whitneyModelOuterCollar_subset_outerThickOpen' z₁.2⟩ =
      (fun x : whitneyModelOuterThickOpen => C.φ k x.1)
      ⟨z₂.1, whitneyModelOuterCollar_subset_outerThickOpen' z₂.2⟩ from h)))
  agrees_b_int := fun _ => rfl
  outerOpen_subset_K := by
    rintro _ ⟨z, hz_open, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨k, z.1, hz_open, rfl⟩)

lemma range_col_eq (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) (k : χ) :
    Set.range (C.col k).collarMap = C.φ k '' whitneyModelOuterCollar := by
  ext m; constructor
  · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- **Automatic `path_to_dual` for BOTH `colCore` (`K_col = whitneyModelOuterCollar`) AND `colCoreBig`
(`K_col = whitneyModelBigCollar`)**, with ZERO extra `collar_rect` hypothesis! -/
theorem auto_path_to_dual
    (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY)
    (hsph_inj : ∀ i, Function.Injective (sph belt att i).core)
    (hsph_lf : LocallyFinite (fun i => Set.range (sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (sph belt att i).core ∩ Set.range (sph belt att j).core).Finite)
    (K_col : Set Euc4) (hK_sub : K_col ⊆ whitneyModelOuterThickOpen)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (ha₀_lt : a₀ < 3 / 2 + 1 / 256) (ha₁_lt : a₁ < 1 + 1 / 128)
    (hK_arch : ∀ v : Euc 2, archSheet4D v ∈ K_col ↔ |v 0| ≤ a₀ ∧ |v 1| ≤ a₁)
    (hK_flat : ∀ v : Euc 2, flatSheetB4D v ∈ K_col ↔ |v 0| ≤ a₀ ∧ |v 1| ≤ a₁)
    (s_dual : ι₁ ⊕ ι₂ → SphereS2)
    (hs_dual_out : ∀ i, (sph belt att i).core (s_dual i) ∉
      (⋃ j ∈ ({j : ι₁ ⊕ ι₂ | j ≠ i} : Set (ι₁ ⊕ ι₂)), Set.range (sph belt att j).core) ∪
        ⋃ k : χ, C.φ k '' K_col) :
    ∀ (i : ι₁ ⊕ ι₂) (s₀ : SphereS2),
      (sph belt att i).core s₀ ∉
        ((⋃ j ∈ ({j : ι₁ ⊕ ι₂ | j ≠ i} : Set (ι₁ ⊕ ι₂)), Set.range (sph belt att j).core) ∪
          ⋃ k : χ, C.φ k '' K_col) →
      ∃ α : C(unitInterval, SphereS2),
        α 0 = s₀ ∧ α 1 = s_dual i ∧
        ∀ t : unitInterval, (sph belt att i).core (α t) ∉
          ((⋃ j ∈ ({j : ι₁ ⊕ ι₂ | j ≠ i} : Set (ι₁ ⊕ ι₂)), Set.range (sph belt att j).core) ∪
            ⋃ k : χ, C.φ k '' K_col) := by
  intro i s₀ hs₀
  have hcol_pw : Pairwise (Disjoint on fun k : χ => C.φ k '' K_col) := fun k₁ k₂ hne =>
    (C.φ_pw hne).mono (Set.image_mono hK_sub) (Set.image_mono hK_sub)
  have hcol_lf : LocallyFinite (fun k : χ => C.φ k '' K_col) :=
    C.φ_lf.subset fun k => Set.image_mono hK_sub
  refine exists_path_to_dual_on_sphereS2_4d (fun j => (sph belt att j).core)
    (fun j => (sph belt att j).core.continuous) hsph_inj hsph_lf hsph_inter_fin
    (fun k => C.φ k '' K_col) hcol_pw hcol_lf i ?_ hs₀ (hs_dual_out i)
  intro k hne
  cases i with
  | inl x =>
    have hx_eq : x = pairX k := by
      by_contra hne_x
      rcases hne with ⟨m, hm1, hm2⟩
      exact Set.disjoint_left.mp (C.φ_otherB_thick k x hne_x) hm1 (Set.image_mono hK_sub hm2)
    subst hx_eq
    refine exists_collaredDisc_on_sphereS2_of_sheet_rect (belt (pairX k)).core
      (belt (pairX k)).core.continuous (hsph_inj (Sum.inl (pairX k)))
      (C.φ k) (C.φ_open k) flatSheetB4D
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j
        · exact PiLp.continuous_apply 2 _ 0
        · exact continuous_const
        · exact continuous_const
        · exact PiLp.continuous_apply 2 _ 1))
      (fun z => WithLp.toLp 2 ![z 0, z 3])
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j
        · exact PiLp.continuous_apply 2 _ 0
        · exact PiLp.continuous_apply 2 _ 3))
      (fun v => by ext j; fin_cases j <;> rfl)
      ha₀ ha₁ ha₀_lt ha₁_lt (fun v hv0 hv1 => flatSheetB4D_mem_outerThickOpen hv0 hv1)
      K_col hK_sub ?_ hK_flat
    rw [C.φ_B_thick k]; congr 1; ext z
    simp only [mem_ofPred_eq, flatSheetB4D]
    constructor
    · rintro ⟨hz, hz1, hz2⟩
      refine ⟨hz, WithLp.toLp 2 ![z 0, z 3], ?_⟩
      ext j; fin_cases j <;> simp [hz1, hz2]
    · rintro ⟨hz, v, rfl⟩
      exact ⟨hz, rfl, rfl⟩
  | inr y =>
    have hy_eq : y = pairY k := by
      by_contra hne_y
      rcases hne with ⟨m, hm1, hm2⟩
      exact Set.disjoint_left.mp (C.φ_otherA_thick k y hne_y) hm1 (Set.image_mono hK_sub hm2)
    subst hy_eq
    refine exists_collaredDisc_on_sphereS2_of_sheet_rect (att (pairY k)).core
      (att (pairY k)).core.continuous (hsph_inj (Sum.inr (pairY k)))
      (C.φ k) (C.φ_open k) archSheet4D contDiff_archSheet4D.continuous
      (fun z => WithLp.toLp 2 ![z 0, z 2])
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j
        · exact PiLp.continuous_apply 2 _ 0
        · exact PiLp.continuous_apply 2 _ 2))
      (fun v => by ext j; fin_cases j <;> rfl)
      ha₀ ha₁ ha₀_lt ha₁_lt (fun v hv0 hv1 => archSheet4D_mem_outerThickOpen hv0 hv1)
      K_col hK_sub ?_ hK_arch
    rw [C.φ_A_thick k]; congr 1; ext z
    simp only [mem_ofPred_eq, archSheet4D]
    constructor
    · rintro ⟨hz, hz1, hz3⟩
      refine ⟨hz, WithLp.toLp 2 ![z 0, z 2], ?_⟩
      ext j; fin_cases j <;> simp [hz1, hz3]
    · rintro ⟨hz, v, rfl⟩
      exact ⟨hz, rfl, rfl⟩

/-- **Automatic `AnnularSphereCollarDualSystem` Assembly (`toAnnularSphereCollarDualSystem`)** on
the standard collar `whitneyModelOuterCollar`, with ZERO `path_to_dual` or `collar_rect` obligations! -/
def toAnnularSphereCollarDualSystem
    (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY)
    (hsph_inj : ∀ i, Function.Injective (sph belt att i).core)
    (hsph_bij : ∀ (i : ι₁ ⊕ ι₂) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((sph belt att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (sph belt att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hsph_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (Set.range (sph belt att i).framing))
    (hsph_lf : LocallyFinite (fun i => Set.range (sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (sph belt att i).core ∩ Set.range (sph belt att j).core).Finite)
    (dual : ι₁ ⊕ ι₂ → AnnularCInfFramedSphere M ∅)
    (dual_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (dual i).framing))
    (s_dual : ι₁ ⊕ ι₂ → SphereS2) (pole : ι₁ ⊕ ι₂ → SphereS2)
    (dual_hit : ∀ i, (sph belt att i).core (s_dual i) = (dual i).core (pole i))
    (s_dual_out : ∀ i, (sph belt att i).core (s_dual i) ∉
      (⋃ j ∈ ({j : ι₁ ⊕ ι₂ | j ≠ i} : Set (ι₁ ⊕ ι₂)), Set.range (sph belt att j).core) ∪
        ⋃ k : χ, C.φ k '' whitneyModelOuterThickOpen)
    (chart : ∀ i, SmoothTransverseChart r (chainControlRadius δ_det 4 (by omega)) ∅
      (Set.range (sph belt att i).core) (Set.range (dual i).core)
      ((sph belt att i).core (s_dual i)))
    (chart_excl : ∀ i,
      ((⋃ j, Set.range (sph belt att j).core) ∪
        (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) ∩
        (chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
        (chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (dual_unique : ∀ (i : ι₁ ⊕ ι₂) (x : SphereS2),
      (dual i).core x ∈
        ((⋃ j, Set.range (sph belt att j).core) ∪
          (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = pole i)
    (latR : ι₁ ⊕ ι₂ → ℝ) (latR_pos : ∀ i, 0 < latR i)
    (merCenter : ι₁ ⊕ ι₂ → Euc 2) (merRad : ι₁ ⊕ ι₂ → ℝ) (merRad_pos : ∀ i, 0 < merRad i)
    (mer_in : ∀ i, ‖merCenter i‖ ^ 2 + (merRad i) ^ 2 ≤ 1)
    (meridian : ∀ (i : ι₁ ⊕ ι₂) (z : BoundaryS1),
      (dual i).core (puncturedSphereCap (pole i) (latR_pos i) (boundaryS1ToD2 z)) =
        (chart i).chart.scaledEmbed (euc2ProdToEuc4 (merCenter i, merRad i • (z : Euc 2)))) :
    AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ where
  sph := sph belt att
  sph_inj := hsph_inj
  sph_bij := hsph_bij
  sph_small := hsph_small
  sph_lf := hsph_lf
  sph_inter_finite := hsph_inter_fin
  colTube := C.colTube
  colTube_open := C.colTube_open
  colTube_pw := fun k₁ k₂ hne => by
    show Disjoint (Set.range (C.colTube k₁)) (Set.range (C.colTube k₂))
    rw [C.range_colTube_eq k₁, C.range_colTube_eq k₂]; exact C.φ_pw hne
  colTube_lf := by
    have hEq : (fun k => Set.range (C.colTube k)) = fun k => C.φ k '' whitneyModelOuterThickOpen :=
      funext C.range_colTube_eq
    rw [hEq]; exact C.φ_lf
  colTube_small := fun k => by rw [C.range_colTube_eq k]; exact C.φ_small k
  dual := dual
  dual_small := dual_small
  s_dual := s_dual
  pole := pole
  dual_hit := dual_hit
  chart := chart
  chart_excl := fun i => by
    refine (Set.inter_subset_inter_left _ (Set.union_subset_union_right _ (Set.iUnion_mono fun k => ?_))).trans
      (chart_excl i)
    rw [C.colTube_core_eq k]; exact Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen'
  dual_unique := fun i x hx => by
    apply dual_unique i x
    rcases hx with hS | hC
    · exact Or.inl hS
    · right; rcases mem_iUnion.mp hC with ⟨k, hk⟩
      rw [C.colTube_core_eq k] at hk
      exact mem_iUnion.mpr ⟨k, Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen' hk⟩
  latR := latR
  latR_pos := latR_pos
  merCenter := merCenter
  merRad := merRad
  merRad_pos := merRad_pos
  mer_in := mer_in
  meridian := meridian
  path_to_dual := fun i s₀ hs₀ => by
    have hEq : (⋃ k : χ, C.colTube k '' {q : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge q.2.1 ≤ 1}) =
        ⋃ k : χ, C.φ k '' whitneyModelOuterCollar := by
      congr 1; funext k; exact C.colTube_core_eq k
    rw [hEq] at hs₀ ⊢
    exact C.auto_path_to_dual hsph_inj hsph_lf hsph_inter_fin whitneyModelOuterCollar
      whitneyModelOuterCollar_subset_outerThickOpen' (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      whitneyModelOuterCollar_inter_archSheet_iff whitneyModelOuterCollar_inter_flatSheetB_iff
      s_dual (fun j hmem => s_dual_out j (by
        rcases hmem with h1 | h2
        · exact Or.inl h1
        · right; rcases mem_iUnion.mp h2 with ⟨k, hk⟩
          exact mem_iUnion.mpr ⟨k, Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen' hk⟩))
      i s₀ hs₀

/-- **Automatic Expanded `AnnularSphereCollarDualSystem` Assembly (`toBigAnnularSphereCollarDualSystem`)**
on the expanded `1/1024`-margin collar `whitneyModelBigCollar` (strictly containing `thinBox (1/4096)`)! -/
def toBigAnnularSphereCollarDualSystem
    (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY)
    (hsph_inj : ∀ i, Function.Injective (sph belt att i).core)
    (hsph_bij : ∀ (i : ι₁ ⊕ ι₂) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((sph belt att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (sph belt att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hsph_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (Set.range (sph belt att i).framing))
    (hsph_lf : LocallyFinite (fun i => Set.range (sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (sph belt att i).core ∩ Set.range (sph belt att j).core).Finite)
    (dual : ι₁ ⊕ ι₂ → AnnularCInfFramedSphere M ∅)
    (dual_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (dual i).framing))
    (s_dual : ι₁ ⊕ ι₂ → SphereS2) (pole : ι₁ ⊕ ι₂ → SphereS2)
    (dual_hit : ∀ i, (sph belt att i).core (s_dual i) = (dual i).core (pole i))
    (s_dual_out : ∀ i, (sph belt att i).core (s_dual i) ∉
      (⋃ j ∈ ({j : ι₁ ⊕ ι₂ | j ≠ i} : Set (ι₁ ⊕ ι₂)), Set.range (sph belt att j).core) ∪
        ⋃ k : χ, C.φ k '' whitneyModelOuterThickOpen)
    (chart : ∀ i, SmoothTransverseChart r (chainControlRadius δ_det 4 (by omega)) ∅
      (Set.range (sph belt att i).core) (Set.range (dual i).core)
      ((sph belt att i).core (s_dual i)))
    (chart_excl : ∀ i,
      ((⋃ j, Set.range (sph belt att j).core) ∪
        (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) ∩
        (chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
        (chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (dual_unique : ∀ (i : ι₁ ⊕ ι₂) (x : SphereS2),
      (dual i).core x ∈
        ((⋃ j, Set.range (sph belt att j).core) ∪
          (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = pole i)
    (latR : ι₁ ⊕ ι₂ → ℝ) (latR_pos : ∀ i, 0 < latR i)
    (merCenter : ι₁ ⊕ ι₂ → Euc 2) (merRad : ι₁ ⊕ ι₂ → ℝ) (merRad_pos : ∀ i, 0 < merRad i)
    (mer_in : ∀ i, ‖merCenter i‖ ^ 2 + (merRad i) ^ 2 ≤ 1)
    (meridian : ∀ (i : ι₁ ⊕ ι₂) (z : BoundaryS1),
      (dual i).core (puncturedSphereCap (pole i) (latR_pos i) (boundaryS1ToD2 z)) =
        (chart i).chart.scaledEmbed (euc2ProdToEuc4 (merCenter i, merRad i • (z : Euc 2)))) :
    AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ where
  sph := sph belt att
  sph_inj := hsph_inj
  sph_bij := hsph_bij
  sph_small := hsph_small
  sph_lf := hsph_lf
  sph_inter_finite := hsph_inter_fin
  colTube := C.colTubeBig
  colTube_open := C.colTubeBig_open
  colTube_pw := fun k₁ k₂ hne =>
    (C.φ_pw hne).mono (C.range_colTubeBig_subset k₁) (C.range_colTubeBig_subset k₂)
  colTube_lf := C.φ_lf.subset C.range_colTubeBig_subset
  colTube_small := fun k => (C.φ_small k).mono (C.range_colTubeBig_subset k)
  dual := dual
  dual_small := dual_small
  s_dual := s_dual
  pole := pole
  dual_hit := dual_hit
  chart := chart
  chart_excl := fun i => by
    refine (Set.inter_subset_inter_left _ (Set.union_subset_union_right _ (Set.iUnion_mono fun k => ?_))).trans
      (chart_excl i)
    exact (Set.image_subset_range _ _).trans (C.range_colTubeBig_subset k)
  dual_unique := fun i x hx => by
    apply dual_unique i x
    rcases hx with hS | hC
    · exact Or.inl hS
    · right; rcases mem_iUnion.mp hC with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨k, C.range_colTubeBig_subset k (Set.image_subset_range _ _ hk)⟩
  latR := latR
  latR_pos := latR_pos
  merCenter := merCenter
  merRad := merRad
  merRad_pos := merRad_pos
  mer_in := mer_in
  meridian := meridian
  path_to_dual := fun i s₀ hs₀ => by
    have hBig_sub : whitneyModelBigCollar ⊆ whitneyModelOuterThickOpen := by
      rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
      exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
        lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num))).trans
        whitneyBigCollarTubeParam_image_open_subset_outerThickOpen
    have hEq : (⋃ k : χ, C.colTubeBig k '' {q : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge q.2.1 ≤ 1}) =
        ⋃ k : χ, C.φ k '' whitneyModelBigCollar := by
      congr 1; funext k; exact C.colTubeBig_core_eq k
    rw [hEq] at hs₀ ⊢
    exact C.auto_path_to_dual hsph_inj hsph_lf hsph_inter_fin whitneyModelBigCollar hBig_sub
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      whitneyModelBigCollar_inter_archSheet_iff whitneyModelBigCollar_inter_flatSheetB_iff
      s_dual (fun j hmem => s_dual_out j (by
        rcases hmem with h1 | h2
        · exact Or.inl h1
        · right; rcases mem_iUnion.mp h2 with ⟨k, hk⟩
          exact mem_iUnion.mpr ⟨k, Set.image_mono hBig_sub hk⟩))
      i s₀ hs₀

end SmoothOuterCollarSystem

/-- **Constructing a Smooth Open Outer Whitney Collar Embedding from `GuidingArcChart4D`**:
Given ANY open `U ⊆ M⁴` with `< δ_tiny` control diameter and a smooth embedded guiding arc
`γ : (-1/4, 5/4) ↪ U` (joining two opposite-sign crossing points `γ 0` and `γ 1`!),
`GuidingArcChart4D.exists_smoothChart4D_along_embedded_arc` produces a maximal-atlas
`C : SmoothChart4D M ∅` straightening `γ([0, 1])` onto `[0, 1] × {0, 0, 0}`; scaling
`whitneyModelOuterThickOpen` linearly into `Metric.ball C.center C.radius` yields a `C^∞` open
embedding `φ : Euc4 → M` with bijective `fderiv`, image inside `U` (hence `< δ_tiny`-controlled!),
and taking the model crossing points `(±1/√2, 1, 0, 0)` to `γ 0` and `γ 1` (after affine centering)! -/
theorem exists_smoothOuterCollar_of_guided_arc_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius}
    {U : Set M} (hU_open : IsOpen U) (hU_small : HasControlDiameter r δ U)
    {γ : ℝ → M}
    (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ_U : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ t ∈ U)
    (hγ_inj : Set.InjOn γ (Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ_imm : ∀ t ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ), ∀ (e : OpenPartialHomeomorph M Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ e.source → deriv (e ∘ γ) t ≠ 0) :
    ∃ (C : SmoothChart4D M ∅) (c_sc : ℝ) (φ : Euc4 → M),
      0 < c_sc ∧
      C.imgBall ⊆ U ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, C.e.symm (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) = γ t) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen ∧
      Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) ∧
      (∀ x ∈ whitneyModelOuterThickOpen,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) ∧
      φ '' whitneyModelOuterThickOpen ⊆ U ∧
      HasControlDiameter r δ (φ '' whitneyModelOuterThickOpen) := by
  obtain ⟨C, hC_U, hC_arc⟩ := exists_smoothChart4D_along_embedded_arc
    (K := (∅ : Set M)) hU_open (Set.disjoint_empty _) (by norm_num : (-(1 / 4 : ℝ)) < 5 / 4)
    hγ_sm hγ_U hγ_inj hγ_imm (by norm_num : (-(1 / 4 : ℝ)) < 0) zero_lt_one (by norm_num : (1 : ℝ) < 5 / 4)
  -- Scale `whitneyModelOuterThickOpen` (`‖x‖ ≤ 10`) into `Metric.ball C.center C.radius`!
  let c_sc : ℝ := C.radius / 20
  have hc_pos : 0 < c_sc := div_pos C.radius_pos (by norm_num)
  let aff : Euc4 → Euc4 := fun x => C.center + c_sc • x
  have haff_cd : ContDiff ℝ ∞ aff := contDiff_const.add (contDiff_id.const_smul c_sc)
  have haff_in_ball : ∀ x ∈ whitneyModelOuterThickOpen, aff x ∈ Metric.ball C.center C.radius := by
    intro x hx
    rcases hx with ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
    have hy0 : |y 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hy
    have hy12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) < 1 + 1 / 64 := lt_of_le_of_lt (le_max_right _ _) hy
    have hro := whitneyROut_bounds θ
    have hr_pos : 0 < whitneyCollarRad θ (y 0) := whitneyCollarRad_pos (abs_lt.mp hy0).1.le
    have hr_le : whitneyCollarRad θ (y 0) ≤ 10 := by
      unfold whitneyCollarRad; nlinarith [(abs_lt.mp hy0).2]
    have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hnorm_lt : ‖whitneyCollarTubeParam (θ, y)‖ < 15 := by
      have hsq : ‖whitneyCollarTubeParam (θ, y)‖ ^ 2 < 15 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [whitneyCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
        have h23 : y 1 ^ 2 + y 2 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hy12 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity)] at this
        have hθ1_le : |θ.1 1| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 0)]
        have h01 : (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
            (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1) ^ 2 ≤ (3 / 2 + 10) ^ 2 := by
          have hexp : (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
              (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1) ^ 2 =
              whitneyCollarRad θ (y 0) ^ 2 + 3 * whitneyCollarRad θ (y 0) * θ.1 1 + 9 / 4 := by
            nlinarith [hsqθ]
          nlinarith [hexp, (abs_le.mp hθ1_le).2]
        nlinarith
      nlinarith [norm_nonneg (whitneyCollarTubeParam (θ, y))]
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖C.center + c_sc • whitneyCollarTubeParam (θ, y) - C.center‖ < C.radius
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    dsimp only [c_sc]; nlinarith [C.radius_pos]
  let φ : Euc4 → M := fun x => C.e.symm (aff x)
  have hsymm_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm C.e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas)
  have hball_tgt : Metric.ball C.center C.radius ⊆ C.e.target :=
    Metric.ball_subset_closedBall.trans C.closedBall_subset_target
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen :=
    hsymm_sm.comp haff_cd.contMDiff.contMDiffOn fun x hx => hball_tgt (haff_in_ball x hx)
  have haff_oe : Topology.IsOpenEmbedding aff :=
    (Homeomorph.addLeft C.center).isOpenEmbedding.comp
      (Homeomorph.smulOfNeZero c_sc hc_pos.ne').isOpenEmbedding
  have hφ_oe : Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) := by
    let g : whitneyModelOuterThickOpen → C.e.target :=
      Set.codRestrict (aff ∘ (Subtype.val : whitneyModelOuterThickOpen → Euc4)) C.e.target
        (fun x => hball_tgt (haff_in_ball x.1 x.2))
    have hg_oe : Topology.IsOpenEmbedding g := by
      have hcomp := haff_oe.comp isOpen_whitneyModelOuterThickOpen.isOpenEmbedding_subtypeVal
      refine ⟨hcomp.isEmbedding.codRestrict C.e.target _, ?_⟩
      have hsub : Subtype.val '' Set.range g =
          Set.range (aff ∘ (Subtype.val : whitneyModelOuterThickOpen → Euc4)) := by
        ext z; constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨g x, ⟨x, rfl⟩, rfl⟩
      exact C.e.open_target.isOpenEmbedding_subtypeVal.isEmbedding.isOpen_iff.mpr
        ⟨Subtype.val '' Set.range g, hsub ▸ hcomp.isOpen_range,
          by ext z; simp only [mem_preimage, mem_image, Subtype.val_inj, exists_eq_right]⟩
    have hsymm_oe : Topology.IsOpenEmbedding (fun y : C.e.target => C.e.symm y.1) := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuousOn_iff_continuous_domRestrict.mp C.e.continuousOn_symm)
        (fun y₁ y₂ h => Subtype.ext (C.e.symm.injOn y₁.2 y₂.2 h)) fun U hU => ?_
      have hUe : IsOpen ((Subtype.val : C.e.target → Euc4) '' U) :=
        C.e.open_target.isOpenMap_subtype_val U hU
      have hEq : (fun y : C.e.target => C.e.symm y.1) '' U = C.e.symm '' ((Subtype.val : C.e.target → Euc4) '' U) := by
        ext m; simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      rw [hEq]
      exact C.e.symm.isOpen_image_of_subset_source hUe (Set.image_subset_iff.mpr fun y _ => y.2)
    exact hsymm_oe.comp hg_oe
  have hφ_sub_U : φ '' whitneyModelOuterThickOpen ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hC_U ⟨aff x, Metric.ball_subset_closedBall (haff_in_ball x hx), rfl⟩
  refine ⟨C, c_sc, φ, hc_pos, hC_U, fun t ht => (hC_arc t ht).2, hφ_sm, hφ_oe, ?_, hφ_sub_U, hU_small.mono hφ_sub_U⟩
  intro x hx
  have hsrc : φ x ∈ C.e.source := C.e.map_target (hball_tgt (haff_in_ball x hx))
  have hbij_Ce : Function.Bijective (fderiv ℝ (C.e ∘ φ) x) := by
    have hev : (C.e ∘ φ) =ᶠ[𝓝 x] aff := by
      filter_upwards [isOpen_whitneyModelOuterThickOpen.mem_nhds hx] with y hy
      exact C.e.right_inv (hball_tgt (haff_in_ball y hy))
    rw [hev.fderiv_eq]
    let L : Euc4 →L[ℝ] Euc4 := c_sc • ContinuousLinearMap.id ℝ Euc4
    have hfd : HasFDerivAt aff L x := (L.hasFDerivAt (x := x)).const_add C.center
    rw [hfd.fderiv]
    refine ⟨fun a b h => smul_right_injective Euc4 hc_pos.ne' h, fun w => ⟨c_sc⁻¹ • w, ?_⟩⟩
    change c_sc • (c_sc⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  exact (bijective_fderiv_iff_chart_4d (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hx))
    C.e_mem_atlas hsrc).mpr hbij_Ce

end Part1OuterCollarsAndExpandedSystem

end Poincare4DModern.Outer
