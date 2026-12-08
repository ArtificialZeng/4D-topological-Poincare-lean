import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5B_ParShellConvexAndDiffPush4D
import Poincare4DModern.DiffTop.SardTransversality

/-!
# Frontier #3 `Sub2.4` — Module 06C6A: Monotone 2D Guide Strips in `D_q` Coordinates
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C6A_MonoGuideStrips4D`)

Provides the pure 2D smooth curve & strip routing primitives used by `S24C_06C6B_Stage1MonoHandoff4D`
to ensure every Stage-1 `.parallelTorus` guide strip enters the narrow closed shell
`s24cModelNarrowShellC (1/256)` monotonically along a clean vertical crossing slice:

1. **`s24cRot45` & `s24cModelNarrowFootprintDq`**:
   Orthogonal involution turning `D_q` coordinates `(u₀, u₁)` into sum/diff coordinates
   `(x, y) = ((u₀+u₁)/√2, (u₀-u₁)/√2)`, plus exact equivalence between `s24cModelNarrowFootprintDq c`
   and `s24cModelNarrowShellC c`.
2. **Smooth 1D Building Blocks (`s24cSmoothCap`, `s24cSmoothRamp`, `s24c_smooth_linear_tail`,
   `s24c_smooth_reparam_knots`)**:
   - FTC-based `C^∞` ramp-to-constant and zero-to-linear primitives;
   - Smooth strictly decreasing linear-tail extension matching `g` on `t ≤ t₁`;
   - Smooth strictly increasing knot reparametrization fixing `0 < a₁ < a₂ < a₃ < 1` onto
     prescribed targets `0 < b₁ < b₂ < b₃ < b₄`.
3. **1D Simultaneous Regular Value (`s24c_06c6a_exists_simultaneous_regular_value_1d`) &
   Smooth Polar Representation (`s24cPolar`, `s24cLocalAngle`)**:
   Finds a simultaneous regular radius `r_D'` for finitely many smooth curves via 1D Sard.
4. **Tubular Strip Thickening (`s24c_06c6a_normal_strip_of_curves`)**:
   Thickens any finite pairwise-disjoint family of regular `C^∞` curves `γ : Fin n → ℝ → Euc 2`
   into regular injective 2D strips `Φ r (s₀, s₁) = γ r s₀ + s₁ • rot90 (deriv (γ r) s₀)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: 45-Degree Orthogonal Involution & `D_q` Narrow Footprint -/

section Rot45AndFootprint

/-- Exact orthogonal involution `(u₀, u₁) ↦ ((u₀ + u₁)/√2, (u₀ - u₁)/√2)` on `Euc 2`. -/
def s24cRot45 (p : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![(p 0 + p 1) / Real.sqrt 2, (p 0 - p 1) / Real.sqrt 2]

def s24cRot45CLM : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := s24cRot45
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [s24cRot45] <;> ring
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp [s24cRot45] <;> ring }

lemma s24cRot45CLM_apply (p : Euc 2) : s24cRot45CLM p = s24cRot45 p := rfl

lemma s24cRot45_invol (p : Euc 2) : s24cRot45 (s24cRot45 p) = p := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change ((p 0 + p 1) / Real.sqrt 2 + (p 0 - p 1) / Real.sqrt 2) / Real.sqrt 2 = p 0
    field_simp [h2]; rw [hsq]; ring
  · change ((p 0 + p 1) / Real.sqrt 2 - (p 0 - p 1) / Real.sqrt 2) / Real.sqrt 2 = p 1
    field_simp [h2]; rw [hsq]; ring

lemma s24cRot45_norm (p : Euc 2) : ‖s24cRot45 p‖ = ‖p‖ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [s24cRot45, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  field_simp [h2]
  rw [show (p 0 + p 1) ^ 2 + (p 0 - p 1) ^ 2 = 2 * (p 0 ^ 2 + p 1 ^ 2) by ring, hsq2]

lemma s24cRot45_sum_diff (p : Euc 2) :
    (s24cRot45 p) 0 + (s24cRot45 p) 1 = Real.sqrt 2 * p 0 ∧
    (s24cRot45 p) 0 - (s24cRot45 p) 1 = Real.sqrt 2 * p 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · change (p 0 + p 1) / Real.sqrt 2 + (p 0 - p 1) / Real.sqrt 2 = Real.sqrt 2 * p 0
    field_simp [h2]; rw [hsq2]; ring
  · change (p 0 + p 1) / Real.sqrt 2 - (p 0 - p 1) / Real.sqrt 2 = Real.sqrt 2 * p 1
    field_simp [h2]; rw [hsq2]; ring

lemma s24cRot45_bij : Function.Bijective s24cRot45 :=
  Function.Involutive.bijective s24cRot45_invol

/-- Exact pullback of `s24cModelNarrowShellC c` into `D_q` coordinates `u ∈ ball 0 2`. -/
def s24cModelNarrowFootprintDq (c : ℝ) : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ ^ 2 ≤ 25 / 128 ∧ 0 ≤ u 0 - u 1 ∧ u 0 - u 1 ≤ 20 * c ∧ -(20 / 64 : ℝ) ≤ u 0}

lemma s24cModelNarrowFootprintDq_iff (c : ℝ) {u : Euc 2} (hu : ‖u‖ < 2) :
    (WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0] : Euc4) ∈
      s24cModelNarrowShellC c ↔ u ∈ s24cModelNarrowFootprintDq c := by
  have hu0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
  have hu1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
  have hp0 : 0 < 1 + (1 / 20 : ℝ) * u 0 := by linarith [(abs_lt.mp hu0).1]
  have hp1 : 0 < 1 + (1 / 20 : ℝ) * u 1 := by linarith [(abs_lt.mp hu1).1]
  let z : Euc4 := WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]
  have hn1 : ‖euc4FstCLM z‖ = 1 + (1 / 20 : ℝ) * u 0 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hp0.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z, euc4FstCLM, euc4ToEuc2Prod, mkEuc2]
  have hn2 : ‖euc4SndCLM z‖ = 1 + (1 / 20 : ℝ) * u 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hp1.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z, euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
  have husq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  change z ∈ s24cModelNarrowShellC c ↔ u ∈ s24cModelNarrowFootprintDq c
  rw [mem_s24cModelNarrowShellC_iff, s24cNarrowFootprint2D, s24cModelNarrowFootprintDq]
  simp only [mem_ofPred_eq, hn1, hn2, cliffR0_sq, husq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma s24cModelNarrowFootprintDq_isCompact (c : ℝ) : IsCompact (s24cModelNarrowFootprintDq c) := by
  have hEq : s24cModelNarrowFootprintDq c =
      ({u : Euc 2 | ‖u‖ ^ 2 ≤ 25 / 128} ∩ {u : Euc 2 | 0 ≤ u 0 - u 1}) ∩
      ({u : Euc 2 | u 0 - u 1 ≤ 20 * c} ∩ {u : Euc 2 | -(20 / 64 : ℝ) ≤ u 0}) := by
    ext u; simp [s24cModelNarrowFootprintDq]; tauto
  have hcl : IsClosed
      (({u : Euc 2 | ‖u‖ ^ 2 ≤ 25 / 128} ∩ {u : Euc 2 | 0 ≤ u 0 - u 1}) ∩
      ({u : Euc 2 | u 0 - u 1 ≤ 20 * c} ∩ {u : Euc 2 | -(20 / 64 : ℝ) ≤ u 0})) :=
    ((isClosed_le (continuous_norm.pow 2) continuous_const).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).inter
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))
  refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset (hEq.symm ▸ hcl) fun u hu => ?_
  rw [mem_closedBall_zero_iff]; nlinarith [hu.1, norm_nonneg u]

lemma s24cModelNarrowFootprintDq_convex (c : ℝ) : Convex ℝ (s24cModelNarrowFootprintDq c) := by
  intro u hu v hv a b ha hb hab
  have hsq : ‖a • u + b • v‖ ^ 2 ≤ 25 / 128 := by
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq2 : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      have hnn_d : 0 ≤ a * (1 - a) * (‖u‖ - ‖v‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
      rw [hb_eq]; nlinarith
    have hlin : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 ≤ 25 / 128 := by
      have h1 : a * ‖u‖ ^ 2 ≤ a * (25 / 128) := mul_le_mul_of_nonneg_left hu.1 ha
      have h2 : b * ‖v‖ ^ 2 ≤ b * (25 / 128) := mul_le_mul_of_nonneg_left hv.1 hb
      have h3 : a * (25 / 128 : ℝ) + b * (25 / 128) = 25 / 128 := by rw [← add_mul, hab, one_mul]
      linarith
    have hnn : 0 ≤ a * ‖u‖ + b * ‖v‖ := by positivity
    nlinarith [norm_nonneg (a • u + b • v)]
  refine ⟨hsq, ?_, ?_, ?_⟩
  · change 0 ≤ (a * u 0 + b * v 0) - (a * u 1 + b * v 1)
    have h1 : 0 ≤ a * (u 0 - u 1) := mul_nonneg ha hu.2.1
    have h2 : 0 ≤ b * (v 0 - v 1) := mul_nonneg hb hv.2.1
    linarith
  · change (a * u 0 + b * v 0) - (a * u 1 + b * v 1) ≤ 20 * c
    have h1 : a * (u 0 - u 1) ≤ a * (20 * c) := mul_le_mul_of_nonneg_left hu.2.2.1 ha
    have h2 : b * (v 0 - v 1) ≤ b * (20 * c) := mul_le_mul_of_nonneg_left hv.2.2.1 hb
    have h3 : a * (20 * c) + b * (20 * c) = 20 * c := by rw [← add_mul, hab, one_mul]
    linarith
  · change -(20 / 64 : ℝ) ≤ a * u 0 + b * v 0
    have h1 : a * (-(20 / 64 : ℝ)) ≤ a * u 0 := mul_le_mul_of_nonneg_left hu.2.2.2 ha
    have h2 : b * (-(20 / 64 : ℝ)) ≤ b * v 0 := mul_le_mul_of_nonneg_left hv.2.2.2 hb
    have h3 : a * (-(20 / 64 : ℝ)) + b * (-(20 / 64 : ℝ)) = -(20 / 64) := by rw [← add_mul, hab, one_mul]
    linarith

lemma s24cModelNarrowFootprintDq_subset_closedBall (c : ℝ) :
    s24cModelNarrowFootprintDq c ⊆ Metric.closedBall (0 : Euc 2) (20 * cliffR0) := fun u hu => by
  rw [mem_closedBall_zero_iff]
  have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
  nlinarith [hu.1, hsq, norm_nonneg u, cliffR0_pos]

lemma s24c_rot45_mem_interior_narrowFootprintDq {c : ℝ} {p : Euc 2}
    (hp_sq : ‖p‖ ^ 2 < 25 / 128) (hy0 : 0 < p 1)
    (hyc : Real.sqrt 2 * p 1 < 20 * c) (hx_lo : -(20 / 64 : ℝ) < (p 0 + p 1) / Real.sqrt 2) :
    s24cRot45 p ∈ interior (s24cModelNarrowFootprintDq c) := by
  let U : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ^ 2 < 25 / 128} ∩ {u : Euc 2 | 0 < u 0 - u 1} ∩
    {u : Euc 2 | u 0 - u 1 < 20 * c} ∩ {u : Euc 2 | -(20 / 64 : ℝ) < u 0}
  have hUo : IsOpen U :=
    (((isOpen_lt (continuous_norm.pow 2) continuous_const).inter
      (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const)).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hUsub : U ⊆ s24cModelNarrowFootprintDq c := fun u hu =>
    ⟨hu.1.1.1.le, hu.1.1.2.le, hu.1.2.le, hu.2.le⟩
  refine interior_maximal hUsub hUo ?_
  have hd := (s24cRot45_sum_diff p).2
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change ‖s24cRot45 p‖ ^ 2 < 25 / 128; rwa [s24cRot45_norm]
  · change 0 < (s24cRot45 p) 0 - (s24cRot45 p) 1; rw [hd]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hy0
  · change (s24cRot45 p) 0 - (s24cRot45 p) 1 < 20 * c; rwa [hd]
  · exact hx_lo

end Rot45AndFootprint

/-! ## Section 2: Smooth 1D Building Blocks (`s24cSmoothCap`, `s24cSmoothRamp`, Linear Tail & Knot Reparam) -/

section Smooth1DBlocks

/-- Helper: `ContDiff ℝ ∞ f` from everywhere derivative `HasDerivAt f (g t) t` with `ContDiff ℝ ∞ g`. -/
lemma s24c_contDiff_of_hasDerivAt {f g : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt f (g t) t) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  | succ k _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
    have hdeq : deriv f = g := funext fun t => (hderiv t).deriv
    rw [hdeq]
    exact hg.of_le (by simp)

private lemma s24c_smoothTransition_cont : Continuous Real.smoothTransition :=
  (Real.smoothTransition.contDiff (n := 0)).continuous

private lemma s24c_one_sub_smoothTransition_cont :
    Continuous (fun s : ℝ => 1 - Real.smoothTransition s) :=
  continuous_const.sub s24c_smoothTransition_cont

/-- Smooth cap function `∫_0^u (1 - smoothTransition s) ds`: equals `u` on `u ≤ 0`,
constant `s24cCapConst ∈ (0, 1)` on `u ≥ 1`, and has strictly positive derivative on `u < 1`. -/
def s24cSmoothCap (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (1 - Real.smoothTransition s)

def s24cCapConst : ℝ := s24cSmoothCap 1

lemma s24c_hasDerivAt_smoothCap (u : ℝ) :
    HasDerivAt s24cSmoothCap (1 - Real.smoothTransition u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (s24c_one_sub_smoothTransition_cont.intervalIntegrable 0 u)
    (s24c_one_sub_smoothTransition_cont.stronglyMeasurableAtFilter _ _)
    s24c_one_sub_smoothTransition_cont.continuousAt

lemma s24c_contDiff_smoothCap : ContDiff ℝ ∞ s24cSmoothCap :=
  s24c_contDiff_of_hasDerivAt s24c_hasDerivAt_smoothCap (contDiff_const.sub Real.smoothTransition.contDiff)

lemma s24c_smoothCap_of_nonpos {u : ℝ} (hu : u ≤ 0) : s24cSmoothCap u = u := by
  have hEq : Set.EqOn (fun s => 1 - Real.smoothTransition s) (fun _ => (1 : ℝ)) (Set.uIcc 0 u) := by
    intro s hs
    rw [Set.uIcc_of_ge hu] at hs
    simp [Real.smoothTransition.zero_of_nonpos hs.2]
  dsimp only [s24cSmoothCap]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

lemma s24c_smoothCap_of_one_le {u : ℝ} (hu : 1 ≤ u) : s24cSmoothCap u = s24cCapConst := by
  have h0 : ∫ s in (1 : ℝ)..u, (1 - Real.smoothTransition s) = 0 := by
    have hEq : Set.EqOn (fun s => 1 - Real.smoothTransition s) (fun _ => (0 : ℝ)) (Set.uIcc 1 u) := by
      intro s hs
      rw [Set.uIcc_of_le hu] at hs
      simp [Real.smoothTransition.one_of_one_le hs.1]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  dsimp only [s24cCapConst, s24cSmoothCap]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (s24c_one_sub_smoothTransition_cont.intervalIntegrable 0 1)
    (s24c_one_sub_smoothTransition_cont.intervalIntegrable 1 u), h0, add_zero]

lemma s24c_smoothCap_mono : Monotone s24cSmoothCap := by
  apply monotone_of_deriv_nonneg (fun t => (s24c_hasDerivAt_smoothCap t).differentiableAt)
  intro t; rw [(s24c_hasDerivAt_smoothCap t).deriv]
  linarith [Real.smoothTransition.le_one t]

lemma s24c_capConst_bounds : 0 < s24cCapConst ∧ s24cCapConst < 1 := by
  have hpos : 0 < s24cCapConst := by
    have h1 : 0 < ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - Real.smoothTransition s) := by
      refine intervalIntegral.integral_pos (by norm_num) s24c_one_sub_smoothTransition_cont.continuousOn
        (fun s _ => by linarith [Real.smoothTransition.le_one s])
        ⟨0, ⟨le_rfl, by norm_num⟩, by simp [Real.smoothTransition.zero_of_nonpos le_rfl]⟩
    have h2 : 0 ≤ ∫ s in (1 / 2 : ℝ)..(1 : ℝ), (1 - Real.smoothTransition s) :=
      intervalIntegral.integral_nonneg (by norm_num) fun s _ => by linarith [Real.smoothTransition.le_one s]
    dsimp only [s24cCapConst, s24cSmoothCap]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (s24c_one_sub_smoothTransition_cont.intervalIntegrable 0 (1 / 2))
      (s24c_one_sub_smoothTransition_cont.intervalIntegrable (1 / 2) 1)]
    linarith
  have hlt1 : s24cCapConst < 1 := by
    have h1 : 0 < ∫ s in (0 : ℝ)..(1 : ℝ), Real.smoothTransition s :=
      intervalIntegral.integral_pos zero_lt_one s24c_smoothTransition_cont.continuousOn
        (fun s _ => Real.smoothTransition.nonneg s)
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Real.smoothTransition.one_of_one_le le_rfl]⟩
    dsimp only [s24cCapConst, s24cSmoothCap]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (s24c_smoothTransition_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    linarith
  exact ⟨hpos, hlt1⟩

lemma s24c_smoothTransition_lt_one {u : ℝ} (hu : u < 1) : Real.smoothTransition u < 1 := by
  by_cases h0 : u ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h0]; exact zero_lt_one
  · push Not at h0
    have h1 : 0 < Real.smoothTransition (1 - u) := Real.smoothTransition.pos_of_pos (by linarith)
    have hsum : Real.smoothTransition u + Real.smoothTransition (1 - u) = 1 := by
      unfold Real.smoothTransition
      have ha : 0 < expNegInvGlue u := expNegInvGlue.pos_of_pos h0
      have hb : 0 < expNegInvGlue (1 - u) := expNegInvGlue.pos_of_pos (by linarith)
      rw [show (1 : ℝ) - (1 - u) = u by ring]
      have hden : expNegInvGlue u + expNegInvGlue (1 - u) ≠ 0 := by linarith
      field_simp [hden]; ring
    linarith

/-- Smooth ramp function `∫_0^u smoothTransition s ds`: equals `0` on `u ≤ 0`,
strictly increasing on `u > 0`, and pure linear `u - s24cCapConst` on `u ≥ 1`. -/
def s24cSmoothRamp (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, Real.smoothTransition s

lemma s24c_hasDerivAt_smoothRamp (u : ℝ) :
    HasDerivAt s24cSmoothRamp (Real.smoothTransition u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (s24c_smoothTransition_cont.intervalIntegrable 0 u)
    (s24c_smoothTransition_cont.stronglyMeasurableAtFilter _ _)
    s24c_smoothTransition_cont.continuousAt

lemma s24c_contDiff_smoothRamp : ContDiff ℝ ∞ s24cSmoothRamp :=
  s24c_contDiff_of_hasDerivAt s24c_hasDerivAt_smoothRamp Real.smoothTransition.contDiff

lemma s24c_smoothRamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : s24cSmoothRamp u = 0 := by
  have hEq : Set.EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Set.uIcc 0 u) := by
    intro s hs; rw [Set.uIcc_of_ge hu] at hs; exact Real.smoothTransition.zero_of_nonpos hs.2
  dsimp only [s24cSmoothRamp]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]

lemma s24c_smoothRamp_add_cap (u : ℝ) : s24cSmoothRamp u + s24cSmoothCap u = u := by
  dsimp only [s24cSmoothRamp, s24cSmoothCap]
  have hadd := intervalIntegral.integral_add (μ := volume)
    (f := Real.smoothTransition) (g := fun s : ℝ => 1 - Real.smoothTransition s)
    (s24c_smoothTransition_cont.intervalIntegrable 0 u)
    (s24c_one_sub_smoothTransition_cont.intervalIntegrable 0 u)
  rw [← hadd]
  simp only [add_sub_cancel, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

lemma s24c_smoothRamp_of_one_le {u : ℝ} (hu : 1 ≤ u) : s24cSmoothRamp u = u - s24cCapConst := by
  linarith [s24c_smoothRamp_add_cap u, s24c_smoothCap_of_one_le hu]

lemma s24c_smoothRamp_mono : Monotone s24cSmoothRamp := by
  apply monotone_of_deriv_nonneg (fun t => (s24c_hasDerivAt_smoothRamp t).differentiableAt)
  intro t; rw [(s24c_hasDerivAt_smoothRamp t).deriv]; exact Real.smoothTransition.nonneg t

/-- **Smooth Linear-Tail Extension (`s24c_smooth_linear_tail`)**:
Given `g : ℝ → ℝ` that is `C^∞` on `(a, b)` (`a < t₁ < b`) with `deriv g t₁ < 0`, builds
`δ > 0` (`t₁ + δ < b`) and `h : ℝ → ℝ` such that `h` is `C^∞` on `(a, ∞)`, `h t = g t` for
`t ∈ (a, t₁]`, `h t = g t₁ + deriv g t₁ * (t - t₁)` for `t ≥ t₁ + δ`, and `deriv h t < 0` on
all of `[t₁, ∞)`! -/
theorem s24c_smooth_linear_tail {g : ℝ → ℝ} {a t₁ b : ℝ}
    (ha : a < t₁) (hb : t₁ < b) (hg : ContDiffOn ℝ ∞ g (Set.Ioo a b))
    (hm : deriv g t₁ < 0) :
    ∃ (δ : ℝ) (h : ℝ → ℝ),
      0 < δ ∧ t₁ + δ < b ∧
      ContDiffOn ℝ ∞ h (Set.Ioi a) ∧
      (∀ t ∈ Set.Ioc a t₁, h t = g t) ∧
      (∀ t : ℝ, t₁ + δ ≤ t → h t = g t₁ + deriv g t₁ * (t - t₁)) ∧
      (∀ t : ℝ, t₁ ≤ t → deriv h t ≤ deriv g t₁ / 2) := by
  let m : ℝ := deriv g t₁
  have hm_neg : m < 0 := hm
  let e : ℝ → ℝ := fun t => g t - (g t₁ + m * (t - t₁))
  have he_cd : ContDiffOn ℝ ∞ e (Set.Ioo a b) :=
    hg.sub (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
  have he_t1 : e t₁ = 0 := by simp [e]
  have hde_cont : ContinuousOn (deriv e) (Set.Ioo a b) := by
    have h1 : ContDiffOn ℝ 1 e (Set.Ioo a b) := he_cd.of_le (by simp)
    have h2 := h1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl
    refine h2.congr fun t ht => ?_
    exact (derivWithin_of_isOpen (f := e) isOpen_Ioo ht).symm
  have hde_t1 : deriv e t₁ = 0 := by
    have hg_at : HasDerivAt g m t₁ :=
      ((hg.contDiffAt (isOpen_Ioo.mem_nhds ⟨ha, hb⟩)).differentiableAt (by simp)).hasDerivAt
    have hl_at : HasDerivAt (fun t : ℝ => g t₁ + m * (t - t₁)) m t₁ := by
      have h1 := ((hasDerivAt_id t₁).sub_const t₁).const_mul m |>.const_add (g t₁)
      simpa using h1
    have hsub := hg_at.sub hl_at
    have hfn : (g - fun t => g t₁ + m * (t - t₁)) = e := rfl
    rw [hfn] at hsub
    simpa using hsub.deriv
  have hε_pos : 0 < (-m) / 24 := by linarith
  have hnhds := (hde_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨ha, hb⟩)).eventually
    (Metric.ball_mem_nhds (deriv e t₁) hε_pos)
  rw [Metric.eventually_nhds_iff_ball] at hnhds
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := hnhds
  let δ : ℝ := min (r₀ / 2) ((b - t₁) / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr₀) (by linarith)
  have hδ_lt_b : t₁ + δ < b := by
    have : δ ≤ (b - t₁) / 2 := min_le_right _ _; linarith
  have hδ_lt_r : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hde_bd : ∀ t ∈ Set.Icc t₁ (t₁ + δ), |deriv e t| ≤ (-m) / 24 := fun t ht => by
    have hball : t ∈ Metric.ball t₁ r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hd := hr₀_sub t hball
    rw [Real.dist_eq, hde_t1, sub_zero] at hd
    exact hd.le
  have he_bd : ∀ t ∈ Set.Icc t₁ (t₁ + δ), |e t| ≤ ((-m) / 24) * δ := fun t ht => by
    have hdiff : ∀ x ∈ Set.Icc t₁ (t₁ + δ), DifferentiableAt ℝ e x := fun x hx =>
      (he_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], by linarith [hx.2]⟩)).differentiableAt (by simp)
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := e) (s := Set.Icc t₁ (t₁ + δ))
      (C := (-m) / 24) hdiff (fun x hx => by simpa [Real.norm_eq_abs] using hde_bd x hx)
      (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ht
    have hdt : |t - t₁| = t - t₁ := abs_of_nonneg (by linarith [ht.1])
    rw [he_t1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hdt] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hε_pos.le)
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((t - t₁) / δ)
  have hβ_cd : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  let h : ℝ → ℝ := fun t =>
    if t < t₁ + δ then g t₁ + m * (t - t₁) + (1 - β t) * e t
    else g t₁ + m * (t - t₁)
  have hh_lt : ∀ t : ℝ, t ≤ t₁ → h t = g t := fun t ht => by
    dsimp only [h]; split_ifs with hlt
    · have hβ0 : β t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
      rw [hβ0, sub_zero, one_mul]; dsimp only [e]; ring
    · linarith
  have hh_ge : ∀ t : ℝ, t₁ + δ ≤ t → h t = g t₁ + m * (t - t₁) := fun t ht => by
    dsimp only [h]; split_ifs with hlt
    · linarith
    · rfl
  have hh_eq_open : Set.EqOn h (fun t => g t₁ + m * (t - t₁) + (1 - β t) * e t) (Set.Ioo a b) := by
    intro t ht
    dsimp only [h]; split_ifs with hlt
    · rfl
    · push Not at hlt
      have hβ1 : β t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
      rw [hβ1, sub_self, zero_mul, add_zero]
  have hh_cd : ContDiffOn ℝ ∞ h (Set.Ioi a) := fun t ht => by
    by_cases hlt : t < b
    · have h1 : ContDiffOn ℝ ∞ (fun t => g t₁ + m * (t - t₁) + (1 - β t) * e t) (Set.Ioo a b) :=
        (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).add
          ((contDiffOn_const.sub hβ_cd.contDiffOn).mul he_cd)
      exact ((h1.congr hh_eq_open).contDiffAt (isOpen_Ioo.mem_nhds ⟨ht, hlt⟩)).contDiffWithinAt
    · have hgt : t₁ + δ < t := by linarith
      have hev : h =ᶠ[𝓝 t] (fun s => g t₁ + m * (s - t₁)) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs => hh_ge s (le_of_lt hs)
      have hlin : ContDiffAt ℝ ∞ (fun s => g t₁ + m * (s - t₁)) t :=
        contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
      exact (hlin.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨δ, h, hδ0, hδ_lt_b, hh_cd, fun t ht => hh_lt t ht.2, hh_ge, fun t ht => ?_⟩
  by_cases hlt : t < t₁ + δ
  · have htI : t ∈ Set.Icc t₁ (t₁ + δ) := ⟨ht, hlt.le⟩
    have htO : t ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hev : h =ᶠ[𝓝 t] (fun s => g t₁ + m * (s - t₁) + (1 - β s) * e s) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds htO) fun s hs => hh_eq_open hs
    have hde_at : HasDerivAt e (deriv e t) t :=
      ((he_cd.contDiffAt (isOpen_Ioo.mem_nhds htO)).differentiableAt (by simp)).hasDerivAt
    have hdβ_at : HasDerivAt β (deriv Real.smoothTransition ((t - t₁) / δ) / δ) t := by
      have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((t - t₁) / δ)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s - t₁) / δ) (1 / δ) t :=
        ((hasDerivAt_id t).sub_const t₁).div_const δ
      have h3 := h1.comp t h2
      rw [mul_one_div] at h3
      exact h3
    have hlin_at : HasDerivAt (fun s => g t₁ + m * (s - t₁)) m t := by
      have h1 := ((hasDerivAt_id t).sub_const t₁).const_mul m |>.const_add (g t₁)
      simpa using h1
    have hprod := ((hasDerivAt_const t (1 : ℝ)).sub hdβ_at).mul hde_at
    have htot : HasDerivAt h
        (m + (-(deriv Real.smoothTransition ((t - t₁) / δ) / δ) * e t + (1 - β t) * deriv e t)) t := by
      convert (hlin_at.add hprod).congr_of_eventuallyEq hev using 1
      dsimp only [Pi.sub_apply]; ring
    rw [htot.deriv]
    have hβ0 : 0 ≤ 1 - β t := by linarith [Real.smoothTransition.le_one ((t - t₁) / δ)]
    have hβ1 : 1 - β t ≤ 1 := by linarith [Real.smoothTransition.nonneg ((t - t₁) / δ)]
    have hbd1 : |(1 - β t) * deriv e t| ≤ (-m) / 24 := by
      rw [abs_mul, abs_of_nonneg hβ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hβ1).trans (hde_bd t htI)
    have hbd2 : |-(deriv Real.smoothTransition ((t - t₁) / δ) / δ) * e t| ≤ 5 * ((-m) / 24) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hδ0]
      have hst5 := abs_deriv_smoothTransition_le_five ((t - t₁) / δ)
      have hdiv : |deriv Real.smoothTransition ((t - t₁) / δ)| / δ ≤ 5 / δ :=
        div_le_div_of_nonneg_right hst5 hδ0.le
      calc |deriv Real.smoothTransition ((t - t₁) / δ)| / δ * |e t|
          ≤ (5 / δ) * (((-m) / 24) * δ) := mul_le_mul hdiv (he_bd t htI) (abs_nonneg _) (by positivity)
        _ = 5 * ((-m) / 24) := by field_simp [hδ0.ne']
    have h1 := (abs_le.mp hbd1).2
    have h2 := (abs_le.mp hbd2).2
    linarith
  · push Not at hlt
    by_cases hgt : t₁ + δ < t
    · have hev : h =ᶠ[𝓝 t] (fun s => g t₁ + m * (s - t₁)) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs => hh_ge s (le_of_lt hs)
      have hlin : HasDerivAt (fun s => g t₁ + m * (s - t₁)) m t := by
        simpa using (((hasDerivAt_id t).sub_const t₁).const_mul m |>.const_add (g t₁))
      rw [(hlin.congr_of_eventuallyEq hev).deriv]; linarith
    · have heq : t = t₁ + δ := le_antisymm (not_lt.mp hgt) hlt
      subst heq
      have htO : t₁ + δ ∈ Set.Ioo a b := ⟨by linarith, hδ_lt_b⟩
      have hev : h =ᶠ[𝓝 (t₁ + δ)] (fun s => g t₁ + m * (s - t₁) + (1 - β s) * e s) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds htO) fun s hs => hh_eq_open hs
      have hdβ0 : deriv β (t₁ + δ) = 0 := by
        have hst1 : HasDerivAt Real.smoothTransition 0 1 := by
          have hhd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1).hasDerivAt
          have h0 : deriv Real.smoothTransition 1 = 0 := by
            have hev1 : Real.smoothTransition =ᶠ[𝓝[≥] (1 : ℝ)] fun _ => (1 : ℝ) :=
              Filter.Eventually.mono self_mem_nhdsWithin fun s hs => Real.smoothTransition.one_of_one_le hs
            have h1' := (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr_of_eventuallyEq hev1
              (Real.smoothTransition.one_of_one_le le_rfl)
            have hdw1 := (hhd.hasDerivWithinAt (s := Set.Ici 1)).derivWithin (uniqueDiffWithinAt_Ici 1)
            have hdw2 := h1'.derivWithin (uniqueDiffWithinAt_Ici 1)
            exact hdw1.symm.trans hdw2
          rwa [h0] at hhd
        have hlin : HasDerivAt (fun s : ℝ => (s - t₁) / δ) (1 / δ) (t₁ + δ) :=
          ((hasDerivAt_id _).sub_const t₁).div_const δ
        have harg : (t₁ + δ - t₁) / δ = 1 := by rw [add_sub_cancel_left, div_self hδ0.ne']
        have hcomp := (harg.symm ▸ hst1).comp (t₁ + δ) hlin
        have hβ_eq : (Real.smoothTransition ∘ fun s : ℝ => (s - t₁) / δ) = β := rfl
        rw [hβ_eq] at hcomp
        simpa using hcomp.deriv
      have hde_at : HasDerivAt e (deriv e (t₁ + δ)) (t₁ + δ) :=
        ((he_cd.contDiffAt (isOpen_Ioo.mem_nhds htO)).differentiableAt (by simp)).hasDerivAt
      have hdβ_at : HasDerivAt β 0 (t₁ + δ) := by
        have := (hβ_cd.differentiable (by simp) (t₁ + δ)).hasDerivAt; rwa [hdβ0] at this
      have hβ1 : β (t₁ + δ) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [add_sub_cancel_left, div_self hδ0.ne'])
      have hprod := ((hasDerivAt_const (t₁ + δ) (1 : ℝ)).sub hdβ_at).mul hde_at
      have hlin_at : HasDerivAt (fun s => g t₁ + m * (s - t₁)) m (t₁ + δ) := by
        simpa using (((hasDerivAt_id _).sub_const t₁).const_mul m |>.const_add (g t₁))
      have htot := (hlin_at.add hprod).congr_of_eventuallyEq hev
      rw [htot.deriv]; dsimp only [Pi.sub_apply]; rw [hβ1]; ring_nf; linarith

/-- Smooth bump on `(a, b)` equal to `0` outside `(a, b)` and `1` on `[a + (b-a)/3, a + 2*(b-a)/3]`. -/
def s24cIntervalBump (a b t : ℝ) : ℝ :=
  let d := (b - a) / 3
  Real.smoothTransition ((t - a) / d) * (1 - Real.smoothTransition ((t - (a + 2 * d)) / d))

lemma s24c_intervalBump_props {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ∞ (s24cIntervalBump a b) ∧
    (∀ t, 0 ≤ s24cIntervalBump a b t) ∧
    (∀ t, t ≤ a → s24cIntervalBump a b t = 0) ∧
    (∀ t, b ≤ t → s24cIntervalBump a b t = 0) ∧
    0 < ∫ t in a..b, s24cIntervalBump a b t := by
  have hd : 0 < (b - a) / 3 := by linarith
  have hcd : ContDiff ℝ ∞ (s24cIntervalBump a b) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hnn : ∀ t, 0 ≤ s24cIntervalBump a b t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one ((t - (a + 2 * ((b - a) / 3))) / ((b - a) / 3))])
  have hl : ∀ t, t ≤ a → s24cIntervalBump a b t = 0 := fun t ht => by
    dsimp only [s24cIntervalBump]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), zero_mul]
  have hr : ∀ t, b ≤ t → s24cIntervalBump a b t = 0 := fun t ht => by
    dsimp only [s24cIntervalBump]
    have h1 : 1 ≤ (t - (a + 2 * ((b - a) / 3))) / ((b - a) / 3) := (one_le_div hd).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]
  have hint : 0 < ∫ t in a..b, s24cIntervalBump a b t := by
    refine intervalIntegral.integral_pos hab hcd.continuous.continuousOn (fun t _ => hnn t)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [s24cIntervalBump]
    have h1 : 1 ≤ ((a + b) / 2 - a) / ((b - a) / 3) := (one_le_div hd).mpr (by linarith)
    have h2 : ((a + b) / 2 - (a + 2 * ((b - a) / 3))) / ((b - a) / 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; norm_num
  exact ⟨hcd, hnn, hl, hr, hint⟩

/-- **Smooth Knot Reparametrization (`s24c_smooth_reparam_knots`)**:
Given `0 < t₁ < t₂ < t₃ < t₄`, produces a `C^∞` strictly increasing `κ : ℝ → ℝ` with
`deriv κ s > 0` everywhere, `κ 0 = 0`, `κ (1/2) = t₁`, `κ (3/4) = t₂`, `κ (7/8) = t₃`, `κ 1 = t₄`! -/
theorem s24c_smooth_reparam_knots {t₁ t₂ t₃ t₄ : ℝ}
    (h1 : 0 < t₁) (h2 : t₁ < t₂) (h3 : t₂ < t₃) (h4 : t₃ < t₄) :
    ∃ κ : ℝ → ℝ,
      ContDiff ℝ ∞ κ ∧
      (∀ s, 0 < deriv κ s) ∧
      StrictMono κ ∧
      κ 0 = 0 ∧ κ (1 / 2) = t₁ ∧ κ (3 / 4) = t₂ ∧ κ (7 / 8) = t₃ ∧ κ 1 = t₄ := by
  have hb0 := s24c_intervalBump_props (a := 0) (b := 1 / 2) (by norm_num)
  have hb1 := s24c_intervalBump_props (a := 1 / 2) (b := 3 / 4) (by norm_num)
  have hb2 := s24c_intervalBump_props (a := 3 / 4) (b := 7 / 8) (by norm_num)
  have hb3 := s24c_intervalBump_props (a := 7 / 8) (b := 1) (by norm_num)
  let I0 := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), s24cIntervalBump 0 (1 / 2) t
  let I1 := ∫ t in (1 / 2 : ℝ)..(3 / 4 : ℝ), s24cIntervalBump (1 / 2) (3 / 4) t
  let I2 := ∫ t in (3 / 4 : ℝ)..(7 / 8 : ℝ), s24cIntervalBump (3 / 4) (7 / 8) t
  let I3 := ∫ t in (7 / 8 : ℝ)..(1 : ℝ), s24cIntervalBump (7 / 8) 1 t
  let c0 : ℝ := min t₁ (min (t₂ - t₁) (min (t₃ - t₂) (t₄ - t₃))) / 4
  have hc0 : 0 < c0 := div_pos (lt_min h1 (lt_min (by linarith) (lt_min (by linarith) (by linarith)))) (by norm_num)
  have hc0_0 : c0 * (1 / 2) < t₁ := by
    have : c0 ≤ t₁ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num); linarith
  have hc0_1 : c0 * (1 / 4) < t₂ - t₁ := by
    have : c0 ≤ (t₂ - t₁) / 4 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hc0_2 : c0 * (1 / 8) < t₃ - t₂ := by
    have : c0 ≤ (t₃ - t₂) / 4 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
    linarith
  have hc0_3 : c0 * (1 / 8) < t₄ - t₃ := by
    have : c0 ≤ (t₄ - t₃) / 4 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    linarith
  let w0 : ℝ := (t₁ - c0 * (1 / 2)) / I0
  let w1 : ℝ := ((t₂ - t₁) - c0 * (1 / 4)) / I1
  let w2 : ℝ := ((t₃ - t₂) - c0 * (1 / 8)) / I2
  let w3 : ℝ := ((t₄ - t₃) - c0 * (1 / 8)) / I3
  have hw0 : 0 < w0 := div_pos (by linarith) hb0.2.2.2.2
  have hw1 : 0 < w1 := div_pos (by linarith) hb1.2.2.2.2
  have hw2 : 0 < w2 := div_pos (by linarith) hb2.2.2.2.2
  have hw3 : 0 < w3 := div_pos (by linarith) hb3.2.2.2.2
  let ρ : ℝ → ℝ := fun s =>
    c0 + w0 * s24cIntervalBump 0 (1 / 2) s + w1 * s24cIntervalBump (1 / 2) (3 / 4) s +
      w2 * s24cIntervalBump (3 / 4) (7 / 8) s + w3 * s24cIntervalBump (7 / 8) 1 s
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (((contDiff_const.add (contDiff_const.mul hb0.1)).add (contDiff_const.mul hb1.1)).add
      (contDiff_const.mul hb2.1)).add (contDiff_const.mul hb3.1)
  have hρ_pos : ∀ s, 0 < ρ s := fun s => by
    have h0 := mul_nonneg hw0.le (hb0.2.1 s)
    have h1' := mul_nonneg hw1.le (hb1.2.1 s)
    have h2' := mul_nonneg hw2.le (hb2.2.1 s)
    have h3' := mul_nonneg hw3.le (hb3.2.1 s)
    dsimp only [ρ]; linarith
  let κ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, ρ s
  have hκ_hd : ∀ u, HasDerivAt κ (ρ u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hρ_cd.continuous.intervalIntegrable 0 u)
      (hρ_cd.continuous.stronglyMeasurableAtFilter _ _) hρ_cd.continuous.continuousAt
  have hκ_cd : ContDiff ℝ ∞ κ := s24c_contDiff_of_hasDerivAt hκ_hd hρ_cd
  have hκ_sm : StrictMono κ :=
    strictMono_of_deriv_pos fun u => by rw [(hκ_hd u).deriv]; exact hρ_pos u
  have hstep : ∀ (a b w I : ℝ), a < b → 0 < I →
      (∀ s ∈ Set.Icc a b, ρ s = c0 + w * s24cIntervalBump a b s) →
      (∫ s in a..b, s24cIntervalBump a b s) = I →
      κ b - κ a = c0 * (b - a) + w * I := fun a b w I hab _ hEq hI => by
    have hsub : κ b - κ a = ∫ s in a..b, ρ s := by
      dsimp only [κ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hρ_cd.continuous.intervalIntegrable 0 a) (hρ_cd.continuous.intervalIntegrable a b)]
      ring
    rw [hsub, intervalIntegral.integral_congr (fun s hs => hEq s (by rwa [Set.uIcc_of_le hab.le] at hs)),
      intervalIntegral.integral_add (f := fun _ => c0) (g := fun x => w * s24cIntervalBump a b x)
        (continuous_const.intervalIntegrable a b)
        ((continuous_const.mul (s24c_intervalBump_props hab).1.continuous).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hI, smul_eq_mul]
    ring
  have hκ0 : κ 0 = 0 := intervalIntegral.integral_same
  have hI0_ne : I0 ≠ 0 := hb0.2.2.2.2.ne'
  have hI1_ne : I1 ≠ 0 := hb1.2.2.2.2.ne'
  have hI2_ne : I2 ≠ 0 := hb2.2.2.2.2.ne'
  have hI3_ne : I3 ≠ 0 := hb3.2.2.2.2.ne'
  have hκ12 : κ (1 / 2) = t₁ := by
    have hs := hstep 0 (1 / 2) w0 I0 (by norm_num) hb0.2.2.2.2 (fun s hs => by
      dsimp only [ρ]
      rw [hb1.2.2.1 s hs.2, hb2.2.2.1 s (by linarith [hs.2]), hb3.2.2.1 s (by linarith [hs.2])]; ring) rfl
    rw [hκ0, sub_zero] at hs
    have hmul : w0 * I0 = t₁ - c0 * (1 / 2) := by dsimp only [w0]; exact div_mul_cancel₀ _ hI0_ne
    linarith
  have hκ34 : κ (3 / 4) = t₂ := by
    have hs := hstep (1 / 2) (3 / 4) w1 I1 (by norm_num) hb1.2.2.2.2 (fun s hs => by
      dsimp only [ρ]
      rw [hb0.2.2.2.1 s hs.1, hb2.2.2.1 s hs.2, hb3.2.2.1 s (by linarith [hs.2])]; ring) rfl
    rw [hκ12] at hs
    have hmul : w1 * I1 = (t₂ - t₁) - c0 * (1 / 4) := by dsimp only [w1]; exact div_mul_cancel₀ _ hI1_ne
    linarith
  have hκ78 : κ (7 / 8) = t₃ := by
    have hs := hstep (3 / 4) (7 / 8) w2 I2 (by norm_num) hb2.2.2.2.2 (fun s hs => by
      dsimp only [ρ]
      rw [hb0.2.2.2.1 s (by linarith [hs.1]), hb1.2.2.2.1 s hs.1, hb3.2.2.1 s hs.2]; ring) rfl
    rw [hκ34] at hs
    have hmul : w2 * I2 = (t₃ - t₂) - c0 * (1 / 8) := by dsimp only [w2]; exact div_mul_cancel₀ _ hI2_ne
    linarith
  have hκ1 : κ 1 = t₄ := by
    have hs := hstep (7 / 8) 1 w3 I3 (by norm_num) hb3.2.2.2.2 (fun s hs => by
      dsimp only [ρ]
      rw [hb0.2.2.2.1 s (by linarith [hs.1]), hb1.2.2.2.1 s (by linarith [hs.1]), hb2.2.2.2.1 s hs.1]; ring) rfl
    rw [hκ78] at hs
    have hmul : w3 * I3 = (t₄ - t₃) - c0 * (1 / 8) := by dsimp only [w3]; exact div_mul_cancel₀ _ hI3_ne
    linarith
  exact ⟨κ, hκ_cd, fun s => by rw [(hκ_hd s).deriv]; exact hρ_pos s, hκ_sm, hκ0, hκ12, hκ34, hκ78, hκ1⟩

end Smooth1DBlocks

/-! ## Section 3: 1D Simultaneous Regular Value & Smooth Polar Coordinates -/

section SardAndPolar

/-- **1D Simultaneous Regular Value (`s24c_06c6a_exists_simultaneous_regular_value_1d`)**:
For finitely many differentiable functions `f : Fin n → ℝ → ℝ` on open `U : Set ℝ` and any
nonempty interval `(a, b)`, there exists `v ∈ Set.Ioo a b` which is a regular value of ALL `f r`. -/
theorem s24c_06c6a_exists_simultaneous_regular_value_1d {n : ℕ}
    (f : Fin n → ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ r : Fin n, DifferentiableOn ℝ (f r) U)
    {a b : ℝ} (hab : a < b) :
    ∃ v ∈ Set.Ioo a b, ∀ r : Fin n, ∀ t ∈ U, f r t = v → deriv (f r) t ≠ 0 := by
  let crit (r : Fin n) : Set ℝ := f r '' {t ∈ U | deriv (f r) t = 0}
  have hzero : ∀ r : Fin n, volume (crit r) = 0 := fun r => by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f := f r) (f' := fderiv ℝ (f r)) (s := {t ∈ U | deriv (f r) t = 0}) ?_ ?_
    · intro t ht
      exact ((hf r t ht.1).differentiableAt (hU.mem_nhds ht.1)).hasFDerivAt.hasFDerivWithinAt
    · intro t ht
      change LinearMap.det (fderiv ℝ (f r) t).toLinearMap = 0
      rw [LinearMap.det_ring]
      have hfd : fderiv ℝ (f r) t = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (f r) t) :=
        ((hf r t ht.1).differentiableAt (hU.mem_nhds ht.1)).hasDerivAt.hasFDerivAt.fderiv
      change fderiv ℝ (f r) t 1 = 0
      rw [hfd]; simp [ht.2]
  have hunion : volume (⋃ r : Fin n, crit r) = 0 :=
    measure_iUnion_null hzero
  have hIoo_ne : volume (Set.Ioo a b) ≠ 0 :=
    isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr hab)
  have hnot_sub : ¬ Set.Ioo a b ⊆ ⋃ r : Fin n, crit r := fun hsub =>
    hIoo_ne (measure_mono_null hsub hunion)
  obtain ⟨v, hvI, hvNot⟩ := Set.not_subset.mp hnot_sub
  refine ⟨v, hvI, fun r t htU hft hder => hvNot (Set.mem_iUnion.mpr ⟨r, t, ⟨htU, hder⟩, hft⟩)⟩

/-- Polar map `(ρ, θ) ↦ (ρ cos θ, ρ sin θ)` into `Euc 2`. -/
def s24cPolar (ρ θ : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]

lemma s24cPolar_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖s24cPolar ρ θ‖ = ρ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hρ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [s24cPolar, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hsc := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma s24cPolar_eq_iff {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {θ₁ θ₂ : ℝ}
    (hdiff : |θ₁ - θ₂| < 2 * Real.pi) :
    s24cPolar ρ₁ θ₁ = s24cPolar ρ₂ θ₂ ↔ ρ₁ = ρ₂ ∧ θ₁ = θ₂ := by
  constructor
  · intro hEq
    have hρ : ρ₁ = ρ₂ := by
      have := congrArg norm hEq; rwa [s24cPolar_norm hρ₁.le, s24cPolar_norm hρ₂.le] at this
    subst hρ
    have hc : Real.cos θ₁ = Real.cos θ₂ :=
      mul_left_cancel₀ hρ₁.ne' (congrArg (fun u : Euc 2 => u 0) hEq)
    have hs : Real.sin θ₁ = Real.sin θ₂ :=
      mul_left_cancel₀ hρ₁.ne' (congrArg (fun u : Euc 2 => u 1) hEq)
    have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    have hsin_sub : Real.sin (θ₁ - θ₂) = 0 := by
      rw [Real.sin_sub, hc, hs]; ring
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hnz : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hne
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · have hbd : -(2 * Real.pi) < θ₁ - θ₂ := (abs_lt.mp hdiff).1
      rcases lt_trichotomy (θ₁ - θ₂) (-Real.pi) with h1 | h1 | h1
      · have := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - θ₂ + 2 * Real.pi) (by linarith) (by linarith)
        rw [Real.sin_add_two_pi] at this; linarith
      · rw [h1, Real.cos_neg, Real.cos_pi] at hcos_sub; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (x := -(θ₁ - θ₂)) (by linarith) (by linarith)
        rw [Real.sin_neg] at this; linarith
    · have hbd : θ₁ - θ₂ < 2 * Real.pi := (abs_lt.mp hdiff).2
      rcases lt_trichotomy (θ₁ - θ₂) Real.pi with h1 | h1 | h1
      · have := Real.sin_pos_of_pos_of_lt_pi hgt h1; linarith
      · rw [h1, Real.cos_pi] at hcos_sub; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - (θ₁ - θ₂)) (by linarith) (by linarith)
        rw [Real.sin_two_pi_sub] at this; linarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- Branch-cut-free smooth local angle centered at unit angle `θ₀`:
`s24cLocalAngle θ₀ u = θ₀ + arctan (⟪u, e⊥⟫ / ⟪u, e⟫)` on the open half-plane `0 < ⟪u, e⟫`. -/
def s24cLocalAngle (θ₀ : ℝ) (u : Euc 2) : ℝ :=
  θ₀ + Real.arctan ((-Real.sin θ₀ * u 0 + Real.cos θ₀ * u 1) / (Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1))

lemma s24c_polar_localAngle_eq (θ₀ : ℝ) {u : Euc 2}
    (hpos : 0 < Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1) :
    s24cPolar ‖u‖ (s24cLocalAngle θ₀ u) = u := by
  set a := Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1
  set b := -Real.sin θ₀ * u 0 + Real.cos θ₀ * u 1
  have hab_sq : a ^ 2 + b ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsc := Real.cos_sq_add_sin_sq θ₀
    dsimp only [a, b]
    calc (Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1) ^ 2 + (-Real.sin θ₀ * u 0 + Real.cos θ₀ * u 1) ^ 2
        = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = u 0 ^ 2 + u 1 ^ 2 := by rw [hsc, one_mul]
  have hrt : Real.sqrt (1 + (b / a) ^ 2) = ‖u‖ / a := by
    have hsq_eq : 1 + (b / a) ^ 2 = (‖u‖ / a) ^ 2 := by
      rw [div_pow, div_pow, ← hab_sq]; field_simp [hpos.ne']
    rw [hsq_eq, Real.sqrt_sq (div_nonneg (norm_nonneg u) hpos.le)]
  have hcos : Real.cos (Real.arctan (b / a)) = a / ‖u‖ := by
    rw [Real.cos_arctan, hrt, one_div_div]
  have hsin : Real.sin (Real.arctan (b / a)) = b / ‖u‖ := by
    rw [Real.sin_arctan, hrt]
    have hun : ‖u‖ ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hab_sq; nlinarith [sq_nonneg b]
    field_simp [hpos.ne', hun]
  have hsc := Real.cos_sq_add_sin_sq θ₀
  have hun : ‖u‖ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hab_sq; nlinarith [sq_nonneg b]
  ext i; fin_cases i
  · change ‖u‖ * Real.cos (θ₀ + Real.arctan (b / a)) = u 0
    rw [Real.cos_add, hcos, hsin]
    dsimp only [a, b]; field_simp [hun]
    linear_combination u 0 * hsc
  · change ‖u‖ * Real.sin (θ₀ + Real.arctan (b / a)) = u 1
    rw [Real.sin_add, hcos, hsin]
    dsimp only [a, b]; field_simp [hun]
    linear_combination u 1 * hsc

lemma s24c_contDiffOn_localAngle (θ₀ : ℝ) :
    ContDiffOn ℝ ∞ (s24cLocalAngle θ₀) {u : Euc 2 | 0 < Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1} := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hnum : ContDiff ℝ ∞ (fun u : Euc 2 => -Real.sin θ₀ * u 0 + Real.cos θ₀ * u 1) :=
    (contDiff_const.mul h0).add (contDiff_const.mul h1)
  have hden : ContDiff ℝ ∞ (fun u : Euc 2 => Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1) :=
    (contDiff_const.mul h0).add (contDiff_const.mul h1)
  refine contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn ?_)
  exact hnum.contDiffOn.div hden.contDiffOn fun u hu => ne_of_gt hu

/-- Every unit-radius point `w` with `‖w‖ = r > 0` admits an angle `θ ∈ (-π, π]` with `s24cPolar r θ = w`. -/
lemma s24c_exists_polar_angle {w : Euc 2} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ = r) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, s24cPolar r θ = w := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hz_norm : ‖z‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, ← hw, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_apply]
    simp [z, Real.norm_eq_abs, sq]
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  ext i; fin_cases i
  · change r * Real.cos z.arg = w 0
    rw [← hz_norm, Complex.norm_mul_cos_arg]
  · change r * Real.sin z.arg = w 1
    rw [← hz_norm, Complex.norm_mul_sin_arg]

end SardAndPolar

/-! ## Section 4: Tubular Normal-Frame Strip Thickening of Regular `C^∞` Curves -/

section NormalStripThickening

/-- 90-degree counterclockwise rotation on `Euc 2`. -/
def s24cRot90 (v : Euc 2) : Euc 2 := WithLp.toLp 2 ![-(v 1), v 0]

def s24cRot90CLM : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := s24cRot90
      map_add' := fun a b => by
        ext i; fin_cases i
        · simp [s24cRot90]; ring
        · simp [s24cRot90]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [s24cRot90] }

/-- Normal tubular strip map `(s₀, s₁) ↦ γ(s₀) + s₁ • rot90 (deriv γ s₀)` of a `C^∞` curve `γ`. -/
def s24cCurveStrip (γ : ℝ → Euc 2) (s : Euc 2) : Euc 2 :=
  γ (s 0) + s 1 • s24cRot90 (deriv γ (s 0))

lemma s24c_contDiff_curveStrip {γ : ℝ → Euc 2} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (s24cCurveStrip γ) := by
  have hdγ : ContDiff ℝ ∞ (deriv γ) :=
    contDiff_infty.mpr fun n => (contDiff_succ_iff_deriv.mp (contDiff_infty.mp hγ (n + 1))).2.2
  have hp0 : ContDiff ℝ ∞ (fun s : Euc 2 => s 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun s : Euc 2 => s 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hγ.comp hp0).add (hp1.smul (s24cRot90CLM.contDiff.comp (hdγ.comp hp0)))

lemma s24c_bijective_fderiv_curveStrip_axis {γ : ℝ → Euc 2} (hγ : ContDiff ℝ ∞ γ)
    {t : ℝ} (hreg : deriv γ t ≠ 0) :
    Function.Bijective (fderiv ℝ (s24cCurveStrip γ) (WithLp.toLp 2 ![t, 0])) := by
  let p : Euc 2 := WithLp.toLp 2 ![t, 0]
  have hdγ : ContDiff ℝ ∞ (deriv γ) :=
    contDiff_infty.mpr fun n => (contDiff_succ_iff_deriv.mp (contDiff_infty.mp hγ (n + 1))).2.2
  have hf_diff : DifferentiableAt ℝ (s24cCurveStrip γ) p :=
    ((s24c_contDiff_curveStrip hγ).differentiable (by simp)) p
  -- Directional derivative along `e₀ = (1, 0)` is `deriv γ t`; along `e₁ = (0, 1)` is `rot90 (deriv γ t)`:
  have he0 : fderiv ℝ (s24cCurveStrip γ) p (WithLp.toLp 2 ![1, 0]) = deriv γ t := by
    let g0 : ℝ → Euc 2 := fun s => p + s • WithLp.toLp 2 ![1, 0]
    have hg0 : HasDerivAt g0 (WithLp.toLp 2 ![1, 0]) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => p + x • WithLp.toLp 2 ![(1 : ℝ), 0])
          ((1 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0]) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).const_add p
      rwa [one_smul] at h1
    have hp0 : g0 0 = p := by simp [g0]
    have hfdp : HasFDerivAt (s24cCurveStrip γ) (fderiv ℝ (s24cCurveStrip γ) p) (g0 0) := by
      rw [hp0]; exact hf_diff.hasFDerivAt
    have hcomp : HasDerivAt (s24cCurveStrip γ ∘ g0) (fderiv ℝ (s24cCurveStrip γ) p (WithLp.toLp 2 ![1, 0])) 0 :=
      hfdp.comp_hasDerivAt (0 : ℝ) hg0
    have heq : (s24cCurveStrip γ ∘ g0) = fun s => γ (t + s) := by
      funext s; simp [s24cCurveStrip, g0, p]
    have hγ' : HasDerivAt (fun s : ℝ => γ (t + s)) (deriv γ t) 0 := by
      have h1 : HasDerivAt γ (deriv γ t) (t + 0) := by
        rw [add_zero]; exact (hγ.differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
      have h3 := h1.scomp (0 : ℝ) h2
      rw [one_smul] at h3
      exact h3
    rw [heq] at hcomp
    exact hcomp.unique hγ'
  have he1 : fderiv ℝ (s24cCurveStrip γ) p (WithLp.toLp 2 ![0, 1]) = s24cRot90 (deriv γ t) := by
    let g1 : ℝ → Euc 2 := fun s => p + s • WithLp.toLp 2 ![0, 1]
    have hg1 : HasDerivAt g1 (WithLp.toLp 2 ![0, 1]) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => p + x • WithLp.toLp 2 ![(0 : ℝ), 1])
          ((1 : ℝ) • WithLp.toLp 2 ![(0 : ℝ), 1]) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1])).const_add p
      rwa [one_smul] at h1
    have hp1 : g1 0 = p := by simp [g1]
    have hfdp : HasFDerivAt (s24cCurveStrip γ) (fderiv ℝ (s24cCurveStrip γ) p) (g1 0) := by
      rw [hp1]; exact hf_diff.hasFDerivAt
    have hcomp : HasDerivAt (s24cCurveStrip γ ∘ g1) (fderiv ℝ (s24cCurveStrip γ) p (WithLp.toLp 2 ![0, 1])) 0 :=
      hfdp.comp_hasDerivAt (0 : ℝ) hg1
    have heq : (s24cCurveStrip γ ∘ g1) = fun s : ℝ => γ t + s • s24cRot90 (deriv γ t) := by
      funext s; simp [s24cCurveStrip, g1, p]
    have hlin : HasDerivAt (fun s : ℝ => γ t + s • s24cRot90 (deriv γ t)) (s24cRot90 (deriv γ t)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (s24cRot90 (deriv γ t))).const_add (γ t)
      rwa [one_smul] at h1
    rw [heq] at hcomp
    exact hcomp.unique hlin
  have hinj : Function.Injective (fderiv ℝ (s24cCurveStrip γ) p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_dec : v = v 0 • WithLp.toLp 2 ![(1 : ℝ), 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
    set w := deriv γ t
    have h0 := congrArg (fun u : Euc 2 => u 0) hv
    have h1 := congrArg (fun u : Euc 2 => u 1) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s24cRot90, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    have hwnz : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
      intro hz; apply hreg; ext i; fin_cases i
      · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hv0 : v 0 = 0 := by
      have : v 0 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h0 + w 1 * h1
      exact (mul_eq_zero.mp this).resolve_right hwnz
    have hv1 : v 1 = 0 := by
      have : v 1 * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination -w 1 * h0 + w 0 * h1
      exact (mul_eq_zero.mp this).resolve_right hwnz
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Tubular Strip Thickening (`s24c_06c6a_normal_strip_of_curves`)**:
Given `n` smooth curves `γ : Fin n → ℝ → Euc 2` regular and injective on `[-δ₀, 1 + δ₀]` with
pairwise-disjoint images on `[-δ₀, 1 + δ₀]`, finds `ε > 0` (`ε ≤ δ₀ / 2`) such that each
`Φ r := s24cCurveStrip (γ r)` is injective with bijective `fderiv` on the open rectangle
`(-2*ε, 1 + 2*ε) × (-2*ε, 2*ε)` and has pairwise-disjoint closed strip images on `[-ε, 1+ε] × [-ε, ε]`! -/
theorem s24c_06c6a_normal_strip_of_curves {n : ℕ} (γ : Fin n → ℝ → Euc 2) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hγ_cd : ∀ r, ContDiff ℝ ∞ (γ r))
    (hγ_reg : ∀ r, ∀ t ∈ Set.Icc (-δ₀) (1 + δ₀), deriv (γ r) t ≠ 0)
    (hγ_inj : ∀ r, Set.InjOn (γ r) (Set.Icc (-δ₀) (1 + δ₀)))
    (hγ_pw : Pairwise fun r₁ r₂ =>
      Disjoint (γ r₁ '' Set.Icc (-δ₀) (1 + δ₀)) (γ r₂ '' Set.Icc (-δ₀) (1 + δ₀))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ₀ / 2 ∧
      (∀ r, ∀ s : Euc 2, s 0 ∈ Set.Ioo (-(2 * ε)) (1 + 2 * ε) → |s 1| < 2 * ε →
        Function.Bijective (fderiv ℝ (s24cCurveStrip (γ r)) s)) ∧
      (∀ r, Set.InjOn (s24cCurveStrip (γ r))
        {s : Euc 2 | s 0 ∈ Set.Ioo (-(2 * ε)) (1 + 2 * ε) ∧ |s 1| < 2 * ε}) ∧
      (Pairwise fun r₁ r₂ => Disjoint
        (s24cCurveStrip (γ r₁) '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (s24cCurveStrip (γ r₂) '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) := by
  classical
  -- Step 1: For each `r`, open neighborhood of `[-δ₀/2, 1+δ₀/2] × {0}` where `Φ r` is regular & injective.
  let segSet : Set (Euc 2) := (fun t : ℝ => WithLp.toLp 2 ![t, 0]) '' Set.Icc (-(δ₀ / 2)) (1 + δ₀ / 2)
  have hseg_cpt : IsCompact segSet :=
    isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const))
  have hPer (r : Fin n) : ∃ εr : ℝ, 0 < εr ∧ εr ≤ δ₀ / 4 ∧
      (∀ s : Euc 2, s 0 ∈ Set.Ioo (-(2 * εr)) (1 + 2 * εr) → |s 1| < 2 * εr →
        Function.Bijective (fderiv ℝ (s24cCurveStrip (γ r)) s)) ∧
      Set.InjOn (s24cCurveStrip (γ r))
        {s : Euc 2 | s 0 ∈ Set.Ioo (-(2 * εr)) (1 + 2 * εr) ∧ |s 1| < 2 * εr} := by
    let Φ := s24cCurveStrip (γ r)
    have hΦ_cd : ContDiff ℝ ∞ Φ := s24c_contDiff_curveStrip (hγ_cd r)
    have hΦ_bij : ∀ p ∈ segSet, Function.Bijective (fderiv ℝ Φ p) := by
      rintro _ ⟨t, ht, rfl⟩
      exact s24c_bijective_fderiv_curveStrip_axis (hγ_cd r)
        (hγ_reg r t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hΦ_inj_seg : Set.InjOn Φ segSet := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hEq
      have h1 : γ r t₁ = γ r t₂ := by simpa [Φ, s24cCurveStrip] using hEq
      have hteq := hγ_inj r ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ h1
      rw [hteq]
    -- Local open ball around each `p ∈ segSet` where `fderiv Φ` is bijective and `Φ` is injective:
    have hOpen_bij : IsOpen {s : Euc 2 | Function.Bijective (fderiv ℝ Φ s)} := by
      let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
      let e1 : Euc 2 := WithLp.toLp 2 ![0, 1]
      let det2 : (Euc 2 →L[ℝ] Euc 2) → ℝ := fun L => L e0 0 * L e1 1 - L e0 1 * L e1 0
      have hdet_cont : Continuous (fun s => det2 (fderiv ℝ Φ s)) := by
        have hfd : Continuous (fderiv ℝ Φ) := hΦ_cd.continuous_fderiv (by simp)
        have he0c : Continuous (fun s => fderiv ℝ Φ s e0) :=
          (ContinuousLinearMap.apply ℝ (Euc 2) e0).continuous.comp hfd
        have he1c : Continuous (fun s => fderiv ℝ Φ s e1) :=
          (ContinuousLinearMap.apply ℝ (Euc 2) e1).continuous.comp hfd
        have hc00 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp he0c
        have hc01 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp he0c
        have hc10 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp he1c
        have hc11 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp he1c
        exact (hc00.mul hc11).sub (hc01.mul hc10)
      have hdet_iff : ∀ L : Euc 2 →L[ℝ] Euc 2, Function.Bijective L ↔ det2 L ≠ 0 := fun L => by
        constructor
        · intro hbij h0
          by_cases ha : L e0 0 = 0 ∧ L e0 1 = 0
          · have he0z : L e0 = 0 := by ext i; fin_cases i; exact ha.1; exact ha.2
            have : e0 = 0 := hbij.1 (he0z.trans (map_zero L).symm)
            have := congrArg (fun u : Euc 2 => u 0) this; norm_num [e0] at this
          · let v : Euc 2 := WithLp.toLp 2 ![L e1 1, -L e0 1]
            by_cases hv : v = 0
            · have hv0 : L e1 1 = 0 := by simpa [v] using congrArg (fun u : Euc 2 => u 0) hv
              have hv1 : L e0 1 = 0 := by
                have := congrArg (fun u : Euc 2 => u 1) hv; simp [v] at this; exact this
              let w : Euc 2 := WithLp.toLp 2 ![L e1 0, -L e0 0]
              have hw_ne : w ≠ 0 := fun hw => ha
                ⟨by have := congrArg (fun u : Euc 2 => u 1) hw; simp [w] at this; exact this, hv1⟩
              have hLw : L w = 0 := by
                have hdec : w = w 0 • e0 + w 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
                rw [hdec, map_add, map_smul, map_smul]
                ext i; fin_cases i
                · simp [w]; ring
                · simp [w, hv0, hv1]
              exact hw_ne (hbij.1 (hLw.trans (map_zero L).symm))
            · have hLv : L v = 0 := by
                have hdec : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
                rw [hdec, map_add, map_smul, map_smul]
                ext i; fin_cases i
                · simp [v]; dsimp only [det2] at h0; linarith
                · simp [v]; ring
              exact hv (hbij.1 (hLv.trans (map_zero L).symm))
        · intro hnz
          have hinj : Function.Injective L := by
            rw [injective_iff_map_eq_zero]
            intro v hv
            have hdec : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
            rw [hdec, map_add, map_smul, map_smul] at hv
            have h0 := congrArg (fun u : Euc 2 => u 0) hv
            have h1 := congrArg (fun u : Euc 2 => u 1) hv
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
            have hv0 : v 0 = 0 := by
              have : v 0 * det2 L = 0 := by dsimp only [det2]; linear_combination L e1 1 * h0 - L e1 0 * h1
              exact (mul_eq_zero.mp this).resolve_right hnz
            have hv1 : v 1 = 0 := by
              have : v 1 * det2 L = 0 := by dsimp only [det2]; linear_combination -L e0 1 * h0 + L e0 0 * h1
              exact (mul_eq_zero.mp this).resolve_right hnz
            ext i; fin_cases i; exact hv0; exact hv1
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hEq : {s : Euc 2 | Function.Bijective (fderiv ℝ Φ s)} =
          {s : Euc 2 | det2 (fderiv ℝ Φ s) ≠ 0} := by ext s; exact hdet_iff _
      rw [hEq]; exact isOpen_ne.preimage hdet_cont
    obtain ⟨d_b, hdb0, hdb_sub⟩ := hseg_cpt.exists_thickening_subset_open hOpen_bij hΦ_bij
    -- Compactness contradiction for global injectivity on `thickening d_i segSet`:
    have hInj_ex : ∃ d_i : ℝ, 0 < d_i ∧ d_i ≤ d_b ∧ Set.InjOn Φ (Metric.thickening d_i segSet) := by
      by_contra hno; push Not at hno
      have hseq : ∀ k : ℕ, ∃ x y : Euc 2,
          x ∈ Metric.thickening (min d_b (1 / ((k : ℝ) + 1))) segSet ∧
          y ∈ Metric.thickening (min d_b (1 / ((k : ℝ) + 1))) segSet ∧
          Φ x = Φ y ∧ x ≠ y := fun k => by
        have hpos : 0 < min d_b (1 / ((k : ℝ) + 1)) := lt_min hdb0 (by positivity)
        have hni := hno _ hpos (min_le_left _ _)
        unfold Set.InjOn at hni; push Not at hni
        rcases hni with ⟨x, hx, y, hy, hEq, hne⟩
        exact ⟨x, y, hx, hy, hEq, hne⟩
      choose x y hx hy hEq hne using hseq
      have hK_cpt : IsCompact (Metric.cthickening d_b segSet) := hseg_cpt.cthickening
      have hx_in : ∀ k, x k ∈ Metric.cthickening d_b segSet := fun k =>
        Metric.thickening_subset_cthickening d_b segSet
          (Metric.thickening_mono (min_le_left _ _) segSet (hx k))
      have hy_in : ∀ k, y k ∈ Metric.cthickening d_b segSet := fun k =>
        Metric.thickening_subset_cthickening d_b segSet
          (Metric.thickening_mono (min_le_left _ _) segSet (hy k))
      obtain ⟨p₀, _, φ, hφ_sm, hxp⟩ := hK_cpt.tendsto_subseq hx_in
      obtain ⟨q₀, _, ψ, hψ_sm, hyq⟩ := hK_cpt.tendsto_subseq (fun k => hy_in (φ k))
      have hxp' : Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 p₀) := hxp.comp hψ_sm.tendsto_atTop
      have hseg_cl : IsClosed segSet := hseg_cpt.isClosed
      have hp_seg : p₀ ∈ segSet := by
        have h0 : Tendsto (fun k => Metric.infDist (x (φ (ψ k))) segSet) atTop (𝓝 (Metric.infDist p₀ segSet)) :=
          (Metric.continuous_infDist_pt segSet).continuousAt.tendsto.comp hxp'
        have hle : ∀ k, Metric.infDist (x (φ (ψ k))) segSet ≤ 1 / ((k : ℝ) + 1) := fun k => by
          have hmem := hx (φ (ψ k))
          rcases Metric.mem_thickening_iff.mp hmem with ⟨z, hz, hdz⟩
          have hk_le : (k : ℝ) ≤ (φ (ψ k) : ℝ) := by exact_mod_cast (hφ_sm.comp hψ_sm).id_le k
          have h1 : 1 / ((φ (ψ k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact (Metric.infDist_le_dist_of_mem hz).trans (hdz.le.trans ((min_le_right _ _).trans h1))
        have hinf0 : Metric.infDist p₀ segSet = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto h0 tendsto_one_div_add_atTop_nhds_zero_nat
            (Filter.Eventually.of_forall hle)) Metric.infDist_nonneg
        exact (hseg_cl.mem_iff_infDist_zero ⟨WithLp.toLp 2 ![0, 0], ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩).mpr hinf0
      have hq_seg : q₀ ∈ segSet := by
        have h0 : Tendsto (fun k => Metric.infDist (y (φ (ψ k))) segSet) atTop (𝓝 (Metric.infDist q₀ segSet)) :=
          (Metric.continuous_infDist_pt segSet).continuousAt.tendsto.comp hyq
        have hle : ∀ k, Metric.infDist (y (φ (ψ k))) segSet ≤ 1 / ((k : ℝ) + 1) := fun k => by
          have hmem := hy (φ (ψ k))
          rcases Metric.mem_thickening_iff.mp hmem with ⟨z, hz, hdz⟩
          have hk_le : (k : ℝ) ≤ (φ (ψ k) : ℝ) := by exact_mod_cast (hφ_sm.comp hψ_sm).id_le k
          have h1 : 1 / ((φ (ψ k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact (Metric.infDist_le_dist_of_mem hz).trans (hdz.le.trans ((min_le_right _ _).trans h1))
        have hinf0 : Metric.infDist q₀ segSet = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto h0 tendsto_one_div_add_atTop_nhds_zero_nat
            (Filter.Eventually.of_forall hle)) Metric.infDist_nonneg
        exact (hseg_cl.mem_iff_infDist_zero ⟨WithLp.toLp 2 ![0, 0], ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩).mpr hinf0
      have hΦpq : Φ p₀ = Φ q₀ := tendsto_nhds_unique
        (hΦ_cd.continuous.continuousAt.tendsto.comp hxp')
        ((hΦ_cd.continuous.continuousAt.tendsto.comp hyq).congr fun k => (hEq (φ (ψ k))).symm)
      have hpq : p₀ = q₀ := hΦ_inj_seg hp_seg hq_seg hΦpq
      subst hpq
      -- Local injectivity at `p₀` via bijective `fderiv Φ p₀` contradicts `Φ (x_k) = Φ (y_k)`, `x_k ≠ y_k`!
      have hbij0 := hΦ_bij p₀ hp_seg
      let L : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ p₀)
        (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
      have hstr : HasStrictFDerivAt Φ (L : Euc 2 →L[ℝ] Euc 2) p₀ :=
        hΦ_cd.contDiffAt.hasStrictFDerivAt (by simp)
      let loc := hstr.toOpenPartialHomeomorph Φ
      have hmem_src : p₀ ∈ loc.source := hstr.mem_toOpenPartialHomeomorph_source
      have hx_ev := hxp'.eventually (loc.open_source.mem_nhds hmem_src)
      have hy_ev := hyq.eventually (loc.open_source.mem_nhds hmem_src)
      obtain ⟨k, hxk, hyk⟩ := (hx_ev.and hy_ev).exists
      exact hne (φ (ψ k)) (loc.injOn hxk hyk (hEq (φ (ψ k))))
    obtain ⟨d_i, hdi0, hdi_le, hdi_inj⟩ := hInj_ex
    let εr : ℝ := min (δ₀ / 4) (d_i / 4)
    have hεr0 : 0 < εr := lt_min (by linarith) (by linarith)
    have hrect_th : {s : Euc 2 | s 0 ∈ Set.Ioo (-(2 * εr)) (1 + 2 * εr) ∧ |s 1| < 2 * εr} ⊆
        Metric.thickening d_i segSet := fun s ⟨hs0, hs1⟩ => by
      have hεr_δ : εr ≤ δ₀ / 4 := min_le_left _ _
      have hεr_d : εr ≤ d_i / 4 := min_le_right _ _
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s 0, 0],
        ⟨s 0, ⟨by linarith [hs0.1], by linarith [hs0.2]⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : s - WithLp.toLp 2 ![s 0, 0] = WithLp.toLp 2 ![0, s 1] := by
        ext i; fin_cases i <;> simp
      rw [hsub]
      have hn : ‖(WithLp.toLp 2 ![0, s 1] : Euc 2)‖ = |s 1| := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [hn]; linarith
    refine ⟨εr, hεr0, min_le_left _ _,
      fun s hs0 hs1 => hdb_sub (Metric.thickening_mono hdi_le segSet (hrect_th ⟨hs0, hs1⟩)),
      hdi_inj.mono hrect_th⟩
  choose εr hεr0 hεr_le hεr_bij hεr_inj using hPer
  -- Step 2: Uniform pairwise separation of `s24cCurveStrip (γ r)` strips for distinct `r₁ ≠ r₂`.
  have hPair : ∃ εp : ℝ, 0 < εp ∧ εp ≤ δ₀ / 2 ∧
      Pairwise fun r₁ r₂ => Disjoint
        (s24cCurveStrip (γ r₁) '' {s : Euc 2 | s 0 ∈ Set.Icc (-εp) (1 + εp) ∧ |s 1| ≤ εp})
        (s24cCurveStrip (γ r₂) '' {s : Euc 2 | s 0 ∈ Set.Icc (-εp) (1 + εp) ∧ |s 1| ≤ εp}) := by
    let K (r : Fin n) : Set (Euc 2) := γ r '' Set.Icc (-δ₀) (1 + δ₀)
    have hK_cpt (r : Fin n) : IsCompact (K r) := isCompact_Icc.image (hγ_cd r).continuous
    have hPair_r (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) : ∃ d > 0,
        Disjoint (Metric.thickening d (K r₁)) (Metric.thickening d (K r₂)) := by
      obtain ⟨d, hd0, hd_sub⟩ := (hK_cpt r₁).exists_thickening_subset_open
        (hK_cpt r₂).isClosed.isOpen_compl (Set.disjoint_left.mp (hγ_pw hne))
      refine ⟨d / 2, half_pos hd0, Set.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
      rcases Metric.mem_thickening_iff.mp hz1 with ⟨a, ha, hza⟩
      rcases Metric.mem_thickening_iff.mp hz2 with ⟨b, hb, hzb⟩
      exact hd_sub (Metric.mem_thickening_iff.mpr ⟨a, ha,
        calc dist b a ≤ dist b z + dist z a := dist_triangle b z a
          _ = dist z b + dist z a := by rw [dist_comm b z]
          _ < d := by linarith⟩) hb
    -- Bound `‖deriv (γ r) t‖` on `[-δ₀, 1 + δ₀]`
    have hM (r : Fin n) : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (-δ₀) (1 + δ₀), ‖deriv (γ r) t‖ ≤ M := by
      have hd_cont : Continuous (deriv (γ r)) :=
        (contDiff_infty.mpr fun k => (contDiff_succ_iff_deriv.mp (contDiff_infty.mp (hγ_cd r) (k + 1))).2.2).continuous
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont.continuousOn
      exact ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht => (hM t ht).trans (le_max_right _ _)⟩
    choose M hM0 hM_bd using hM
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨δ₀ / 2, half_pos hδ₀, le_rfl, fun r => r.elim0⟩
    · have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
      let M_max : ℝ := Finset.univ.sup' hne_n M
      have hMmax0 : 0 < M_max := (hM0 ⟨0, Nat.pos_of_ne_zero hn0⟩).trans_le
        (Finset.le_sup' M (Finset.mem_univ _))
      let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
      have hd_ex : ∃ d_min : ℝ, 0 < d_min ∧ ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ →
          Disjoint (Metric.thickening d_min (K r₁)) (Metric.thickening d_min (K r₂)) := by
        by_cases hp : pairs.Nonempty
        · choose dp hdp0 hdp_d using fun (p : {p : Fin n × Fin n // p.1 ≠ p.2}) => hPair_r p.1.1 p.1.2 p.2
          let dVal : Fin n × Fin n → ℝ := fun p => if h : p.1 ≠ p.2 then dp ⟨p, h⟩ else 1
          let d_min := pairs.inf' hp dVal
          have hdmin0 : 0 < d_min := (Finset.lt_inf'_iff hp).mpr fun p hp' => by
            have hne := (Finset.mem_filter.mp hp').2
            dsimp only [dVal]; rw [dite_eq_left hne]; exact hdp0 ⟨p, hne⟩
          refine ⟨d_min, hdmin0, fun r₁ r₂ hne => ?_⟩
          have hmem : (r₁, r₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle : d_min ≤ dp ⟨(r₁, r₂), hne⟩ := by
            have := Finset.inf'_le dVal hmem; dsimp only [dVal] at this; rwa [dite_eq_left hne] at this
          exact (hdp_d ⟨(r₁, r₂), hne⟩).mono (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)
        · refine ⟨1, zero_lt_one, fun r₁ r₂ hne => False.elim (hp ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)⟩
      obtain ⟨d_min, hdmin0, hdmin_d⟩ := hd_ex
      let εp : ℝ := min (δ₀ / 2) (d_min / (2 * M_max))
      have hεp0 : 0 < εp := lt_min (half_pos hδ₀) (div_pos hdmin0 (by positivity))
      have hSub (r : Fin n) :
          s24cCurveStrip (γ r) '' {s : Euc 2 | s 0 ∈ Set.Icc (-εp) (1 + εp) ∧ |s 1| ≤ εp} ⊆
            Metric.thickening d_min (K r) := by
        rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
        have hs0' : s 0 ∈ Set.Icc (-δ₀) (1 + δ₀) :=
          ⟨by linarith [hs0.1, min_le_left (δ₀ / 2) (d_min / (2 * M_max))],
           by linarith [hs0.2, min_le_left (δ₀ / 2) (d_min / (2 * M_max))]⟩
        refine Metric.mem_thickening_iff.mpr ⟨γ r (s 0), ⟨s 0, hs0', rfl⟩, ?_⟩
        rw [dist_eq_norm, show s24cCurveStrip (γ r) s - γ r (s 0) = s 1 • s24cRot90 (deriv (γ r) (s 0)) by
          unfold s24cCurveStrip; abel, norm_smul, Real.norm_eq_abs]
        have hrot_n : ‖s24cRot90 (deriv (γ r) (s 0))‖ = ‖deriv (γ r) (s 0)‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [s24cRot90, Real.norm_eq_abs, sq_abs]; ring
        rw [hrot_n]
        have hMle : ‖deriv (γ r) (s 0)‖ ≤ M_max := (hM_bd r (s 0) hs0').trans (Finset.le_sup' M (Finset.mem_univ r))
        have hs1' : |s 1| ≤ d_min / (2 * M_max) := hs1.trans (min_le_right _ _)
        calc |s 1| * ‖deriv (γ r) (s 0)‖ ≤ (d_min / (2 * M_max)) * M_max :=
              mul_le_mul hs1' hMle (norm_nonneg _) (by positivity)
          _ = d_min / 2 := by field_simp [hMmax0.ne']
          _ < d_min := half_lt_self hdmin0
      refine ⟨εp, hεp0, min_le_left _ _, fun r₁ r₂ hne => (hdmin_d r₁ r₂ hne).mono (hSub r₁) (hSub r₂)⟩
  obtain ⟨εp, hεp0, hεp_le, hεp_pw⟩ := hPair
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨min (δ₀ / 2) εp, lt_min (half_pos hδ₀) hεp0, min_le_left _ _,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  · have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
    let ε_min : ℝ := min εp (Finset.univ.inf' hne_n εr)
    have hεmin0 : 0 < ε_min := lt_min hεp0 ((Finset.lt_inf'_iff hne_n).mpr fun r _ => hεr0 r)
    have hεmin_p : ε_min ≤ εp := min_le_left _ _
    have hεmin_r (r : Fin n) : ε_min ≤ εr r := (min_le_right _ _).trans (Finset.inf'_le εr (Finset.mem_univ r))
    refine ⟨ε_min, hεmin0, hεmin_p.trans hεp_le, ?_, ?_, ?_⟩
    · intro r s hs0 hs1
      exact hεr_bij r s ⟨by linarith [hs0.1, hεmin_r r], by linarith [hs0.2, hεmin_r r]⟩
        (by linarith [hεmin_r r])
    · intro r
      refine (hεr_inj r).mono fun s hs => ?_
      exact ⟨⟨by linarith [hs.1.1, hεmin_r r], by linarith [hs.1.2, hεmin_r r]⟩, by linarith [hs.2, hεmin_r r]⟩
    · intro r₁ r₂ hne
      refine (hεp_pw hne).mono (Set.image_mono fun s hs => ?_) (Set.image_mono fun s hs => ?_)
      · exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2.trans hεmin_p⟩
      · exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2.trans hεmin_p⟩

end NormalStripThickening

#print axioms s24cModelNarrowFootprintDq_iff
#print axioms s24cModelNarrowFootprintDq_convex
#print axioms s24c_smooth_linear_tail
#print axioms s24c_smooth_reparam_knots
#print axioms s24c_06c6a_exists_simultaneous_regular_value_1d
#print axioms s24c_06c6a_normal_strip_of_curves

end Poincare4DModern.Core
