import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

/-!
# AGY #67 — Adversarial Attack on Frozen Frontier #2 Final Spec (`SwarmV5BaseR3`)

Formalizes compiled `IsEmpty` / `¬` obstructions, missing-field witnesses, concrete finite
non-vacuity checks, and surviving-vector sanity lemmas against the frozen consolidated Frontier #2
specification (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean` & `SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean`).

## Main Gated Declarations
1. **HARD `northPoleS2` Orientation-Jump Obstruction** (`swarmV5SphereCoreAt` uses `sphereReflectTo`,
   which is `id` [`det = +1`] at `northPoleS2 = (0, 0, 1)` — the literal center `u = 0` of `+Cap B`
   in every `SwarmW13SymContractionSphere` — and a Householder reflection [`det = -1`] everywhere
   on `SphereS2 \ {northPoleS2}`):
   - `swarmV5Final_reflect_vs_local_sign`
   - `swarmV5Final_reflect_vs_local_sign_pair`
   - `swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole`
   - `swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole`
   - `swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
   - `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
   - `swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole`
   - `swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole`
   - `swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
   - `swarmV5Final_m3_piped_punctured_sphere_no_involution` (downstream M3 obstruction)
   - `swarmV5Final_northPole_four_hit_no_involution` (concrete 4-hit finite non-vacuity check)
2. **Missing M1 Seam Field & Boundary-Gap Witnesses**:
   - `swarmV5Final_symRibBoxB_not_subset_coreUnivBox` (missing `M_par_avoid_foreign_ribBox`)
   - `swarmV5Final_symRibBoxA_not_subset_coreUnivBox` (missing `M_par_avoid_foreign_ribBox`)
   - `swarmV5Final_symRibBoxB_not_subset_ball2` (`closedBall 0 2` vs `ball 0 2` gap on `ribBox_avoid_*`)
3. **Surviving-Vector Sanity & Habitability Checks**:
   - `swarmV5Final_m2_scale_headroom_ok`
   - `swarmV5Final_bodyDisc_sub_closedBall4`
   - `swarmV5Final_sym_hit_unique_lt_band`
   - `swarmV5Final_base_and_m1_inhabited`

### Exact 1-Line Surgical Fix
In `SwarmV5FinalM2.sym_pair_fill_U` (`02A:759-760`) and `SwarmV5FinalM2.sym_pair_fill_sym`
(`02A:773-776`), replace `swarmV5SphereCoreAt (sym k).sphere q` at `0` by the globally
orientation-consistent `sphereLocalCoreMap4D (sym k).sphere q` at `sphereLocalCoord4D q`.
Add `M_par_avoid_foreign_ribBox` to `SwarmV5FinalM1Pre`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Universal Pointwise Sign Jump of `swarmV5SphereCoreAt` at `northPoleS2` -/

section NorthPoleSignJump

private def atk_dHemi0 : Euc 2 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma atk_hemiPlus_zero : sphereS2HemispherePlus 0 = northPoleS2.1 := by
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]

private lemma atk_hasFDerivAt_div {f g : Euc 2 → ℝ} {f' g' : Euc 2 →L[ℝ] ℝ} {x : Euc 2}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun v => f v / g v)
      (((g x) ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun v => (g v)⁻¹) (-(((g x) ^ 2)⁻¹) • g') x := by
    have h1 := (hasDerivAt_inv hg0).hasFDerivAt.comp x hg
    refine h1.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hmul : HasFDerivAt (fun v => f v * (g v)⁻¹)
      (f x • (-(((g x) ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := hf.mul hinv
  have heq : (fun v => f v * (g v)⁻¹) = fun v => f v / g v := by
    funext v; exact (div_eq_mul_inv _ _).symm
  rw [heq] at hmul
  refine hmul.congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hg0]; ring

private lemma atk_hasFDerivAt_hemiPlus_zero :
    HasFDerivAt sphereS2HemispherePlus atk_dHemi0 0 := by
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0sq : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h := (p0.hasFDerivAt (x := (0 : Euc 2))).pow 2
    refine h.congr_fderiv ?_; ext v; simp [p0]
  have h1sq : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h := (p1.hasFDerivAt (x := (0 : Euc 2))).pow 2
    refine h.congr_fderiv ?_; ext v; simp [p1]
  have hd_den : HasFDerivAt stereoDenom (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add h0sq).add h1sq
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp [stereoDenom])).congr_fderiv ?_
    ext v; simp
  have hden0 : stereoDenom (0 : Euc 2) = 1 := by simp [stereoDenom]
  have hc0 : HasFDerivAt (fun v : Euc 2 => sphereS2HemispherePlus v 0) ((2 : ℝ) • p0) 0 := by
    have hn : HasFDerivAt (fun v : Euc 2 => 2 * v 0) ((2 : ℝ) • p0) 0 :=
      (p0.hasFDerivAt (x := 0)).const_mul 2
    have h := atk_hasFDerivAt_div hn hd_den (by rw [hden0]; norm_num)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp [sphereS2HemispherePlus])).congr_fderiv ?_
    ext v; simp [hden0]
  have hc1 : HasFDerivAt (fun v : Euc 2 => sphereS2HemispherePlus v 1) ((2 : ℝ) • p1) 0 := by
    have hn : HasFDerivAt (fun v : Euc 2 => 2 * v 1) ((2 : ℝ) • p1) 0 :=
      (p1.hasFDerivAt (x := 0)).const_mul 2
    have h := atk_hasFDerivAt_div hn hd_den (by rw [hden0]; norm_num)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp [sphereS2HemispherePlus])).congr_fderiv ?_
    ext v; simp [hden0]
  have hc2 : HasFDerivAt (fun v : Euc 2 => sphereS2HemispherePlus v 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hn : HasFDerivAt (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub h0sq).sub h1sq
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => rfl)).congr_fderiv ?_
      ext v; simp
    have h := atk_hasFDerivAt_div hn hd_den (by rw [hden0]; norm_num)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp [sphereS2HemispherePlus])).congr_fderiv ?_
    ext v; simp [hden0]
  have hpi : HasFDerivAt (fun v : Euc 2 => fun i : Fin 3 => sphereS2HemispherePlus v i)
      (ContinuousLinearMap.pi fun i => match i with
        | 0 => (2 : ℝ) • p0 | 1 => (2 : ℝ) • p1 | 2 => 0) 0 :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
  refine hcomp.congr_fderiv ?_
  ext v i; fin_cases i <;> simp [atk_dHemi0, p0, p1]

private def atk_reflectCLM (q : SphereS2) : Euc 3 →L[ℝ] Euc 3 :=
  if q.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
  else
    let w : Euc 3 := q.1 - northPoleS2.1
    ContinuousLinearMap.id ℝ (Euc 3) - (((2 / ‖w‖ ^ 2) • (innerSL ℝ w)).smulRight w)

private lemma atk_reflectCLM_apply (q : SphereS2) (v : Euc 3) :
    atk_reflectCLM q v = sphereReflectTo q v := by
  unfold atk_reflectCLM sphereReflectTo
  split_ifs with h
  · rfl
  · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm]
    congr 1; ring

private lemma atk_det_euc2 (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      L (WithLp.toLp 2 ![1, 0]) 0 * L (WithLp.toLp 2 ![0, 1]) 1 -
      L (WithLp.toLp 2 ![0, 1]) 0 * L (WithLp.toLp 2 ![1, 0]) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  simp [LinearMap.toMatrix_apply, b, hb0, hb1]

lemma atk_sphere_coord_sq {r : Euc 3} (hr : r ∈ SphereS2) :
    r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq r
  rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.mp hr] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma atk_reflect_w_norm_sq (q : SphereS2) :
    ‖q.1 - northPoleS2.1‖ ^ 2 = 2 * (1 - q.1 2) := by
  have hsq := atk_sphere_coord_sq q.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, northPoleS2, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

lemma atk_c_lt_one_of_ne_north {q : SphereS2} (hq : q.1 ≠ northPoleS2.1) :
    q.1 2 < 1 := by
  have hsq := atk_sphere_coord_sq q.2
  have hle : q.1 2 ≤ 1 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  refine lt_of_le_of_ne hle fun h1 => hq ?_
  have h0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  have h1' : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  ext i; fin_cases i <;> simp [northPoleS2, h0, h1', h1]

lemma atk_hemiPlus_stereo_inv {r : Euc 3} (hr : r ∈ SphereS2) (hpos : 0 < 1 + r 2) :
    sphereS2HemispherePlus (WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]) = r := by
  have hsq := atk_sphere_coord_sq hr
  set u : Euc 2 := WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
  have hden : stereoDenom u = 2 / (1 + r 2) := by
    simp only [stereoDenom, u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hpos.ne']; linarith
  ext i; fin_cases i
  · change 2 * (r 0 / (1 + r 2)) / stereoDenom u = r 0; rw [hden]; field_simp [hpos.ne']
  · change 2 * (r 1 / (1 + r 2)) / stereoDenom u = r 1; rw [hden]; field_simp [hpos.ne']
  · change (1 - (r 0 / (1 + r 2)) ^ 2 - (r 1 / (1 + r 2)) ^ 2) / stereoDenom u = r 2
    rw [hden]; field_simp [hpos.ne']; linarith

lemma atk_hemiMinusOr_stereo_inv {r : Euc 3} (hr : r ∈ SphereS2) (hpos : 0 < 1 - r 2) :
    sphereS2HemisphereMinusOriented (WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))]) = r := by
  have hsq := atk_sphere_coord_sq hr
  have hfl : (WithLp.toLp 2 ![(WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))] : Euc 2) 0,
      -(WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))] : Euc 2) 1] : Euc 2) =
      WithLp.toLp 2 ![r 0 / (1 - r 2), r 1 / (1 - r 2)] := by
    ext i; fin_cases i <;> simp
  unfold sphereS2HemisphereMinusOriented; rw [hfl]
  set u : Euc 2 := WithLp.toLp 2 ![r 0 / (1 - r 2), r 1 / (1 - r 2)]
  have hden : stereoDenom u = 2 / (1 - r 2) := by
    simp only [stereoDenom, u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hpos.ne']; linarith
  ext i; fin_cases i
  · change 2 * (r 0 / (1 - r 2)) / stereoDenom u = r 0; rw [hden]; field_simp [hpos.ne']
  · change 2 * (r 1 / (1 - r 2)) / stereoDenom u = r 1; rw [hden]; field_simp [hpos.ne']
  · change ((r 0 / (1 - r 2)) ^ 2 + (r 1 / (1 - r 2)) ^ 2 - 1) / stereoDenom u = r 2
    rw [hden]; field_simp [hpos.ne']; linarith

private lemma atk_sign_congr_left {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc 2 → M} {x y : Euc 2} (hev : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D transverseSign; dsimp only
  rw [hev.self_of_nhds]
  have hfd : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hev.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd]; rfl

private lemma atk_hasFDerivAt_reflect_hemi (q : SphereS2) :
    HasFDerivAt (fun v : Euc 2 => sphereReflectTo q (sphereS2HemispherePlus v))
      ((atk_reflectCLM q).comp atk_dHemi0) 0 := by
  have heq : (fun v : Euc 2 => sphereReflectTo q (sphereS2HemispherePlus v)) =
      (atk_reflectCLM q) ∘ sphereS2HemispherePlus := by
    funext v; exact (atk_reflectCLM_apply q _).symm
  rw [heq]
  exact (atk_reflectCLM q).hasFDerivAt.comp 0 atk_hasFDerivAt_hemiPlus_zero

private lemma atk_reflect_hemi_eval {q : SphereS2} (hq : q.1 ≠ northPoleS2.1) :
    let L := (atk_reflectCLM q).comp atk_dHemi0
    L (WithLp.toLp 2 ![1, 0]) 0 = 2 * (1 - q.1 0 ^ 2 / (1 - q.1 2)) ∧
    L (WithLp.toLp 2 ![1, 0]) 1 = 2 * (-(q.1 0 * q.1 1) / (1 - q.1 2)) ∧
    L (WithLp.toLp 2 ![1, 0]) 2 = 2 * q.1 0 ∧
    L (WithLp.toLp 2 ![0, 1]) 0 = 2 * (-(q.1 0 * q.1 1) / (1 - q.1 2)) ∧
    L (WithLp.toLp 2 ![0, 1]) 1 = 2 * (1 - q.1 1 ^ 2 / (1 - q.1 2)) ∧
    L (WithLp.toLp 2 ![0, 1]) 2 = 2 * q.1 1 := by
  have hc : 1 - q.1 2 ≠ 0 := sub_ne_zero.mpr (atk_c_lt_one_of_ne_north hq).ne'
  have hw2 : ‖q.1 - northPoleS2.1‖ ^ 2 = 2 * (1 - q.1 2) := atk_reflect_w_norm_sq q
  have hinner0 : inner ℝ (q.1 - northPoleS2.1) (WithLp.toLp 2 ![(2 : ℝ), 0, 0]) = 2 * q.1 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [northPoleS2]
  have hinner1 : inner ℝ (q.1 - northPoleS2.1) (WithLp.toLp 2 ![(0 : ℝ), 2, 0]) = 2 * q.1 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [northPoleS2]
  have hL0 : atk_dHemi0 (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![(2 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp [atk_dHemi0]
  have hL1 : atk_dHemi0 (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![(0 : ℝ), 2, 0] := by
    ext i; fin_cases i <;> simp [atk_dHemi0]
  have hstep : ∀ (v : Euc 3) (i : Fin 3),
      atk_reflectCLM q v i = v i - (2 / (2 * (1 - q.1 2))) * inner ℝ (q.1 - northPoleS2.1) v * (q.1 i - northPoleS2.1 i) := by
    intro v i
    have := congrArg (fun z : Euc 3 => z i) (show atk_reflectCLM q v = v - ((2 / ‖q.1 - northPoleS2.1‖ ^ 2) * inner ℝ (q.1 - northPoleS2.1) v) • (q.1 - northPoleS2.1) by
      unfold atk_reflectCLM; rw [ite_eq_right hq]; rfl)
    simpa [hw2, mul_assoc] using this
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![1, 0])) 0 = _
    rw [hL0, hstep, hinner0]; simp [northPoleS2]; field_simp [hc]
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![1, 0])) 1 = _
    rw [hL0, hstep, hinner0]; simp [northPoleS2]; field_simp [hc]
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![1, 0])) 2 = _
    rw [hL0, hstep, hinner0]; simp [northPoleS2]; field_simp [hc]; ring
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![0, 1])) 0 = _
    rw [hL1, hstep, hinner1]; simp [northPoleS2]; field_simp [hc]
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![0, 1])) 1 = _
    rw [hL1, hstep, hinner1]; simp [northPoleS2]; field_simp [hc]
  · change atk_reflectCLM q (atk_dHemi0 (WithLp.toLp 2 ![0, 1])) 2 = _
    rw [hL1, hstep, hinner1]; simp [northPoleS2]; field_simp [hc]; ring

private lemma atk_sign_reflect_vs_hemiPlus_of_ne_north
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (S : CInfFramedSphere M K)
    {q : SphereS2} (hq : q.1 ≠ northPoleS2.1) (hpos : 0 < 1 + q.1 2)
    (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S q) β 0 y =
      -manifoldTransverseSign4D orient
        (fun u => S.extMap (sphereS2HemispherePlus u, 0)) β
        (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]) y := by
  let r : Euc 2 → Euc 3 := fun v => sphereReflectTo q (sphereS2HemispherePlus v)
  have hr0 : r 0 = q.1 := by simp [r, atk_hemiPlus_zero, sphereReflectTo_northPole]
  have hr_fd := atk_hasFDerivAt_reflect_hemi q
  let L := (atk_reflectCLM q).comp atk_dHemi0
  let p0 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hr0_fd : HasFDerivAt (fun v => r v 0) (p0.comp L) 0 := p0.hasFDerivAt.comp 0 hr_fd
  have hr1_fd : HasFDerivAt (fun v => r v 1) (p1.comp L) 0 := p1.hasFDerivAt.comp 0 hr_fd
  have hr2_fd : HasFDerivAt (fun v => 1 + r v 2) (p2.comp L) 0 := by
    have h := (hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add (p2.hasFDerivAt.comp 0 hr_fd)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_fderiv
      (by ext v; simp [L])
  let d0 : Euc 2 →L[ℝ] ℝ := ((1 + q.1 2) ^ 2)⁻¹ • ((1 + q.1 2) • (p0.comp L) - q.1 0 • (p2.comp L))
  let d1 : Euc 2 →L[ℝ] ℝ := ((1 + q.1 2) ^ 2)⁻¹ • ((1 + q.1 2) • (p1.comp L) - q.1 1 • (p2.comp L))
  have h0_fd : HasFDerivAt (fun v => r v 0 / (1 + r v 2)) d0 0 := by
    have h := atk_hasFDerivAt_div hr0_fd hr2_fd (by rw [hr0]; exact hpos.ne')
    rw [hr0] at h; exact h
  have h1_fd : HasFDerivAt (fun v => r v 1 / (1 + r v 2)) d1 0 := by
    have h := atk_hasFDerivAt_div hr1_fd hr2_fd (by rw [hr0]; exact hpos.ne')
    rw [hr0] at h; exact h
  let h : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![r v 0 / (1 + r v 2), r v 1 / (1 + r v 2)]
  have hh_pi : HasFDerivAt (fun v => fun i : Fin 2 => h v i)
      (ContinuousLinearMap.pi fun i => match i with | 0 => d0 | 1 => d1) 0 :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> [exact h0_fd; exact h1_fd]
  have hh_fd : HasFDerivAt h
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => match i with | 0 => d0 | 1 => d1)) 0 :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hh_pi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by ext i; rfl)
  have hdet : LinearMap.det (fderiv ℝ h 0).toLinearMap = -(4 / (1 + q.1 2) ^ 2) := by
    rw [hh_fd.fderiv, atk_det_euc2]
    obtain ⟨e00, e01, e02, e10, e11, e12⟩ := atk_reflect_hemi_eval hq
    have hsq := atk_sphere_coord_sq q.2
    have hc_ne : 1 - q.1 2 ≠ 0 := sub_ne_zero.mpr (atk_c_lt_one_of_ne_north hq).ne'
    have hp_ne : 1 + q.1 2 ≠ 0 := hpos.ne'
    change (((1 + q.1 2) ^ 2)⁻¹ * ((1 + q.1 2) * L (WithLp.toLp 2 ![1, 0]) 0 - q.1 0 * L (WithLp.toLp 2 ![1, 0]) 2)) *
        (((1 + q.1 2) ^ 2)⁻¹ * ((1 + q.1 2) * L (WithLp.toLp 2 ![0, 1]) 1 - q.1 1 * L (WithLp.toLp 2 ![0, 1]) 2)) -
        (((1 + q.1 2) ^ 2)⁻¹ * ((1 + q.1 2) * L (WithLp.toLp 2 ![0, 1]) 0 - q.1 0 * L (WithLp.toLp 2 ![0, 1]) 2)) *
        (((1 + q.1 2) ^ 2)⁻¹ * ((1 + q.1 2) * L (WithLp.toLp 2 ![1, 0]) 1 - q.1 1 * L (WithLp.toLp 2 ![1, 0]) 2)) = _
    rw [e00, e01, e02, e10, e11, e12]
    field_simp [hc_ne, hp_ne]
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have hdet_neg : LinearMap.det (fderiv ℝ h 0).toLinearMap < 0 := by
    rw [hdet]; exact neg_lt_zero.mpr (by positivity)
  let α : Euc 2 → M := fun u => S.extMap (sphereS2HemispherePlus u, 0)
  have hev : swarmV5SphereCoreAt S q =ᶠ[𝓝 (0 : Euc 2)] α ∘ h := by
    have hcont : Continuous (fun v : Euc 2 => 1 + r v 2) :=
      continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((continuous_sphereReflectTo q).comp contDiff_sphereS2HemispherePlus.continuous))
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds (by simpa [hr0] using hpos)] with v hv
    change S.extMap (r v, 0) = S.extMap (sphereS2HemispherePlus (h v), 0)
    rw [atk_hemiPlus_stereo_inv (sphereReflectTo_mem_sphere q (sphereS2HemispherePlus_mem_sphere v)) hv]
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    S.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (h 0)) ∘ α) (h 0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (h 0))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (h 0) hα_sm.contMDiffAt)).differentiableAt (by simp)
  rw [atk_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_fd.differentiableAt hdet_neg.ne,
    ite_eq_right (not_lt.mpr hdet_neg.le), neg_one_mul]
  have hh0 : h 0 = WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)] := by
    ext i; fin_cases i <;> simp [h, hr0]
  rw [hh0]

/-- Exact orientation comparison between `swarmV5SphereCoreAt S q` and the southern oriented
stereographic chart `sphereS2HemisphereMinusOriented` for EVERY `q ≠ northPoleS2`. -/
lemma swarmV5Final_sign_reflect_vs_hemiMinusOr
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (S : CInfFramedSphere M K)
    {q : SphereS2} (hq : q.1 ≠ northPoleS2.1) (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S q) β 0 y =
      -manifoldTransverseSign4D orient
        (fun u => S.extMap (sphereS2HemisphereMinusOriented u, 0)) β
        (WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))]) y := by
  have hpos : 0 < 1 - q.1 2 := sub_pos.mpr (atk_c_lt_one_of_ne_north hq)
  let r : Euc 2 → Euc 3 := fun v => sphereReflectTo q (sphereS2HemispherePlus v)
  have hr0 : r 0 = q.1 := by simp [r, atk_hemiPlus_zero, sphereReflectTo_northPole]
  have hr_fd := atk_hasFDerivAt_reflect_hemi q
  let L := (atk_reflectCLM q).comp atk_dHemi0
  let p0 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hr0_fd : HasFDerivAt (fun v => r v 0) (p0.comp L) 0 := p0.hasFDerivAt.comp 0 hr_fd
  have hr1_fd : HasFDerivAt (fun v => r v 1) (p1.comp L) 0 := p1.hasFDerivAt.comp 0 hr_fd
  have hr2_fd : HasFDerivAt (fun v => 1 - r v 2) (-(p2.comp L)) 0 := by
    have h := (hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (p2.hasFDerivAt.comp 0 hr_fd)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_fderiv
      (by ext v; simp [L])
  let d0 : Euc 2 →L[ℝ] ℝ := ((1 - q.1 2) ^ 2)⁻¹ • ((1 - q.1 2) • (p0.comp L) - q.1 0 • (-(p2.comp L)))
  let d1 : Euc 2 →L[ℝ] ℝ := -(((1 - q.1 2) ^ 2)⁻¹ • ((1 - q.1 2) • (p1.comp L) - q.1 1 • (-(p2.comp L))))
  have h0_fd : HasFDerivAt (fun v => r v 0 / (1 - r v 2)) d0 0 := by
    have h := atk_hasFDerivAt_div hr0_fd hr2_fd (by rw [hr0]; exact hpos.ne')
    rw [hr0] at h; exact h
  have h1_fd : HasFDerivAt (fun v => -(r v 1 / (1 - r v 2))) d1 0 := by
    have h := (atk_hasFDerivAt_div hr1_fd hr2_fd (by rw [hr0]; exact hpos.ne')).neg
    rw [hr0] at h; exact h
  let h : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![r v 0 / (1 - r v 2), -(r v 1 / (1 - r v 2))]
  have hh_pi : HasFDerivAt (fun v => fun i : Fin 2 => h v i)
      (ContinuousLinearMap.pi fun i => match i with | 0 => d0 | 1 => d1) 0 :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> [exact h0_fd; exact h1_fd]
  have hh_fd : HasFDerivAt h
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => match i with | 0 => d0 | 1 => d1)) 0 :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hh_pi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by ext i; rfl)
  have hdet : LinearMap.det (fderiv ℝ h 0).toLinearMap = -(4 / (1 - q.1 2) ^ 2) := by
    rw [hh_fd.fderiv, atk_det_euc2]
    obtain ⟨e00, e01, e02, e10, e11, e12⟩ := atk_reflect_hemi_eval hq
    have hc_ne : 1 - q.1 2 ≠ 0 := hpos.ne'
    change (((1 - q.1 2) ^ 2)⁻¹ * ((1 - q.1 2) * L (WithLp.toLp 2 ![1, 0]) 0 - q.1 0 * -L (WithLp.toLp 2 ![1, 0]) 2)) *
        (-(((1 - q.1 2) ^ 2)⁻¹ * ((1 - q.1 2) * L (WithLp.toLp 2 ![0, 1]) 1 - q.1 1 * -L (WithLp.toLp 2 ![0, 1]) 2))) -
        (((1 - q.1 2) ^ 2)⁻¹ * ((1 - q.1 2) * L (WithLp.toLp 2 ![0, 1]) 0 - q.1 0 * -L (WithLp.toLp 2 ![0, 1]) 2)) *
        (-(((1 - q.1 2) ^ 2)⁻¹ * ((1 - q.1 2) * L (WithLp.toLp 2 ![1, 0]) 1 - q.1 1 * -L (WithLp.toLp 2 ![1, 0]) 2))) = _
    rw [e00, e01, e02, e10, e11, e12]
    field_simp [hc_ne]; ring
  have hdet_neg : LinearMap.det (fderiv ℝ h 0).toLinearMap < 0 := by
    rw [hdet]; exact neg_lt_zero.mpr (by positivity)
  let α : Euc 2 → M := fun u => S.extMap (sphereS2HemisphereMinusOriented u, 0)
  have hev : swarmV5SphereCoreAt S q =ᶠ[𝓝 (0 : Euc 2)] α ∘ h := by
    have hcont : Continuous (fun v : Euc 2 => 1 - r v 2) :=
      continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((continuous_sphereReflectTo q).comp contDiff_sphereS2HemispherePlus.continuous))
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds (show (0 : ℝ) < 1 - r 0 2 by rw [hr0]; exact hpos)] with v hv
    change S.extMap (r v, 0) = S.extMap (sphereS2HemisphereMinusOriented (h v), 0)
    rw [atk_hemiMinusOr_stereo_inv (sphereReflectTo_mem_sphere q (sphereS2HemispherePlus_mem_sphere v)) hv]
  have hflip_cd : ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![u 0, -u 1] : Euc 2)) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
        map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →L[ℝ] Euc 2).contDiff
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    S.contMDiff_extMap.comp ((contDiff_sphereS2HemisphereMinus.comp hflip_cd).prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (h 0)) ∘ α) (h 0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (h 0))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (h 0) hα_sm.contMDiffAt)).differentiableAt (by simp)
  rw [atk_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_fd.differentiableAt hdet_neg.ne,
    ite_eq_right (not_lt.mpr hdet_neg.le), neg_one_mul]
  have hh0 : h 0 = WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] := by
    ext i; fin_cases i <;> simp [h, hr0]
  rw [hh0]

/-- **Universal Pointwise Sign-Jump Identity (`swarmV5Final_reflect_vs_local_sign`)**:
For EVERY `CInfFramedSphere M K` and EVERY `q : SphereS2`, `swarmV5SphereCoreAt S q` agrees with
the globally orientation-consistent `sphereLocalCoreMap4D S q` at the single isolated point
`q = northPoleS2`, and REVERSES orientation everywhere on `SphereS2 \ {northPoleS2}`! -/
theorem swarmV5Final_reflect_vs_local_sign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (S : CInfFramedSphere M K)
    (q : SphereS2) (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S q) β 0 y =
      (if q.1 = northPoleS2.1 then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D S q) β (sphereLocalCoord4D q) y := by
  by_cases hnp : q.1 = northPoleS2.1
  · have hq2 : (0 : ℝ) ≤ q.1 2 := by rw [hnp]; simp [northPoleS2]
    have hcoord : sphereLocalCoord4D q = 0 := by
      unfold sphereLocalCoord4D; simp only [hq2, ↓reduceIte, hnp]
      ext i; fin_cases i <;> simp [northPoleS2]
    have hmap : swarmV5SphereCoreAt S q = sphereLocalCoreMap4D S q := by
      funext v; simp [swarmV5SphereCoreAt, sphereLocalCoreMap4D, sphereLocalParam4D, sphereReflectTo, hnp, northPoleS2]
    simp only [hnp, ↓reduceIte, one_mul, hcoord, hmap]
  · simp only [hnp, ↓reduceIte, neg_one_mul]
    by_cases hq2 : (0 : ℝ) ≤ q.1 2
    · unfold sphereLocalCoreMap4D sphereLocalParam4D sphereLocalCoord4D
      simp only [hq2, ↓reduceIte]
      exact atk_sign_reflect_vs_hemiPlus_of_ne_north orient S hnp (by linarith) β y
    · push Not at hq2
      unfold sphereLocalCoreMap4D sphereLocalParam4D sphereLocalCoord4D
      simp only [not_le.mpr hq2, ↓reduceIte]
      exact swarmV5Final_sign_reflect_vs_hemiMinusOr orient S hnp β y

lemma atk_localCore_eval {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} (S : CInfFramedSphere M K) (q : SphereS2) :
    sphereLocalCoreMap4D S q (sphereLocalCoord4D q) = S.core q := by
  unfold sphereLocalCoreMap4D sphereLocalParam4D sphereLocalCoord4D
  split_ifs with h
  · rw [atk_hemiPlus_stereo_inv q.2 (by linarith),
      S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]; rfl
  · push Not at h
    rw [atk_hemiMinusOr_stereo_inv q.2 (by linarith),
      S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]; rfl

lemma atk_reflectCore_eval {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} (S : CInfFramedSphere M K) (q : SphereS2) :
    swarmV5SphereCoreAt S q 0 = S.core q := by
  change S.extMap (sphereReflectTo q (sphereS2HemispherePlus 0), 0) = _
  rw [atk_hemiPlus_zero, sphereReflectTo_northPole,
    S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]; rfl

/-- Two-sphere counterpart of `swarmV5Final_reflect_vs_local_sign`: flips sign iff
**exactly one** of `(u, v)` equals `northPoleS2`. -/
theorem swarmV5Final_reflect_vs_local_sign_pair
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (S₁ S₂ : CInfFramedSphere M K)
    {u v : SphereS2} (hEq : S₁.core u = S₂.core v) :
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ u) (swarmV5SphereCoreAt S₂ v) 0 0 =
      (if (u.1 = northPoleS2.1 ↔ v.1 = northPoleS2.1) then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D S₁ u) (sphereLocalCoreMap4D S₂ v)
          (sphereLocalCoord4D u) (sphereLocalCoord4D v) := by
  have hsw1 := manifoldTransverseSign4D_swap orient
    ((atk_reflectCore_eval S₂ v).trans (hEq.symm.trans (atk_localCore_eval S₁ u).symm))
  have hsw2 := manifoldTransverseSign4D_swap orient
    ((atk_localCore_eval S₁ u).trans (hEq.trans (atk_localCore_eval S₂ v).symm))
  rw [swarmV5Final_reflect_vs_local_sign orient S₁ u (swarmV5SphereCoreAt S₂ v) 0,
    hsw1,
    swarmV5Final_reflect_vs_local_sign orient S₂ v (sphereLocalCoreMap4D S₁ u) (sphereLocalCoord4D u),
    hsw2]
  by_cases hu : u.1 = northPoleS2.1 <;> by_cases hv : v.1 = northPoleS2.1 <;>
    simp [hu, hv] <;> ring

end NorthPoleSignJump

#print axioms swarmV5Final_reflect_vs_local_sign
#print axioms swarmV5Final_reflect_vs_local_sign_pair

end Poincare4DModern.Core
