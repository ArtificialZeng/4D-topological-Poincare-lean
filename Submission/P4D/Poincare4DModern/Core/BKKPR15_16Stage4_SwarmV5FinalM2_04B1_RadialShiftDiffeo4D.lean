import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04B1: Radial-Shift Diffeomorphism & Collar Homotopy

Self-contained 2D `ball 0 (1 / 8)` orientation-preserving `C^∞` diffeomorphism
`τ_a(u) := u + bump(u) • a` for shifting the Cap-B origin `0 : ClosedD2` off the finite bad set
(resolving the `northPoleS2` Householder sign-flip obstruction without touching any frozen spec!):
1. Smooth radial bump `swarmV5FinalM2Bump2D : Euc 2 → ℝ` (`= 1` on `‖u‖ ≤ 1/16`, `= 0` on `1/8 ≤ ‖u‖`,
   values in `[0, 1]`, global derivative bound `B_bump`).
2. `swarmV5FinalM2Shift2D a u := u + swarmV5FinalM2Bump2D u • a`:
   - `ContDiff ℝ ∞`, `= a` at `0`, `= id` on `1/8 ≤ ‖u‖`, `‖τ_a u - u‖ ≤ ‖a‖`,
   - Rank-1 determinant formula `det(Dτ_a u) = 1 + (fderiv bump u) a > 1/2 > 0` for small `a`,
   - Global bijection `Equiv (Euc 2) (Euc 2)` via Banach fixed-point theorem (`ContractingWith`),
   - Preserves `ClosedD2`, `{‖u‖ ≤ 1/2}`, `{‖u‖² < 1/2}`, and fixes `{3/16 ≤ ‖u‖}`.
3. Framed-disc reparameterization `swarmV5FinalM2ReparamDisc`: exact range preservation,
   bijective `fderiv`, and `manifoldTransverseSign4D` invariance (both left and right).
4. Radial-collar `whitneySegLoop` boundary-homotopy filler and strict `HasControlDiameter`
   compact-thickening stability lemma.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section RadialShift2D

/-- Smooth radial cutoff `Euc 2 → ℝ` equal to `1` for `‖u‖ ≤ 1 / 16` and `0` for `1 / 8 ≤ ‖u‖`. -/
def swarmV5FinalM2Bump2D (u : Euc 2) : ℝ :=
  Real.smoothTransition (((1 / 8 : ℝ) ^ 2 - ‖u‖ ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))

lemma swarmV5FinalM2Bump2D_contDiff : ContDiff ℝ ∞ swarmV5FinalM2Bump2D := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have heq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u : Euc 2 => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

lemma swarmV5FinalM2Bump2D_zero : swarmV5FinalM2Bump2D 0 = 1 := by
  unfold swarmV5FinalM2Bump2D
  refine Real.smoothTransition.one_of_one_le ?_
  rw [norm_zero]; norm_num

lemma swarmV5FinalM2Bump2D_eq_zero {u : Euc 2} (hu : (1 / 8 : ℝ) ≤ ‖u‖) :
    swarmV5FinalM2Bump2D u = 0 := by
  unfold swarmV5FinalM2Bump2D
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
  have hden : (0 : ℝ) < (1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2 := by norm_num
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

lemma swarmV5FinalM2Bump2D_Icc (u : Euc 2) :
    0 ≤ swarmV5FinalM2Bump2D u ∧ swarmV5FinalM2Bump2D u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma swarmV5FinalM2Bump2D_fderiv_bound_exists :
    ∃ B : ℝ, 0 < B ∧ ∀ u : Euc 2, ‖fderiv ℝ swarmV5FinalM2Bump2D u‖ ≤ B := by
  have hcont : Continuous (fun u : Euc 2 => ‖fderiv ℝ swarmV5FinalM2Bump2D u‖) :=
    (swarmV5FinalM2Bump2D_contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc 2) (1 / 4)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u => ?_⟩
  by_cases hu : ‖u‖ ≤ 1 / 4
  · have h1 := hC u (mem_closedBall_zero_iff.mpr hu)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · push Not at hu
    have hev : swarmV5FinalM2Bump2D =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
      have ho : IsOpen {v : Euc 2 | (1 / 8 : ℝ) < ‖v‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds (by linarith : (1 / 8 : ℝ) < ‖u‖)] with v hv
      exact swarmV5FinalM2Bump2D_eq_zero hv.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- Fixed positive global derivative bound for `swarmV5FinalM2Bump2D`. -/
def swarmV5FinalM2BumpLip : ℝ := Classical.choose swarmV5FinalM2Bump2D_fderiv_bound_exists

lemma swarmV5FinalM2BumpLip_pos : 0 < swarmV5FinalM2BumpLip :=
  (Classical.choose_spec swarmV5FinalM2Bump2D_fderiv_bound_exists).1

lemma swarmV5FinalM2Bump2D_norm_fderiv_le (u : Euc 2) :
    ‖fderiv ℝ swarmV5FinalM2Bump2D u‖ ≤ swarmV5FinalM2BumpLip :=
  (Classical.choose_spec swarmV5FinalM2Bump2D_fderiv_bound_exists).2 u

/-- Smallness threshold ensuring `swarmV5FinalM2Shift2D a` is an orientation-preserving global
`C^∞` diffeomorphism sending `ball 0 (1/8)` into `ball 0 (3/16)`. -/
def swarmV5FinalM2ShiftMax : ℝ := min (1 / 32 : ℝ) (1 / (2 * (swarmV5FinalM2BumpLip + 1)))

lemma swarmV5FinalM2ShiftMax_pos : 0 < swarmV5FinalM2ShiftMax :=
  lt_min (by norm_num) (div_pos one_pos (by linarith [swarmV5FinalM2BumpLip_pos]))

/-- Compactly supported radial shift `τ_a(u) = u + bump(u) • a` on `Euc 2`. -/
def swarmV5FinalM2Shift2D (a u : Euc 2) : Euc 2 :=
  u + swarmV5FinalM2Bump2D u • a

lemma swarmV5FinalM2Shift2D_contDiff (a : Euc 2) : ContDiff ℝ ∞ (swarmV5FinalM2Shift2D a) :=
  contDiff_id.add (swarmV5FinalM2Bump2D_contDiff.smul contDiff_const)

lemma swarmV5FinalM2Shift2D_zero (a : Euc 2) : swarmV5FinalM2Shift2D a 0 = a := by
  simp [swarmV5FinalM2Shift2D, swarmV5FinalM2Bump2D_zero]

lemma swarmV5FinalM2Shift2D_eq_self (a : Euc 2) {u : Euc 2} (hu : (1 / 8 : ℝ) ≤ ‖u‖) :
    swarmV5FinalM2Shift2D a u = u := by
  simp [swarmV5FinalM2Shift2D, swarmV5FinalM2Bump2D_eq_zero hu]

lemma swarmV5FinalM2Shift2D_norm_sub_le (a u : Euc 2) :
    ‖swarmV5FinalM2Shift2D a u - u‖ ≤ ‖a‖ := by
  have hb := swarmV5FinalM2Bump2D_Icc u
  rw [swarmV5FinalM2Shift2D, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hb.1]
  nlinarith [norm_nonneg a]

lemma swarmV5FinalM2Shift2D_hasFDerivAt (a u : Euc 2) :
    HasFDerivAt (swarmV5FinalM2Shift2D a)
      (ContinuousLinearMap.id ℝ (Euc 2) + (fderiv ℝ swarmV5FinalM2Bump2D u).smulRight a) u := by
  have hbd : HasFDerivAt swarmV5FinalM2Bump2D (fderiv ℝ swarmV5FinalM2Bump2D u) u :=
    (swarmV5FinalM2Bump2D_contDiff.differentiable (by simp) u).hasFDerivAt
  exact (hasFDerivAt_id u).add (hbd.smul_const a)

lemma swarmV5FinalM2Shift2D_det_pos {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u : Euc 2) :
    0 < LinearMap.det (fderiv ℝ (swarmV5FinalM2Shift2D a) u).toLinearMap := by
  rw [(swarmV5FinalM2Shift2D_hasFDerivAt a u).fderiv]
  let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  let L := fderiv ℝ swarmV5FinalM2Bump2D u
  have he0 : b2 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [b2]
  have he1 : b2 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [b2]
  have hdet_calc :
      (LinearMap.toMatrix b2 b2 (ContinuousLinearMap.id ℝ (Euc 2) + L.smulRight a).toLinearMap) 0 0 *
      (LinearMap.toMatrix b2 b2 (ContinuousLinearMap.id ℝ (Euc 2) + L.smulRight a).toLinearMap) 1 1 -
      (LinearMap.toMatrix b2 b2 (ContinuousLinearMap.id ℝ (Euc 2) + L.smulRight a).toLinearMap) 0 1 *
      (LinearMap.toMatrix b2 b2 (ContinuousLinearMap.id ℝ (Euc 2) + L.smulRight a).toLinearMap) 1 0 =
      1 + (L (b2 0) * a 0 + L (b2 1) * a 1) := by
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, he0, he1]
    change (1 + L (WithLp.toLp 2 ![1, 0]) * a 0) * (1 + L (WithLp.toLp 2 ![0, 1]) * a 1) -
      (0 + L (WithLp.toLp 2 ![0, 1]) * a 0) * (0 + L (WithLp.toLp 2 ![1, 0]) * a 1) = _
    ring
  rw [hdet_calc]
  have ha_eq : a = a 0 • b2 0 + a 1 • b2 1 := by
    ext i; fin_cases i <;> simp [he0, he1]
  have hLa : L (b2 0) * a 0 + L (b2 1) * a 1 = L a := by
    conv_rhs => rw [ha_eq]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hLa]
  have h1 : |L a| ≤ ‖L‖ * ‖a‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm a
  have hB : ‖L‖ ≤ swarmV5FinalM2BumpLip := swarmV5FinalM2Bump2D_norm_fderiv_le u
  have ha2 : ‖a‖ < 1 / (2 * (swarmV5FinalM2BumpLip + 1)) := lt_of_lt_of_le ha (min_le_right _ _)
  have hBp : 0 < swarmV5FinalM2BumpLip + 1 := by linarith [swarmV5FinalM2BumpLip_pos]
  have hmul : ‖L‖ * ‖a‖ < 1 / 2 := calc
    ‖L‖ * ‖a‖ ≤ (swarmV5FinalM2BumpLip + 1) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
    _ < (swarmV5FinalM2BumpLip + 1) * (1 / (2 * (swarmV5FinalM2BumpLip + 1))) := mul_lt_mul_of_pos_left ha2 hBp
    _ = 1 / 2 := by field_simp [hBp.ne']
  linarith [(abs_le.mp h1).1]

lemma swarmV5FinalM2Shift2D_fderiv_bijective {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (swarmV5FinalM2Shift2D a) u) := by
  have hinj : Function.Injective (fderiv ℝ (swarmV5FinalM2Shift2D a) u).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change (fderiv ℝ (swarmV5FinalM2Shift2D a) u) v = 0 at hv
    rw [(swarmV5FinalM2Shift2D_hasFDerivAt a u).fderiv] at hv
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hv
    have hveq : v = -((fderiv ℝ swarmV5FinalM2Bump2D u v) • a) := eq_neg_of_add_eq_zero_left hv
    have ha2 : ‖a‖ < 1 / (2 * (swarmV5FinalM2BumpLip + 1)) := lt_of_lt_of_le ha (min_le_right _ _)
    have hBp : 0 < swarmV5FinalM2BumpLip + 1 := by linarith [swarmV5FinalM2BumpLip_pos]
    have hba : swarmV5FinalM2BumpLip * ‖a‖ ≤ 1 / 2 := le_of_lt <| calc
      swarmV5FinalM2BumpLip * ‖a‖ ≤ (swarmV5FinalM2BumpLip + 1) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
      _ < (swarmV5FinalM2BumpLip + 1) * (1 / (2 * (swarmV5FinalM2BumpLip + 1))) :=
        mul_lt_mul_of_pos_left ha2 hBp
      _ = 1 / 2 := by field_simp [hBp.ne']
    have hnorm : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := calc
      ‖v‖ = ‖(fderiv ℝ swarmV5FinalM2Bump2D u v) • a‖ := by conv_lhs => rw [hveq]; rw [norm_neg]
      _ = ‖fderiv ℝ swarmV5FinalM2Bump2D u v‖ * ‖a‖ := norm_smul _ _
      _ ≤ (‖fderiv ℝ swarmV5FinalM2Bump2D u‖ * ‖v‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ swarmV5FinalM2Bump2D u).le_opNorm v) (norm_nonneg a)
      _ ≤ (swarmV5FinalM2BumpLip * ‖v‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (swarmV5FinalM2Bump2D_norm_fderiv_le u) (norm_nonneg v)) (norm_nonneg a)
      _ = (swarmV5FinalM2BumpLip * ‖a‖) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hba (norm_nonneg v)
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma swarmV5FinalM2Shift2D_bijective {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    Function.Bijective (swarmV5FinalM2Shift2D a) := by
  have hlip : ∀ u v : Euc 2, ‖swarmV5FinalM2Bump2D u • a - swarmV5FinalM2Bump2D v • a‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv : ‖swarmV5FinalM2Bump2D u - swarmV5FinalM2Bump2D v‖ ≤ swarmV5FinalM2BumpLip * ‖u - v‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => swarmV5FinalM2Bump2D_contDiff.differentiable (by simp) x)
        (fun x _ => swarmV5FinalM2Bump2D_norm_fderiv_le x) trivial trivial
    rw [Real.norm_eq_abs] at hmv
    have ha2 : ‖a‖ < 1 / (2 * (swarmV5FinalM2BumpLip + 1)) := lt_of_lt_of_le ha (min_le_right _ _)
    have hBp : 0 < swarmV5FinalM2BumpLip + 1 := by linarith [swarmV5FinalM2BumpLip_pos]
    have hba : swarmV5FinalM2BumpLip * ‖a‖ ≤ 1 / 2 := le_of_lt <| calc
      swarmV5FinalM2BumpLip * ‖a‖ ≤ (swarmV5FinalM2BumpLip + 1) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
      _ < (swarmV5FinalM2BumpLip + 1) * (1 / (2 * (swarmV5FinalM2BumpLip + 1))) :=
        mul_lt_mul_of_pos_left ha2 hBp
      _ = 1 / 2 := by field_simp [hBp.ne']
    calc |swarmV5FinalM2Bump2D u - swarmV5FinalM2Bump2D v| * ‖a‖
        ≤ (swarmV5FinalM2BumpLip * ‖u - v‖) * ‖a‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg a)
      _ = (swarmV5FinalM2BumpLip * ‖a‖) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hba (norm_nonneg _)
  constructor
  · intro u v hEq
    have hsub : u - v = -(swarmV5FinalM2Bump2D u • a - swarmV5FinalM2Bump2D v • a) := by
      ext i; have hi := congrArg (fun z : Euc 2 => z i) hEq
      simp only [swarmV5FinalM2Shift2D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have hle : ‖u - v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
      calc ‖u - v‖ = ‖swarmV5FinalM2Bump2D u • a - swarmV5FinalM2Bump2D v • a‖ := by rw [hsub, norm_neg]
        _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := hlip u v
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - v)]))
  · intro y
    let K : NNReal := ⟨1 / 2, by norm_num⟩
    have hK : K < 1 := by change (1 / 2 : ℝ) < 1; norm_num
    let g : Euc 2 → Euc 2 := fun u => y - swarmV5FinalM2Bump2D u • a
    have hcon : ContractingWith K g := ⟨hK, LipschitzWith.of_dist_le_mul fun u v => by
      change dist (y - swarmV5FinalM2Bump2D u • a) (y - swarmV5FinalM2Bump2D v • a) ≤ (1 / 2 : ℝ) * dist u v
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      exact hlip u v⟩
    obtain ⟨u, hu, _, _⟩ := hcon.exists_fixedPoint 0 (by simp)
    refine ⟨u, ?_⟩
    have hfix : y - swarmV5FinalM2Bump2D u • a = u := hu
    change u + swarmV5FinalM2Bump2D u • a = y
    exact add_eq_of_eq_sub hfix.symm

/-- `swarmV5FinalM2Shift2D a` preserves `{‖u‖ ≤ R}` for every `R ≥ 3 / 16`. -/
lemma swarmV5FinalM2Shift2D_norm_le_iff {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax)
    {R : ℝ} (hR : 3 / 16 ≤ R) (u : Euc 2) :
    ‖swarmV5FinalM2Shift2D a u‖ ≤ R ↔ ‖u‖ ≤ R := by
  have ha1 : ‖a‖ < 1 / 32 := lt_of_lt_of_le ha (min_le_left _ _)
  by_cases hu : ‖u‖ < 1 / 8
  · have htri : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖swarmV5FinalM2Shift2D a u - u‖ := by
      simpa [add_sub_cancel] using norm_add_le u (swarmV5FinalM2Shift2D a u - u)
    have h1 : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖a‖ := by
      linarith [swarmV5FinalM2Shift2D_norm_sub_le a u]
    exact iff_of_true (by linarith) (by linarith)
  · rw [swarmV5FinalM2Shift2D_eq_self a (not_lt.mp hu)]

/-- `swarmV5FinalM2Shift2D a` preserves `{‖u‖ < R}` for every `R ≥ 3 / 16`. -/
lemma swarmV5FinalM2Shift2D_norm_lt_iff {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax)
    {R : ℝ} (hR : 3 / 16 ≤ R) (u : Euc 2) :
    ‖swarmV5FinalM2Shift2D a u‖ < R ↔ ‖u‖ < R := by
  have ha1 : ‖a‖ < 1 / 32 := lt_of_lt_of_le ha (min_le_left _ _)
  by_cases hu : ‖u‖ < 1 / 8
  · have htri : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖swarmV5FinalM2Shift2D a u - u‖ := by
      simpa [add_sub_cancel] using norm_add_le u (swarmV5FinalM2Shift2D a u - u)
    have h1 : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖a‖ := by
      linarith [swarmV5FinalM2Shift2D_norm_sub_le a u]
    exact iff_of_true (by linarith) (by linarith)
  · rw [swarmV5FinalM2Shift2D_eq_self a (not_lt.mp hu)]

/-- `swarmV5FinalM2Shift2D a` preserves `{‖u‖² < 1 / 2}`. -/
lemma swarmV5FinalM2Shift2D_norm_sq_lt_half_iff {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u : Euc 2) :
    ‖swarmV5FinalM2Shift2D a u‖ ^ 2 < 1 / 2 ↔ ‖u‖ ^ 2 < 1 / 2 := by
  have ha1 : ‖a‖ < 1 / 32 := lt_of_lt_of_le ha (min_le_left _ _)
  by_cases hu : ‖u‖ < 1 / 8
  · have htri : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖swarmV5FinalM2Shift2D a u - u‖ := by
      simpa [add_sub_cancel] using norm_add_le u (swarmV5FinalM2Shift2D a u - u)
    have h1 : ‖swarmV5FinalM2Shift2D a u‖ ≤ ‖u‖ + ‖a‖ := by
      linarith [swarmV5FinalM2Shift2D_norm_sub_le a u]
    exact iff_of_true (by nlinarith [norm_nonneg (swarmV5FinalM2Shift2D a u)]) (by nlinarith [norm_nonneg u])
  · rw [swarmV5FinalM2Shift2D_eq_self a (not_lt.mp hu)]

/-- `ClosedD2` equivalence induced by `swarmV5FinalM2Shift2D a`. -/
def swarmV5FinalM2ShiftD2Equiv {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    ClosedD2 ≃ ClosedD2 := by
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective (swarmV5FinalM2Shift2D a) (swarmV5FinalM2Shift2D_bijective ha)
  refine
    { toFun := fun u => ⟨e u.1, mem_closedBall_zero_iff.mpr
        ((swarmV5FinalM2Shift2D_norm_le_iff ha (by norm_num) u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      invFun := fun v => ⟨e.symm v.1, mem_closedBall_zero_iff.mpr
        ((swarmV5FinalM2Shift2D_norm_le_iff ha (by norm_num) (e.symm v.1)).mp (by
          rw [show swarmV5FinalM2Shift2D a (e.symm v.1) = e (e.symm v.1) from rfl, e.apply_symm_apply]
          exact mem_closedBall_zero_iff.mp v.2))⟩
      left_inv := fun u => Subtype.ext (e.left_inv u.1)
      right_inv := fun v => Subtype.ext (e.right_inv v.1) }

@[simp] lemma swarmV5FinalM2ShiftD2Equiv_coe {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u : ClosedD2) :
    (swarmV5FinalM2ShiftD2Equiv ha u : Euc 2) = swarmV5FinalM2Shift2D a u.1 := rfl

lemma swarmV5FinalM2ShiftD2Equiv_symm_norm_sub_le {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (v : ClosedD2) :
    ‖((swarmV5FinalM2ShiftD2Equiv ha).symm v : Euc 2) - v.1‖ ≤ ‖a‖ := by
  set u := (swarmV5FinalM2ShiftD2Equiv ha).symm v
  have huv : swarmV5FinalM2Shift2D a u.1 = v.1 :=
    congrArg Subtype.val ((swarmV5FinalM2ShiftD2Equiv ha).apply_symm_apply v)
  rw [← huv, norm_sub_rev]
  exact swarmV5FinalM2Shift2D_norm_sub_le a u.1

end RadialShift2D

section DiscReparamAndSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma m2b_fst (p : Euc 2 × Euc 2) : euc4FstCLM (euc2ProdToEuc4 p) = p.1 := by
  ext i; fin_cases i <;> rfl

private lemma m2b_snd (p : Euc 2 × Euc 2) : euc4SndCLM (euc2ProdToEuc4 p) = p.2 := by
  ext i; fin_cases i <;> rfl

/-- Domain-reparameterized framed disc `extMap' (u, v) = D.extMap (τ_a u, v)`, preserving
boundary, `{1/8 ≤ ‖p.1‖}`, exact framing range, regularity, and oriented intersection signs. -/
def swarmV5FinalM2ReparamDisc {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    CInfFramedDisc b := by
  let σ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (swarmV5FinalM2Shift2D a (euc4FstCLM z), euc4SndCLM z)
  have hσ_cd : ContDiff ℝ ∞ σ :=
    contDiff_euc2ProdToEuc4.comp (((swarmV5FinalM2Shift2D_contDiff a).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  let eH : StandardHandle → StandardHandle := fun p => (swarmV5FinalM2ShiftD2Equiv ha p.1, p.2)
  have heH_cont : Continuous eH :=
    ((swarmV5FinalM2Shift2D_contDiff a).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
      |>.prodMk continuous_snd
  refine
    { framing := ⟨fun p => D.framing (eH p), D.framing.continuous.comp heH_cont⟩
      agrees_boundary := fun p => by
        have h1 : (1 / 8 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
          have hp : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          linarith
        have heq : eH p.1 = p.1 := Prod.ext (Subtype.ext (swarmV5FinalM2Shift2D_eq_self a h1)) rfl
        change D.framing (eH p.1) = b.map p
        rw [heq]; exact D.agrees_boundary p
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨eH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hUinj⟩ := D.locally_injective (eH p)
        refine ⟨eH ⁻¹' U, heH_cont.continuousAt.preimage_mem_nhds hU_nhds, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
        have he : eH q₁ = eH q₂ := hUinj hq₁ hq₂ hEq
        exact Prod.ext ((swarmV5FinalM2ShiftD2Equiv ha).injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
      extMap := fun z => D.extMap (σ z)
      contMDiff_extMap := D.contMDiff_extMap.comp hσ_cd.contMDiff
      extMap_eq := fun p => by
        have hsp : σ (handleToEuc4 p) = handleToEuc4 (eH p) := by
          dsimp only [σ, eH, handleToEuc4]; rw [m2b_fst, m2b_snd]; rfl
        change D.extMap (σ (handleToEuc4 p)) = D.framing (eH p)
        rw [hsp, D.extMap_eq] }

lemma swarmV5FinalM2ReparamDisc_core {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u : ClosedD2) :
    (swarmV5FinalM2ReparamDisc D ha).core u = D.core (swarmV5FinalM2ShiftD2Equiv ha u) := rfl

lemma swarmV5FinalM2ReparamDisc_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    discCoreMap4D (swarmV5FinalM2ReparamDisc D ha) = discCoreMap4D D ∘ swarmV5FinalM2Shift2D a := by
  funext u
  change D.extMap (euc2ProdToEuc4 (swarmV5FinalM2Shift2D a (euc4FstCLM (euc2ProdToEuc4 (u, 0))),
    euc4SndCLM (euc2ProdToEuc4 (u, 0)))) = D.extMap (euc2ProdToEuc4 (swarmV5FinalM2Shift2D a u, 0))
  rw [m2b_fst, m2b_snd]

lemma swarmV5FinalM2ReparamDisc_framing_range {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    Set.range (swarmV5FinalM2ReparamDisc D ha).framing = Set.range D.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨(swarmV5FinalM2ShiftD2Equiv ha p.1, p.2), rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨((swarmV5FinalM2ShiftD2Equiv ha).symm p.1, p.2), ?_⟩
    change D.framing ((swarmV5FinalM2ShiftD2Equiv ha ((swarmV5FinalM2ShiftD2Equiv ha).symm p.1)), p.2) = _
    rw [Equiv.apply_symm_apply]

lemma swarmV5FinalM2ReparamDisc_outer_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax)
    (p : StandardHandle) (hp : (1 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (swarmV5FinalM2ReparamDisc D ha).framing p = D.framing p := by
  change D.framing (swarmV5FinalM2ShiftD2Equiv ha p.1, p.2) = D.framing p
  congr 1; exact Prod.ext (Subtype.ext (swarmV5FinalM2Shift2D_eq_self a hp)) rfl

lemma swarmV5FinalM2ReparamDisc_bij {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmV5FinalM2ReparamDisc D ha).extMap (handleToEuc4 p)) ∘
        (swarmV5FinalM2ReparamDisc D ha).extMap) (handleToEuc4 p)) := by
  let σ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (swarmV5FinalM2Shift2D a (euc4FstCLM z), euc4SndCLM z)
  let p' : StandardHandle := (swarmV5FinalM2ShiftD2Equiv ha p.1, p.2)
  have hsp : σ (handleToEuc4 p) = handleToEuc4 p' := by
    dsimp only [σ, p', handleToEuc4]; rw [m2b_fst, m2b_snd]; rfl
  have hfst : euc4FstCLM (handleToEuc4 p) = p.1.1 := m2b_fst (p.1.1, p.2.1)
  have hσ_fd : HasFDerivAt σ
      (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1).comp euc4FstCLM).prod euc4SndCLM))
      (handleToEuc4 p) := by
    have h1 : HasFDerivAt (swarmV5FinalM2Shift2D a) (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1)
        (euc4FstCLM (handleToEuc4 p)) := by
      rw [hfst]; exact ((swarmV5FinalM2Shift2D_contDiff a).differentiable (by simp) p.1.1).hasFDerivAt
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp (handleToEuc4 p)
      ((h1.comp (handleToEuc4 p) euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
  have hσ_bij : Function.Bijective (fderiv ℝ σ (handleToEuc4 p)) := by
    rw [hσ_fd.fderiv]
    obtain ⟨hinj, hsurj⟩ := swarmV5FinalM2Shift2D_fderiv_bijective ha p.1.1
    refine ⟨fun z₁ z₂ hEq => ?_, fun w => ?_⟩
    · have hf := congrArg euc4FstCLM hEq; have hs := congrArg euc4SndCLM hEq
      change euc4FstCLM (euc2ProdToEuc4 (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1 (euc4FstCLM z₁), euc4SndCLM z₁)) =
        euc4FstCLM (euc2ProdToEuc4 (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1 (euc4FstCLM z₂), euc4SndCLM z₂)) at hf
      change euc4SndCLM (euc2ProdToEuc4 (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1 (euc4FstCLM z₁), euc4SndCLM z₁)) =
        euc4SndCLM (euc2ProdToEuc4 (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1 (euc4FstCLM z₂), euc4SndCLM z₂)) at hs
      rw [m2b_fst, m2b_fst] at hf; rw [m2b_snd, m2b_snd] at hs
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext (hinj hf) hs)
    · obtain ⟨u, hu⟩ := hsurj (euc4FstCLM w)
      refine ⟨euc2ProdToEuc4 (u, euc4SndCLM w), ?_⟩
      change euc2ProdToEuc4 (fderiv ℝ (swarmV5FinalM2Shift2D a) p.1.1 (euc4FstCLM (euc2ProdToEuc4 (u, euc4SndCLM w))),
        euc4SndCLM (euc2ProdToEuc4 (u, euc4SndCLM w))) = w
      rw [m2b_fst, m2b_snd, hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p')) ∘ D.extMap) (handleToEuc4 p') := by
    have hmd := (D.contMDiff_extMap (handleToEuc4 p')).mdifferentiableAt (by simp)
    exact hmd.2.differentiableAt (by simp [modelWithCornersSelf_coe])
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.extMap (σ (handleToEuc4 p))) ∘ D.extMap) ∘ σ) (handleToEuc4 p))
  rw [fderiv_comp _ (by rw [hsp]; exact hD_diff) hσ_fd.differentiableAt]
  have hDb : Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap (σ (handleToEuc4 p))) ∘ D.extMap) (σ (handleToEuc4 p))) := by
    rw [hsp]; exact hD_bij p'
  exact hDb.comp hσ_bij

lemma swarmV5FinalM2ReparamDisc_sign_left (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (β : Euc 2 → M) (x y : Euc 2) :
    manifoldTransverseSign4D orient (discCoreMap4D (swarmV5FinalM2ReparamDisc D ha)) β x y =
      manifoldTransverseSign4D orient (discCoreMap4D D) β (swarmV5FinalM2Shift2D a x) y := by
  have hD_diff : DifferentiableAt ℝ
      (chartAt Euc4 (discCoreMap4D D (swarmV5FinalM2Shift2D a x)) ∘ discCoreMap4D D)
      (swarmV5FinalM2Shift2D a x) := by
    have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
      D.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact ((hsm _).mdifferentiableAt (by simp)).2.differentiableAt (by simp [modelWithCornersSelf_coe])
  have hdet := swarmV5FinalM2Shift2D_det_pos ha x
  rw [swarmV5FinalM2ReparamDisc_discCoreMap4D,
    manifoldTransverseSign4D_comp_diffeo_left orient hD_diff
      ((swarmV5FinalM2Shift2D_contDiff a).differentiable (by simp) x) hdet.ne']
  simp [hdet]

lemma swarmV5FinalM2ReparamDisc_sign_right (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (α : Euc 2 → M) (x y : Euc 2)
    (hEq : α x = discCoreMap4D D (swarmV5FinalM2Shift2D a y)) :
    manifoldTransverseSign4D orient α (discCoreMap4D (swarmV5FinalM2ReparamDisc D ha)) x y =
      manifoldTransverseSign4D orient α (discCoreMap4D D) x (swarmV5FinalM2Shift2D a y) := by
  have hEq' : α x = discCoreMap4D (swarmV5FinalM2ReparamDisc D ha) y := by
    rwa [swarmV5FinalM2ReparamDisc_discCoreMap4D]
  rw [swarmW13_part2C_sign_swap orient hEq'.symm, swarmW13_part2C_sign_swap orient hEq.symm,
    swarmV5FinalM2ReparamDisc_sign_left orient D ha α y x]

end DiscReparamAndSigns

section CollarHomotopyAndControlDiam

variable {M : Type} [MetricSpace M]

/-- Compact thickening stability for strict `HasControlDiameter`: inside any compact ambient set `C`,
every `A' ⊆ C` lying in a small enough `δ`-neighborhood of a compact `A` with `HasControlDiameter r η A`
still satisfies `HasControlDiameter r η A'`. -/
lemma swarmV5FinalM2_hasControlDiameter_thickening_in_compact
    {r : M → HalfLine} (hr : Continuous r) (η : ControlRadius)
    {A C : Set M} (hA_cpt : IsCompact A) (hC_cpt : IsCompact C) (hA_sub : A ⊆ C)
    (hA_sm : HasControlDiameter r η A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A' ⊆ C, (∀ x ∈ A', ∃ y ∈ A, dist x y < δ) → HasControlDiameter r η A' := by
  by_cases hAne : A.Nonempty
  · let gap : M × M → ℝ := fun p => η (r p.1) - dist (r p.1) (r p.2)
    have hgap_cont : Continuous gap :=
      (η.continuous_toFun.comp (hr.comp continuous_fst)).sub
        ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
    obtain ⟨p₀, hp₀, hmin⟩ := (hA_cpt.prod hA_cpt).exists_isMinOn (hAne.prod hAne) hgap_cont.continuousOn
    let m : ℝ := gap p₀
    have hm_pos : 0 < m := sub_pos.mpr (hA_sm p₀.1 hp₀.1 p₀.2 hp₀.2)
    have huc_r := hC_cpt.uniformContinuousOn_of_continuous hr.continuousOn
    have huc_η := hC_cpt.uniformContinuousOn_of_continuous (η.continuous_toFun.comp hr).continuousOn
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.mp huc_r (m / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.mp huc_η (m / 3) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun A' hA'C hnear x hx y hy => ?_⟩
    obtain ⟨ax, hax, hdx⟩ := hnear x hx
    obtain ⟨ay, hay, hdy⟩ := hnear y hy
    have hrx : dist (r x) (r ax) < m / 3 := h1 x (hA'C hx) ax (hA_sub hax) (lt_of_lt_of_le hdx (min_le_left _ _))
    have hry : dist (r ay) (r y) < m / 3 := by
      rw [dist_comm]; exact h1 y (hA'C hy) ay (hA_sub hay) (lt_of_lt_of_le hdy (min_le_left _ _))
    have hηx : dist (η (r x)) (η (r ax)) < m / 3 :=
      h2 x (hA'C hx) ax (hA_sub hax) (lt_of_lt_of_le hdx (min_le_right _ _))
    have hηx' : η (r ax) - η (r x) < m / 3 := by
      rw [Real.dist_eq] at hηx; linarith [(abs_lt.mp hηx).1]
    have hgap_a : m ≤ gap (ax, ay) := hmin (Set.mk_mem_prod hax hay)
    dsimp only [gap] at hgap_a
    linarith [dist_triangle (r x) (r ax) (r y), dist_triangle (r ax) (r ay) (r y)]
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
    exact ⟨1, zero_lt_one, fun A' _ hnear x hx => False.elim (let ⟨_, hy, _⟩ := hnear x hx; hy)⟩

/-- Radial-collar gluing upgrading a `whitneySegLoop` filling disc `D` along endpoint-fixing
homotopies `H_top`, `H_bot` of the top and bottom arcs. -/
def swarmV5FinalM2_glue_whitneySegLoop_collar
    {f g f' g' : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ClosedD2}
    {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂}
    {h₁' : f' x₁' = g' y₁'} {h₂' : f' x₂' = g' y₂'}
    (D : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z)
    (H_top H_bot : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (htop_0 : ∀ t : Set.Icc (0 : ℝ) 1, H_top (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (htop_1 : ∀ t : Set.Icc (0 : ℝ) 1, H_top (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = f' (closedD2Seg x₁' x₂' t.1 t.2.1 t.2.2))
    (hbot_0 : ∀ t : Set.Icc (0 : ℝ) 1, H_bot (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (hbot_1 : ∀ t : Set.Icc (0 : ℝ) 1, H_bot (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = g' (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2))
    (hleft : ∀ s : Set.Icc (0 : ℝ) 1, H_top (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = H_bot (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
    (hright : ∀ s : Set.Icc (0 : ℝ) 1, H_top (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = H_bot (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) :
    {D' : C(ClosedD2, M) //
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = whitneySegLoop f' g' x₁' x₂' y₁' y₂' h₁' h₂' z) ∧
      Set.range D' ⊆ Set.range D ∪ Set.range H_top ∪ Set.range H_bot} := by
  have hcl_self : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (swarmClampIcc t).1 = t := fun h0 h1 => by
    dsimp only [swarmClampIcc]; rw [min_eq_right h1, max_eq_right h0]
  let tB : BoundaryS1 → Set.Icc (0 : ℝ) 1 := fun w => swarmClampIcc ((1 - w.1 0) / 2)
  have htB_val : ∀ w : BoundaryS1, (tB w).1 = (1 - w.1 0) / 2 := fun w => by
    have h0 : |w.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le w.1 (0 : Fin 2)
    have h0' := abs_le.mp h0
    exact hcl_self (by linarith) (by linarith)
  have htB_cont : Continuous tB :=
    continuous_swarmClampIcc.comp
      ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2)
  let Hbdy : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M) :=
    ⟨fun sw => if (0 : ℝ) ≤ sw.2.1 1 then H_top (sw.1, tB sw.2) else H_bot (sw.1, tB sw.2),
      Continuous.if_le
        (H_top.continuous.comp (continuous_fst.prodMk (htB_cont.comp continuous_snd)))
        (H_bot.continuous.comp (continuous_fst.prodMk (htB_cont.comp continuous_snd)))
        continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd))
        fun ⟨s, w⟩ hw => by
          have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq w.1
            rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp w.2] at h
            simpa [Real.norm_eq_abs, sq_abs] using h.symm
          rcases sq_eq_one_iff.mp (by nlinarith : w.1 0 ^ 2 = 1) with hp | hn
          · have ht0 : tB w = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by rw [htB_val, hp]; norm_num)
            rw [ht0, hleft s]
          · have ht1 : tB w = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by rw [htB_val, hn]; norm_num)
            rw [ht1, hright s]⟩
  let scaleIn : ClosedD2 → ClosedD2 := fun z =>
    ⟨if ‖z.1‖ ≤ 1 / 2 then (2 : ℝ) • z.1 else 0, by
      split_ifs with h
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      · exact mem_closedBall_self zero_le_one⟩
  let radOut : ClosedD2 → BoundaryS1 := fun z =>
    if h : (1 / 4 : ℝ) ≤ ‖z.1‖ then
      ⟨(‖z.1‖⁻¹ : ℝ) • z.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (by linarith)]⟩
    else ⟨WithLp.toLp 2 ![1, 0], by rw [mem_sphere_zero_iff_norm]; simp [EuclideanSpace.norm_eq]⟩
  let sOut : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun z => swarmClampIcc (2 * ‖z.1‖ - 1)
  let F : ClosedD2 → M := fun z =>
    if ‖z.1‖ ≤ 1 / 2 then D (scaleIn z) else Hbdy (sOut z, radOut z)
  have hF_in_cont : ContinuousOn (fun z : ClosedD2 => D (scaleIn z)) {z : ClosedD2 | ‖z.1‖ ≤ 1 / 2} := by
    let gIn : {z : ClosedD2 // ‖z.1‖ ≤ 1 / 2} → ClosedD2 := fun z =>
      ⟨(2 : ℝ) • z.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [z.2]⟩
    have hgIn : Continuous gIn :=
      ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)).subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((D.continuous.comp hgIn).congr fun z => by
        change D (gIn z) = D (scaleIn z.1); congr 1
        exact Subtype.ext (by
          change (2 : ℝ) • z.1.1 = if ‖z.1.1‖ ≤ 1 / 2 then (2 : ℝ) • z.1.1 else 0
          split_ifs; rfl; exfalso; exact ‹¬ ‖z.1.1‖ ≤ 1 / 2› z.2))
  have hF_out_cont : ContinuousOn (fun z : ClosedD2 => Hbdy (sOut z, radOut z)) {z : ClosedD2 | (1 / 2 : ℝ) ≤ ‖z.1‖} := by
    have hr_cont : ContinuousOn radOut {z : ClosedD2 | (1 / 2 : ℝ) ≤ ‖z.1‖} := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hne : ∀ z : {z : ClosedD2 // (1 / 2 : ℝ) ≤ ‖z.1‖}, ‖z.1.1‖ ≠ 0 := fun z => by
        have hz : (1 / 2 : ℝ) ≤ ‖z.1.1‖ := z.2; linarith
      let gOut : {z : ClosedD2 // (1 / 2 : ℝ) ≤ ‖z.1‖} → BoundaryS1 := fun z =>
        ⟨(‖z.1.1‖⁻¹ : ℝ) • z.1.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (hne z)]⟩
      have hgOut : Continuous gOut :=
        (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ hne).smul
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      exact hgOut.congr fun z => by
        have h14 : (1 / 4 : ℝ) ≤ ‖z.1.1‖ := by have hz : (1 / 2 : ℝ) ≤ ‖z.1.1‖ := z.2; linarith
        exact Subtype.ext (by change _ = (radOut z.1).1; dsimp only [radOut]; split_ifs; rfl)
    have hs_cont : Continuous sOut :=
      continuous_swarmClampIcc.comp ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)
    exact Hbdy.continuous.comp_continuousOn (hs_cont.continuousOn.prodMk hr_cont)
  have hmatch : ∀ z : ClosedD2, ‖z.1‖ = 1 / 2 → D (scaleIn z) = Hbdy (sOut z, radOut z) := fun z hz => by
    have hrad : (1 / 4 : ℝ) ≤ ‖z.1‖ := by linarith
    have hs0 : sOut z = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
      change (swarmClampIcc (2 * ‖z.1‖ - 1)).1 = 0
      rw [hz, hcl_self (by norm_num) (by norm_num)]; norm_num)
    have hsc : scaleIn z = boundaryS1ToD2 (radOut z) := Subtype.ext (by
      change (scaleIn z).1 = (radOut z).1
      have hle : ‖z.1‖ ≤ 1 / 2 := hz.le
      dsimp only [scaleIn, radOut]
      split_ifs
      change (2 : ℝ) • z.1 = (‖z.1‖⁻¹ : ℝ) • z.1; rw [hz]; norm_num)
    rw [hsc, hD_bdy (radOut z), hs0]
    change (if (0 : ℝ) ≤ (radOut z).1 1 then f _ else g _) =
      if (0 : ℝ) ≤ (radOut z).1 1 then H_top _ else H_bot _
    split_ifs
    · rw [htop_0]; congr 1; exact Subtype.ext (by simp [closedD2Seg, htB_val])
    · rw [hbot_0]; congr 1; exact Subtype.ext (by simp [closedD2Seg, htB_val])
  have hF_cont : Continuous F := by
    have hcl1 : IsClosed {z : ClosedD2 | ‖z.1‖ ≤ 1 / 2} := isClosed_le continuous_subtype_val.norm continuous_const
    have hcl2 : IsClosed {z : ClosedD2 | (1 / 2 : ℝ) ≤ ‖z.1‖} := isClosed_le continuous_const continuous_subtype_val.norm
    have hcov : {z : ClosedD2 | ‖z.1‖ ≤ 1 / 2} ∪ {z : ClosedD2 | (1 / 2 : ℝ) ≤ ‖z.1‖} = Set.univ := by
      ext z; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact hF_in_cont.congr fun z hz => by dsimp only [F]; split_ifs; rfl; exact absurd hz ‹_›
    · exact hF_out_cont.congr fun z hz => by
        dsimp only [F]; split_ifs with hle
        · exact hmatch z (le_antisymm hle hz)
        · rfl
  refine ⟨⟨F, hF_cont⟩, fun z => ?_, ?_⟩
  · have hzn : ‖(boundaryS1ToD2 z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by linarith
    have hs1 : sOut (boundaryS1ToD2 z) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
      change (swarmClampIcc (2 * ‖(boundaryS1ToD2 z : Euc 2)‖ - 1)).1 = 1
      rw [hzn, hcl_self (by norm_num) (by norm_num)]; norm_num)
    have hrz : radOut (boundaryS1ToD2 z) = z := Subtype.ext (by
      have h14 : (1 / 4 : ℝ) ≤ ‖(boundaryS1ToD2 z : Euc 2)‖ := by linarith
      change (radOut (boundaryS1ToD2 z)).1 = z.1
      dsimp only [radOut]; split_ifs
      change (‖(boundaryS1ToD2 z : Euc 2)‖⁻¹ : ℝ) • (boundaryS1ToD2 z : Euc 2) = z.1
      rw [hzn, inv_one, one_smul]; rfl)
    change F (boundaryS1ToD2 z) = _
    have hFz : F (boundaryS1ToD2 z) = Hbdy (sOut (boundaryS1ToD2 z), radOut (boundaryS1ToD2 z)) := by
      dsimp only [F]; split_ifs; rfl
    rw [hFz, hs1, hrz]
    change (if (0 : ℝ) ≤ z.1 1 then H_top _ else H_bot _) = if (0 : ℝ) ≤ z.1 1 then f' _ else g' _
    split_ifs
    · rw [htop_1]; congr 1; exact Subtype.ext (by simp [closedD2Seg, htB_val])
    · rw [hbot_1]; congr 1; exact Subtype.ext (by simp [closedD2Seg, htB_val])
  · rintro _ ⟨z, rfl⟩; change F z ∈ _; dsimp only [F]; split_ifs
    · exact Or.inl (Or.inl ⟨scaleIn z, rfl⟩)
    · dsimp only [Hbdy, ContinuousMap.coe_mk]; split_ifs
      · exact Or.inl (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩

/-- Linear homotopy in `ClosedD2` from `seg u₁ u₂` to `τ_a (seg u₁' u₂')` (`τ_a uᵢ' = uᵢ`),
with uniform displacement `≤ 2 * ‖a‖` from `seg u₁ u₂ t`! -/
def swarmV5FinalM2_shift_segHomotopy (f : C(ClosedD2, M))
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u₁ u₂ : ClosedD2) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
  let u₁' := (swarmV5FinalM2ShiftD2Equiv ha).symm u₁
  let u₂' := (swarmV5FinalM2ShiftD2Equiv ha).symm u₂
  let hD2 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ClosedD2 := fun st =>
    closedD2Seg
      (closedD2Seg u₁ u₂ st.2.1 st.2.2.1 st.2.2.2)
      (swarmV5FinalM2ShiftD2Equiv ha (closedD2Seg u₁' u₂' st.2.1 st.2.2.1 st.2.2.2))
      st.1.1 st.1.2.1 st.1.2.2
  ⟨fun st => f (hD2 st), f.continuous.comp (Continuous.subtype_mk (by
    have hs : Continuous (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => st.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => st.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hg1 : Continuous (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        (1 - st.2.1) • u₁.1 + st.2.1 • u₂.1) :=
      ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)
    have hg2 : Continuous (fun st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        swarmV5FinalM2Shift2D a ((1 - st.2.1) • u₁'.1 + st.2.1 • u₂'.1)) :=
      (swarmV5FinalM2Shift2D_contDiff a).continuous.comp
        (((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const))
    exact ((continuous_const.sub hs).smul hg1).add (hs.smul hg2)) _)⟩

lemma swarmV5FinalM2_shift_segHomotopy_spec (f : C(ClosedD2, M))
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) (u₁ u₂ : ClosedD2) :
    let u₁' := (swarmV5FinalM2ShiftD2Equiv ha).symm u₁
    let u₂' := (swarmV5FinalM2ShiftD2Equiv ha).symm u₂
    let H := swarmV5FinalM2_shift_segHomotopy f ha u₁ u₂
    (∀ t : Set.Icc (0 : ℝ) 1, H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg u₁ u₂ t.1 t.2.1 t.2.2)) ∧
    (∀ t : Set.Icc (0 : ℝ) 1, H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
      f (swarmV5FinalM2ShiftD2Equiv ha (closedD2Seg u₁' u₂' t.1 t.2.1 t.2.2))) ∧
    (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f u₁) ∧
    (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f u₂) ∧
    Set.range H ⊆ Set.range f ∧
    (∀ st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ∃ w : ClosedD2,
      H st = f w ∧ dist w (closedD2Seg u₁ u₂ st.2.1 st.2.2.1 st.2.2.2) ≤ 2 * ‖a‖) := by
  intro u₁' u₂' H
  have hu1 : swarmV5FinalM2ShiftD2Equiv ha u₁' = u₁ := Equiv.apply_symm_apply _ _
  have hu2 : swarmV5FinalM2ShiftD2Equiv ha u₂' = u₂ := Equiv.apply_symm_apply _ _
  refine ⟨fun t => congrArg f (Subtype.ext (by simp [closedD2Seg])),
    fun t => congrArg f (Subtype.ext (by simp [closedD2Seg]; rfl)),
    fun s => congrArg f (Subtype.ext (by
      simp only [closedD2Seg, sub_zero, one_smul, zero_smul, add_zero]
      have : swarmV5FinalM2Shift2D a u₁'.1 = u₁.1 := congrArg Subtype.val hu1
      change (1 - s.1) • u₁.1 + s.1 • swarmV5FinalM2Shift2D a u₁'.1 = u₁.1
      rw [this, ← add_smul]; simp)),
    fun s => congrArg f (Subtype.ext (by
      simp only [closedD2Seg, sub_self, zero_smul, one_smul, zero_add]
      have : swarmV5FinalM2Shift2D a u₂'.1 = u₂.1 := congrArg Subtype.val hu2
      change (1 - s.1) • u₂.1 + s.1 • swarmV5FinalM2Shift2D a u₂'.1 = u₂.1
      rw [this, ← add_smul]; simp)),
    by rintro _ ⟨st, rfl⟩; exact ⟨_, rfl⟩,
    fun ⟨s, t⟩ => ⟨_, rfl, ?_⟩⟩
  set p := closedD2Seg u₁ u₂ t.1 t.2.1 t.2.2
  set p' := closedD2Seg u₁' u₂' t.1 t.2.1 t.2.2
  set q := swarmV5FinalM2ShiftD2Equiv ha p'
  have hsub : ((closedD2Seg p q s.1 s.2.1 s.2.2 : ClosedD2) : Euc 2) - p.1 = s.1 • (q.1 - p.1) := by
    change (1 - s.1) • p.1 + s.1 • q.1 - p.1 = s.1 • (q.1 - p.1)
    rw [sub_smul, one_smul, smul_sub]; abel
  have hp'p : ‖p'.1 - p.1‖ ≤ ‖a‖ := by
    have heq : p'.1 - p.1 = (1 - t.1) • (u₁'.1 - u₁.1) + t.1 • (u₂'.1 - u₂.1) := by
      change (1 - t.1) • u₁'.1 + t.1 • u₂'.1 - ((1 - t.1) • u₁.1 + t.1 • u₂.1) = _
      rw [smul_sub, smul_sub]; abel
    rw [heq]
    calc ‖(1 - t.1) • (u₁'.1 - u₁.1) + t.1 • (u₂'.1 - u₂.1)‖
        ≤ ‖(1 - t.1) • (u₁'.1 - u₁.1)‖ + ‖t.1 • (u₂'.1 - u₂.1)‖ := norm_add_le _ _
      _ = (1 - t.1) * ‖u₁'.1 - u₁.1‖ + t.1 * ‖u₂'.1 - u₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
      _ ≤ (1 - t.1) * ‖a‖ + t.1 * ‖a‖ := add_le_add
          (mul_le_mul_of_nonneg_left (swarmV5FinalM2ShiftD2Equiv_symm_norm_sub_le ha u₁) (by linarith [t.2.2]))
          (mul_le_mul_of_nonneg_left (swarmV5FinalM2ShiftD2Equiv_symm_norm_sub_le ha u₂) t.2.1)
      _ = ‖a‖ := by ring
  have hqp : ‖q.1 - p.1‖ ≤ 2 * ‖a‖ := by
    have htri : ‖q.1 - p.1‖ ≤ ‖q.1 - p'.1‖ + ‖p'.1 - p.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (q.1 - p'.1) (p'.1 - p.1)
    have hqp' : ‖q.1 - p'.1‖ ≤ ‖a‖ := swarmV5FinalM2Shift2D_norm_sub_le a p'.1
    linarith
  change dist ((closedD2Seg p q s.1 s.2.1 s.2.2 : ClosedD2) : Euc 2) p.1 ≤ 2 * ‖a‖
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg s.2.1]
  nlinarith [s.2.1, s.2.2, norm_nonneg (q.1 - p.1)]

end CollarHomotopyAndControlDiam

#print axioms swarmV5FinalM2ReparamDisc_bij
#print axioms swarmV5FinalM2ReparamDisc_sign_left
#print axioms swarmV5FinalM2_hasControlDiameter_thickening_in_compact
#print axioms swarmV5FinalM2_glue_whitneySegLoop_collar

end Poincare4DModern.Core
