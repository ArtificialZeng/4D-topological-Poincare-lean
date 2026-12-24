import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeModel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — `S²` Diffeomorphisms, Framing Bijectivity, Algebraic Duality, and Immersed Self-Intersection Cancellation

Builds on `BKKPR20_Step3_SmoothDoubleTubeModel5D` to provide:
1. **Part 1 — Universal 3×3 Orientation Criterion & Concrete `SmoothS2Diffeo` Instances**:
   - `det_mat3Cols_sphereLocalParam4D_pos`: proves `det [q, ∂₀q, ∂₁q] = 4 / (1 + ‖u‖²)² > 0` for both
     `sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented`.
   - `smoothS2Diffeo_of_isotopy`: any smooth 1-parameter family of invertible `S²` maps from `id`
     automatically yields a `SmoothS2Diffeo`.
   - Concrete instances: `mobiusBoostYDiffeo`, `mobiusBoostZDiffeo`, `sphereLatStretchDiffeo`,
     `exists_so3ToSouthPoleDiffeo`, plus local orientation-preserving diffeos for `doubleCapNorth`,
     `doubleBeltMid`, and `doubleCapSouth`.
2. **Part 2 — `SmoothDoubleTubeNeckData.bijective_fderiv` & `smoothDoubleTube_algebraic_duality_4d`**.
3. **Part 3 — `smoothDoubleTube_immersed_self_intersection_zero_4d`**:
   - Proves exact zero algebraic self-intersection for double-tubed Clifford duals built from ANY
     **FINITE SELF-TRANSVERSE IMMERSED** partner sphere `G`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Master 3×3 Orientation Criterion & Concrete `SmoothS2Diffeo` Instances -/

section Part1OrientationCriterion

/-- Explicit stereographic inverse adapted to a target hemisphere `w₁ : SphereS2`. -/
def sphereStereoInvFor (w₁ : SphereS2) (x : Euc 3) : Euc 2 :=
  if 0 ≤ w₁.1 2 then
    WithLp.toLp 2 ![x 0 / (1 + x 2), x 1 / (1 + x 2)]
  else
    WithLp.toLp 2 ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]

lemma sphereStereoInvFor_self (w₁ : SphereS2) :
    sphereStereoInvFor w₁ w₁.1 = sphereLocalCoord4D w₁ := rfl

lemma contDiffAt_sphereStereoInvFor (w₁ : SphereS2) :
    ContDiffAt ℝ ∞ (sphereStereoInvFor w₁) w₁.1 := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w₁.1 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  unfold sphereStereoInvFor
  split_ifs with h
  · have hd_ne : 1 + w₁.1 2 ≠ 0 := by linarith
    have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 + x 2), x 1 / (1 + x 2)]) w₁.1 :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (hc 0).div (contDiffAt_const.add (hc 2)) hd_ne
        | 1 => (hc 1).div (contDiffAt_const.add (hc 2)) hd_ne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w₁.1 hpi
  · push Not at h
    have hd_ne : 1 - w₁.1 2 ≠ 0 := by linarith
    have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]) w₁.1 :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (hc 0).div (contDiffAt_const.sub (hc 2)) hd_ne
        | 1 => ((hc 1).div (contDiffAt_const.sub (hc 2)) hd_ne).neg
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w₁.1 hpi

lemma sphereLocalParam4D_sphereStereoInvFor {w₁ : SphereS2} {x : Euc 3} (hx : x ∈ SphereS2)
    (hdom : (0 ≤ w₁.1 2 ∧ -1 < x 2) ∨ (w₁.1 2 < 0 ∧ x 2 < 1)) :
    sphereLocalParam4D w₁ (sphereStereoInvFor w₁ x) = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 - x 2 ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hx)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  rcases hdom with ⟨hge, hgt⟩ | ⟨hlt, hlt1⟩
  · have hd : 0 < 1 + x 2 := by linarith
    unfold sphereLocalParam4D sphereStereoInvFor
    rw [ite_eq_left hge, ite_eq_left hge]
    set u : Euc 2 := WithLp.toLp 2 ![x 0 / (1 + x 2), x 1 / (1 + x 2)]
    have hden : stereoDenom u = 2 / (1 + x 2) := by
      unfold stereoDenom; simp only [u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd.ne']; nlinarith
    refine PiLp.ext fun i => match i with
      | 0 => by change 2 * u 0 / stereoDenom u = x 0; rw [hden]; simp [u]; field_simp [hd.ne']
      | 1 => by change 2 * u 1 / stereoDenom u = x 1; rw [hden]; simp [u]; field_simp [hd.ne']
      | 2 => by change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = x 2; rw [hden]; simp [u]; field_simp [hd.ne']; nlinarith
  · have hnot : ¬ (0 ≤ w₁.1 2) := not_le.mpr hlt
    have hd : 0 < 1 - x 2 := by linarith
    unfold sphereLocalParam4D sphereStereoInvFor
    rw [ite_eq_right hnot, ite_eq_right hnot]
    set u : Euc 2 := WithLp.toLp 2 ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]
    set u' : Euc 2 := WithLp.toLp 2 ![u 0, -u 1]
    have hu' : u' = WithLp.toLp 2 ![x 0 / (1 - x 2), x 1 / (1 - x 2)] :=
      PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp [u', u]
    have hden : stereoDenom u' = 2 / (1 - x 2) := by
      rw [hu']; unfold stereoDenom; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd.ne']; nlinarith
    refine PiLp.ext fun i => match i with
      | 0 => by
        change 2 * u' 0 / stereoDenom u' = x 0; rw [hden, hu']; simp; field_simp [hd.ne']
      | 1 => by
        change 2 * u' 1 / stereoDenom u' = x 1; rw [hden, hu']; simp; field_simp [hd.ne']
      | 2 => by
        change (u' 0 ^ 2 + u' 1 ^ 2 - 1) / stereoDenom u' = x 2
        rw [hden, hu']; simp; field_simp [hd.ne']; nlinarith

/-- 3×3 matrix with columns `[v₀, v₁, v₂]` in `Euc 3`. -/
def mat3Cols (v₀ v₁ v₂ : Euc 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match j with | 0 => v₀ i | 1 => v₁ i | 2 => v₂ i

private def euc3CoordCLM (i : Fin 3) : Euc 3 →L[ℝ] ℝ :=
  { toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i }

@[simp] private lemma euc3CoordCLM_apply (i : Fin 3) (x : Euc 3) :
    euc3CoordCLM i x = x i := rfl

/-- Exact `det [q(u), ∂₀q(u), ∂₁q(u)] = 4 / (stereoDenom u)² > 0` for `sphereS2HemispherePlus`! -/
lemma det_mat3Cols_sphereS2HemispherePlus (u : Euc 2) :
    let q := sphereS2HemispherePlus
    let df := fderiv ℝ q u
    (mat3Cols (q u) (df (EuclideanSpace.single 0 1)) (df (EuclideanSpace.single 1 1))).det =
      4 / stereoDenom u ^ 2 := by
  intro q df
  have hd_pos : 0 < stereoDenom u := stereoDenom_pos u
  have hd_ne : stereoDenom u ≠ 0 := hd_pos.ne'
  have hq_diff : DifferentiableAt ℝ q u := (contDiff_sphereS2HemispherePlus.differentiable (by simp) u)
  have hdir : ∀ (i : Fin 3) (v : Euc 2) (d : ℝ),
      HasDerivAt (fun t : ℝ => q (u + t • v) i) d 0 → df v i = d := fun i v d hd => by
    let hline := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hpt : u + id (0 : ℝ) • v = u := by simp
    have hcomp : HasFDerivAt (fun x : Euc 2 => q x i) ((euc3CoordCLM i).comp df) (u + id (0 : ℝ) • v) := by
      rw [hpt]; exact (euc3CoordCLM i).hasFDerivAt.comp u hq_diff.hasFDerivAt
    have hc := hcomp.comp_hasDerivAt (0 : ℝ) hline
    have h1 : HasDerivAt (fun t : ℝ => q (u + t • v) i) (df v i) (0 : ℝ) := by
      simpa [Function.comp_def, euc3CoordCLM_apply] using hc
    exact h1.unique hd
  let e0 : Euc 2 := EuclideanSpace.single 0 1
  let e1 : Euc 2 := EuclideanSpace.single 1 1
  have he0_0 : ∀ t : ℝ, (u + t • e0) 0 = u 0 + t := fun t => by simp [e0, EuclideanSpace.single]
  have he0_1 : ∀ t : ℝ, (u + t • e0) 1 = u 1 := fun t => by simp [e0, EuclideanSpace.single]
  have he1_0 : ∀ t : ℝ, (u + t • e1) 0 = u 0 := fun t => by simp [e1, EuclideanSpace.single]
  have he1_1 : ∀ t : ℝ, (u + t • e1) 1 = u 1 + t := fun t => by simp [e1, EuclideanSpace.single]
  have hd_t0 : HasDerivAt (fun t : ℝ => stereoDenom (u + t • e0)) (2 * u 0) 0 := by
    have heq : (fun t : ℝ => stereoDenom (u + t • e0)) = fun t => 1 + (u 0 + t) ^ 2 + u 1 ^ 2 := by
      funext t; simp [stereoDenom, he0_0, he0_1]
    rw [heq]
    have hsq : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2) (2 * u 0) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).pow 2 using 1
      · funext t; rfl
      · simp
    exact (hsq.const_add (1 : ℝ)).add_const (u 1 ^ 2)
  have hd_t1 : HasDerivAt (fun t : ℝ => stereoDenom (u + t • e1)) (2 * u 1) 0 := by
    have heq : (fun t : ℝ => stereoDenom (u + t • e1)) = fun t => 1 + u 0 ^ 2 + (u 1 + t) ^ 2 := by
      funext t; simp [stereoDenom, he1_0, he1_1]
    rw [heq]
    have hsq : HasDerivAt (fun t : ℝ => (u 1 + t) ^ 2) (2 * u 1) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow 2 using 1
      · funext t; rfl
      · simp
    exact hsq.const_add (1 + u 0 ^ 2)
  have hden0 : stereoDenom (u + (0 : ℝ) • e0) = stereoDenom u := by simp
  have hden1 : stereoDenom (u + (0 : ℝ) • e1) = stereoDenom u := by simp
  have h00 : df (EuclideanSpace.single 0 1) 0 = (2 * stereoDenom u - 4 * u 0 ^ 2) / stereoDenom u ^ 2 := by
    refine hdir 0 e0 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 2 * (u + t • e0) 0) 2 0 := by
      have heq : (fun t : ℝ => 2 * (u + t • e0) 0) = fun t => 2 * (u 0 + t) := by funext t; rw [he0_0]
      rw [heq]
      convert ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).const_mul (2 : ℝ) using 1
      · funext t; rfl
      · norm_num
    have hq0 := hnum.div hd_t0 (by rwa [hden0])
    convert hq0 using 1
    · funext t; rfl
    · rw [hden0, he0_0, add_zero]; ring
  have h10 : df (EuclideanSpace.single 0 1) 1 = (-4 * u 0 * u 1) / stereoDenom u ^ 2 := by
    refine hdir 1 e0 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 2 * (u + t • e0) 1) 0 0 := by
      have heq : (fun t : ℝ => 2 * (u + t • e0) 1) = fun _ => 2 * u 1 := by funext t; rw [he0_1]
      rw [heq]; exact hasDerivAt_const 0 (2 * u 1)
    have hq1 := hnum.div hd_t0 (by rwa [hden0])
    convert hq1 using 1
    · funext t; rfl
    · rw [hden0, he0_1]; ring
  have h20 : df (EuclideanSpace.single 0 1) 2 = (-4 * u 0) / stereoDenom u ^ 2 := by
    refine hdir 2 e0 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 1 - (u + t • e0) 0 ^ 2 - (u + t • e0) 1 ^ 2) (-(2 * u 0)) 0 := by
      have heq : (fun t : ℝ => 1 - (u + t • e0) 0 ^ 2 - (u + t • e0) 1 ^ 2) =
          fun t => 1 - (u 0 + t) ^ 2 - u 1 ^ 2 := by funext t; rw [he0_0, he0_1]
      rw [heq]
      have hsq : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2) (2 * u 0) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).const_add (u 0)).pow 2 using 1
        · funext t; rfl
        · simp
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq).sub_const (u 1 ^ 2) using 1
      ring
    have hq2 := hnum.div hd_t0 (by rwa [hden0])
    convert hq2 using 1
    · funext t; rfl
    · rw [hden0, he0_0, he0_1, add_zero]; unfold stereoDenom; ring
  have h01 : df (EuclideanSpace.single 1 1) 0 = (-4 * u 0 * u 1) / stereoDenom u ^ 2 := by
    refine hdir 0 e1 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 2 * (u + t • e1) 0) 0 0 := by
      have heq : (fun t : ℝ => 2 * (u + t • e1) 0) = fun _ => 2 * u 0 := by funext t; rw [he1_0]
      rw [heq]; exact hasDerivAt_const 0 (2 * u 0)
    have hq0 := hnum.div hd_t1 (by rwa [hden1])
    convert hq0 using 1
    · funext t; rfl
    · rw [hden1, he1_0]; ring
  have h11 : df (EuclideanSpace.single 1 1) 1 = (2 * stereoDenom u - 4 * u 1 ^ 2) / stereoDenom u ^ 2 := by
    refine hdir 1 e1 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 2 * (u + t • e1) 1) 2 0 := by
      have heq : (fun t : ℝ => 2 * (u + t • e1) 1) = fun t => 2 * (u 1 + t) := by funext t; rw [he1_1]
      rw [heq]
      convert ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).const_mul (2 : ℝ) using 1
      · funext t; rfl
      · norm_num
    have hq1 := hnum.div hd_t1 (by rwa [hden1])
    convert hq1 using 1
    · funext t; rfl
    · rw [hden1, he1_1, add_zero]; ring
  have h21 : df (EuclideanSpace.single 1 1) 2 = (-4 * u 1) / stereoDenom u ^ 2 := by
    refine hdir 2 e1 _ ?_
    have hnum : HasDerivAt (fun t : ℝ => 1 - (u + t • e1) 0 ^ 2 - (u + t • e1) 1 ^ 2) (-(2 * u 1)) 0 := by
      have heq : (fun t : ℝ => 1 - (u + t • e1) 0 ^ 2 - (u + t • e1) 1 ^ 2) =
          fun t => 1 - u 0 ^ 2 - (u 1 + t) ^ 2 := by funext t; rw [he1_0, he1_1]
      rw [heq]
      have hsq : HasDerivAt (fun t : ℝ => (u 1 + t) ^ 2) (2 * u 1) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).const_add (u 1)).pow 2 using 1
        · funext t; rfl
        · simp
      convert (hasDerivAt_const (0 : ℝ) (1 - u 0 ^ 2)).sub hsq using 1
      ring
    have hq2 := hnum.div hd_t1 (by rwa [hden1])
    convert hq2 using 1
    · funext t; rfl
    · rw [hden1, he1_0, he1_1, add_zero]; unfold stereoDenom; ring
  rw [Matrix.det_fin_three]
  simp only [mat3Cols, Matrix.of_apply, h00, h10, h20, h01, h11, h21,
    q, sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  unfold stereoDenom at hd_ne ⊢
  field_simp [hd_ne]; ring

/-- `sphereS2HemisphereMinusOriented u = diag(1, -1, -1) (sphereS2HemispherePlus u)`, so it ALSO has
`det [q(u), ∂₀q(u), ∂₁q(u)] = 4 / (stereoDenom u)² > 0`! -/
lemma det_mat3Cols_sphereLocalParam4D_pos (w : SphereS2) (u : Euc 2) :
    let q := sphereLocalParam4D w
    let df := fderiv ℝ q u
    0 < (mat3Cols (q u) (df (EuclideanSpace.single 0 1)) (df (EuclideanSpace.single 1 1))).det := by
  intro q df
  have hd_pos : 0 < stereoDenom u := stereoDenom_pos u
  by_cases h : 0 ≤ w.1 2
  · have hq : q = sphereS2HemispherePlus := by funext x; unfold q sphereLocalParam4D; exact ite_eq_left h
    have hdf : df = fderiv ℝ sphereS2HemispherePlus u := by dsimp only [df]; rw [hq]
    rw [hq, hdf, det_mat3Cols_sphereS2HemispherePlus]; positivity
  · let Rx : Euc 3 ≃L[ℝ] Euc 3 :=
      ({ toFun := fun x => WithLp.toLp 2 ![x 0, -x 1, -x 2]
         invFun := fun x => WithLp.toLp 2 ![x 0, -x 1, -x 2]
         left_inv := fun x => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp | 2 => by simp
         right_inv := fun x => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp | 2 => by simp
         map_add' := fun a b => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp; ring | 2 => by simp; ring
         map_smul' := fun c a => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp | 2 => by simp } :
        Euc 3 ≃ₗ[ℝ] Euc 3).toContinuousLinearEquiv
    have hq_eq : q = Rx ∘ sphereS2HemispherePlus := by
      funext x; unfold q sphereLocalParam4D; rw [ite_eq_right h]
      unfold sphereS2HemisphereMinusOriented sphereS2HemisphereMinus sphereS2HemispherePlus
      have hden : stereoDenom (WithLp.toLp 2 ![x 0, -x 1]) = stereoDenom x := by
        unfold stereoDenom; simp
      refine PiLp.ext fun i => match i with
        | 0 => by simp [Rx, hden]
        | 1 => by simp [Rx, hden]; ring
        | 2 => by simp [Rx, hden]; ring
    have hfd_eq : df = Rx.toContinuousLinearMap.comp (fderiv ℝ sphereS2HemispherePlus u) := by
      dsimp only [df]; rw [hq_eq]
      exact (Rx.toContinuousLinearMap.hasFDerivAt.comp u
        (contDiff_sphereS2HemispherePlus.differentiable (by simp) u).hasFDerivAt).fderiv
    let Rmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
    have hmat_eq : mat3Cols (q u) (df (EuclideanSpace.single 0 1)) (df (EuclideanSpace.single 1 1)) =
        Rmat * mat3Cols (sphereS2HemispherePlus u)
          (fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 0 1))
          (fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 1 1)) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hq_eq, hfd_eq]
      fin_cases i <;> fin_cases j <;> simp [mat3Cols, Rmat, Rx, Matrix.diagonal]
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three,
      det_mat3Cols_sphereS2HemispherePlus]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have h1 : (1 : ℝ) * -1 * -1 = 1 := by norm_num
    rw [h1, one_mul]; positivity

/-- **Exact Orientation Equivalence (`local_pos_diffeo_of_det3_pos`)**:
If `F : Euc 3 → Euc 3` is `ContDiffAt ℝ ∞` at `w₀ ∈ S²`, maps a neighborhood of `w₀` in `S²` into `S²`,
and satisfies `0 < det [F(w₀), D(F ∘ p)(u₀)(e₀), D(F ∘ p)(u₀)(e₁)]`, then the explicit stereographic
conjugate `τ := sphereStereoInvFor w₁ ∘ F ∘ sphereLocalParam4D w₀` has `0 < det Dτ(u₀)`! -/
theorem local_pos_diffeo_of_det3_pos
    {F : Euc 3 → Euc 3} {w₀ : SphereS2}
    (hF_cd : ContDiffAt ℝ ∞ F w₀.1)
    (hF_mem : ∀ᶠ w : Euc 3 in 𝓝 w₀.1, w ∈ SphereS2 → F w ∈ SphereS2)
    (hF_w0 : F w₀.1 ∈ SphereS2)
    (hdet_pos : 0 < (mat3Cols (F w₀.1)
      (fderiv ℝ (F ∘ sphereLocalParam4D w₀) (sphereLocalCoord4D w₀) (EuclideanSpace.single 0 1))
      (fderiv ℝ (F ∘ sphereLocalParam4D w₀) (sphereLocalCoord4D w₀) (EuclideanSpace.single 1 1))).det) :
    let w₁ : SphereS2 := ⟨F w₀.1, hF_w0⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), F (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  intro w₁
  let u₀ := sphereLocalCoord4D w₀
  let u₁ := sphereLocalCoord4D w₁
  let p := sphereLocalParam4D w₀
  let q := sphereLocalParam4D w₁
  let τ : Euc 2 → Euc 2 := fun u => sphereStereoInvFor w₁ (F (p u))
  have hp_u0 : p u₀ = w₀.1 := sphereLocalParam4D_apply_coord w₀
  have hτ_u0 : τ u₀ = u₁ := by change sphereStereoInvFor w₁ (F (p u₀)) = u₁; rw [hp_u0]; rfl
  have hp_cd : ContDiffAt ℝ ∞ p u₀ := (contDiff_sphereLocalParam4D' w₀).contDiffAt
  have hFp_cd : ContDiffAt ℝ ∞ (F ∘ p) u₀ := (hp_u0.symm ▸ hF_cd).comp u₀ hp_cd
  have hτ_cd : ContDiffAt ℝ ∞ τ u₀ :=
    ContDiffAt.comp (g := sphereStereoInvFor w₁) u₀
      (show ContDiffAt ℝ ∞ (sphereStereoInvFor w₁) (F (p u₀)) by rw [hp_u0]; exact contDiffAt_sphereStereoInvFor w₁)
      hFp_cd
  have hτ_ev : ∀ᶠ u in 𝓝 u₀, F (p u) = q (τ u) := by
    have h1 : ∀ᶠ u in 𝓝 u₀, F (p u) ∈ SphereS2 :=
      (hp_cd.continuousAt.eventually (hp_u0.symm ▸ hF_mem)).mono fun u hu => hu (sphereLocalParam4D_mem_sphere w₀ u)
    have h2 : ∀ᶠ u in 𝓝 u₀, (0 ≤ w₁.1 2 ∧ -1 < (F (p u)) 2) ∨ (w₁.1 2 < 0 ∧ (F (p u)) 2 < 1) := by
      have hz_c : ContinuousAt (fun u : Euc 2 => (F (p u)) 2) u₀ :=
        (PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp hFp_cd.continuousAt
      by_cases hge : 0 ≤ w₁.1 2
      · have hgt : -1 < (F (p u₀)) 2 := by rw [hp_u0]; change -1 < w₁.1 2; linarith
        exact (hz_c.eventually (Ioi_mem_nhds hgt)).mono fun u hu => Or.inl ⟨hge, hu⟩
      · push Not at hge
        have hlt : (F (p u₀)) 2 < 1 := by rw [hp_u0]; change w₁.1 2 < 1; linarith
        exact (hz_c.eventually (Iio_mem_nhds hlt)).mono fun u hu => Or.inr ⟨hge, hu⟩
    filter_upwards [h1, h2] with u hu1 hu2
    exact (sphereLocalParam4D_sphereStereoInvFor hu1 hu2).symm
  have hfd_eq : fderiv ℝ (F ∘ p) u₀ = (fderiv ℝ q u₁).comp (fderiv ℝ τ u₀) := by
    have hev : (F ∘ p) =ᶠ[𝓝 u₀] (q ∘ τ) := hτ_ev
    rw [hev.fderiv_eq]
    have hq_d : DifferentiableAt ℝ q (τ u₀) := (contDiff_sphereLocalParam4D' w₁).differentiable (by simp) _
    rw [fderiv_comp u₀ hq_d (hτ_cd.differentiableAt (by simp)), hτ_u0]
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Mτ : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix B2 B2 (fderiv ℝ τ u₀).toLinearMap
  let M3τ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), 0, 0], ![0, Mτ 0 0, Mτ 0 1], ![0, Mτ 1 0, Mτ 1 1]]
  have hmat_mul : mat3Cols (F w₀.1) (fderiv ℝ (F ∘ p) u₀ (EuclideanSpace.single 0 1))
      (fderiv ℝ (F ∘ p) u₀ (EuclideanSpace.single 1 1)) =
      mat3Cols (q u₁) (fderiv ℝ q u₁ (EuclideanSpace.single 0 1))
        (fderiv ℝ q u₁ (EuclideanSpace.single 1 1)) * M3τ := by
    have hq_u1 : q u₁ = F w₀.1 := sphereLocalParam4D_apply_coord w₁
    have hdecomp : ∀ (v : Euc 2),
        v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := fun v =>
      PiLp.ext fun k => match k with
        | 0 => by simp [EuclideanSpace.single]
        | 1 => by simp [EuclideanSpace.single]
    have hMτ_apply : ∀ (i j : Fin 2), Mτ i j = (fderiv ℝ τ u₀ (EuclideanSpace.single j 1)) i := fun i j => by
      simp [Mτ, B2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    match j with
    | 0 => simp [mat3Cols, M3τ, hq_u1]
    | 1 =>
      simp only [mat3Cols, M3τ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [hdecomp (fderiv ℝ τ u₀ (EuclideanSpace.single 0 1))]
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, hMτ_apply 0 0, hMτ_apply 1 0]; ring
    | 2 =>
      simp only [mat3Cols, M3τ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [hdecomp (fderiv ℝ τ u₀ (EuclideanSpace.single 1 1))]
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, hMτ_apply 0 1, hMτ_apply 1 1]; ring
  have hdet_M3τ : M3τ.det = LinearMap.det (fderiv ℝ τ u₀).toLinearMap := by
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_three, Matrix.det_fin_two]
    simp [M3τ, Mτ]
  have hdet_q : 0 < (mat3Cols (q u₁) (fderiv ℝ q u₁ (EuclideanSpace.single 0 1))
      (fderiv ℝ q u₁ (EuclideanSpace.single 1 1))).det := det_mat3Cols_sphereLocalParam4D_pos w₁ u₁
  have hdet_prod : 0 < (mat3Cols (q u₁) (fderiv ℝ q u₁ (EuclideanSpace.single 0 1))
      (fderiv ℝ q u₁ (EuclideanSpace.single 1 1))).det * LinearMap.det (fderiv ℝ τ u₀).toLinearMap := by
    rw [← hdet_M3τ, ← Matrix.det_mul, ← hmat_mul]; exact hdet_pos
  have hτ_det : 0 < LinearMap.det (fderiv ℝ τ u₀).toLinearMap := by nlinarith
  exact ⟨τ, hτ_u0, hτ_cd, hτ_det, hτ_ev⟩

/-- **Master Isotopy Builder for `SmoothS2Diffeo` (`smoothS2Diffeo_of_isotopy`)**:
Any smooth 1-parameter family `H : ℝ × Euc 3 → Euc 3` with `H (0, w) = w`, `H (t, ·)` mapping `S²`
into `S²` with smooth inverse `Hinv t` on `S²`, yields a `SmoothS2Diffeo` at `t = 1` automatically! -/
theorem smoothS2Diffeo_of_isotopy
    (H Hinv : ℝ × Euc 3 → Euc 3)
    (hH_0 : ∀ w : SphereS2, H (0, w.1) = w.1)
    (hH_mem : ∀ (t : ℝ) (w : SphereS2), H (t, w.1) ∈ SphereS2)
    (hHinv_mem : ∀ (t : ℝ) (w : SphereS2), Hinv (t, w.1) ∈ SphereS2)
    (hleft : ∀ (t : ℝ) (w : SphereS2), Hinv (t, H (t, w.1)) = w.1)
    (hright : ∀ (t : ℝ) (w : SphereS2), H (t, Hinv (t, w.1)) = w.1)
    (hH_cd : ∀ (t : ℝ) (w : SphereS2), ContDiffAt ℝ ∞ H (t, w.1))
    (hHinv_cd : ∀ (t : ℝ) (w : SphereS2), ContDiffAt ℝ ∞ Hinv (t, w.1)) :
    ∃ Φ : SmoothS2Diffeo, (∀ w, Φ.toFun w = H (1, w)) ∧ (∀ w, Φ.invFun w = Hinv (1, w)) := by
  refine ⟨{
    toFun := fun w => H (1, w)
    invFun := fun w => Hinv (1, w)
    mem_sphere := hH_mem 1
    inv_mem_sphere := hHinv_mem 1
    left_inv := hleft 1
    right_inv := hright 1
    contDiffAt_toFun := fun w => ContDiffAt.comp (g := H) w.1 (hH_cd 1 w) (contDiffAt_const.prodMk contDiffAt_id)
    contDiffAt_invFun := fun w => ContDiffAt.comp (g := Hinv) w.1 (hHinv_cd 1 w) (contDiffAt_const.prodMk contDiffAt_id)
    local_pos_diffeo := fun w₀ => by
      let u₀ := sphereLocalCoord4D w₀
      let p := sphereLocalParam4D w₀
      have hp_u0 : p u₀ = w₀.1 := sphereLocalParam4D_apply_coord w₀
      have hH_cd1 : ContDiffAt ℝ ∞ (fun w => H (1, w)) w₀.1 :=
        ContDiffAt.comp (g := H) w₀.1 (hH_cd 1 w₀) (contDiffAt_const.prodMk contDiffAt_id)
      refine local_pos_diffeo_of_det3_pos hH_cd1
        (Filter.Eventually.of_forall fun w hw => hH_mem 1 ⟨w, hw⟩) (hH_mem 1 w₀) ?_
      let G : ℝ × Euc 2 → Euc 3 := fun q => H (q.1, p q.2)
      have hG_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ G (t, u₀) := fun t =>
        (by rw [hp_u0]; exact hH_cd t w₀ : ContDiffAt ℝ ∞ H (t, p u₀)).comp (t, u₀)
          (contDiffAt_fst.prodMk ((contDiff_sphereLocalParam4D' w₀).contDiffAt.comp (t, u₀) contDiffAt_snd))
      let dFun : ℝ → ℝ := fun t =>
        (mat3Cols (H (t, w₀.1))
          (fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 0 1))
          (fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 1 1))).det
      have hd_eq_G : ∀ t : ℝ, ∀ v : Euc 2,
          fderiv ℝ (fun u => H (t, p u)) u₀ v = fderiv ℝ G (t, u₀) (0, v) := fun t v => by
        have hcomp : (fun u => H (t, p u)) = G ∘ fun u => (t, u) := rfl
        rw [hcomp]
        have h1 : HasFDerivAt (fun u : Euc 2 => (t, u)) (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) u₀ :=
          (hasFDerivAt_const t u₀).prodMk (hasFDerivAt_id u₀)
        have h2 := ((hG_cd t).differentiableAt (by simp)).hasFDerivAt.comp u₀ h1
        rw [h2.fderiv]; rfl
      have hd_cont : Continuous dFun := by
        have hG_c1 : ∀ t : ℝ, ContinuousAt (fun s : ℝ => fderiv ℝ G (s, u₀)) t := fun t =>
          ContinuousAt.comp (g := fderiv ℝ G) (f := fun s : ℝ => (s, u₀))
            ((hG_cd t).continuousAt_fderiv (by simp))
            (continuous_id.prodMk continuous_const).continuousAt
        have hcol0 : Continuous (fun t : ℝ => H (t, w₀.1)) :=
          continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := H) (f := fun s : ℝ => (s, w₀.1))
              (hH_cd t w₀).continuousAt (continuous_id.prodMk continuous_const).continuousAt
        have hcol1 : Continuous (fun t : ℝ => fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 0 1)) := by
          simp_rw [hd_eq_G]
          exact continuous_iff_continuousAt.mpr fun t =>
            (ContinuousLinearMap.apply ℝ (Euc 3) ((0 : ℝ), EuclideanSpace.single 0 1)).continuous.continuousAt.comp (hG_c1 t)
        have hcol2 : Continuous (fun t : ℝ => fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 1 1)) := by
          simp_rw [hd_eq_G]
          exact continuous_iff_continuousAt.mpr fun t =>
            (ContinuousLinearMap.apply ℝ (Euc 3) ((0 : ℝ), EuclideanSpace.single 1 1)).continuous.continuousAt.comp (hG_c1 t)
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        fin_cases j
        · exact (PiLp.continuous_apply 2 _ i).comp hcol0
        · exact (PiLp.continuous_apply 2 _ i).comp hcol1
        · exact (PiLp.continuous_apply 2 _ i).comp hcol2
      have hd_ne : ∀ t : ℝ, dFun t ≠ 0 := fun t h0 => by
        let M := mat3Cols (H (t, w₀.1))
          (fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 0 1))
          (fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 1 1))
        obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hcomb : c 0 • H (t, w₀.1) +
            c 1 • fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 0 1) +
            c 2 • fderiv ℝ (fun u => H (t, p u)) u₀ (EuclideanSpace.single 1 1) = 0 := by
          ext i
          have hi := congrFun hMc i
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
          simp only [mat3Cols, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply, Pi.zero_apply] at hi ⊢
          linarith
        have hft : DifferentiableAt ℝ (fun u => H (t, p u)) u₀ :=
          ((hG_cd t).differentiableAt (by simp)).comp u₀ ((differentiableAt_const t).prodMk differentiableAt_id)
        have horth : ∀ w : Euc 2, ⟪H (t, w₀.1), fderiv ℝ (fun u => H (t, p u)) u₀ w⟫ = 0 := fun w => by
          let hline := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
          have hpt : u₀ + id (0 : ℝ) • w = u₀ := by simp
          have hgi : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => H (t, p (u₀ + s • w)) i)
              (fderiv ℝ (fun u => H (t, p u)) u₀ w i) (0 : ℝ) := fun i => by
            have hcomp : HasFDerivAt (fun u : Euc 2 => H (t, p u) i)
                ((euc3CoordCLM i).comp (fderiv ℝ (fun u => H (t, p u)) u₀)) (u₀ + id (0 : ℝ) • w) := by
              rw [hpt]; exact (euc3CoordCLM i).hasFDerivAt.comp u₀ hft.hasFDerivAt
            simpa [Function.comp_def, euc3CoordCLM_apply] using
              hcomp.comp_hasDerivAt (0 : ℝ) hline
          have hsq_i : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => H (t, p (u₀ + s • w)) i ^ 2)
              (2 * H (t, w₀.1) i * fderiv ℝ (fun u => H (t, p u)) u₀ w i) (0 : ℝ) := fun i => by
            convert (hgi i).pow 2 using 1
            rw [show u₀ + (0 : ℝ) • w = u₀ by simp, hp_u0]; ring
          have hsum_d : HasDerivAt (fun s : ℝ =>
              H (t, p (u₀ + s • w)) 0 ^ 2 + H (t, p (u₀ + s • w)) 1 ^ 2 + H (t, p (u₀ + s • w)) 2 ^ 2)
              (2 * H (t, w₀.1) 0 * fderiv ℝ (fun u => H (t, p u)) u₀ w 0 +
               2 * H (t, w₀.1) 1 * fderiv ℝ (fun u => H (t, p u)) u₀ w 1 +
               2 * H (t, w₀.1) 2 * fderiv ℝ (fun u => H (t, p u)) u₀ w 2) 0 :=
            ((hsq_i 0).add (hsq_i 1)).add (hsq_i 2)
          have hconst : (fun s : ℝ =>
              H (t, p (u₀ + s • w)) 0 ^ 2 + H (t, p (u₀ + s • w)) 1 ^ 2 + H (t, p (u₀ + s • w)) 2 ^ 2) = fun _ => (1 : ℝ) := by
            funext s
            have h := congrArg (fun x : ℝ => x ^ 2)
              (mem_sphere_zero_iff_norm.mp (hH_mem t ⟨p (u₀ + s • w), sphereLocalParam4D_mem_sphere w₀ _⟩))
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
            simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; exact h
          have h0_eq : 2 * H (t, w₀.1) 0 * fderiv ℝ (fun u => H (t, p u)) u₀ w 0 +
              2 * H (t, w₀.1) 1 * fderiv ℝ (fun u => H (t, p u)) u₀ w 1 +
              2 * H (t, w₀.1) 2 * fderiv ℝ (fun u => H (t, p u)) u₀ w 2 = 0 :=
            hsum_d.unique (by rw [hconst]; exact hasDerivAt_const 0 (1 : ℝ))
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial]; linarith
        have hc0 : c 0 = 0 := by
          have hi := congrArg (fun x : Euc 3 => ⟪H (t, w₀.1), x⟫) hcomb
          rw [inner_zero_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, horth, horth, mul_zero, mul_zero, add_zero, add_zero,
            real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hH_mem t w₀), one_pow, mul_one] at hi
          exact hi
        rw [hc0, zero_smul, zero_add] at hcomb
        let w₁t : SphereS2 := ⟨H (t, w₀.1), hH_mem t w₀⟩
        have hcomp_id : (fun u : Euc 2 => Hinv (t, H (t, p u))) = p := by
          funext u; exact hleft t ⟨p u, sphereLocalParam4D_mem_sphere w₀ u⟩
        have hinv_d : DifferentiableAt ℝ (fun x => Hinv (t, x)) (H (t, p u₀)) := by
          rw [hp_u0]; exact ((hHinv_cd t w₁t).comp w₁t.1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have hft_d : DifferentiableAt ℝ (fun u => H (t, p u)) u₀ := hft
        have hchain : (fderiv ℝ (fun x => Hinv (t, x)) (H (t, w₀.1))).comp (fderiv ℝ (fun u => H (t, p u)) u₀) =
            fderiv ℝ p u₀ := by
          have h := fderiv_comp u₀ hinv_d hft_d
          rw [hp_u0] at h; rw [← h]; exact congrArg (fun f => fderiv ℝ f u₀) hcomp_id
        have hcomb2 : fderiv ℝ p u₀ (c 1 • EuclideanSpace.single 0 1 + c 2 • EuclideanSpace.single 1 1) = 0 := by
          rw [← hchain, ContinuousLinearMap.comp_apply, map_add, map_smul, map_smul, hcomb, map_zero]
        have hdet_p := det_mat3Cols_sphereLocalParam4D_pos w₀ u₀
        have hMc2 : (mat3Cols (p u₀) (fderiv ℝ p u₀ (EuclideanSpace.single 0 1))
            (fderiv ℝ p u₀ (EuclideanSpace.single 1 1))).mulVec ![0, c 1, c 2] = 0 := by
          ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          have hi := congrArg (fun x : Euc 3 => x i) hcomb2
          rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            smul_eq_mul, smul_eq_mul, PiLp.zero_apply] at hi
          simp only [mat3Cols, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, Pi.zero_apply]
          linarith
        have hvec0 : (![0, c 1, c 2] : Fin 3 → ℝ) = 0 := by
          by_contra hnz
          exact hdet_p.ne' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, c 1, c 2], hnz, hMc2⟩)
        have hc1 : c 1 = 0 := congrFun hvec0 1
        have hc2 : c 2 = 0 := congrFun hvec0 2
        exact hc_ne (funext fun i => match i with | 0 => hc0 | 1 => hc1 | 2 => hc2)
      have hd_0 : 0 < dFun 0 := by
        have hEq : (fun u => H (0, p u)) = p := funext fun u => hH_0 ⟨p u, sphereLocalParam4D_mem_sphere w₀ u⟩
        dsimp only [dFun]; rw [hEq, hH_0 w₀, ← hp_u0]; exact det_mat3Cols_sphereLocalParam4D_pos w₀ u₀
      by_contra hle; push Not at hle
      have hlt : dFun 1 < 0 := lt_of_le_of_ne hle (hd_ne 1)
      rcases intermediate_value_Icc' zero_le_one hd_cont.continuousOn ⟨hlt.le, hd_0.le⟩ with ⟨t, _, ht0⟩
      exact hd_ne t ht0
  }, fun _ => rfl, fun _ => rfl⟩

/-- `SmoothS2Diffeo` instance for `mobiusBoostY μ` (`|μ| < 1`). -/
theorem exists_mobiusBoostYDiffeo {μ : ℝ} (hμ : |μ| < 1) :
    ∃ Φ : SmoothS2Diffeo, (∀ w, Φ.toFun w = mobiusBoostY μ w) ∧ (∀ w, Φ.invFun w = mobiusBoostY (-μ) w) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ_mem : ∀ t, |σ t * μ| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    have h1 : σ t ≤ 1 := Real.smoothTransition.le_one t
    have h2 := abs_lt.mp hμ
    nlinarith [abs_nonneg μ, Real.smoothTransition.nonneg t]
  have hcd : ∀ (c : ℝ) (hc : |c| < 1) (t : ℝ) (w : SphereS2),
      ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => mobiusBoostY (σ q.1 * c) q.2) (t, w.1) := fun c hc t w => by
    have hμt : |σ t * c| < 1 := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      have h1 : σ t ≤ 1 := Real.smoothTransition.le_one t
      have h2 := abs_lt.mp hc
      nlinarith [abs_nonneg c, Real.smoothTransition.nonneg t]
    have hσ_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => σ q.1 * c) (t, w.1) :=
      (Real.smoothTransition.contDiff.contDiffAt.comp (t, w.1) contDiffAt_fst).mul contDiffAt_const
    have hx : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => q.2 j) (t, w.1) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (t, w.1) contDiffAt_snd
    have hs_pos : 0 < 1 - (σ t * c) ^ 2 := by have := abs_lt.mp hμt; nlinarith
    have hs_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => Real.sqrt (1 - (σ q.1 * c) ^ 2)) (t, w.1) :=
      (contDiffAt_const.sub (hσ_cd.pow 2)).sqrt hs_pos.ne'
    have hd_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => 1 + (σ q.1 * c) * q.2 1) (t, w.1) :=
      contDiffAt_const.add (hσ_cd.mul (hx 1))
    have hd_ne : 1 + (σ t * c) * w.1 1 ≠ 0 := (mobiusBoostY_denom_pos hμt).ne'
    have hpi : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 =>
        ![Real.sqrt (1 - (σ q.1 * c) ^ 2) * q.2 0 / (1 + (σ q.1 * c) * q.2 1),
          (q.2 1 + σ q.1 * c) / (1 + (σ q.1 * c) * q.2 1),
          Real.sqrt (1 - (σ q.1 * c) ^ 2) * q.2 2 / (1 + (σ q.1 * c) * q.2 1)]) (t, w.1) :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (hs_cd.mul (hx 0)).div hd_cd hd_ne
        | 1 => ((hx 1).add hσ_cd).div hd_cd hd_ne
        | 2 => (hs_cd.mul (hx 2)).div hd_cd hd_ne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp (t, w.1) hpi
  obtain ⟨Φ, hto, hinv⟩ := smoothS2Diffeo_of_isotopy
    (fun q => mobiusBoostY (σ q.1 * μ) q.2)
    (fun q => mobiusBoostY (σ q.1 * (-μ)) q.2)
    (fun w => by
      have h0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
      rw [h0, zero_mul]; ext i; match i with
        | 0 => simp [mobiusBoostY] | 1 => simp [mobiusBoostY] | 2 => simp [mobiusBoostY])
    (fun t w => mobiusBoostY_mem_sphere (hσ_mem t) w)
    (fun t w => mobiusBoostY_mem_sphere (by simpa [mul_neg] using hσ_mem t) w)
    (fun t w => by
      dsimp only
      have hneg : σ t * (-μ) = -(σ t * μ) := by ring
      rw [hneg]; exact mobiusBoostY_comp_neg (hσ_mem t) w)
    (fun t w => by
      have hneg : σ t * (-μ) = -(σ t * μ) := by ring
      rw [hneg]; have h := mobiusBoostY_comp_neg (μ := -(σ t * μ)) (by rw [abs_neg]; exact hσ_mem t) w
      rwa [neg_neg] at h)
    (hcd μ hμ) (hcd (-μ) (by rwa [abs_neg]))
  have h1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  exact ⟨Φ, fun w => by rw [hto, h1, one_mul], fun w => by rw [hinv, h1, one_mul]⟩

/-- `SmoothS2Diffeo` instance for `mobiusBoostZ μ` (`|μ| < 1`). -/
theorem exists_mobiusBoostZDiffeo {μ : ℝ} (hμ : |μ| < 1) :
    ∃ Φ : SmoothS2Diffeo, (∀ w, Φ.toFun w = mobiusBoostZ μ w) ∧ (∀ w, Φ.invFun w = mobiusBoostZ (-μ) w) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ_mem : ∀ t, |σ t * μ| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    have h1 : σ t ≤ 1 := Real.smoothTransition.le_one t
    have h2 := abs_lt.mp hμ
    nlinarith [abs_nonneg μ, Real.smoothTransition.nonneg t]
  have hcd : ∀ (c : ℝ) (hc : |c| < 1) (t : ℝ) (w : SphereS2),
      ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => mobiusBoostZ (σ q.1 * c) q.2) (t, w.1) := fun c hc t w => by
    have hμt : |σ t * c| < 1 := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      have h1 : σ t ≤ 1 := Real.smoothTransition.le_one t
      have h2 := abs_lt.mp hc
      nlinarith [abs_nonneg c, Real.smoothTransition.nonneg t]
    have hσ_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => σ q.1 * c) (t, w.1) :=
      (Real.smoothTransition.contDiff.contDiffAt.comp (t, w.1) contDiffAt_fst).mul contDiffAt_const
    have hx : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => q.2 j) (t, w.1) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (t, w.1) contDiffAt_snd
    have hs_pos : 0 < 1 - (σ t * c) ^ 2 := by have := abs_lt.mp hμt; nlinarith
    have hs_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => Real.sqrt (1 - (σ q.1 * c) ^ 2)) (t, w.1) :=
      (contDiffAt_const.sub (hσ_cd.pow 2)).sqrt hs_pos.ne'
    have hd_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => 1 + (σ q.1 * c) * q.2 2) (t, w.1) :=
      contDiffAt_const.add (hσ_cd.mul (hx 2))
    have hd_ne : 1 + (σ t * c) * w.1 2 ≠ 0 := (mobiusBoostZ_denom_pos hμt).ne'
    have hpi : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 =>
        ![Real.sqrt (1 - (σ q.1 * c) ^ 2) * q.2 0 / (1 + (σ q.1 * c) * q.2 2),
          Real.sqrt (1 - (σ q.1 * c) ^ 2) * q.2 1 / (1 + (σ q.1 * c) * q.2 2),
          (q.2 2 + σ q.1 * c) / (1 + (σ q.1 * c) * q.2 2)]) (t, w.1) :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (hs_cd.mul (hx 0)).div hd_cd hd_ne
        | 1 => (hs_cd.mul (hx 1)).div hd_cd hd_ne
        | 2 => ((hx 2).add hσ_cd).div hd_cd hd_ne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp (t, w.1) hpi
  obtain ⟨Φ, hto, hinv⟩ := smoothS2Diffeo_of_isotopy
    (fun q => mobiusBoostZ (σ q.1 * μ) q.2)
    (fun q => mobiusBoostZ (σ q.1 * (-μ)) q.2)
    (fun w => by
      have h0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
      rw [h0, zero_mul]; ext i; match i with
        | 0 => simp [mobiusBoostZ] | 1 => simp [mobiusBoostZ] | 2 => simp [mobiusBoostZ])
    (fun t w => mobiusBoostZ_mem_sphere (hσ_mem t) w)
    (fun t w => mobiusBoostZ_mem_sphere (by simpa [mul_neg] using hσ_mem t) w)
    (fun t w => by
      dsimp only
      have hneg : σ t * (-μ) = -(σ t * μ) := by ring
      rw [hneg]; exact mobiusBoostZ_comp_neg (hσ_mem t) w)
    (fun t w => by
      have hneg : σ t * (-μ) = -(σ t * μ) := by ring
      rw [hneg]; have h := mobiusBoostZ_comp_neg (μ := -(σ t * μ)) (by rw [abs_neg]; exact hσ_mem t) w
      rwa [neg_neg] at h)
    (hcd μ hμ) (hcd (-μ) (by rwa [abs_neg]))
  have h1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  exact ⟨Φ, fun w => by rw [hto, h1, one_mul], fun w => by rw [hinv, h1, one_mul]⟩

/-- `SmoothS2Diffeo` instance for `sphereLatStretch c` (`c > 0`). -/
theorem exists_sphereLatStretchDiffeo {c : ℝ} (hc : 0 < c) :
    ∃ Φ : SmoothS2Diffeo, (∀ w, Φ.toFun w = sphereLatStretch c w) ∧ (∀ w, Φ.invFun w = sphereLatStretch c⁻¹ w) := by
  let cOf : ℝ → ℝ := fun t => (1 - Real.smoothTransition t) + Real.smoothTransition t * c
  have hcOf_pos : ∀ t, 0 < cOf t := fun t => by
    dsimp only [cOf]
    have h0 := Real.smoothTransition.nonneg t; have h1 := Real.smoothTransition.le_one t
    by_cases hs : Real.smoothTransition t = 0
    · rw [hs]; norm_num
    · have hsp : 0 < Real.smoothTransition t := lt_of_le_of_ne h0 (Ne.symm hs)
      nlinarith
  have hcd : ∀ (invFlag : Bool) (t : ℝ) (w : SphereS2),
      ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => sphereLatStretch (if invFlag then (cOf q.1)⁻¹ else cOf q.1) q.2) (t, w.1) := by
    intro invFlag t w
    let cf : ℝ → ℝ := fun s => if invFlag then (cOf s)⁻¹ else cOf s
    have hcf_pos : 0 < cf t := by
      dsimp only [cf]; split_ifs
      · exact inv_pos.mpr (hcOf_pos t)
      · exact hcOf_pos t
    have hcf_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => cf q.1) (t, w.1) := by
      have hc0 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => cOf q.1) (t, w.1) :=
        (contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp (t, w.1) contDiffAt_fst)).add
          ((Real.smoothTransition.contDiff.contDiffAt.comp (t, w.1) contDiffAt_fst).mul contDiffAt_const)
      dsimp only [cf]; split_ifs
      · exact hc0.inv (hcOf_pos t).ne'
      · exact hc0
    have hx : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => q.2 j) (t, w.1) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (t, w.1) contDiffAt_snd
    have hp : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 + (cf t * w.1 2) ^ 2 := sphereLatStretch_rad_pos hcf_pos
    have hd_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 =>
        Real.sqrt (q.2 0 ^ 2 + q.2 1 ^ 2 + (cf q.1 * q.2 2) ^ 2)) (t, w.1) :=
      ((((hx 0).pow 2).add ((hx 1).pow 2)).add ((hcf_cd.mul (hx 2)).pow 2)).sqrt hp.ne'
    have hd_ne : Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (cf t * w.1 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hpi : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 =>
        ![q.2 0 / Real.sqrt (q.2 0 ^ 2 + q.2 1 ^ 2 + (cf q.1 * q.2 2) ^ 2),
          q.2 1 / Real.sqrt (q.2 0 ^ 2 + q.2 1 ^ 2 + (cf q.1 * q.2 2) ^ 2),
          cf q.1 * q.2 2 / Real.sqrt (q.2 0 ^ 2 + q.2 1 ^ 2 + (cf q.1 * q.2 2) ^ 2)]) (t, w.1) :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (hx 0).div hd_cd hd_ne
        | 1 => (hx 1).div hd_cd hd_ne
        | 2 => (hcf_cd.mul (hx 2)).div hd_cd hd_ne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp (t, w.1) hpi
  obtain ⟨Φ, hto, hinv⟩ := smoothS2Diffeo_of_isotopy
    (fun q => sphereLatStretch (cOf q.1) q.2)
    (fun q => sphereLatStretch (cOf q.1)⁻¹ q.2)
    (fun w => by
      have h0 : cOf 0 = 1 := by simp [cOf, Real.smoothTransition.zero_of_nonpos le_rfl]
      have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [h0]; refine PiLp.ext fun i => match i with
        | 0 => by simp [sphereLatStretch, hw_sq]
        | 1 => by simp [sphereLatStretch, hw_sq]
        | 2 => by simp [sphereLatStretch, hw_sq])
    (fun t w => sphereLatStretch_mem_sphere (hcOf_pos t) w)
    (fun t w => sphereLatStretch_mem_sphere (inv_pos.mpr (hcOf_pos t)) w)
    (fun t w => sphereLatStretch_comp_inv (hcOf_pos t) w)
    (fun t w => by have h := sphereLatStretch_comp_inv (inv_pos.mpr (hcOf_pos t)) w; rwa [inv_inv] at h)
    (fun t w => by simpa using hcd false t w)
    (fun t w => by simpa using hcd true t w)
  have h1 : cOf 1 = c := by simp [cOf, Real.smoothTransition.one_of_one_le le_rfl]
  exact ⟨Φ, fun w => by rw [hto, h1], fun w => by rw [hinv, h1]⟩

/-- Explicit `SmoothS2Diffeo` induced by an `SO(3)` rotation sending `southPoleS2 ↦ w₀`! -/
theorem exists_so3ToSouthPoleDiffeo (w₀ : SphereS2) :
    ∃ Φ : SmoothS2Diffeo, Φ.toHomeomorph southPoleS2 = w₀ := by
  have hu_ex : ∃ (u : Euc 3) (φ : ℝ), ‖u‖ = 1 ∧ ⟪u, southPoleS2.1⟫ = 0 ∧
      w₀.1 = Real.cos φ • southPoleS2.1 + Real.sin φ • u := by
    let eS := southPoleS2.1
    have heS_n : ‖eS‖ = 1 := mem_sphere_zero_iff_norm.mp southPoleS2.2
    let c : ℝ := ⟪w₀.1, eS⟫
    let w : Euc 3 := w₀.1 - c • eS
    have hw_orth : ⟪w, eS⟫ = 0 := by
      dsimp only [w, c]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, heS_n]; simp
    have hsplit : c ^ 2 + ‖w‖ ^ 2 = 1 := by
      have hw0 : w₀.1 = c • eS + w := by dsimp only [w]; abel
      have heSw : ⟪eS, w⟫ = 0 := by rw [real_inner_comm]; exact hw_orth
      have h1 : ‖w₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w₀.2, one_pow]
      rw [hw0, norm_add_sq_real, inner_smul_left, heSw,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, heS_n, mul_one, sq_abs] at h1
      linarith
    by_cases hw0 : ‖w‖ = 0
    · have hwz : w = 0 := norm_eq_zero.mp hw0
      have hc2 : c ^ 2 = 1 := by rw [hw0] at hsplit; linarith
      let u0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
      have hu0_n : ‖u0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [u0]
      have hu0_o : ⟪u0, eS⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u0, eS, southPoleS2]
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · refine ⟨u0, 0, hu0_n, hu0_o, ?_⟩
        have : w₀.1 = c • eS := sub_eq_zero.mp hwz; rw [this, hc1]; simp [eS]
      · refine ⟨u0, Real.pi, hu0_n, hu0_o, ?_⟩
        have : w₀.1 = c • eS := sub_eq_zero.mp hwz; rw [this, hcm1]; simp [eS]
    · have hwp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      let u : Euc 3 := ‖w‖⁻¹ • w
      have hu_n : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwp, inv_mul_cancel₀ hwp.ne']
      have hu_o : ⟪u, eS⟫ = 0 := by dsimp only [u]; rw [inner_smul_left, hw_orth, mul_zero]
      have hc_le : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖w‖]
      let φ := Real.arccos c
      have hcos : Real.cos φ = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsin : Real.sin φ = ‖w‖ := by
        rw [Real.sin_arccos]; have : 1 - c ^ 2 = ‖w‖ ^ 2 := by linarith
        rw [this, Real.sqrt_sq (norm_nonneg w)]
      refine ⟨u, φ, hu_n, hu_o, ?_⟩
      rw [hcos, hsin]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]; dsimp only [w]; abel
  obtain ⟨u, φ, hu_n, hu_o, hw₀_eq⟩ := hu_ex
  let eS := southPoleS2.1
  have heS_n : ‖eS‖ = 1 := mem_sphere_zero_iff_norm.mp southPoleS2.2
  have heSu : ⟪eS, u⟫ = 0 := by rw [real_inner_comm]; exact hu_o
  let rot : ℝ → Euc 3 → Euc 3 := fun θ x =>
    x + (Real.cos θ - 1) • (⟪x, eS⟫ • eS + ⟪x, u⟫ • u) +
      Real.sin θ • (⟪x, eS⟫ • u - ⟪x, u⟫ • eS)
  have hrot_norm : ∀ θ (x : Euc 3), ‖rot θ x‖ ^ 2 = ‖x‖ ^ 2 := fun θ x => by
    let a0 := ⟪x, eS⟫; let a1 := ⟪x, u⟫; let y := x - a0 • eS - a1 • u
    have hy0 : ⟪y, eS⟫ = 0 := by
      dsimp only [y, a0, a1]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, heS_n, hu_o]; simp
    have hyu : ⟪y, u⟫ = 0 := by
      dsimp only [y, a0, a1]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_n, heSu]; simp
    have hx_dec : x = y + (a0 • eS + a1 • u) := by dsimp only [y]; abel
    have hrot_dec : rot θ x = y + ((Real.cos θ * a0 - Real.sin θ * a1) • eS +
        (Real.sin θ * a0 + Real.cos θ * a1) • u) := by
      dsimp only [rot, y, a0, a1]; rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have horth_sum : ∀ b0 b1 : ℝ, ‖y + (b0 • eS + b1 • u)‖ ^ 2 = ‖y‖ ^ 2 + b0 ^ 2 + b1 ^ 2 := fun b0 b1 => by
      rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, hy0, hyu, mul_zero, mul_zero,
        add_zero, mul_zero, add_zero, norm_add_sq_real, inner_smul_left, inner_smul_right, heSu,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        heS_n, hu_n, mul_one, mul_one, sq_abs, sq_abs]; ring
    rw [hrot_dec, horth_sum]; conv_rhs => rw [hx_dec, horth_sum]
    have hcs := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg a0, sq_nonneg a1]
  have hrot_inv : ∀ θ (x : Euc 3), rot (-θ) (rot θ x) = x := fun θ x => by
    have h1 : ⟪rot θ x, eS⟫ = Real.cos θ * ⟪x, eS⟫ - Real.sin θ * ⟪x, u⟫ := by
      dsimp only [rot]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_sub_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, heS_n, hu_o]
      simp only [RCLike.conj_to_real]; ring
    have h2 : ⟪rot θ x, u⟫ = Real.sin θ * ⟪x, eS⟫ + Real.cos θ * ⟪x, u⟫ := by
      dsimp only [rot]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_sub_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hu_n, heSu]
      simp only [RCLike.conj_to_real]; ring
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i; dsimp only [rot]; rw [h1, h2, Real.cos_neg, Real.sin_neg]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (⟪x, eS⟫ * eS i + ⟪x, u⟫ * u i) * hcs
  have hrot_cd : ∀ (s : ℝ) (p : ℝ × Euc 3), ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => rot (s * q.1) q.2) p := fun s p => by
    have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => s * q.1) p := contDiffAt_const.mul contDiffAt_fst
    have hi1 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => ⟪q.2, eS⟫) p :=
      (InnerProductSpace.toDual ℝ (Euc 3) eS).contDiff.contDiffAt.comp p contDiffAt_snd |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [real_inner_comm])
    have hi2 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 3 => ⟪q.2, u⟫) p :=
      (InnerProductSpace.toDual ℝ (Euc 3) u).contDiff.contDiffAt.comp p contDiffAt_snd |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [real_inner_comm])
    exact (contDiffAt_snd.add
      (((Real.contDiff_cos.contDiffAt.comp p hθ).sub contDiffAt_const).smul
        ((hi1.smul contDiffAt_const).add (hi2.smul contDiffAt_const)))).add
      ((Real.contDiff_sin.contDiffAt.comp p hθ).smul
        ((hi1.smul contDiffAt_const).sub (hi2.smul contDiffAt_const)))
  obtain ⟨Φ, hΦ_to, _⟩ := smoothS2Diffeo_of_isotopy
    (fun q => rot (φ * q.1) q.2) (fun q => rot ((-φ) * q.1) q.2)
    (fun w => by simp [rot])
    (fun t w => by
      rw [mem_sphere_zero_iff_norm]
      have h := hrot_norm (φ * t) w.1; rw [mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
      nlinarith [norm_nonneg (rot (φ * t) w.1)])
    (fun t w => by
      rw [mem_sphere_zero_iff_norm]
      have h := hrot_norm ((-φ) * t) w.1; rw [mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
      nlinarith [norm_nonneg (rot ((-φ) * t) w.1)])
    (fun t w => by rw [neg_mul]; exact hrot_inv (φ * t) w.1)
    (fun t w => by rw [neg_mul]; have h := hrot_inv (-(φ * t)) w.1; rwa [neg_neg] at h)
    (fun t w => hrot_cd φ (t, w.1))
    (fun t w => hrot_cd (-φ) (t, w.1))
  refine ⟨Φ, Subtype.ext ?_⟩
  change Φ.toFun southPoleS2.1 = w₀.1
  rw [hΦ_to, mul_one, hw₀_eq]
  dsimp only [rot, eS]
  rw [real_inner_self_eq_norm_sq, heS_n, heSu]; simp [sub_smul]

/-- Master local orientation-preserving diffeo for ANY radial sphere map `F(x,y,z) = (σ(z)x, σ(z)y, φ(z))`
via the exact algebraic identity `det [F(w₀), DF(w₀) a, DF(w₀) b] = deriv φ (w₀ 2) · det [w₀, a, b]`! -/
private lemma radial_local_pos_diffeo_s3a
    (φ σ : ℝ → ℝ) {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1)
    (hφ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ φ z)
    (hφ_deriv_pos : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → 0 < deriv φ z)
    (hσ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ σ z)
    (hσ_sq : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → σ z ^ 2 * (1 - z ^ 2) = 1 - φ z ^ 2)
    (w₀ : SphereS2) (hza : a < w₀.1 2) (hzb : w₀.1 2 < b ∨ (b = 1 ∧ w₀.1 2 = 1))
    (hw₁_mem : WithLp.toLp 2 ![σ (w₀.1 2) * w₀.1 0, σ (w₀.1 2) * w₀.1 1, φ (w₀.1 2)] ∈ SphereS2) :
    let F : Euc 3 → Euc 3 := fun w => WithLp.toLp 2 ![σ (w 2) * w 0, σ (w 2) * w 1, φ (w 2)]
    let w₁ : SphereS2 := ⟨F w₀.1, hw₁_mem⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), F (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  intro F w₁
  have hz0_le1 : w₀.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w₀.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w₀.2).le)).2
  have hF_cd : ContDiffAt ℝ ∞ F w₀.1 := by
    have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w₀.1 := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![σ (x 2) * x 0, σ (x 2) * x 1, φ (x 2)]) w₀.1 :=
      contDiffAt_pi.mpr fun i => match i with
        | 0 => (ContDiffAt.comp (g := σ) w₀.1 (hσ_cd _ hza hzb) (hc 2)).mul (hc 0)
        | 1 => (ContDiffAt.comp (g := σ) w₀.1 (hσ_cd _ hza hzb) (hc 2)).mul (hc 1)
        | 2 => ContDiffAt.comp (g := φ) w₀.1 (hφ_cd _ hza hzb) (hc 2)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w₀.1 hpi
  have hF_mem : ∀ᶠ w : Euc 3 in 𝓝 w₀.1, w ∈ SphereS2 → F w ∈ SphereS2 := by
    have hopen : IsOpen {w : Euc 3 | a < w 2 ∧ (b = 1 ∨ w 2 < b)} := by
      have hc2 : Continuous (fun w : Euc 3 => w 2) := PiLp.continuous_apply 2 _ (2 : Fin 3)
      by_cases hb1 : b = 1
      · convert (isOpen_Ioi (a := a)).preimage hc2 using 1; ext w; simp [hb1]
      · convert ((isOpen_Ioi (a := a)).preimage hc2).inter ((isOpen_Iio (a := b)).preimage hc2) using 1; ext w; simp [hb1]
    have hmem0 : w₀.1 ∈ {w : Euc 3 | a < w 2 ∧ (b = 1 ∨ w 2 < b)} :=
      ⟨hza, hzb.elim Or.inr (fun h => Or.inl h.1)⟩
    filter_upwards [hopen.mem_nhds hmem0] with w ⟨hwa, hwb⟩ hwS
    have hw_le1 : w 2 ≤ 1 := (abs_le.mp (by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w (2 : Fin 3)).trans
        (mem_sphere_zero_iff_norm.mp hwS).le)).2
    have hcond : w 2 < b ∨ (b = 1 ∧ w 2 = 1) := by
      rcases hwb with hb1 | hlt
      · rcases lt_or_eq_of_le hw_le1 with h1 | h1
        · exact Or.inl (hb1.symm ▸ h1)
        · exact Or.inr ⟨hb1, h1⟩
      · exact Or.inl hlt
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 - w 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hwS)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [F, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have hsum : (σ (w 2) * w 0) ^ 2 + (σ (w 2) * w 1) ^ 2 + φ (w 2) ^ 2 = 1 := by
      have hfac : (σ (w 2) * w 0) ^ 2 + (σ (w 2) * w 1) ^ 2 = σ (w 2) ^ 2 * (1 - w 2 ^ 2) := by rw [← hw_sq]; ring
      rw [hfac, hσ_sq _ hwa hcond]; ring
    rw [hsum, Real.sqrt_one]
  refine local_pos_diffeo_of_det3_pos hF_cd hF_mem hw₁_mem ?_
  let u₀ := sphereLocalCoord4D w₀
  let p := sphereLocalParam4D w₀
  have hp_u0 : p u₀ = w₀.1 := sphereLocalParam4D_apply_coord w₀
  set z := w₀.1 2
  have hφ'p : 0 < deriv φ z := hφ_deriv_pos z hza hzb
  have hσ_d : HasDerivAt σ (deriv σ z) z := ((hσ_cd z hza hzb).differentiableAt (by simp)).hasDerivAt
  have hφ_d : HasDerivAt φ (deriv φ z) z := ((hφ_cd z hza hzb).differentiableAt (by simp)).hasDerivAt
  have hderiv_rel : σ z * deriv σ z * (1 - z ^ 2) - z * σ z ^ 2 = -(φ z * deriv φ z) := by
    have hd1 : HasDerivAt (fun t : ℝ => σ t ^ 2 * (1 - t ^ 2))
        (2 * σ z * deriv σ z * (1 - z ^ 2) + σ z ^ 2 * (-2 * z)) z := by
      have h1 : HasDerivAt (fun t : ℝ => σ t ^ 2) (2 * σ z * deriv σ z) z :=
        (hσ_d.pow 2).congr_deriv (by push_cast; ring)
      have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * z) z := by
        convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1; ring
      exact h1.mul h2
    have hd2 : HasDerivAt (fun t : ℝ => 1 - φ t ^ 2) (-2 * φ z * deriv φ z) z := by
      have h1 : HasDerivAt (fun t : ℝ => φ t ^ 2) (2 * φ z * deriv φ z) z :=
        (hφ_d.pow 2).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_const z (1 : ℝ)).sub h1).congr_deriv (by ring)
    have huniq : 2 * σ z * deriv σ z * (1 - z ^ 2) + σ z ^ 2 * (-2 * z) = -2 * φ z * deriv φ z := by
      by_cases hz1 : z = 1
      · have hev : (fun t : ℝ => σ t ^ 2 * (1 - t ^ 2)) =ᶠ[𝓝[Iic 1] z] fun t => 1 - φ t ^ 2 := by
          have hmem : Ioi a ∈ 𝓝[Iic 1] z := nhdsWithin_le_nhds (Ioi_mem_nhds hza)
          filter_upwards [hmem, self_mem_nhdsWithin] with t hta ht1
          have hcond : t < b ∨ (b = 1 ∧ t = 1) := by
            have hb1 : b = 1 := hzb.elim (fun h => by linarith) (fun h => h.1)
            rcases lt_or_eq_of_le (mem_Iic.mp ht1) with hlt | heq
            · exact Or.inl (hb1.symm ▸ hlt)
            · exact Or.inr ⟨hb1, heq⟩
          exact hσ_sq t (mem_Ioi.mp hta) hcond
        have hud : UniqueDiffWithinAt ℝ (Iic 1) z := by
          rw [hz1]; exact uniqueDiffWithinAt_Iic 1
        have hd2' : HasDerivWithinAt (fun t : ℝ => σ t ^ 2 * (1 - t ^ 2)) (-2 * φ z * deriv φ z) (Iic 1) z :=
          hd2.hasDerivWithinAt.congr_of_eventuallyEq hev (hσ_sq z hza hzb)
        exact (hd1.hasDerivWithinAt.derivWithin hud).symm.trans (hd2'.derivWithin hud)
      · have hlt1 : z < 1 := lt_of_le_of_ne hz0_le1 hz1
        have hev : (fun t : ℝ => σ t ^ 2 * (1 - t ^ 2)) =ᶠ[𝓝 z] fun t => 1 - φ t ^ 2 := by
          have hmem : z ∈ Ioo a (min b 1) := ⟨hza, lt_min (hzb.elim id (fun h => by linarith [h.2])) hlt1⟩
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
          exact hσ_sq t ht.1 (Or.inl (lt_of_lt_of_le ht.2 (min_le_left _ _)))
        exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    linarith
  -- Compute `DF(w₀)` explicitly on any vector `v : Euc 3`!
  have hDF_apply : ∀ v : Euc 3,
      fderiv ℝ F w₀.1 v = WithLp.toLp 2 ![σ z * v 0 + deriv σ z * w₀.1 0 * v 2,
        σ z * v 1 + deriv σ z * w₀.1 1 * v 2, deriv φ z * v 2] := by
    have hcoord : ∀ j : Fin 3, HasFDerivAt (fun x : Euc 3 => x j) (EuclideanSpace.proj (𝕜 := ℝ) j) w₀.1 :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hσ2 : HasFDerivAt (fun x : Euc 3 => σ (x 2)) (deriv σ z • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) w₀.1 := by
      simpa only [Function.comp_def] using hσ_d.comp_hasFDerivAt w₀.1 (hcoord 2)
    have hφ2 : HasFDerivAt (fun x : Euc 3 => φ (x 2)) (deriv φ z • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) w₀.1 := by
      simpa only [Function.comp_def] using hφ_d.comp_hasFDerivAt w₀.1 (hcoord 2)
    have hf0 : HasFDerivAt (fun x : Euc 3 => σ (x 2) * x 0)
        (σ z • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         w₀.1 0 • (deriv σ z • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) w₀.1 := hσ2.mul (hcoord 0)
    have hf1 : HasFDerivAt (fun x : Euc 3 => σ (x 2) * x 1)
        (σ z • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
         w₀.1 1 • (deriv σ z • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) w₀.1 := hσ2.mul (hcoord 1)
    have hF_diff : DifferentiableAt ℝ F w₀.1 := hF_cd.differentiableAt (by simp)
    intro v; refine PiLp.ext fun i => ?_
    have hproj : fderiv ℝ F w₀.1 v i = fderiv ℝ (fun x : Euc 3 => F x i) w₀.1 v := by
      have h1 : HasFDerivAt (fun x : Euc 3 => F x i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F w₀.1)) w₀.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w₀.1 hF_diff.hasFDerivAt
      rw [h1.fderiv]; rfl
    rw [hproj]
    match i with
    | 0 =>
      rw [show (fun x => F x 0) = fun x => σ (x 2) * x 0 from rfl, hf0.fderiv]
      simp [EuclideanSpace.proj]; ring
    | 1 =>
      rw [show (fun x => F x 1) = fun x => σ (x 2) * x 1 from rfl, hf1.fderiv]
      simp [EuclideanSpace.proj]; ring
    | 2 =>
      rw [show (fun x => F x 2) = fun x => φ (x 2) from rfl, hφ2.fderiv]
      simp [EuclideanSpace.proj]
  let a := fderiv ℝ p u₀ (EuclideanSpace.single 0 1)
  let b := fderiv ℝ p u₀ (EuclideanSpace.single 1 1)
  have hchain : ∀ v : Euc 2, fderiv ℝ (F ∘ p) u₀ v = fderiv ℝ F w₀.1 (fderiv ℝ p u₀ v) := fun v => by
    have hp_d : DifferentiableAt ℝ p u₀ := (contDiff_sphereLocalParam4D' w₀).differentiable (by simp) u₀
    have hF_d : DifferentiableAt ℝ F (p u₀) := hp_u0.symm ▸ hF_cd.differentiableAt (by simp)
    rw [fderiv_comp u₀ hF_d hp_d, hp_u0]; rfl
  have horth : ∀ v : Euc 2, w₀.1 0 * fderiv ℝ p u₀ v 0 + w₀.1 1 * fderiv ℝ p u₀ v 1 + z * fderiv ℝ p u₀ v 2 = 0 := fun v => by
    have hp_d : DifferentiableAt ℝ p u₀ := (contDiff_sphereLocalParam4D' w₀).differentiable (by simp) u₀
    let hline := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀
    have hpt : u₀ + id (0 : ℝ) • v = u₀ := by simp
    have hgi : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => p (u₀ + s • v) i) (fderiv ℝ p u₀ v i) (0 : ℝ) := fun i => by
      have hcomp : HasFDerivAt (fun u : Euc 2 => p u i)
          ((euc3CoordCLM i).comp (fderiv ℝ p u₀)) (u₀ + id (0 : ℝ) • v) := by
        rw [hpt]; exact (euc3CoordCLM i).hasFDerivAt.comp u₀ hp_d.hasFDerivAt
      simpa [Function.comp_def, euc3CoordCLM_apply] using
        hcomp.comp_hasDerivAt (0 : ℝ) hline
    have hsq_i : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => p (u₀ + s • v) i ^ 2)
        (2 * w₀.1 i * fderiv ℝ p u₀ v i) (0 : ℝ) := fun i => by
      convert (hgi i).pow 2 using 1
      rw [show u₀ + (0 : ℝ) • v = u₀ by simp, hp_u0]; ring
    have hsum_d : HasDerivAt (fun s : ℝ => p (u₀ + s • v) 0 ^ 2 + p (u₀ + s • v) 1 ^ 2 + p (u₀ + s • v) 2 ^ 2)
        (2 * w₀.1 0 * fderiv ℝ p u₀ v 0 + 2 * w₀.1 1 * fderiv ℝ p u₀ v 1 + 2 * w₀.1 2 * fderiv ℝ p u₀ v 2) 0 :=
      ((hsq_i 0).add (hsq_i 1)).add (hsq_i 2)
    have hconst : (fun s : ℝ => p (u₀ + s • v) 0 ^ 2 + p (u₀ + s • v) 1 ^ 2 + p (u₀ + s • v) 2 ^ 2) = fun _ => (1 : ℝ) := by
      funext s
      have h := congrArg (fun x : ℝ => x ^ 2) (mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere w₀ (u₀ + s • v)))
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; exact h
    have h0_eq := hsum_d.unique (by rw [hconst]; exact hasDerivAt_const 0 (1 : ℝ))
    dsimp only [z]; linarith
  have ha_o : w₀.1 0 * a 0 + w₀.1 1 * a 1 + z * a 2 = 0 := horth (EuclideanSpace.single 0 1)
  have hb_o : w₀.1 0 * b 0 + w₀.1 1 * b 1 + z * b 2 = 0 := horth (EuclideanSpace.single 1 1)
  have hw_sq : w₀.1 0 ^ 2 + w₀.1 1 ^ 2 = 1 - z ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₀.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  have hsq_rel : σ z ^ 2 * (1 - z ^ 2) = 1 - φ z ^ 2 := hσ_sq z hza hzb
  -- Exact polynomial identity: `det [F(w₀), DF(w₀) a, DF(w₀) b] = deriv φ z * det [w₀, a, b]`!
  have hdet_eq : (mat3Cols (F w₀.1) (fderiv ℝ (F ∘ p) u₀ (EuclideanSpace.single 0 1))
      (fderiv ℝ (F ∘ p) u₀ (EuclideanSpace.single 1 1))).det =
      deriv φ z * (mat3Cols w₀.1 a b).det := by
    rw [hchain, hchain, hDF_apply a, hDF_apply b, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [mat3Cols, F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    set D := w₀.1 0 * (a 1 * b 2 - b 1 * a 2) - a 0 * (w₀.1 1 * b 2 - b 1 * z) + b 0 * (w₀.1 1 * a 2 - a 1 * z)
    have hY : a 0 * b 1 - a 1 * b 0 = z * D := by
      linear_combination -(a 0 * b 1 - a 1 * b 0) * hw_sq - (w₀.1 1 * b 0 - w₀.1 0 * b 1) * ha_o -
        (w₀.1 0 * a 1 - w₀.1 1 * a 0) * hb_o
    have hX : b 2 * (w₀.1 0 * a 1 - w₀.1 1 * a 0) - a 2 * (w₀.1 0 * b 1 - w₀.1 1 * b 0) = (1 - z ^ 2) * D := by
      have hD_split : D = z * (a 0 * b 1 - a 1 * b 0) +
          (b 2 * (w₀.1 0 * a 1 - w₀.1 1 * a 0) - a 2 * (w₀.1 0 * b 1 - w₀.1 1 * b 0)) := by dsimp only [D]; ring
      linear_combination -z * hY + hD_split
    linear_combination (φ z * σ z ^ 2) * hY + (deriv φ z * σ z ^ 2 - φ z * σ z * deriv σ z) * hX +
      (D * φ z) * (-hderiv_rel) + (D * deriv φ z) * hsq_rel
  rw [hdet_eq, ← hp_u0]
  exact mul_pos hφ'p (det_mat3Cols_sphereLocalParam4D_pos w₀ u₀)

lemma doubleCapNorth_local_pos_diffeo (w₀ : SphereS2) (hw₀ : 9 / 16 < w₀.1 2) :
    let w₁ : SphereS2 := ⟨doubleCapNorth w₀.1, doubleCapNorth_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), doubleCapNorth (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  have hz_le1 : w₀.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w₀.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w₀.2).le)).2
  have hzb : w₀.1 2 < 1 ∨ ((1 : ℝ) = 1 ∧ w₀.1 2 = 1) :=
    (lt_or_eq_of_le hz_le1).elim Or.inl (fun h => Or.inr ⟨rfl, h⟩)
  exact radial_local_pos_diffeo_s3a doubleCapLatNorth doubleCapScaleNorth (a := 9 / 16) (b := 1)
    (by norm_num) le_rfl (fun z _ _ => contDiff_doubleCapLatNorth.contDiffAt)
    (fun z _ _ => by linarith [deriv_doubleCapLatNorth_ge_two z])
    (fun z hz _ => contDiffAt_doubleCapScaleNorth hz)
    (fun z hz hle => doubleCapScaleNorth_sq hz (hle.elim le_of_lt (fun h => h.2.le)))
    w₀ hw₀ hzb (doubleCapNorth_mem_sphere hw₀)

lemma doubleBeltMid_local_pos_diffeo (w₀ : SphereS2) (hw₀ : |w₀.1 2| < 7 / 16) :
    let w₁ : SphereS2 := ⟨doubleBeltMid w₀.1, doubleBeltMid_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), doubleBeltMid (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  have hab := abs_lt.mp hw₀
  exact radial_local_pos_diffeo_s3a (fun z => 2 * z) doubleBeltScale (a := -7 / 16) (b := 7 / 16)
    (by norm_num) (by norm_num)
    (fun z _ _ => (contDiff_const.mul contDiff_id).contDiffAt)
    (fun z _ _ => by
      have h : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      rw [h.deriv]; norm_num)
    (fun z h1 h2 => contDiffAt_doubleBeltScale (abs_lt.mpr ⟨by linarith, h2.elim id (fun h => by norm_num at h)⟩))
    (fun z h1 h2 => doubleBeltScale_sq (abs_lt.mpr ⟨by linarith, h2.elim id (fun h => by norm_num at h)⟩))
    w₀ (by linarith [hab.1]) (Or.inl hab.2) (doubleBeltMid_mem_sphere hw₀)

lemma doubleCapSouth_local_pos_diffeo (w₀ : SphereS2) (hw₀ : w₀.1 2 < -9 / 16) :
    let w₁ : SphereS2 := ⟨doubleCapSouth w₀.1, doubleCapSouth_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), doubleCapSouth (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  intro w₁
  -- Conjugate `doubleCapNorth_local_pos_diffeo` by `reflectZ` via `local_pos_diffeo_of_det3_pos`!
  let w₀r := reflectZSphereS2 w₀
  have hw₀r : 9 / 16 < w₀r.1 2 := by change 9 / 16 < -w₀.1 2; linarith
  obtain ⟨τN, hτN_pt, hτN_cd, hτN_det, hτN_ev⟩ := doubleCapNorth_local_pos_diffeo w₀r hw₀r
  -- Notice `reflectZ (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₀r (reflectV1 u)`!
  have href_param : ∀ (w : SphereS2) (hw : w.1 2 < 0) (u : Euc 2),
      reflectZEuc3CLE (sphereLocalParam4D w u) = sphereLocalParam4D (reflectZSphereS2 w) (reflectV1Euc2CLE u) := by
    intro w hw u
    have hge : 0 ≤ (reflectZSphereS2 w).1 2 := by change 0 ≤ -w.1 2; linarith
    unfold sphereLocalParam4D; rw [ite_eq_right (not_le.mpr hw), ite_eq_left hge]
    unfold sphereS2HemisphereMinusOriented sphereS2HemisphereMinus sphereS2HemispherePlus
    have hden : stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) = stereoDenom (reflectV1Euc2CLE u) := rfl
    refine PiLp.ext fun i => match i with
      | 0 => by simp [reflectZEuc3CLE, reflectV1Euc2CLE, hden]
      | 1 => by simp [reflectZEuc3CLE, reflectV1Euc2CLE, hden]
      | 2 => by simp [reflectZEuc3CLE, reflectV1Euc2CLE, hden]; ring
  have href_coord : ∀ (w : SphereS2) (hw : w.1 2 < 0),
      reflectV1Euc2CLE (sphereLocalCoord4D w) = sphereLocalCoord4D (reflectZSphereS2 w) := fun w hw => by
    have hge : 0 ≤ (reflectZSphereS2 w).1 2 := by change 0 ≤ -w.1 2; linarith
    unfold sphereLocalCoord4D; rw [ite_eq_right (not_le.mpr hw), ite_eq_left hge]
    refine PiLp.ext fun i => match i with
      | 0 => by simp [reflectV1Euc2CLE, reflectZSphereS2, reflectZEuc3CLE]; ring
      | 1 => by simp [reflectV1Euc2CLE, reflectZSphereS2, reflectZEuc3CLE]; ring
  have href_inv : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
    PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
  let w₁r : SphereS2 := ⟨doubleCapNorth w₀r.1, doubleCapNorth_mem_sphere hw₀r⟩
  have hw₁_eq : w₁ = reflectZSphereS2 w₁r := Subtype.ext rfl
  -- Use `local_pos_diffeo_of_det3_pos` with `τ := sphereStereoInvFor w₁ ∘ doubleCapSouth ∘ p`!
  -- Actually wait: if `w₁.1 2 < 0` we have `τ := reflectV1 ∘ τN ∘ reflectV1` directly, and if `0 ≤ w₁.1 2`,
  -- we can just prove `det [doubleCapSouth w₀, D(doubleCapSouth ∘ p)(e₀), D(doubleCapSouth ∘ p)(e₁)] > 0`!
  have hmem_S : ∀ᶠ w : Euc 3 in 𝓝 w₀.1, w ∈ SphereS2 → doubleCapSouth w ∈ SphereS2 := by
    have hopen : IsOpen {w : Euc 3 | w 2 < -9 / 16} :=
      (isOpen_Iio (a := (-9 / 16 : ℝ))).preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3))
    filter_upwards [hopen.mem_nhds hw₀] with w hw hwS
    exact doubleCapSouth_mem_sphere (w := ⟨w, hwS⟩) hw
  refine local_pos_diffeo_of_det3_pos (contDiffAt_doubleCapSouth hw₀) hmem_S
    (doubleCapSouth_mem_sphere hw₀) ?_
  let u₀ := sphereLocalCoord4D w₀
  let u₀r := sphereLocalCoord4D w₀r
  have hcomp_ev : (doubleCapSouth ∘ sphereLocalParam4D w₀) =ᶠ[𝓝 u₀]
      (reflectZEuc3CLE ∘ (doubleCapNorth ∘ sphereLocalParam4D w₀r) ∘ reflectV1Euc2CLE) := by
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [Function.comp_apply, doubleCapSouth]
    rw [href_param w₀ (by linarith) u]
  rw [hcomp_ev.fderiv_eq]
  have hN_ev : (doubleCapNorth ∘ sphereLocalParam4D w₀r) =ᶠ[𝓝 u₀r] (sphereLocalParam4D w₁r ∘ τN) := hτN_ev
  have hN_fd : fderiv ℝ (doubleCapNorth ∘ sphereLocalParam4D w₀r) u₀r =
      (fderiv ℝ (sphereLocalParam4D w₁r) (sphereLocalCoord4D w₁r)).comp (fderiv ℝ τN u₀r) := by
    rw [hN_ev.fderiv_eq, fderiv_comp u₀r
      ((contDiff_sphereLocalParam4D' w₁r).differentiable (by simp) _) (hτN_cd.differentiableAt (by simp)), hτN_pt]
  have href_u0 : reflectV1Euc2CLE u₀ = u₀r := href_coord w₀ (by linarith)
  have hN_diff : DifferentiableAt ℝ (doubleCapNorth ∘ sphereLocalParam4D w₀r) (reflectV1Euc2CLE u₀) := by
    rw [href_u0]
    have hp_eq : sphereLocalParam4D w₀r u₀r = w₀r.1 := sphereLocalParam4D_apply_coord w₀r
    have hdN : DifferentiableAt ℝ doubleCapNorth (sphereLocalParam4D w₀r u₀r) := by
      rw [hp_eq]; exact (contDiffAt_doubleCapNorth hw₀r).differentiableAt (by simp)
    exact hdN.comp u₀r ((contDiff_sphereLocalParam4D' w₀r).differentiable (by simp) u₀r)
  have hfull_fd : fderiv ℝ (reflectZEuc3CLE ∘ (doubleCapNorth ∘ sphereLocalParam4D w₀r) ∘ reflectV1Euc2CLE) u₀ =
      reflectZEuc3CLE.toContinuousLinearMap.comp
        ((fderiv ℝ (doubleCapNorth ∘ sphereLocalParam4D w₀r) u₀r).comp reflectV1Euc2CLE.toContinuousLinearMap) := by
    have hN' : HasFDerivAt (doubleCapNorth ∘ sphereLocalParam4D w₀r)
        (fderiv ℝ (doubleCapNorth ∘ sphereLocalParam4D w₀r) u₀r) (reflectV1Euc2CLE u₀) := by
      rw [← href_u0]; exact hN_diff.hasFDerivAt
    exact (reflectZEuc3CLE.hasFDerivAt.comp u₀ (hN'.comp u₀ reflectV1Euc2CLE.hasFDerivAt)).fderiv
  rw [hfull_fd, hN_fd]
  -- `reflectZ` has det `-1`, `reflectV1` has det `-1`, so their product has det `(-1)*(-1) = +1`!
  let M_reflZ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Mτ : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix B2 B2 (fderiv ℝ τN u₀r).toLinearMap
  let M3τ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 : ℝ), 0, 0], ![0, Mτ 0 0, -Mτ 0 1], ![0, Mτ 1 0, -Mτ 1 1]]
  have hmat_eq : mat3Cols (doubleCapSouth w₀.1)
      (reflectZEuc3CLE ((fderiv ℝ (sphereLocalParam4D w₁r) (sphereLocalCoord4D w₁r)) (fderiv ℝ τN u₀r (reflectV1Euc2CLE (EuclideanSpace.single 0 1)))))
      (reflectZEuc3CLE ((fderiv ℝ (sphereLocalParam4D w₁r) (sphereLocalCoord4D w₁r)) (fderiv ℝ τN u₀r (reflectV1Euc2CLE (EuclideanSpace.single 1 1))))) =
      M_reflZ * (mat3Cols (sphereLocalParam4D w₁r (sphereLocalCoord4D w₁r))
        (fderiv ℝ (sphereLocalParam4D w₁r) (sphereLocalCoord4D w₁r) (EuclideanSpace.single 0 1))
        (fderiv ℝ (sphereLocalParam4D w₁r) (sphereLocalCoord4D w₁r) (EuclideanSpace.single 1 1)) * M3τ) := by
    have hdecomp : ∀ (v : Euc 2),
        v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := fun v =>
      PiLp.ext fun k => match k with
        | 0 => by simp [EuclideanSpace.single, PiLp.single_apply]
        | 1 => by simp [EuclideanSpace.single, PiLp.single_apply]
    have hMτ_apply : ∀ (i j : Fin 2), Mτ i j = (fderiv ℝ τN u₀r (EuclideanSpace.single j 1)) i := fun i j => by
      simp [Mτ, B2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    have he0 : reflectV1Euc2CLE (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = EuclideanSpace.single 0 1 :=
      PiLp.ext fun k => match k with
        | 0 => by simp [reflectV1Euc2CLE, EuclideanSpace.single, PiLp.single_apply]
        | 1 => by simp [reflectV1Euc2CLE, EuclideanSpace.single, PiLp.single_apply]
    have he1 : reflectV1Euc2CLE (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = -(EuclideanSpace.single 1 1) :=
      PiLp.ext fun k => match k with
        | 0 => by simp [reflectV1Euc2CLE, EuclideanSpace.single, PiLp.single_apply]
        | 1 => by simp [reflectV1Euc2CLE, EuclideanSpace.single, PiLp.single_apply]
    have hw1r_pt : sphereLocalParam4D w₁r (sphereLocalCoord4D w₁r) = doubleCapNorth w₀r.1 :=
      sphereLocalParam4D_apply_coord w₁r
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [M_reflZ, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul]
    fin_cases j
    · fin_cases i <;> simp [mat3Cols, M3τ, doubleCapSouth, reflectZEuc3CLE, hw1r_pt, w₀r, reflectZSphereS2,
        Matrix.mul_apply, Fin.sum_univ_three]
    · rw [he0]; conv_lhs =>
        simp only [mat3Cols, Matrix.of_apply]
        rw [hdecomp (fderiv ℝ τN u₀r (EuclideanSpace.single 0 1)), map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      fin_cases i <;>
        simp [mat3Cols, M3τ, reflectZEuc3CLE, Matrix.mul_apply, Fin.sum_univ_three, hMτ_apply] <;> ring
    · rw [he1, map_neg, map_neg, map_neg]; conv_lhs =>
        simp only [mat3Cols, Matrix.of_apply, PiLp.neg_apply]
        rw [hdecomp (fderiv ℝ τN u₀r (EuclideanSpace.single 1 1)), map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      fin_cases i <;>
        simp [mat3Cols, M3τ, reflectZEuc3CLE, Matrix.mul_apply, Fin.sum_univ_three, hMτ_apply] <;> ring
  have hdet_M3τ : M3τ.det = -LinearMap.det (fderiv ℝ τN u₀r).toLinearMap := by
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_three, Matrix.det_fin_two]
    simp [M3τ, Mτ]; ring
  have hdet_reflZ : M_reflZ.det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp
  change 0 < (mat3Cols (doubleCapSouth w₀.1) _ _).det
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hmat_eq, Matrix.det_mul, Matrix.det_mul, hdet_reflZ, hdet_M3τ]
  have hpos := det_mat3Cols_sphereLocalParam4D_pos w₁r (sphereLocalCoord4D w₁r)
  nlinarith

end Part1OrientationCriterion

/-! ## Part 2 — Framing Bijectivity & Exact Algebraic Duality for `SmoothDoubleTubeNeckData` -/

section Part2BijectiveAndDuality

private def euc4ToEuc2ProdCLE_s3a : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
     map_smul' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl) } :
    Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

/-- Full 4D framing bijectivity of `SmoothDoubleTubeNeckData.toAnnularCInfFramedSphere`. -/
theorem SmoothDoubleTubeNeckData.bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    let D := N.toAnnularCInfFramedSphere
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  intro D
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hgPos_bij := G.shiftFrame_bijective_fderiv hG_bij v₁ r₀ hr₀ hb₁
  have hgNeg_bij := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D_bijective_fderiv
    (G.shiftFrame_bijective_fderiv hG_bij v₂ r₀ hr₀ hb₂)
  have hne_s : ∀ q : Euc 3, q ∈ SphereS2 → q ≠ 0 := fun q hq h0 => by
    have hn := mem_sphere_zero_iff_norm.mp hq; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hparam_cont : Continuous (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp
      ((contDiff_sphereLocalParam4D' x).continuous.comp (continuous_fst.comp euc4ToEuc2ProdCLE_s3a.continuous))
  have hz0_eq : (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) 2 = x.1 2 := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
  -- Helper for zone-conjugation by an orientation-preserving local diffeo `τ`
  have hzone_bij : ∀ (S : AnnularCInfFramedSphere M K)
      (hS_bij : ∀ (w : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (S.framing (w, u)) ∘ annularSphereLocalFramedMap4D S w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, u.1))))
      (x₁ : SphereS2) (τ : Euc 2 → Euc 2),
      D.framing (x, v) = S.framing (x₁, v) →
      τ (sphereLocalCoord4D x) = sphereLocalCoord4D x₁ →
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D x) →
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap →
      (∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
        annularSphereLocalFramedMap4D D x z =
          annularSphereLocalFramedMap4D S x₁ (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro S hS_bij x₁ τ hfr hτ_pt hτ_cd hτ_det hev
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hT_pt : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1) := by
      dsimp only [T, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hτ_pt]
    have hev_c : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 z₀]
        ((chartAt Euc4 (S.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D S x₁) ∘ T) :=
      hev.mono fun z hz => by simp only [Function.comp_apply, hfr, hz]; rfl
    have hT_diff : DifferentiableAt ℝ T z₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun z : Euc4 => τ (euc4ToEuc2Prod z).1) z₀ :=
        ContDiffAt.comp (g := τ) z₀ (by simpa [z₀] using hτ_cd : ContDiffAt ℝ ∞ τ (euc4ToEuc2Prod z₀).1)
          (contDiff_fst.comp euc4ToEuc2ProdCLE_s3a.contDiff).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) z₀ :=
        (contDiff_snd.comp euc4ToEuc2ProdCLE_s3a.contDiff).contDiffAt
      exact (euc4ToEuc2ProdCLE_s3a.symm.contDiff.contDiffAt.comp z₀ (h1.prodMk h2)).differentiableAt (by simp)
    have hS_diff : DifferentiableAt ℝ (chartAt Euc4 (S.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D S x₁) (T z₀) := by
      rw [hT_pt]
      have hmd := (contMDiff_annularSphereLocalFramedMap4D S x₁).contMDiffAt
        (x := euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1))
      have hpt : annularSphereLocalFramedMap4D S x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) = S.framing (x₁, v) := by
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact S.extMap_eq x₁ v
      have hsrc : annularSphereLocalFramedMap4D S x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) ∈
          (chartAt Euc4 (S.framing (x₁, v))).source := by
        rw [hpt]; exact mem_chart_source Euc4 _
      have hc := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (S.framing (x₁, v)))).contMDiffAt
        ((chartAt Euc4 (S.framing (x₁, v))).open_source.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
    have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
      have hLτ : Function.Bijective (fderiv ℝ τ (sphereLocalCoord4D x)) := by
        have hu : IsUnit ((fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap : Module.End ℝ (Euc 2)) :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hτ_det.ne')
        let invL : Euc 2 →ₗ[ℝ] Euc 2 := (hu.unit⁻¹ : (Module.End ℝ (Euc 2))ˣ).val
        have hmul : invL.comp (fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap = LinearMap.id := hu.unit.inv_mul
        have hinj : Function.Injective (fderiv ℝ τ (sphereLocalCoord4D x)) := fun a b hab => by
          have h1 := congrArg invL hab
          have ha : invL (fderiv ℝ τ (sphereLocalCoord4D x) a) = a := LinearMap.congr_fun hmul a
          have hb : invL (fderiv ℝ τ (sphereLocalCoord4D x) b) = b := LinearMap.congr_fun hmul b
          exact ha.symm.trans (h1.trans hb)
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hfd_T : HasFDerivAt T
          (euc4ToEuc2ProdCLE_s3a.symm.toContinuousLinearMap.comp
            (((fderiv ℝ τ (sphereLocalCoord4D x)).comp
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3a.toContinuousLinearMap)).prod
             ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3a.toContinuousLinearMap))) z₀ := by
        have h1 : HasFDerivAt (fun z : Euc4 => τ (euc4ToEuc2Prod z).1)
            ((fderiv ℝ τ (sphereLocalCoord4D x)).comp
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3a.toContinuousLinearMap)) z₀ := by
          have hτf : HasFDerivAt τ (fderiv ℝ τ (sphereLocalCoord4D x)) (euc4ToEuc2Prod z₀).1 := by
            rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x by dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
            exact (hτ_cd.differentiableAt (by simp)).hasFDerivAt
          exact hτf.comp z₀ ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3a.toContinuousLinearMap).hasFDerivAt
        exact euc4ToEuc2ProdCLE_s3a.symm.hasFDerivAt.comp z₀ (h1.prodMk
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3a.toContinuousLinearMap).hasFDerivAt)
      rw [hfd_T.fderiv]
      refine euc4ToEuc2ProdCLE_s3a.symm.bijective.comp ?_
      have hprod_bij : Function.Bijective (fun p : Euc 2 × Euc 2 => (fderiv ℝ τ (sphereLocalCoord4D x) p.1, p.2)) :=
        ⟨fun a b hab => by
           dsimp only at hab
           exact Prod.ext (hLτ.1 (Prod.mk.inj hab).1) (Prod.mk.inj hab).2,
         fun y => by obtain ⟨a, ha⟩ := hLτ.2 y.1; exact ⟨(a, y.2), Prod.ext ha rfl⟩⟩
      exact hprod_bij.comp euc4ToEuc2ProdCLE_s3a.bijective
    rw [hev_c.fderiv_eq, fderiv_comp z₀ hS_diff hT_diff, hT_pt]
    exact (hS_bij x₁ v).comp hT_bij
  have hv_nhds : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
      ‖(euc4ToEuc2Prod z).2‖ < 1 + 1 / 16 :=
    (isOpen_Iio.preimage (continuous_norm.comp (continuous_snd.comp euc4ToEuc2ProdCLE_s3a.continuous))).mem_nhds
      (by show ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2‖ < 1 + 1 / 16
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp v.2) (by norm_num))
  have hv_le : ‖v.1‖ ≤ 1 + 1 / 16 := (mem_closedBall_zero_iff.mp v.2).trans (by norm_num)
  have hux : unitVec3 x.1 = x.1 := unitVec3_of_mem_sphere x.2
  have hfst_tend : Tendsto (fun z : Euc4 => (euc4ToEuc2Prod z).1)
      (𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) (𝓝 (sphereLocalCoord4D x)) := by
    have h : Tendsto (fun z : Euc4 => (euc4ToEuc2Prod z).1)
        (𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
        (𝓝 (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) :=
      (continuous_fst.comp euc4ToEuc2ProdCLE_s3a.continuous).continuousAt
    rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h
  by_cases hN : 9 / 16 < x.1 2
  · let x₁ : SphereS2 := ⟨doubleCapNorth x.1, doubleCapNorth_mem_sphere hN⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapNorth_local_pos_diffeo x hN
    refine hzone_bij gPos hgPos_bij x₁ τ ?_ hτ_pt hτ_cd hτ_det ?_
    · change N.extMapRaw (x.1, v.1) = gPos.framing (x₁, v)
      have hz : 9 / 16 < (unitVec3 x.1) 2 := by rw [hux]; exact hN
      have h1 := N.extMapRaw_eq_north (p := (x.1, v.1)) (hne_s x.1 x.2) hz hv_le
      rw [hux] at h1; rw [h1]; exact gPos.extMap_eq x₁ v
    · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
          9 / 16 < (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 :=
        (isOpen_Ioi.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioi]; rw [hz0_eq]; exact hN)
      have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
          doubleCapNorth (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
            sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
        hfst_tend.eventually hτ_ev
      filter_upwards [h1, h2, hv_nhds] with z hz1 hz2 hzv
      change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
      have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
      have hu := unitVec3_of_mem_sphere hm
      have hzz : 9 / 16 < (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 := by rw [hu]; exact hz1
      have heq := N.extMapRaw_eq_north (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (hne_s _ hm) hzz hzv.le
      rw [hu] at heq; rw [heq, hz2]
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · push Not at hN
    by_cases hS : x.1 2 < -9 / 16
    · let x₁ : SphereS2 := ⟨doubleCapSouth x.1, doubleCapSouth_mem_sphere hS⟩
      obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapSouth_local_pos_diffeo x hS
      refine hzone_bij gNeg hgNeg_bij x₁ τ ?_ hτ_pt hτ_cd hτ_det ?_
      · change N.extMapRaw (x.1, v.1) = gNeg.framing (x₁, v)
        have hz : (unitVec3 x.1) 2 < -9 / 16 := by rw [hux]; exact hS
        have h1 := N.extMapRaw_eq_south (p := (x.1, v.1)) (hne_s x.1 x.2) hz hv_le
        rw [hux] at h1; rw [h1]; exact gNeg.extMap_eq x₁ v
      · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
            (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 < -9 / 16 :=
          (isOpen_Iio.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Iio]; rw [hz0_eq]; exact hS)
        have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
            doubleCapSouth (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
              sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
          hfst_tend.eventually hτ_ev
        filter_upwards [h1, h2, hv_nhds] with z hz1 hz2 hzv
        change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
        have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
        have hu := unitVec3_of_mem_sphere hm
        have hzz : (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 < -9 / 16 := by rw [hu]; exact hz1
        have heq := N.extMapRaw_eq_south (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (hne_s _ hm) hzz hzv.le
        rw [hu] at heq; rw [heq, hz2]
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · push Not at hS
      by_cases hM : |x.1 2| < 7 / 16
      · let x₁ : SphereS2 := ⟨doubleBeltMid x.1, doubleBeltMid_mem_sphere hM⟩
        obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleBeltMid_local_pos_diffeo x hM
        refine hzone_bij L hL_bij x₁ τ ?_ hτ_pt hτ_cd hτ_det ?_
        · change N.extMapRaw (x.1, v.1) = L.framing (x₁, v)
          have hz1 : -7 / 16 < (unitVec3 x.1) 2 := by rw [hux]; linarith [(abs_lt.mp hM).1]
          have hz2 : (unitVec3 x.1) 2 < 7 / 16 := by rw [hux]; exact (abs_lt.mp hM).2
          have h1 := N.extMapRaw_eq_mid (p := (x.1, v.1)) (hne_s x.1 x.2) hz1 hz2 hv_le
          rw [hux] at h1; rw [h1]; exact L.extMap_eq x₁ v
        · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
              (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16) :=
            (isOpen_Ioo.preimage hparam_cont).mem_nhds (by
              simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact ⟨by linarith [(abs_lt.mp hM).1], (abs_lt.mp hM).2⟩)
          have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
              doubleBeltMid (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
                sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
            hfst_tend.eventually hτ_ev
          filter_upwards [h1, h2, hv_nhds] with z hz1 hz2 hzv
          change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
          have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
          have hu := unitVec3_of_mem_sphere hm
          have hzz1 : -7 / 16 < (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 := by rw [hu]; exact hz1.1
          have hzz2 : (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 < 7 / 16 := by rw [hu]; exact hz1.2
          have heq := N.extMapRaw_eq_mid (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (hne_s _ hm) hzz1 hzz2 hzv.le
          rw [hu] at heq; rw [heq, hz2]
          dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · push Not at hM
        by_cases hpos : 0 ≤ x.1 2
        · have hlo : 7 / 16 ≤ x.1 2 := by rwa [abs_of_nonneg hpos] at hM
          have hfr : D.framing (x, v) = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (x.1, v.1)) := by
            change N.extMapRaw (x.1, v.1) = _
            have hz1 : 23 / 64 < (unitVec3 x.1) 2 := by rw [hux]; linarith
            have hz2 : (unitVec3 x.1) 2 < 41 / 64 := by rw [hux]; linarith
            have h1 := N.extMapRaw_eq_neck1 (p := (x.1, v.1)) (hne_s x.1 x.2) hz1 hz2 hv_le
            rw [hux] at h1; exact h1
          have hev : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))]
              (chartAt Euc4 (N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (x.1, v.1))) ∘
                fun z : Euc4 => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁
                  (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := by
            have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
                (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (23 / 64 : ℝ) (41 / 64) :=
              (isOpen_Ioo.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact ⟨by linarith, by linarith⟩)
            filter_upwards [h1, hv_nhds] with z hz hzv
            simp only [Function.comp_apply, hfr]; congr 1
            change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
            have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
            have hu := unitVec3_of_mem_sphere hm
            have hzz1 : 23 / 64 < (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 := by rw [hu]; exact hz.1
            have hzz2 : (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 < 41 / 64 := by rw [hu]; exact hz.2
            have heq := N.extMapRaw_eq_neck1 (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (hne_s _ hm) hzz1 hzz2 hzv.le
            rw [hu] at heq; exact heq
          rw [hev.fderiv_eq]; exact N.neck₁_bij (x, v) (abs_le.mpr ⟨by linarith, by linarith⟩)
        · push Not at hpos
          have hhi : x.1 2 ≤ -7 / 16 := by rw [abs_of_neg hpos] at hM; linarith
          have hfr : D.framing (x, v) = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (x.1, v.1)) := by
            change N.extMapRaw (x.1, v.1) = _
            have hz1 : -41 / 64 < (unitVec3 x.1) 2 := by rw [hux]; linarith
            have hz2 : (unitVec3 x.1) 2 < -23 / 64 := by rw [hux]; linarith
            have h1 := N.extMapRaw_eq_neck2 (p := (x.1, v.1)) (hne_s x.1 x.2) hz1 hz2 hv_le
            rw [hux] at h1; exact h1
          have hev : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))]
              (chartAt Euc4 (N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (x.1, v.1))) ∘
                fun z : Euc4 => N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂
                  (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := by
            have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
                (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (-41 / 64 : ℝ) (-23 / 64) :=
              (isOpen_Ioo.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact ⟨by linarith, by linarith⟩)
            filter_upwards [h1, hv_nhds] with z hz hzv
            simp only [Function.comp_apply, hfr]; congr 1
            change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
            have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
            have hu := unitVec3_of_mem_sphere hm
            have hzz1 : -41 / 64 < (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 := by rw [hu]; exact hz.1
            have hzz2 : (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2 < -23 / 64 := by rw [hu]; exact hz.2
            have heq := N.extMapRaw_eq_neck2 (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) (hne_s _ hm) hzz1 hzz2 hzv.le
            rw [hu] at heq; exact heq
          rw [hev.fderiv_eq]; exact N.neck₂_bij (x, v) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- **Exact Algebraic Intersection Additivity for `SmoothDoubleTubeNeckData`**! -/
theorem smoothDoubleTube_algebraic_duality_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {X : Type*} (α : X → M) (α_loc : X → Euc 2 → M) (x_coord : X → Euc 2)
    (hα_loc_eq : ∀ a : X, α_loc a (x_coord a) = α a)
    (hAvoidNeck₁ : ∀ (a : X) (w : SphereS2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
      α a ≠ N.toAnnularCInfFramedSphere.core w)
    (hAvoidNeck₂ : ∀ (a : X) (w : SphereS2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
      α a ≠ N.toAnnularCInfFramedSphere.core w)
    (hL_mid : ∀ (a : X) (w : SphereS2), α a = L.core w → |w.1 2| < 3 / 4)
    (hgPos_north : ∀ (a : X) (w : SphereS2), α a = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w → -1 / 4 < w.1 2)
    (hgNeg_south : ∀ (a : X) (w : SphereS2), α a = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w → w.1 2 < 1 / 4)
    (hfinL : {p : X × SphereS2 | α p.1 = L.core p.2}.Finite)
    (hfinP : {p : X × SphereS2 | α p.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core p.2}.Finite)
    (hfinN : {p : X × SphereS2 | α p.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core p.2}.Finite) :
    let D := N.toAnnularCInfFramedSphere
    let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
    let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
    ∃ (hfinD : {p : X × SphereS2 | α p.1 = D.core p.2}.Finite),
      (∀ p : X × SphereS2, α p.1 = D.core p.2 →
        (∃ w : SphereS2, α p.1 = L.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D L w)
            (x_coord p.1) (sphereLocalCoord4D w)) ∨
        (∃ w : SphereS2, α p.1 = gPos.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D gPos w)
            (x_coord p.1) (sphereLocalCoord4D w)) ∨
        (∃ w : SphereS2, α p.1 = gNeg.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D gNeg w)
            (x_coord p.1) (sphereLocalCoord4D w))) ∧
      (let : Fintype {p : X × SphereS2 | α p.1 = D.core p.2} := hfinD.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = L.core p.2} := hfinL.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = gPos.core p.2} := hfinP.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = gNeg.core p.2} := hfinN.fintype
       (∑ p : {p : X × SphereS2 | α p.1 = D.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D D p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
       (∑ p : {p : X × SphereS2 | α p.1 = L.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D L p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
       (∑ p : {p : X × SphereS2 | α p.1 = gPos.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D gPos p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
       (∑ p : {p : X × SphereS2 | α p.1 = gNeg.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D gNeg p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2))) := by
  classical
  intro D gPos gNeg
  have hne_s : ∀ q : Euc 3, q ∈ SphereS2 → q ≠ 0 := fun q hq h0 => by
    have hn := mem_sphere_zero_iff_norm.mp hq; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hsign_zone : ∀ (S : AnnularCInfFramedSphere M K) (a : X) (w w₁ : SphereS2) (τ : Euc 2 → Euc 2),
      α a = S.core w₁ → τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ →
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) →
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap →
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w),
        annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D S w₁ (τ u)) →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
        manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D S w₁) (x_coord a) (sphereLocalCoord4D w₁) := by
    intro S a w w₁ τ hhit hτ_pt hτ_cd hτ_det hev
    let e := chartAt Euc4 (α_loc a (x_coord a))
    unfold manifoldTransverseSign4D; dsimp only; congr 1
    have hfd_eq : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D D w) (sphereLocalCoord4D w) =
        fderiv ℝ ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) (sphereLocalCoord4D w) :=
      Filter.EventuallyEq.fderiv_eq (hev.mono fun u hu => congrArg e hu)
    have hts1 : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α_loc a)
        (e ∘ annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α_loc a)
        ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) (x_coord a) (sphereLocalCoord4D w) := by
      unfold transverseSign transverseDiffMap; rw [hfd_eq]
    rw [hts1]
    have hsrc : annularSphereLocalCoreMap4D S w₁ (sphereLocalCoord4D w₁) ∈ e.source := by
      rw [annularSphereLocalCoreMap4D_apply_coord, ← hhit, ← hα_loc_eq a]; exact mem_chart_source Euc4 _
    have hS_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D S w₁) (sphereLocalCoord4D w₁) := by
      have hmd := (contMDiff_annularSphereLocalCoreMap4D S w₁).contMDiffAt (x := sphereLocalCoord4D w₁)
      have hc := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α_loc a (x_coord a)))).contMDiffAt
        (e.open_source.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (sphereLocalCoord4D w₁) hmd)).differentiableAt (by simp)
    rw [transverseSign_comp_diffeo_right_a5d (hτ_pt.symm ▸ hS_diff) (hτ_cd.differentiableAt (by simp)),
      ite_eq_left hτ_det, one_mul, hτ_pt]
  have h0_le : ‖(0 : Euc 2)‖ ≤ 1 + 1 / 16 := by rw [norm_zero]; norm_num
  have hD_north : ∀ (w : SphereS2) (hw : 9 / 16 < w.1 2),
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz : 9 / 16 < (unitVec3 w.1) 2 := by rw [hu]; exact hw
    have h1 := N.extMapRaw_eq_north (p := (w.1, 0)) (hne_s w.1 w.2) hz h0_le
    rw [hu] at h1; rw [h1]
    exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_mid : ∀ (w : SphereS2) (hw : |w.1 2| < 7 / 16),
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ := fun w hw => by
    have h := abs_lt.mp hw
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz1 : -7 / 16 < (unitVec3 w.1) 2 := by rw [hu]; linarith [h.1]
    have hz2 : (unitVec3 w.1) 2 < 7 / 16 := by rw [hu]; exact h.2
    have h1 := N.extMapRaw_eq_mid (p := (w.1, 0)) (hne_s w.1 w.2) hz1 hz2 h0_le
    rw [hu] at h1; rw [h1]
    exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_south : ∀ (w : SphereS2) (hw : w.1 2 < -9 / 16),
      D.core w = gNeg.core ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz : (unitVec3 w.1) 2 < -9 / 16 := by rw [hu]; exact hw
    have h1 := N.extMapRaw_eq_south (p := (w.1, 0)) (hne_s w.1 w.2) hz h0_le
    rw [hu] at h1; rw [h1]
    exact gNeg.extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hsign_north : ∀ (a : X) (w : SphereS2) (hw : 9 / 16 < w.1 2), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D gPos ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapNorth_local_pos_diffeo w hw
    refine hsign_zone gPos a w w₁ τ (hhit.trans (hD_north w hw)) hτ_pt hτ_cd hτ_det ?_
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), 9 / 16 < (sphereLocalParam4D w u) 2 :=
      (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change 9 / 16 < (sphereLocalParam4D w (sphereLocalCoord4D w)) 2; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gPos.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz : 9 / 16 < (unitVec3 (sphereLocalParam4D w u)) 2 := by rw [hu]; exact hu1
    have h1 := N.extMapRaw_eq_north (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz h0_le
    rw [hu] at h1; rw [h1, hu2]
  have hsign_mid : ∀ (a : X) (w : SphereS2) (hw : |w.1 2| < 7 / 16), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D L ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleBeltMid_local_pos_diffeo w hw
    refine hsign_zone L a w w₁ τ (hhit.trans (hD_mid w hw)) hτ_pt hτ_cd hτ_det ?_
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16) :=
      (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 ∈ Ioo _ _
            rw [sphereLocalParam4D_apply_coord]; exact ⟨by linarith [(abs_lt.mp hw).1], (abs_lt.mp hw).2⟩)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = L.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz1 : -7 / 16 < (unitVec3 (sphereLocalParam4D w u)) 2 := by rw [hu]; exact hu1.1
    have hz2 : (unitVec3 (sphereLocalParam4D w u)) 2 < 7 / 16 := by rw [hu]; exact hu1.2
    have h1 := N.extMapRaw_eq_mid (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz1 hz2 h0_le
    rw [hu] at h1; rw [h1, hu2]
  have hsign_south : ∀ (a : X) (w : SphereS2) (hw : w.1 2 < -9 / 16), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D gNeg ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapSouth_local_pos_diffeo w hw
    refine hsign_zone gNeg a w w₁ τ (hhit.trans (hD_south w hw)) hτ_pt hτ_cd hτ_det ?_
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 < -9 / 16 :=
      (isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 < -9 / 16; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gNeg.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz : (unitVec3 (sphereLocalParam4D w u)) 2 < -9 / 16 := by rw [hu]; exact hu1
    have h1 := N.extMapRaw_eq_south (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz h0_le
    rw [hu] at h1; rw [h1, hu2]
  -- Exact bijections for the 3 open zones
  have hinv_north_ex : ∀ w' : SphereS2, -1 / 4 < w'.1 2 →
      ∃ w : SphereS2, 5 / 8 < w.1 2 ∧ doubleCapNorth w.1 = w'.1 := fun w' hw' => by
    have hw'_le1 : w'.1 2 ≤ 1 := (abs_le.mp (by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w'.1 (2 : Fin 3)).trans
        (mem_sphere_zero_iff_norm.mp w'.2).le)).2
    have h58 : doubleCapLatNorth (5 / 8) = -1 / 4 := by rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
    have h1 : doubleCapLatNorth 1 = 1 := by rw [doubleCapLatNorth_of_ge (by norm_num)]; norm_num
    rcases intermediate_value_Icc (a := (5 / 8 : ℝ)) (b := 1) (by norm_num)
      contDiff_doubleCapLatNorth.continuous.continuousOn
      (show w'.1 2 ∈ Icc (doubleCapLatNorth (5 / 8)) (doubleCapLatNorth 1) from ⟨by linarith [h58], by linarith [h1]⟩)
      with ⟨z, ⟨hz1, hz2⟩, hz_eq⟩
    have hz58 : 5 / 8 < z := lt_of_le_of_ne hz1 (fun heq => by rw [← heq, h58] at hz_eq; linarith)
    have hsc_pos : 0 < doubleCapScaleNorth z := doubleCapScaleNorth_pos (by linarith)
    let w_vec : Euc 3 := WithLp.toLp 2 ![w'.1 0 / doubleCapScaleNorth z, w'.1 1 / doubleCapScaleNorth z, z]
    have hw_mem : w_vec ∈ SphereS2 := by
      have hsq' : w'.1 0 ^ 2 + w'.1 1 ^ 2 = 1 - w'.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [w_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hsum : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 + z ^ 2 = 1 := by
        have hsq := doubleCapScaleNorth_sq (by linarith) hz2
        have h1' : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 =
            (1 - doubleCapLatNorth z ^ 2) / doubleCapScaleNorth z ^ 2 := by
          rw [hz_eq, ← hsq']; field_simp [hsc_pos.ne']
        rw [h1', ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
      rw [hsum, Real.sqrt_one]
    refine ⟨⟨w_vec, hw_mem⟩, hz58, PiLp.ext fun i => match i with
      | 0 => by simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
      | 1 => by simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
      | 2 => by simp [doubleCapNorth, w_vec, hz_eq]⟩
  have hinv_mid_ex : ∀ w' : SphereS2, |w'.1 2| < 3 / 4 →
      ∃ w : SphereS2, |w.1 2| < 3 / 8 ∧ doubleBeltMid w.1 = w'.1 := fun w' hw' => by
    let z : ℝ := w'.1 2 / 2
    have hz_abs : |z| < 3 / 8 := by have h := abs_lt.mp hw'; dsimp only [z]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsc_pos : 0 < doubleBeltScale z := doubleBeltScale_pos (by linarith)
    let w_vec : Euc 3 := WithLp.toLp 2 ![w'.1 0 / doubleBeltScale z, w'.1 1 / doubleBeltScale z, z]
    have hw_mem : w_vec ∈ SphereS2 := by
      have hsq' : w'.1 0 ^ 2 + w'.1 1 ^ 2 = 1 - w'.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [w_vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hsum : (w'.1 0 / doubleBeltScale z) ^ 2 + (w'.1 1 / doubleBeltScale z) ^ 2 + z ^ 2 = 1 := by
        have hsq := doubleBeltScale_sq (by linarith : |z| < 7 / 16)
        have h1' : (w'.1 0 / doubleBeltScale z) ^ 2 + (w'.1 1 / doubleBeltScale z) ^ 2 =
            (1 - (2 * z) ^ 2) / doubleBeltScale z ^ 2 := by
          have hz2 : 2 * z = w'.1 2 := by dsimp only [z]; ring
          rw [hz2, ← hsq']; field_simp [hsc_pos.ne']
        rw [h1', ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
      rw [hsum, Real.sqrt_one]
    refine ⟨⟨w_vec, hw_mem⟩, hz_abs, PiLp.ext fun i => match i with
      | 0 => by simp [doubleBeltMid, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
      | 1 => by simp [doubleBeltMid, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
      | 2 => by simp [doubleBeltMid, w_vec, z]; ring⟩
  have hinv_south_ex : ∀ w' : SphereS2, w'.1 2 < 1 / 4 →
      ∃ w : SphereS2, w.1 2 < -5 / 8 ∧ doubleCapSouth w.1 = w'.1 := fun w' hw' => by
    obtain ⟨wr, hwr, hEq⟩ := hinv_north_ex (reflectZSphereS2 w') (by change -1 / 4 < -w'.1 2; linarith)
    refine ⟨reflectZSphereS2 wr, by change -wr.1 2 < -5 / 8; linarith, ?_⟩
    change reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE (reflectZEuc3CLE wr.1))) = w'.1
    have hr : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
      PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
    rw [hr, hEq]; exact hr w'.1
  have hinj_north : ∀ w₁ w₂ : SphereS2, 5 / 8 < w₁.1 2 → 5 / 8 < w₂.1 2 →
      doubleCapNorth w₁.1 = doubleCapNorth w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hz : w₁.1 2 = w₂.1 2 := strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hEq)
    have hsc := (doubleCapScaleNorth_pos (by linarith : 9 / 16 < w₁.1 2)).ne'
    have h0 : w₁.1 0 = w₂.1 0 := mul_left_cancel₀ hsc (by
      have h := congrArg (fun x : Euc 3 => x 0) hEq; simpa [doubleCapNorth, hz] using h)
    have h1' : w₁.1 1 = w₂.1 1 := mul_left_cancel₀ hsc (by
      have h := congrArg (fun x : Euc 3 => x 1) hEq; simpa [doubleCapNorth, hz] using h)
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1' | 2 => hz)
  have hinj_mid : ∀ w₁ w₂ : SphereS2, |w₁.1 2| < 3 / 8 → |w₂.1 2| < 3 / 8 →
      doubleBeltMid w₁.1 = doubleBeltMid w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hz : w₁.1 2 = w₂.1 2 := by
      have h := congrArg (fun x : Euc 3 => x 2) hEq
      simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h; linarith
    have hsc := (doubleBeltScale_pos (by linarith : |w₁.1 2| < 7 / 16)).ne'
    have h0 : w₁.1 0 = w₂.1 0 := mul_left_cancel₀ hsc (by
      have h := congrArg (fun x : Euc 3 => x 0) hEq; simpa [doubleBeltMid, hz] using h)
    have h1' : w₁.1 1 = w₂.1 1 := mul_left_cancel₀ hsc (by
      have h := congrArg (fun x : Euc 3 => x 1) hEq; simpa [doubleBeltMid, hz] using h)
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1' | 2 => hz)
  have hinj_south : ∀ w₁ w₂ : SphereS2, w₁.1 2 < -5 / 8 → w₂.1 2 < -5 / 8 →
      doubleCapSouth w₁.1 = doubleCapSouth w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hr := hinj_north (reflectZSphereS2 w₁) (reflectZSphereS2 w₂)
      (by change 5 / 8 < -w₁.1 2; linarith) (by change 5 / 8 < -w₂.1 2; linarith) (reflectZEuc3CLE.injective hEq)
    rw [← reflectZSphereS2_invol w₁, ← reflectZSphereS2_invol w₂, hr]
  have hzone_trichot : ∀ p : X × SphereS2, α p.1 = D.core p.2 →
      |p.2.1 2| < 3 / 8 ∨ 5 / 8 < p.2.1 2 ∨ p.2.1 2 < -5 / 8 := fun p hp => by
    by_cases h1 : 5 / 8 < p.2.1 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : 3 / 8 ≤ p.2.1 2
      · exact False.elim (hAvoidNeck₁ p.1 p.2 (abs_le.mpr ⟨by linarith, by linarith⟩) hp)
      · by_cases h3 : -3 / 8 < p.2.1 2
        · exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
        · by_cases h4 : -5 / 8 ≤ p.2.1 2
          · exact False.elim (hAvoidNeck₂ p.1 p.2 (abs_le.mpr ⟨by linarith, by linarith⟩) hp)
          · exact Or.inr (Or.inr (by linarith))
  let SD := {p : X × SphereS2 | α p.1 = D.core p.2}
  let SL := {p : X × SphereS2 | α p.1 = L.core p.2}
  let SP := {p : X × SphereS2 | α p.1 = gPos.core p.2}
  let SN := {p : X × SphereS2 | α p.1 = gNeg.core p.2}
  let toSum : SD → (SL ⊕ SP) ⊕ SN := fun q =>
    if hM : |q.1.2.1 2| < 3 / 8 then
      Sum.inl (Sum.inl ⟨(q.1.1, ⟨doubleBeltMid q.1.2.1, doubleBeltMid_mem_sphere (by linarith)⟩),
        q.2.trans (hD_mid q.1.2 (by linarith))⟩)
    else if hP : 5 / 8 < q.1.2.1 2 then
      Sum.inl (Sum.inr ⟨(q.1.1, ⟨doubleCapNorth q.1.2.1, doubleCapNorth_mem_sphere (by linarith)⟩),
        q.2.trans (hD_north q.1.2 (by linarith))⟩)
    else
      have hS : q.1.2.1 2 < -5 / 8 := (hzone_trichot q.1 q.2).resolve_left hM |>.resolve_left hP
      Sum.inr ⟨(q.1.1, ⟨doubleCapSouth q.1.2.1, doubleCapSouth_mem_sphere (by linarith)⟩),
        q.2.trans (hD_south q.1.2 (by linarith))⟩
  let fromSum : (SL ⊕ SP) ⊕ SN → SD := fun s =>
    match s with
    | Sum.inl (Sum.inl q) =>
      let h := hinv_mid_ex q.1.2 (hL_mid q.1.1 q.1.2 q.2)
      let w := h.choose; have hw := h.choose_spec
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w; rw [hD_mid w (by linarith [hw.1])]
        have : (⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith [hw.1])⟩ : SphereS2) = q.1.2 := Subtype.ext hw.2
        rw [this]; exact q.2⟩
    | Sum.inl (Sum.inr q) =>
      let h := hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2)
      let w := h.choose; have hw := h.choose_spec
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w; rw [hD_north w (by linarith [hw.1])]
        have : (⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith [hw.1])⟩ : SphereS2) = q.1.2 := Subtype.ext hw.2
        rw [this]; exact q.2⟩
    | Sum.inr q =>
      let h := hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2)
      let w := h.choose; have hw := h.choose_spec
      have hw1 : w.1 2 < -5 / 8 := hw.1
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w; rw [hD_south w (by linarith [hw1])]
        have : (⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith [hw1])⟩ : SphereS2) = q.1.2 := Subtype.ext hw.2
        rw [this]; exact q.2⟩
  let eAll : SD ≃ (SL ⊕ SP) ⊕ SN :=
    { toFun := toSum, invFun := fromSum
      left_inv := fun q => by
        dsimp only [toSum]; split_ifs with hM hP
        · dsimp only [fromSum]; apply Subtype.ext; refine Prod.ext rfl ?_
          have hw := (hinv_mid_ex ⟨doubleBeltMid q.1.2.1, doubleBeltMid_mem_sphere (by linarith)⟩
            (hL_mid q.1.1 _ (q.2.trans (hD_mid q.1.2 (by linarith))))).choose_spec
          exact hinj_mid _ q.1.2 hw.1 hM hw.2
        · dsimp only [fromSum]; apply Subtype.ext; refine Prod.ext rfl ?_
          have hw := (hinv_north_ex ⟨doubleCapNorth q.1.2.1, doubleCapNorth_mem_sphere (by linarith)⟩
            (hgPos_north q.1.1 _ (q.2.trans (hD_north q.1.2 (by linarith))))).choose_spec
          exact hinj_north _ q.1.2 hw.1 hP hw.2
        · have hS : q.1.2.1 2 < -5 / 8 := (hzone_trichot q.1 q.2).resolve_left hM |>.resolve_left hP
          dsimp only [fromSum]; apply Subtype.ext; refine Prod.ext rfl ?_
          have hw := (hinv_south_ex ⟨doubleCapSouth q.1.2.1, doubleCapSouth_mem_sphere (by linarith)⟩
            (hgNeg_south q.1.1 _ (q.2.trans (hD_south q.1.2 (by linarith))))).choose_spec
          exact hinj_south _ q.1.2 hw.1 hS hw.2
      right_inv := fun s => by
        rcases s with (q | q) | q
        · dsimp only [fromSum, toSum]
          have hw := (hinv_mid_ex q.1.2 (hL_mid q.1.1 q.1.2 q.2)).choose_spec
          rw [dite_eq_left hw.1]; congr 2; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2))
        · dsimp only [fromSum, toSum]
          have hw := (hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2)).choose_spec
          have hnotM : ¬ |(hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2)).choose.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw.1])]; linarith [hw.1]
          rw [dite_eq_right hnotM, dite_eq_left hw.1]; congr 2; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2))
        · dsimp only [fromSum, toSum]
          have hw := (hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2)).choose_spec
          have hnotM : ¬ |(hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2)).choose.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
          have hnotP : ¬ 5 / 8 < (hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2)).choose.1 2 := by linarith [hw.1]
          rw [dite_eq_right hnotM, dite_eq_right hnotP]; congr 1; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2)) }
  have : Finite SL := hfinL.to_subtype
  have : Finite SP := hfinP.to_subtype
  have : Finite SN := hfinN.to_subtype
  have hfinD : SD.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ eAll.symm)
  refine ⟨hfinD, fun p hp => ?_, ?_⟩
  · rcases hzone_trichot p hp with hM | hP | hS
    · left; exact ⟨⟨doubleBeltMid p.2.1, doubleBeltMid_mem_sphere (by linarith)⟩,
        hp.trans (hD_mid p.2 (by linarith)), hsign_mid p.1 p.2 (by linarith) hp⟩
    · right; left; exact ⟨⟨doubleCapNorth p.2.1, doubleCapNorth_mem_sphere (by linarith)⟩,
        hp.trans (hD_north p.2 (by linarith)), hsign_north p.1 p.2 (by linarith) hp⟩
    · right; right; exact ⟨⟨doubleCapSouth p.2.1, doubleCapSouth_mem_sphere (by linarith)⟩,
        hp.trans (hD_south p.2 (by linarith)), hsign_south p.1 p.2 (by linarith) hp⟩
  · letI : Fintype SD := hfinD.fintype; letI : Fintype SL := hfinL.fintype
    letI : Fintype SP := hfinP.fintype; letI : Fintype SN := hfinN.fintype
    let fSum : (SL ⊕ SP) ⊕ SN → ℤ := fun s =>
      match s with
      | Sum.inl (Sum.inl q) =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D L q.1.2) (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
      | Sum.inl (Sum.inr q) =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2) (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
      | Sum.inr q =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2) (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
    have hcongr : ∀ q : SD,
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D D q.1.2) (x_coord q.1.1) (sphereLocalCoord4D q.1.2) =
          fSum (eAll q) := fun q => by
      change _ = fSum (toSum q); dsimp only [toSum]; split_ifs with hM hP
      · exact hsign_mid q.1.1 q.1.2 (by linarith) q.2
      · exact hsign_north q.1.1 q.1.2 (by linarith) q.2
      · exact hsign_south q.1.1 q.1.2 (by linarith [(hzone_trichot q.1 q.2).resolve_left hM |>.resolve_left hP]) q.2
    calc (∑ q : SD, manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D D q.1.2)
            (x_coord q.1.1) (sphereLocalCoord4D q.1.2))
        = ∑ q : SD, fSum (eAll q) := Finset.sum_congr rfl fun q _ => hcongr q
      _ = ∑ s : (SL ⊕ SP) ⊕ SN, fSum s := Equiv.sum_comp eAll fSum
      _ = _ := by simp only [Fintype.sum_sum_type, fSum]; convert rfl

end Part2BijectiveAndDuality

/-! ## Part 3 — Exact Zero Self-Intersection for Immersed Partner Spheres `G` -/

section Part3ImmersedSelfIntersection

/-- Helper: symmetry of `manifoldTransverseSign4D` in 4D (`2 + 2 = 4`, even permutation of 4 columns!). -/
lemma manifoldTransverseSign4D_symm_s3a
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2) (hEq : α x = β y) :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient β α y x :=
  (manifoldTransverseSign4D_swap_s3b orient hEq).symm

private noncomputable def doubleBeltMidZoneEquiv :
    {w : SphereS2 | |w.1 2| < 3 / 8} ≃ {w' : SphereS2 | |w'.1 2| < 3 / 4} :=
  { toFun := fun w =>
      have hw : |w.1.1 2| < 3 / 8 := w.2
      ⟨⟨doubleBeltMid w.1.1, doubleBeltMid_mem_sphere (by linarith)⟩, by
        change |2 * w.1.1 2| < 3 / 4; rw [abs_mul, abs_of_pos two_pos]; linarith⟩
    invFun := fun w' =>
      let z := w'.1.1 2 / 2
      have hw' : |w'.1.1 2| < 3 / 4 := w'.2
      have hz_abs : |z| < 3 / 8 := by have h := abs_lt.mp hw'; dsimp only [z]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsc_pos : 0 < doubleBeltScale z := doubleBeltScale_pos (by linarith)
      ⟨⟨WithLp.toLp 2 ![w'.1.1 0 / doubleBeltScale z, w'.1.1 1 / doubleBeltScale z, z], by
        have hsq' : w'.1.1 0 ^ 2 + w'.1.1 1 ^ 2 = 1 - w'.1.1 2 ^ 2 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.1.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have hsum : (w'.1.1 0 / doubleBeltScale z) ^ 2 + (w'.1.1 1 / doubleBeltScale z) ^ 2 + z ^ 2 = 1 := by
          have hsq := doubleBeltScale_sq (by linarith : |z| < 7 / 16)
          have h1' : (w'.1.1 0 / doubleBeltScale z) ^ 2 + (w'.1.1 1 / doubleBeltScale z) ^ 2 =
              (1 - (2 * z) ^ 2) / doubleBeltScale z ^ 2 := by
            have hz2 : 2 * z = w'.1.1 2 := by dsimp only [z]; ring
            rw [hz2, ← hsq']; field_simp [hsc_pos.ne']
          rw [h1', ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
        rw [hsum, Real.sqrt_one]⟩, hz_abs⟩
    left_inv := fun w => by
      apply Subtype.ext; apply Subtype.ext; refine PiLp.ext fun i => ?_
      have hw : |w.1.1 2| < 3 / 8 := w.2
      have hsc := (doubleBeltScale_pos (by linarith : |w.1.1 2| < 7 / 16)).ne'
      match i with
      | 0 => simp [doubleBeltMid, mul_div_cancel_left₀ _ hsc]
      | 1 => simp [doubleBeltMid, mul_div_cancel_left₀ _ hsc]
      | 2 => simp [doubleBeltMid]
    right_inv := fun w' => by
      apply Subtype.ext; apply Subtype.ext; refine PiLp.ext fun i => ?_
      have hw' : |w'.1.1 2| < 3 / 4 := w'.2
      have hsc := (doubleBeltScale_pos (by have h := abs_lt.mp hw'; exact abs_lt.mpr ⟨by linarith, by linarith⟩ : |w'.1.1 2 / 2| < 7 / 16)).ne'
      match i with
      | 0 => simp [doubleBeltMid, mul_div_cancel₀ _ hsc]
      | 1 => simp [doubleBeltMid, mul_div_cancel₀ _ hsc]
      | 2 => simp [doubleBeltMid]; ring }

private lemma doubleCapNorth_inv_ex (w' : SphereS2) (hw' : -1 / 4 < w'.1 2) :
    ∃ w : SphereS2, 5 / 8 < w.1 2 ∧ doubleCapNorth w.1 = w'.1 := by
  have hw'_le1 : w'.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w'.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w'.2).le)).2
  have h58 : doubleCapLatNorth (5 / 8) = -1 / 4 := by rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
  have h1 : doubleCapLatNorth 1 = 1 := by rw [doubleCapLatNorth_of_ge (by norm_num)]; norm_num
  rcases intermediate_value_Icc (a := (5 / 8 : ℝ)) (b := 1) (by norm_num)
    contDiff_doubleCapLatNorth.continuous.continuousOn
    (show w'.1 2 ∈ Icc (doubleCapLatNorth (5 / 8)) (doubleCapLatNorth 1) from ⟨by linarith [h58], by linarith [h1]⟩)
    with ⟨z, ⟨hz1, hz2⟩, hz_eq⟩
  have hz58 : 5 / 8 < z := lt_of_le_of_ne hz1 (fun heq => by rw [← heq, h58] at hz_eq; linarith)
  have hsc_pos : 0 < doubleCapScaleNorth z := doubleCapScaleNorth_pos (by linarith)
  let w_vec : Euc 3 := WithLp.toLp 2 ![w'.1 0 / doubleCapScaleNorth z, w'.1 1 / doubleCapScaleNorth z, z]
  have hw_mem : w_vec ∈ SphereS2 := by
    have hsq' : w'.1 0 ^ 2 + w'.1 1 ^ 2 = 1 - w'.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [w_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    have hsum : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 + z ^ 2 = 1 := by
      have hsq := doubleCapScaleNorth_sq (by linarith) hz2
      have h1' : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 =
          (1 - doubleCapLatNorth z ^ 2) / doubleCapScaleNorth z ^ 2 := by
        rw [hz_eq, ← hsq']; field_simp [hsc_pos.ne']
      rw [h1', ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
    rw [hsum, Real.sqrt_one]
  refine ⟨⟨w_vec, hw_mem⟩, hz58, PiLp.ext fun i => match i with
    | 0 => by simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 1 => by simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 2 => by simp [doubleCapNorth, w_vec, hz_eq]⟩

private lemma doubleCapNorth_inj_zone (w₁ w₂ : SphereS2) (h1 : 5 / 8 < w₁.1 2) (_h2 : 5 / 8 < w₂.1 2)
    (hEq : doubleCapNorth w₁.1 = doubleCapNorth w₂.1) : w₁ = w₂ := by
  have hz : w₁.1 2 = w₂.1 2 := strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hEq)
  have hsc := (doubleCapScaleNorth_pos (by linarith : 9 / 16 < w₁.1 2)).ne'
  have h0 : w₁.1 0 = w₂.1 0 := mul_left_cancel₀ hsc (by
    have h := congrArg (fun x : Euc 3 => x 0) hEq; simpa [doubleCapNorth, hz] using h)
  have h1' : w₁.1 1 = w₂.1 1 := mul_left_cancel₀ hsc (by
    have h := congrArg (fun x : Euc 3 => x 1) hEq; simpa [doubleCapNorth, hz] using h)
  exact Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1' | 2 => hz)

private noncomputable def doubleCapNorthZoneEquiv :
    {w : SphereS2 | 5 / 8 < w.1 2} ≃ {w' : SphereS2 | -1 / 4 < w'.1 2} :=
  { toFun := fun w =>
      have hw : 5 / 8 < w.1.1 2 := w.2
      ⟨⟨doubleCapNorth w.1.1, doubleCapNorth_mem_sphere (by linarith)⟩, by
        have h := strictMono_doubleCapLatNorth hw
        rw [doubleCapLatNorth_of_le (by norm_num)] at h; change -1 / 4 < doubleCapLatNorth (w.1.1 2); linarith⟩
    invFun := fun w' => ⟨(doubleCapNorth_inv_ex w'.1 w'.2).choose, (doubleCapNorth_inv_ex w'.1 w'.2).choose_spec.1⟩
    left_inv := fun w => by
      dsimp only
      have hw : 5 / 8 < w.1.1 2 := w.2
      have hw' : -1 / 4 < doubleCapLatNorth (w.1.1 2) := by
        have h := strictMono_doubleCapLatNorth hw
        rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith
      let w' : SphereS2 := ⟨doubleCapNorth w.1.1, doubleCapNorth_mem_sphere (by linarith)⟩
      have hex := (doubleCapNorth_inv_ex w' hw').choose_spec
      exact Subtype.ext (doubleCapNorth_inj_zone _ w.1 hex.1 hw hex.2)
    right_inv := fun w' => Subtype.ext (Subtype.ext (doubleCapNorth_inv_ex w'.1 w'.2).choose_spec.2) }

private noncomputable def doubleCapSouthZoneEquiv :
    {w : SphereS2 | w.1 2 < -5 / 8} ≃ {w' : SphereS2 | w'.1 2 < 1 / 4} :=
  { toFun := fun w =>
      have hw : w.1.1 2 < -5 / 8 := w.2
      ⟨⟨doubleCapSouth w.1.1, doubleCapSouth_mem_sphere (by linarith)⟩, by
        have h := strictMono_doubleCapLatNorth (by change 5 / 8 < -w.1.1 2; linarith)
        rw [doubleCapLatNorth_of_le (by norm_num)] at h
        change -doubleCapLatNorth (-w.1.1 2) < 1 / 4; linarith⟩
    invFun := fun w' =>
      have hw' : w'.1.1 2 < 1 / 4 := w'.2
      let r := doubleCapNorthZoneEquiv.symm ⟨reflectZSphereS2 w'.1, by change -1 / 4 < -w'.1.1 2; linarith⟩
      have hr : 5 / 8 < r.1.1 2 := r.2
      ⟨reflectZSphereS2 r.1, by change -r.1.1 2 < -5 / 8; linarith⟩
    left_inv := fun w => by
      apply Subtype.ext
      have hw : w.1.1 2 < -5 / 8 := w.2
      have h1 : doubleCapNorthZoneEquiv.symm ⟨reflectZSphereS2 ⟨doubleCapSouth w.1.1, doubleCapSouth_mem_sphere (by linarith)⟩,
          by change -1 / 4 < -(-doubleCapLatNorth (-w.1.1 2)); have h := strictMono_doubleCapLatNorth (by linarith : 5 / 8 < -w.1.1 2); rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith⟩ =
          ⟨reflectZSphereS2 w.1, by change 5 / 8 < -w.1.1 2; linarith⟩ := by
        apply doubleCapNorthZoneEquiv.injective; rw [doubleCapNorthZoneEquiv.apply_symm_apply]
        apply Subtype.ext; apply Subtype.ext
        change reflectZEuc3CLE (reflectZEuc3CLE (doubleCapNorth (reflectZSphereS2 w.1).1)) = doubleCapNorth (reflectZSphereS2 w.1).1
        exact PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
      change reflectZSphereS2 (doubleCapNorthZoneEquiv.symm _).1 = w.1
      rw [h1]; exact reflectZSphereS2_invol w.1
    right_inv := fun w' => by
      apply Subtype.ext; apply Subtype.ext
      have hw' : w'.1.1 2 < 1 / 4 := w'.2
      have hwr : -1 / 4 < (reflectZSphereS2 w'.1).1 2 := by change -1 / 4 < -w'.1.1 2; linarith
      let r := doubleCapNorthZoneEquiv.symm ⟨reflectZSphereS2 w'.1, hwr⟩
      have hr_eq : doubleCapNorth r.1.1 = (reflectZSphereS2 w'.1).1 :=
        congrArg (fun x : {w : SphereS2 | -1 / 4 < w.1 2} => x.1.1)
          (doubleCapNorthZoneEquiv.apply_symm_apply ⟨reflectZSphereS2 w'.1, hwr⟩)
      change reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE (reflectZEuc3CLE r.1.1))) = w'.1.1
      have hinv : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
        PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
      rw [hinv, hr_eq]; exact hinv w'.1.1 }

private lemma doubleBeltMidZoneEquiv_val (w : {w : SphereS2 | |w.1 2| < 3 / 8}) :
    (doubleBeltMidZoneEquiv w).1 =
      ⟨doubleBeltMid w.1.1, doubleBeltMid_mem_sphere (by have h : |w.1.1 2| < 3 / 8 := w.2; linarith)⟩ := rfl

private lemma doubleCapNorthZoneEquiv_val (w : {w : SphereS2 | 5 / 8 < w.1 2}) :
    (doubleCapNorthZoneEquiv w).1 =
      ⟨doubleCapNorth w.1.1, doubleCapNorth_mem_sphere (by have h : 5 / 8 < w.1.1 2 := w.2; linarith)⟩ := rfl

private lemma doubleCapSouthZoneEquiv_val (w : {w : SphereS2 | w.1 2 < -5 / 8}) :
    (doubleCapSouthZoneEquiv w).1 =
      ⟨doubleCapSouth w.1.1, doubleCapSouth_mem_sphere (by have h : w.1.1 2 < -5 / 8 := w.2; linarith)⟩ := rfl

set_option maxHeartbeats 1200000 in
/-- **Exact Zero Algebraic Self-Intersection for Immersed Partner Spheres `G`
(`smoothDoubleTube_immersed_self_intersection_zero_4d`)**:
Unlike the embedded-only version, accepts ANY finite self-transverse **IMMERSED** partner sphere `G`
whose parallel pushoffs `gPos = G.shiftFrame v₁ r₀` and `gNeg = (G.shiftFrame v₂ r₀).reverseOrientZ4D`
have finite transverse self- and mutual-crossings summing to `0`
(`∑self(gPos) + ∑self(gNeg) + ∑(gPos ∩ gNeg) + ∑(gNeg ∩ gPos) = 0`), while `L` is embedded and
satisfies `∑(L ∩ gPos) + ∑(L ∩ gNeg) = 0`! -/
theorem smoothDoubleTube_immersed_self_intersection_zero_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_inj : Function.Injective L.core)
    -- Closed necks have no self-intersections and avoid `L`, `gPos`, `gNeg`, and each other
    (hNeck₁_inj : Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w) {w | |w.1 2 - 1 / 2| ≤ 1 / 8})
    (hNeck₂_inj : Set.InjOn (fun w : SphereS2 => N.toAnnularCInfFramedSphere.core w) {w | |w.1 2 + 1 / 2| ≤ 1 / 8})
    (hNecks_disj : ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 → |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
      N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂)
    (hNeck₁_avoid_rest : ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂)
    (hNeck₂_avoid_rest : ∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      N.toAnnularCInfFramedSphere.core w₁ ≠ N.toAnnularCInfFramedSphere.core w₂)
    -- All crossings between `L`, `gPos`, `gNeg` stay inside the retained caps/belt
    (hLP_zone : ∀ wL wP : SphereS2, L.core wL = (G.shiftFrame v₁ r₀ hr₀ hb₁).core wP →
      |wL.1 2| < 3 / 4 ∧ -1 / 4 < wP.1 2)
    (hLN_zone : ∀ wL wN : SphereS2, L.core wL = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core wN →
      |wL.1 2| < 3 / 4 ∧ wN.1 2 < 1 / 4)
    (hPP_zone : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core w₁ = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w₂ →
      -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2)
    (hNN_zone : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w₁ = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w₂ →
      w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4)
    (hPN_zone : ∀ wP wN : SphereS2,
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core wP = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core wN →
      -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4)
    -- Finiteness, transversality, and algebraic cancellation of `L ∩ (gPos, gNeg)` and `(gPos, gNeg)` self/mutual crossings!
    (hfin_LP : {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
    (hfin_LN : {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite)
    (hfin_PP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
    (hfin_NN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite)
    (hfin_PN : {q : SphereS2 × SphereS2 | (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite)
    (htr_LP : ∀ q : SphereS2 × SphereS2, L.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htr_LN : ∀ q : SphereS2 × SphereS2, L.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htr_PP : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htr_NN : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htr_PN : ∀ q : SphereS2 × SphereS2,
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hsum_L :
      letI : Fintype {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hfin_LP.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2} := hfin_LN.fintype
      (∑ q : {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      (∑ q : {q : SphereS2 × SphereS2 | L.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)
    (hsum_G :
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hfin_PP.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2} := hfin_NN.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2} := hfin_PN.fintype
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      2 * (∑ q : {q : SphereS2 × SphereS2 | (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.1.1)
          (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) :
    let D := N.toAnnularCInfFramedSphere
    ∃ (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2}.Finite),
      (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → D.core q.1 = D.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1)
          (annularSphereLocalCoreMap4D D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2} := hfin.fintype
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2},
         manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1.1)
           (annularSphereLocalCoreMap4D D q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  classical
  intro D
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hne_s : ∀ q : Euc 3, q ∈ SphereS2 → q ≠ 0 := fun q hq h0 => by
    have hn := mem_sphere_zero_iff_norm.mp hq; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  -- Zone classification of any self-crossing `(w₁, w₂)` (`w₁ ≠ w₂`, `D.core w₁ = D.core w₂`)!
  have hzone_of : ∀ w : SphereS2,
      |w.1 2| < 3 / 8 ∨ 5 / 8 < w.1 2 ∨ w.1 2 < -5 / 8 ∨ |w.1 2 - 1 / 2| ≤ 1 / 8 ∨ |w.1 2 + 1 / 2| ≤ 1 / 8 := fun w => by
    by_cases h1 : 5 / 8 < w.1 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : 3 / 8 ≤ w.1 2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))))
      · by_cases h3 : -3 / 8 < w.1 2
        · exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
        · by_cases h4 : -5 / 8 ≤ w.1 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))))
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
  have hno_neck : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → D.core q.1 = D.core q.2 →
      (|q.1.1 2| < 3 / 8 ∨ 5 / 8 < q.1.1 2 ∨ q.1.1 2 < -5 / 8) ∧
      (|q.2.1 2| < 3 / 8 ∨ 5 / 8 < q.2.1 2 ∨ q.2.1 2 < -5 / 8) := fun q hne hEq => by
    have hnot1 : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ → D.core w₁ = D.core w₂ →
        ¬ (|w₁.1 2 - 1 / 2| ≤ 1 / 8) ∧ ¬ (|w₁.1 2 + 1 / 2| ≤ 1 / 8) := fun w₁ w₂ hne' hEq' => by
      constructor
      · intro h1
        rcases hzone_of w₂ with hM | hP | hS | hN1 | hN2
        · exact hNeck₁_avoid_rest w₁ w₂ h1 (Or.inl hM) hEq'
        · exact hNeck₁_avoid_rest w₁ w₂ h1 (Or.inr (Or.inl hP)) hEq'
        · exact hNeck₁_avoid_rest w₁ w₂ h1 (Or.inr (Or.inr hS)) hEq'
        · exact hne' (hNeck₁_inj h1 hN1 hEq')
        · exact hNecks_disj w₁ w₂ h1 hN2 hEq'
      · intro h2
        rcases hzone_of w₂ with hM | hP | hS | hN1 | hN2
        · exact hNeck₂_avoid_rest w₁ w₂ h2 (Or.inl hM) hEq'
        · exact hNeck₂_avoid_rest w₁ w₂ h2 (Or.inr (Or.inl hP)) hEq'
        · exact hNeck₂_avoid_rest w₁ w₂ h2 (Or.inr (Or.inr hS)) hEq'
        · exact hNecks_disj w₂ w₁ hN1 h2 hEq'.symm
        · exact hne' (hNeck₂_inj h2 hN2 hEq')
    have hn1 := hnot1 q.1 q.2 hne hEq
    have hn2 := hnot1 q.2 q.1 hne.symm hEq.symm
    constructor
    · rcases hzone_of q.1 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hn1.1 h)
      · exact False.elim (hn1.2 h)
    · rcases hzone_of q.2 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact False.elim (hn2.1 h)
      · exact False.elim (hn2.2 h)
  -- Helper: evaluate `D.core` & preserve transverse sign on BOTH factors across the 3 open zones!
  have h0_le : ‖(0 : Euc 2)‖ ≤ 1 + 1 / 16 := by rw [norm_zero]; norm_num
  have hD_mid : ∀ (w : SphereS2) (hw : |w.1 2| < 7 / 16),
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz1 : -7 / 16 < (unitVec3 w.1) 2 := by rw [hu]; linarith [(abs_lt.mp hw).1]
    have hz2 : (unitVec3 w.1) 2 < 7 / 16 := by rw [hu]; exact (abs_lt.mp hw).2
    have h1 := N.extMapRaw_eq_mid (p := (w.1, 0)) (hne_s w.1 w.2) hz1 hz2 h0_le
    rw [hu] at h1; rw [h1]
    exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_north : ∀ (w : SphereS2) (hw : 9 / 16 < w.1 2),
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz : 9 / 16 < (unitVec3 w.1) 2 := by rw [hu]; exact hw
    have h1 := N.extMapRaw_eq_north (p := (w.1, 0)) (hne_s w.1 w.2) hz h0_le
    rw [hu] at h1; rw [h1]
    exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_south : ∀ (w : SphereS2) (hw : w.1 2 < -9 / 16),
      D.core w = gNeg.core ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hu := unitVec3_of_mem_sphere w.2
    have hz : (unitVec3 w.1) 2 < -9 / 16 := by rw [hu]; exact hw
    have h1 := N.extMapRaw_eq_south (p := (w.1, 0)) (hne_s w.1 w.2) hz h0_le
    rw [hu] at h1; rw [h1]
    exact gNeg.extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  -- Local sign equality when replacing `D` on the right (and hence on the left by `manifoldTransverseSign4D_symm_s3a`!)
  have hsign_right : ∀ (α : Euc 2 → M) (x₀ : Euc 2) (w : SphereS2)
      (S : AnnularCInfFramedSphere M K) (w₁ : SphereS2) (τ : Euc 2 → Euc 2),
      α x₀ = S.core w₁ → τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ →
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) →
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap →
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w), annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D S w₁ (τ u)) →
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D D w) x₀ (sphereLocalCoord4D w) =
        manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D S w₁) x₀ (sphereLocalCoord4D w₁) := by
    intro α x₀ w S w₁ τ hhit hτ_pt hτ_cd hτ_det hev
    let e := chartAt Euc4 (α x₀)
    unfold manifoldTransverseSign4D; dsimp only; congr 1
    have hfd_eq : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D D w) (sphereLocalCoord4D w) =
        fderiv ℝ ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) (sphereLocalCoord4D w) :=
      Filter.EventuallyEq.fderiv_eq (hev.mono fun u hu => congrArg e hu)
    have hts1 : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ annularSphereLocalCoreMap4D D w) x₀ (sphereLocalCoord4D w) =
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α)
        ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) x₀ (sphereLocalCoord4D w) := by
      unfold transverseSign transverseDiffMap; rw [hfd_eq]
    rw [hts1]
    have hsrc : annularSphereLocalCoreMap4D S w₁ (sphereLocalCoord4D w₁) ∈ e.source := by
      rw [annularSphereLocalCoreMap4D_apply_coord, ← hhit]; exact mem_chart_source Euc4 _
    have hS_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D S w₁) (sphereLocalCoord4D w₁) := by
      have hmd := (contMDiff_annularSphereLocalCoreMap4D S w₁).contMDiffAt (x := sphereLocalCoord4D w₁)
      have hc := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x₀))).contMDiffAt
        (e.open_source.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (sphereLocalCoord4D w₁) hmd)).differentiableAt (by simp)
    rw [transverseSign_comp_diffeo_right_a5d (hτ_pt.symm ▸ hS_diff) (hτ_cd.differentiableAt (by simp)),
      ite_eq_left hτ_det, one_mul, hτ_pt]
  have hsign_ev_mid : ∀ (w : SphereS2) (hw : |w.1 2| < 7 / 16),
      let w₁ : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩
      ∃ τ : Euc 2 → Euc 2, τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ ∧
        ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) ∧
        0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap ∧
        (∀ᶠ u in 𝓝 (sphereLocalCoord4D w), annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D L w₁ (τ u)) := fun w hw => by
    obtain ⟨τ, h1, h2, h3, h4⟩ := doubleBeltMid_local_pos_diffeo w hw
    refine ⟨τ, h1, h2, h3, ?_⟩
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16) :=
      (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 ∈ Ioo _ _
            rw [sphereLocalParam4D_apply_coord]; exact ⟨by linarith [(abs_lt.mp hw).1], (abs_lt.mp hw).2⟩)
    filter_upwards [hopen, h4] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = L.extMap (sphereLocalParam4D _ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz1 : -7 / 16 < (unitVec3 (sphereLocalParam4D w u)) 2 := by rw [hu]; exact hu1.1
    have hz2 : (unitVec3 (sphereLocalParam4D w u)) 2 < 7 / 16 := by rw [hu]; exact hu1.2
    have heq := N.extMapRaw_eq_mid (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz1 hz2 h0_le
    rw [hu] at heq; rw [heq, hu2]
  have hsign_ev_north : ∀ (w : SphereS2) (hw : 9 / 16 < w.1 2),
      let w₁ : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩
      ∃ τ : Euc 2 → Euc 2, τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ ∧
        ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) ∧
        0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap ∧
        (∀ᶠ u in 𝓝 (sphereLocalCoord4D w), annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D gPos w₁ (τ u)) := fun w hw => by
    obtain ⟨τ, h1, h2, h3, h4⟩ := doubleCapNorth_local_pos_diffeo w hw
    refine ⟨τ, h1, h2, h3, ?_⟩
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), 9 / 16 < (sphereLocalParam4D w u) 2 :=
      (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change 9 / 16 < (sphereLocalParam4D w (sphereLocalCoord4D w)) 2; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, h4] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gPos.extMap (sphereLocalParam4D _ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz : 9 / 16 < (unitVec3 (sphereLocalParam4D w u)) 2 := by rw [hu]; exact hu1
    have heq := N.extMapRaw_eq_north (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz h0_le
    rw [hu] at heq; rw [heq, hu2]
  have hsign_ev_south : ∀ (w : SphereS2) (hw : w.1 2 < -9 / 16),
      let w₁ : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩
      ∃ τ : Euc 2 → Euc 2, τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ ∧
        ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) ∧
        0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap ∧
        (∀ᶠ u in 𝓝 (sphereLocalCoord4D w), annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D gNeg w₁ (τ u)) := fun w hw => by
    obtain ⟨τ, h1, h2, h3, h4⟩ := doubleCapSouth_local_pos_diffeo w hw
    refine ⟨τ, h1, h2, h3, ?_⟩
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 < -9 / 16 :=
      (isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous)).mem_nhds
        (by change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 < -9 / 16; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, h4] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gNeg.extMap (sphereLocalParam4D _ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hu := unitVec3_of_mem_sphere hm
    have hz : (unitVec3 (sphereLocalParam4D w u)) 2 < -9 / 16 := by rw [hu]; exact hu1
    have heq := N.extMapRaw_eq_south (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) hz h0_le
    rw [hu] at heq; rw [heq, hu2]
  -- Helper to transfer BOTH factors simultaneously using `hsign_right` + `manifoldTransverseSign4D_symm_s3a`!
  have hsign_both : ∀ (w₁ w₂ : SphereS2) (S₁ S₂ : AnnularCInfFramedSphere M K) (y₁ y₂ : SphereS2) (τ₁ τ₂ : Euc 2 → Euc 2),
      D.core w₁ = D.core w₂ → D.core w₁ = S₁.core y₁ → D.core w₂ = S₂.core y₂ →
      τ₁ (sphereLocalCoord4D w₁) = sphereLocalCoord4D y₁ →
      ContDiffAt ℝ ∞ τ₁ (sphereLocalCoord4D w₁) → 0 < LinearMap.det (fderiv ℝ τ₁ (sphereLocalCoord4D w₁)).toLinearMap →
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₁), annularSphereLocalCoreMap4D D w₁ u = annularSphereLocalCoreMap4D S₁ y₁ (τ₁ u)) →
      τ₂ (sphereLocalCoord4D w₂) = sphereLocalCoord4D y₂ →
      ContDiffAt ℝ ∞ τ₂ (sphereLocalCoord4D w₂) → 0 < LinearMap.det (fderiv ℝ τ₂ (sphereLocalCoord4D w₂)).toLinearMap →
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₂), annularSphereLocalCoreMap4D D w₂ u = annularSphereLocalCoreMap4D S₂ y₂ (τ₂ u)) →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D w₁) (annularSphereLocalCoreMap4D D w₂)
        (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ y₁) (annularSphereLocalCoreMap4D S₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) := by
    intro w₁ w₂ S₁ S₂ y₁ y₂ τ₁ τ₂ hEq h1 h2 hτ1p hτ1c hτ1d hτ1e hτ2p hτ2c hτ2d hτ2e
    have hstep1 := hsign_right (annularSphereLocalCoreMap4D D w₁) (sphereLocalCoord4D w₁) w₂ S₂ y₂ τ₂
      (by rw [annularSphereLocalCoreMap4D_apply_coord, hEq, h2]) hτ2p hτ2c hτ2d hτ2e
    rw [hstep1]
    have hpt1 : annularSphereLocalCoreMap4D D w₁ (sphereLocalCoord4D w₁) =
        annularSphereLocalCoreMap4D S₂ y₂ (sphereLocalCoord4D y₂) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hEq, h2]
    rw [manifoldTransverseSign4D_symm_s3a orient _ _ _ _ hpt1]
    have hstep2 := hsign_right (annularSphereLocalCoreMap4D S₂ y₂) (sphereLocalCoord4D y₂) w₁ S₁ y₁ τ₁
      (by rw [annularSphereLocalCoreMap4D_apply_coord, ← h2, ← hEq, h1]) hτ1p hτ1c hτ1d hτ1e
    rw [hstep2]
    have hpt2 : annularSphereLocalCoreMap4D S₂ y₂ (sphereLocalCoord4D y₂) =
        annularSphereLocalCoreMap4D S₁ y₁ (sphereLocalCoord4D y₁) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, ← h2, ← hEq, h1]
    exact manifoldTransverseSign4D_symm_s3a orient _ _ _ _ hpt2
  -- Partition `S_self := {q | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2}` into the 8 non-empty zone-pairs:
  -- `(L, P), (L, N), (P, L), (N, L), (P, P), (N, N), (P, N), (N, P)` (`(L, L)` is EMPTY by `hL_inj`!)
  -- Apply `smoothDoubleTube_algebraic_duality_4d`? Even cleaner: build the explicit bijection directly!
  -- Actually, notice that for `q ∈ S_self`:
  -- `((M×P) ⊕ (M×N)) ⊕ ((P×M) ⊕ (N×M)) ⊕ ((P×P) ⊕ (N×N)) ⊕ ((P×N) ⊕ (N×P))`!
  -- Reconstruct the 3 zone inverses (`|z| < 3/8`, `z > 5/8`, `z < -5/8`) once!
  let hzone_bij_M := doubleBeltMidZoneEquiv
  let hzone_bij_P := doubleCapNorthZoneEquiv
  let hzone_bij_N := doubleCapSouthZoneEquiv
  -- Define the 8 summand types matching our hypotheses!
  let S_self := {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2}
  let T_LP := {q : SphereS2 × SphereS2 | L.core q.1 = gPos.core q.2}
  let T_LN := {q : SphereS2 × SphereS2 | L.core q.1 = gNeg.core q.2}
  let T_PP := {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2}
  let T_NN := {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2}
  let T_PN := {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2}
  -- Note `S_self ≃ (T_LP ⊕ T_LN) ⊕ (T_LP ⊕ T_LN) ⊕ (T_PP ⊕ T_NN) ⊕ (T_PN ⊕ T_PN)`!
  -- Wait: for `(P, L)` we map `(wP, wL) ↦ (wL', wP') ∈ T_LP` (which preserves sign by `manifoldTransverseSign4D_symm_s3a`!),
  -- and for `(N, P)` we map `(wN, wP) ↦ (wP', wN') ∈ T_PN` (which ALSO preserves sign by `manifoldTransverseSign4D_symm_s3a`!)!
  let BigSum := ((T_LP ⊕ T_LN) ⊕ (T_LP ⊕ T_LN)) ⊕ ((T_PP ⊕ T_NN) ⊕ (T_PN ⊕ T_PN))
  have hMM_absurd : ∀ q : S_self, |q.1.1.1 2| < 3 / 8 → |q.1.2.1 2| < 3 / 8 → False := fun q h1M h2M =>
    q.2.1 (by
      have h1 := hD_mid q.1.1 (by linarith); have h2 := hD_mid q.1.2 (by linarith)
      have heq := hL_inj (h1.symm.trans (q.2.2.trans h2))
      have hbij := hzone_bij_M.injective (Subtype.ext heq : hzone_bij_M ⟨q.1.1, h1M⟩ = hzone_bij_M ⟨q.1.2, h2M⟩)
      exact congrArg Subtype.val hbij)
  let toBig : S_self → BigSum := fun q =>
    if h1M : |q.1.1.1 2| < 3 / 8 then
      if h2M : |q.1.2.1 2| < 3 / 8 then
        False.elim (hMM_absurd q h1M h2M)
      else if h2P : 5 / 8 < q.1.2.1 2 then
        Sum.inl (Sum.inl (Sum.inl ⟨((hzone_bij_M ⟨q.1.1, h1M⟩).1, (hzone_bij_P ⟨q.1.2, h2P⟩).1),
          (hD_mid q.1.1 (by linarith)).symm.trans (q.2.2.trans (hD_north q.1.2 (by linarith)))⟩))
      else
        have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M |>.resolve_left h2P
        Sum.inl (Sum.inl (Sum.inr ⟨((hzone_bij_M ⟨q.1.1, h1M⟩).1, (hzone_bij_N ⟨q.1.2, h2N⟩).1),
          (hD_mid q.1.1 (by linarith)).symm.trans (q.2.2.trans (hD_south q.1.2 (by linarith)))⟩))
    else if h1P : 5 / 8 < q.1.1.1 2 then
      if h2M : |q.1.2.1 2| < 3 / 8 then
        Sum.inl (Sum.inr (Sum.inl ⟨((hzone_bij_M ⟨q.1.2, h2M⟩).1, (hzone_bij_P ⟨q.1.1, h1P⟩).1),
          (hD_mid q.1.2 (by linarith)).symm.trans (q.2.2.symm.trans (hD_north q.1.1 (by linarith)))⟩))
      else if h2P : 5 / 8 < q.1.2.1 2 then
        Sum.inr (Sum.inl (Sum.inl ⟨((hzone_bij_P ⟨q.1.1, h1P⟩).1, (hzone_bij_P ⟨q.1.2, h2P⟩).1),
          fun h => q.2.1 (congrArg Subtype.val (hzone_bij_P.injective (Subtype.ext h : hzone_bij_P ⟨q.1.1, h1P⟩ = hzone_bij_P ⟨q.1.2, h2P⟩))),
          (hD_north q.1.1 (by linarith)).symm.trans (q.2.2.trans (hD_north q.1.2 (by linarith)))⟩))
      else
        have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M |>.resolve_left h2P
        Sum.inr (Sum.inr (Sum.inl ⟨((hzone_bij_P ⟨q.1.1, h1P⟩).1, (hzone_bij_N ⟨q.1.2, h2N⟩).1),
          (hD_north q.1.1 (by linarith)).symm.trans (q.2.2.trans (hD_south q.1.2 (by linarith)))⟩))
    else
      have h1N : q.1.1.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).1).resolve_left h1M |>.resolve_left h1P
      if h2M : |q.1.2.1 2| < 3 / 8 then
        Sum.inl (Sum.inr (Sum.inr ⟨((hzone_bij_M ⟨q.1.2, h2M⟩).1, (hzone_bij_N ⟨q.1.1, h1N⟩).1),
          (hD_mid q.1.2 (by linarith)).symm.trans (q.2.2.symm.trans (hD_south q.1.1 (by linarith)))⟩))
      else if h2P : 5 / 8 < q.1.2.1 2 then
        Sum.inr (Sum.inr (Sum.inr ⟨((hzone_bij_P ⟨q.1.2, h2P⟩).1, (hzone_bij_N ⟨q.1.1, h1N⟩).1),
          (hD_north q.1.2 (by linarith)).symm.trans (q.2.2.symm.trans (hD_south q.1.1 (by linarith)))⟩))
      else
        have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M |>.resolve_left h2P
        Sum.inr (Sum.inl (Sum.inr ⟨((hzone_bij_N ⟨q.1.1, h1N⟩).1, (hzone_bij_N ⟨q.1.2, h2N⟩).1),
          fun h => q.2.1 (congrArg Subtype.val (hzone_bij_N.injective (Subtype.ext h : hzone_bij_N ⟨q.1.1, h1N⟩ = hzone_bij_N ⟨q.1.2, h2N⟩))),
          (hD_south q.1.1 (by linarith)).symm.trans (q.2.2.trans (hD_south q.1.2 (by linarith)))⟩))
  let fromBig : BigSum → S_self := fun s =>
    match s with
    | Sum.inl (Sum.inl (Sum.inl q)) =>
      let w1 := hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩
      let w2 := hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : |w1.1.1 2| < 3 / 8 := w1.2
      have hw2 : 5 / 8 < w2.1.1 2 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; have h1 := (abs_lt.mp hw1).2; rw [h] at h1; linarith, by
        rw [hD_mid w1.1 (by linarith), hD_north w2.1 (by linarith)]
        have he1 : (⟨doubleBeltMid w1.1.1, doubleBeltMid_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_M.apply_symm_apply ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩)
        have he2 : (⟨doubleCapNorth w2.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩)
        rw [he1, he2]; exact q.2⟩
    | Sum.inl (Sum.inl (Sum.inr q)) =>
      let w1 := hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩
      let w2 := hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : |w1.1.1 2| < 3 / 8 := w1.2
      have hw2 : w2.1.1 2 < -5 / 8 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; have h1 := (abs_lt.mp hw1).1; rw [h] at h1; linarith, by
        rw [hD_mid w1.1 (by linarith), hD_south w2.1 (by linarith)]
        have he1 : (⟨doubleBeltMid w1.1.1, doubleBeltMid_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_M.apply_symm_apply ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩)
        have he2 : (⟨doubleCapSouth w2.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩)
        rw [he1, he2]; exact q.2⟩
    | Sum.inl (Sum.inr (Sum.inl q)) =>
      let w2 := hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩
      let w1 := hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : 5 / 8 < w1.1.1 2 := w1.2
      have hw2 : |w2.1.1 2| < 3 / 8 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; have h2 := (abs_lt.mp hw2).2; rw [h] at hw1; linarith, by
        rw [hD_north w1.1 (by linarith), hD_mid w2.1 (by linarith)]
        have he1 : (⟨doubleCapNorth w1.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩)
        have he2 : (⟨doubleBeltMid w2.1.1, doubleBeltMid_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_M.apply_symm_apply ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩)
        rw [he1, he2]; exact q.2.symm⟩
    | Sum.inl (Sum.inr (Sum.inr q)) =>
      let w2 := hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩
      let w1 := hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : w1.1.1 2 < -5 / 8 := w1.2
      have hw2 : |w2.1.1 2| < 3 / 8 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; have h2 := (abs_lt.mp hw2).1; rw [h] at hw1; linarith, by
        rw [hD_south w1.1 (by linarith), hD_mid w2.1 (by linarith)]
        have he1 : (⟨doubleCapSouth w1.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩)
        have he2 : (⟨doubleBeltMid w2.1.1, doubleBeltMid_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_M.apply_symm_apply ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩)
        rw [he1, he2]; exact q.2.symm⟩
    | Sum.inr (Sum.inl (Sum.inl q)) =>
      let w1 := hzone_bij_P.symm ⟨q.1.1, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩
      let w2 := hzone_bij_P.symm ⟨q.1.2, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩
      have hw1 : 5 / 8 < w1.1.1 2 := w1.2
      have hw2 : 5 / 8 < w2.1.1 2 := w2.2
      ⟨(w1.1, w2.1), fun h => q.2.1 (congrArg Subtype.val (hzone_bij_P.symm.injective (Subtype.ext h))), by
        rw [hD_north w1.1 (by linarith), hD_north w2.1 (by linarith)]
        have he1 : (⟨doubleCapNorth w1.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.1, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩)
        have he2 : (⟨doubleCapNorth w2.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.2, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩)
        rw [he1, he2]; exact q.2.2⟩
    | Sum.inr (Sum.inl (Sum.inr q)) =>
      let w1 := hzone_bij_N.symm ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩
      let w2 := hzone_bij_N.symm ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩
      have hw1 : w1.1.1 2 < -5 / 8 := w1.2
      have hw2 : w2.1.1 2 < -5 / 8 := w2.2
      ⟨(w1.1, w2.1), fun h => q.2.1 (congrArg Subtype.val (hzone_bij_N.symm.injective (Subtype.ext h))), by
        rw [hD_south w1.1 (by linarith), hD_south w2.1 (by linarith)]
        have he1 : (⟨doubleCapSouth w1.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩)
        have he2 : (⟨doubleCapSouth w2.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩)
        rw [he1, he2]; exact q.2.2⟩
    | Sum.inr (Sum.inr (Sum.inl q)) =>
      let w1 := hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩
      let w2 := hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : 5 / 8 < w1.1.1 2 := w1.2
      have hw2 : w2.1.1 2 < -5 / 8 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; rw [h] at hw1; linarith, by
        rw [hD_north w1.1 (by linarith), hD_south w2.1 (by linarith)]
        have he1 : (⟨doubleCapNorth w1.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩)
        have he2 : (⟨doubleCapSouth w2.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩)
        rw [he1, he2]; exact q.2⟩
    | Sum.inr (Sum.inr (Sum.inr q)) =>
      let w2 := hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩
      let w1 := hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩
      have hw1 : w1.1.1 2 < -5 / 8 := w1.2
      have hw2 : 5 / 8 < w2.1.1 2 := w2.2
      ⟨(w1.1, w2.1), fun h => by dsimp only at h; rw [h] at hw1; linarith, by
        rw [hD_south w1.1 (by linarith), hD_north w2.1 (by linarith)]
        have he1 : (⟨doubleCapSouth w1.1.1, doubleCapSouth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.2 :=
          congrArg Subtype.val (hzone_bij_N.apply_symm_apply ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩)
        have he2 : (⟨doubleCapNorth w2.1.1, doubleCapNorth_mem_sphere (by linarith)⟩ : SphereS2) = q.1.1 :=
          congrArg Subtype.val (hzone_bij_P.apply_symm_apply ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩)
        rw [he1, he2]; exact q.2.symm⟩
  let eSelf : S_self ≃ BigSum :=
    { toFun := toBig, invFun := fromBig
      left_inv := fun q => by
        dsimp only [toBig]; split_ifs with h1M h2M h2P h1P h2M' h2P' h2M'' h2P''
        · exact False.elim (hMM_absurd q h1M h2M)
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_M.symm_apply_apply ⟨q.1.1, h1M⟩))
            (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.2, h2P⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_M.symm_apply_apply ⟨q.1.1, h1M⟩))
            (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.2, _⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.1, h1P⟩))
            (congrArg Subtype.val (hzone_bij_M.symm_apply_apply ⟨q.1.2, h2M'⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.1, h1P⟩))
            (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.2, h2P'⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.1, h1P⟩))
            (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.2, _⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.1, _⟩))
            (congrArg Subtype.val (hzone_bij_M.symm_apply_apply ⟨q.1.2, h2M''⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.1, _⟩))
            (congrArg Subtype.val (hzone_bij_P.symm_apply_apply ⟨q.1.2, h2P''⟩))
        · dsimp only [fromBig]; apply Subtype.ext
          exact Prod.ext (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.1, _⟩))
            (congrArg Subtype.val (hzone_bij_N.symm_apply_apply ⟨q.1.2, _⟩))
      right_inv := fun s => by
        rcases s with ((q | q) | (q | q)) | ((q | q) | (q | q))
        · dsimp only [fromBig, toBig]
          have hw1 : |(hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 :=
            (hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw2 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot2 : ¬ |(hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw2])]; linarith [hw2]
          rw [dite_eq_left hw1, dite_eq_right hnot2, dite_eq_left hw2]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_M.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw1 : |(hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 :=
            (hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw2 : (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot2M : ¬ |(hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw2])]; linarith [hw2]
          have hnot2P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 := by linarith [hw2]
          rw [dite_eq_left hw1, dite_eq_right hnot2M, dite_eq_right hnot2P]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_M.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw2 : |(hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 :=
            (hzone_bij_M.symm ⟨q.1.1, (hLP_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw1 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_P.symm ⟨q.1.2, (hLP_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw1])]; linarith [hw1]
          rw [dite_eq_right hnot1M, dite_eq_left hw1, dite_eq_left hw2]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_M.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw2 : |(hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 :=
            (hzone_bij_M.symm ⟨q.1.1, (hLN_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw1 : (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw1])]; linarith [hw1]
          have hnot1P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.2, (hLN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 := by linarith [hw1]
          rw [dite_eq_right hnot1M, dite_eq_right hnot1P, dite_eq_left hw2]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_M.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw1 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.1, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.1, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).2
          have hw2 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.2, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.2, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_P.symm ⟨q.1.1, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw1])]; linarith [hw1]
          have hnot2M : ¬ |(hzone_bij_P.symm ⟨q.1.2, (hPP_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw2])]; linarith [hw2]
          rw [dite_eq_right hnot1M, dite_eq_left hw1, dite_eq_right hnot2M, dite_eq_left hw2]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw1 : (hzone_bij_N.symm ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).2
          have hw2 : (hzone_bij_N.symm ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_N.symm ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw1])]; linarith [hw1]
          have hnot1P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.1, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).1⟩).1.1 2 := by linarith [hw1]
          have hnot2M : ¬ |(hzone_bij_N.symm ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw2])]; linarith [hw2]
          have hnot2P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.2, (hNN_zone q.1.1 q.1.2 q.2.1 q.2.2).2⟩).1.1 2 := by linarith [hw2]
          rw [dite_eq_right hnot1M, dite_eq_right hnot1P, dite_eq_right hnot2M, dite_eq_right hnot2P]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw1 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw2 : (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw1])]; linarith [hw1]
          have hnot2M : ¬ |(hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw2])]; linarith [hw2]
          have hnot2P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 := by linarith [hw2]
          rw [dite_eq_right hnot1M, dite_eq_left hw1, dite_eq_right hnot2M, dite_eq_right hnot2P]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _)))
        · dsimp only [fromBig, toBig]
          have hw2 : 5 / 8 < (hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2 :=
            (hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).2
          have hw1 : (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 < -5 / 8 :=
            (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).2
          have hnot1M : ¬ |(hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw1])]; linarith [hw1]
          have hnot1P : ¬ 5 / 8 < (hzone_bij_N.symm ⟨q.1.2, (hPN_zone q.1.1 q.1.2 q.2).2⟩).1.1 2 := by linarith [hw1]
          have hnot2M : ¬ |(hzone_bij_P.symm ⟨q.1.1, (hPN_zone q.1.1 q.1.2 q.2).1⟩).1.1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw2])]; linarith [hw2]
          rw [dite_eq_right hnot1M, dite_eq_right hnot1P, dite_eq_right hnot2M, dite_eq_left hw2]
          congr 3; exact Subtype.ext (Prod.ext (congrArg Subtype.val (hzone_bij_P.apply_symm_apply _))
            (congrArg Subtype.val (hzone_bij_N.apply_symm_apply _))) }
  have : Finite T_LP := hfin_LP.to_subtype; have : Finite T_LN := hfin_LN.to_subtype
  have : Finite T_PP := hfin_PP.to_subtype; have : Finite T_NN := hfin_NN.to_subtype
  have : Finite T_PN := hfin_PN.to_subtype
  have hfin_self : S_self.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ eSelf.symm)
  let sgnBig : BigSum → ℤ := fun s =>
    match s with
    | Sum.inl (Sum.inl (Sum.inl q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inl (Sum.inl (Sum.inr q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inl (Sum.inr (Sum.inl q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inl (Sum.inr (Sum.inr q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inr (Sum.inl (Sum.inl q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inr (Sum.inl (Sum.inr q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inr (Sum.inr (Sum.inl q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
    | Sum.inr (Sum.inr (Sum.inr q)) =>
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  have hsgn_eq : ∀ q : S_self,
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1.1) (annularSphereLocalCoreMap4D D q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) = sgnBig (eSelf q) := fun q => by
    change _ = sgnBig (toBig q); dsimp only [toBig]
    split_ifs with h1M h2M h2P h1P h2M' h2P' h2M'' h2P''
    · exact False.elim (hMM_absurd q h1M h2M)
    · dsimp only [sgnBig, hzone_bij_M, hzone_bij_P]
      rw [doubleBeltMidZoneEquiv_val, doubleCapNorthZoneEquiv_val]
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_mid q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_north q.1.2 (by linarith)
      exact hsign_both q.1.1 q.1.2 L gPos _ _ τ1 τ2 q.2.2 (hD_mid _ (by linarith)) (hD_north _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d
    · dsimp only [sgnBig, hzone_bij_M, hzone_bij_N]
      rw [doubleBeltMidZoneEquiv_val, doubleCapSouthZoneEquiv_val]
      have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M |>.resolve_left h2P
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_mid q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_south q.1.2 (by linarith)
      exact hsign_both q.1.1 q.1.2 L gNeg _ _ τ1 τ2 q.2.2 (hD_mid _ (by linarith)) (hD_south _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d
    · dsimp only [sgnBig, hzone_bij_M, hzone_bij_P]
      rw [doubleBeltMidZoneEquiv_val, doubleCapNorthZoneEquiv_val]
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_north q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_mid q.1.2 (by linarith)
      rw [hsign_both q.1.1 q.1.2 gPos L _ _ τ1 τ2 q.2.2 (hD_north _ (by linarith)) (hD_mid _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d]
      exact manifoldTransverseSign4D_symm_s3a orient _ _ _ _ (by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        exact (hD_north _ (by linarith)).symm.trans (q.2.2.trans (hD_mid _ (by linarith))))
    · dsimp only [sgnBig, hzone_bij_P]
      rw [doubleCapNorthZoneEquiv_val, doubleCapNorthZoneEquiv_val]
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_north q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_north q.1.2 (by linarith)
      exact hsign_both q.1.1 q.1.2 gPos gPos _ _ τ1 τ2 q.2.2 (hD_north _ (by linarith)) (hD_north _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d
    · dsimp only [sgnBig, hzone_bij_P, hzone_bij_N]
      rw [doubleCapNorthZoneEquiv_val, doubleCapSouthZoneEquiv_val]
      have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M' |>.resolve_left h2P'
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_north q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_south q.1.2 (by linarith)
      exact hsign_both q.1.1 q.1.2 gPos gNeg _ _ τ1 τ2 q.2.2 (hD_north _ (by linarith)) (hD_south _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d
    · dsimp only [sgnBig, hzone_bij_M, hzone_bij_N]
      rw [doubleBeltMidZoneEquiv_val, doubleCapSouthZoneEquiv_val]
      have h1N : q.1.1.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).1).resolve_left h1M |>.resolve_left h1P
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_south q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_mid q.1.2 (by linarith)
      rw [hsign_both q.1.1 q.1.2 gNeg L _ _ τ1 τ2 q.2.2 (hD_south _ (by linarith)) (hD_mid _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d]
      exact manifoldTransverseSign4D_symm_s3a orient _ _ _ _ (by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        exact (hD_south _ (by linarith)).symm.trans (q.2.2.trans (hD_mid _ (by linarith))))
    · dsimp only [sgnBig, hzone_bij_P, hzone_bij_N]
      rw [doubleCapNorthZoneEquiv_val, doubleCapSouthZoneEquiv_val]
      have h1N : q.1.1.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).1).resolve_left h1M |>.resolve_left h1P
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_south q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_north q.1.2 (by linarith)
      rw [hsign_both q.1.1 q.1.2 gNeg gPos _ _ τ1 τ2 q.2.2 (hD_south _ (by linarith)) (hD_north _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d]
      exact manifoldTransverseSign4D_symm_s3a orient _ _ _ _ (by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        exact (hD_south _ (by linarith)).symm.trans (q.2.2.trans (hD_north _ (by linarith))))
    · dsimp only [sgnBig, hzone_bij_N]
      rw [doubleCapSouthZoneEquiv_val, doubleCapSouthZoneEquiv_val]
      have h1N : q.1.1.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).1).resolve_left h1M |>.resolve_left h1P
      have h2N : q.1.2.1 2 < -5 / 8 := ((hno_neck q.1 q.2.1 q.2.2).2).resolve_left h2M'' |>.resolve_left h2P''
      obtain ⟨τ1, h1a, h1b, h1c, h1d⟩ := hsign_ev_south q.1.1 (by linarith)
      obtain ⟨τ2, h2a, h2b, h2c, h2d⟩ := hsign_ev_south q.1.2 (by linarith)
      exact hsign_both q.1.1 q.1.2 gNeg gNeg _ _ τ1 τ2 q.2.2 (hD_south _ (by linarith)) (hD_south _ (by linarith))
        h1a h1b h1c h1d h2a h2b h2c h2d
  refine ⟨hfin_self, fun q hne hEq => ?_, ?_⟩
  · rw [hsgn_eq ⟨q, hne, hEq⟩]
    rcases eSelf ⟨q, hne, hEq⟩ with ((p | p) | (p | p)) | ((p | p) | (p | p))
    · exact htr_LP p.1 p.2
    · exact htr_LN p.1 p.2
    · exact htr_LP p.1 p.2
    · exact htr_LN p.1 p.2
    · exact htr_PP p.1 p.2.1 p.2.2
    · exact htr_NN p.1 p.2.1 p.2.2
    · exact htr_PN p.1 p.2
    · exact htr_PN p.1 p.2
  · letI : Fintype S_self := hfin_self.fintype
    letI : Fintype T_LP := hfin_LP.fintype; letI : Fintype T_LN := hfin_LN.fintype
    letI : Fintype T_PP := hfin_PP.fintype; letI : Fintype T_NN := hfin_NN.fintype
    letI : Fintype T_PN := hfin_PN.fintype
    calc (∑ q : S_self, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1.1)
            (annularSphereLocalCoreMap4D D q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
        = ∑ q : S_self, sgnBig (eSelf q) := Finset.sum_congr rfl fun q _ => hsgn_eq q
      _ = ∑ s : BigSum, sgnBig s := Equiv.sum_comp eSelf sgnBig
      _ = 0 := by
        dsimp only [BigSum]
        simp only [Fintype.sum_sum_type, sgnBig]
        have hL' :
            (∑ q : T_LP, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1)
              (annularSphereLocalCoreMap4D gPos q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
            (∑ q : T_LN, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D L q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0 := by
          convert hsum_L
        have hG' :
            (∑ q : T_PP, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gPos q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
            (∑ q : T_NN, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
            2 * (∑ q : T_PN, manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0 := by
          convert hsum_G
        linarith [hL', hG']

end Part3ImmersedSelfIntersection

end Poincare4DModern.Outer
