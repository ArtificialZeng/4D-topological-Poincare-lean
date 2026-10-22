import SignedBeltRawTarget
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

/-!
# CL-ACTUAL-SIGNED-BELT-DISK-NORMALIZATION: proofs

1. **Coordinates and a smooth GL⁺ path** (`pm00 … pm11`). For `[[p, q], [r, t]]` with `p t − q r > 0`, write the
   conformal part `a = ((p+t) + i(r−q))/2 = ‖a‖ e^{iθ}` and the anti-conformal part `b = ((p−t) + i(r+q))/2`. Then
   `Q(s) = (1 − s + s‖a‖) R_{sθ} + s · b-part`:
   - `Q(0) = I` and `Q(1) = [[p, q], [r, t]]`;
   - `det Q(s) = (1 − s + s‖a‖)² − s²‖b‖² > 0` on `[0, 1]`;
   - all entries are C∞.

   It is NOT the straight segment between matrices, which may be singular.
2. **The time family** (`famFun`). `P(t) = c(t) Q(σ(2t − 1))`, with `c(t) = 1 − (1 − ℓ) σ(2t)` a radial
   precontraction:
   - for `t ≤ 1/2`, `P(t) = c(t) • id` contracts the ORIGINAL ellipsoid inside itself (it is star-shaped);
   - for `t ≥ 1/2`, `P(t) = ℓ • Q(·)` stays in a ball inside `ξ.target`, by a compactness bound chosen BEFORE `ℓ`;
   - `P` and its explicit inverse are jointly C∞ for all real `t`, and `P(1) = ℓ • A`, `A = e⁻¹ S B⁻¹`, where
     `S` is the coordinate-zero reflection when `det B < 0`. So `det A > 0`.
3. **The leaf.**
   - DG `exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed` with fixed set `{0}` handles the WHOLE compact
     original ellipsoid and its whole track;
   - `exists_homeomorph_glue` through `ξ` gives `K`;
   - `exists_cone_extension` on `(y, z) ↦ (K y, z)`, with the factors swapped, gives `Eb`.
4. **The adapter.** `det B₀ ≠ 0` comes from `correctionLaws`; `B₀ (B̄ e₃) ⊆ ξ.target` comes from `overlapLaws`
   at `N = 0`.
5. **Raw.** ONE replay of `handleReparamRawTarget_holds` with its SAME witnesses. The adapter is applied inside the
   N5 branch; `Kb` injectivity and `κ₃ > 0` rewrite the original product incidence.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualSignedBeltDiskProof
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualSignedBeltDisk
open Poincare4D.ActualMarkedAttachingHandleReparam (exists_homeomorph_glue exists_cone_extension coneMap
  coneMap_of_eq coneMap_of_ne coneMap_norm sphereOf)

/-! ## Coordinates of `E2` -/

/-- The vector of `E2` with coordinates `(x, y)`. -/
def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] theorem mk2_apply_zero (x y : ℝ) : (mk2 x y) 0 = x := rfl
@[simp] theorem mk2_apply_one (x y : ℝ) : (mk2 x y) 1 = y := rfl

theorem eq_mk2 (v : E2) : v = mk2 (v 0) (v 1) := PiLp.ext fun i => by fin_cases i <;> rfl

theorem mk2_eq (x y : ℝ) :
    mk2 x y = x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + y • EuclideanSpace.single 1 1 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [mk2]

/-- The matrix entries of a continuous linear map of `E2`. -/
def ent (A : E2 →L[ℝ] E2) (i j : Fin 2) : ℝ := (A (EuclideanSpace.single j 1)) i

theorem clm_apply_eq (A : E2 →L[ℝ] E2) (v : E2) :
    A v = mk2 (ent A 0 0 * v 0 + ent A 0 1 * v 1) (ent A 1 0 * v 0 + ent A 1 1 * v 1) := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single 1 1 := by
    conv_lhs => rw [eq_mk2 v]
    exact mk2_eq _ _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ent] <;> ring

theorem det_eq_ent (A : E2 →L[ℝ] E2) :
    LinearMap.det (A : E2 →ₗ[ℝ] E2) = ent A 0 0 * ent A 1 1 - ent A 0 1 * ent A 1 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ent]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun v : E2 => v i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_mk2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => mk2 (f x) (g x)) := by
  have h : (fun x => mk2 (f x) (g x)) = fun x => f x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g x • EuclideanSpace.single 1 1 := funext fun x => mk2_eq _ _
  rw [h]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-! ## The explicit smooth GL⁺ path -/

section GLPath
variable (p q r t : ℝ)

/-- The conformal part `((p+t) + i(r−q))/2` of `[[p, q], [r, t]]`. -/
def confPart : ℂ := ⟨(p + t) / 2, (r - q) / 2⟩

def pathRho (s : ℝ) : ℝ := 1 - s + s * ‖confPart p q r t‖

def pathAngle : ℝ := Complex.arg (confPart p q r t)

def pm00 (s : ℝ) : ℝ := pathRho p q r t s * Real.cos (s * pathAngle p q r t) + s * ((p - t) / 2)
def pm01 (s : ℝ) : ℝ := -(pathRho p q r t s * Real.sin (s * pathAngle p q r t)) + s * ((r + q) / 2)
def pm10 (s : ℝ) : ℝ := pathRho p q r t s * Real.sin (s * pathAngle p q r t) + s * ((r + q) / 2)
def pm11 (s : ℝ) : ℝ := pathRho p q r t s * Real.cos (s * pathAngle p q r t) - s * ((p - t) / 2)

theorem pm_zero : pm00 p q r t 0 = 1 ∧ pm01 p q r t 0 = 0 ∧ pm10 p q r t 0 = 0 ∧ pm11 p q r t 0 = 1 := by
  simp [pm00, pm01, pm10, pm11, pathRho]

theorem pm_one : pm00 p q r t 1 = p ∧ pm01 p q r t 1 = q ∧ pm10 p q r t 1 = r ∧ pm11 p q r t 1 = t := by
  have hc : ‖confPart p q r t‖ * Real.cos (pathAngle p q r t) = (p + t) / 2 :=
    Complex.norm_mul_cos_arg (confPart p q r t)
  have hs : ‖confPart p q r t‖ * Real.sin (pathAngle p q r t) = (r - q) / 2 :=
    Complex.norm_mul_sin_arg (confPart p q r t)
  have h1 : pathRho p q r t 1 = ‖confPart p q r t‖ := by simp [pathRho]
  simp only [pm00, pm01, pm10, pm11, h1, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem pm_det (s : ℝ) : pm00 p q r t s * pm11 p q r t s - pm01 p q r t s * pm10 p q r t s =
    (pathRho p q r t s) ^ 2 - s ^ 2 * (((p - t) / 2) ^ 2 + ((r + q) / 2) ^ 2) := by
  have h := Real.sin_sq_add_cos_sq (s * pathAngle p q r t)
  simp only [pm00, pm01, pm10, pm11]
  linear_combination (pathRho p q r t s) ^ 2 * h

theorem pm_det_pos (hD : 0 < p * t - q * r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 < pm00 p q r t s * pm11 p q r t s - pm01 p q r t s * pm10 p q r t s := by
  rw [pm_det]
  have hn : ‖confPart p q r t‖ ^ 2 = ((p + t) / 2) ^ 2 + ((r - q) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [confPart]
    ring
  have hρ0 : 0 ≤ ‖confPart p q r t‖ := norm_nonneg _
  have key : (pathRho p q r t s) ^ 2 - s ^ 2 * (((p - t) / 2) ^ 2 + ((r + q) / 2) ^ 2) =
      (1 - s) ^ 2 + 2 * s * (1 - s) * ‖confPart p q r t‖ + s ^ 2 * (p * t - q * r) := by
    simp only [pathRho]
    linear_combination s ^ 2 * hn
  rw [key]
  obtain ⟨hs0, hs1⟩ := hs
  rcases lt_or_eq_of_le hs1 with h | h
  · have h1 : 0 < (1 - s) ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * s * (1 - s) * ‖confPart p q r t‖ := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0) (by linarith)) hρ0
    have h3 : 0 ≤ s ^ 2 * (p * t - q * r) := mul_nonneg (sq_nonneg _) hD.le
    linarith
  · subst h
    nlinarith

theorem contDiff_pm00 : ContDiff ℝ ∞ (pm00 p q r t) := by
  unfold pm00 pathRho; fun_prop
theorem contDiff_pm01 : ContDiff ℝ ∞ (pm01 p q r t) := by
  unfold pm01 pathRho; fun_prop
theorem contDiff_pm10 : ContDiff ℝ ∞ (pm10 p q r t) := by
  unfold pm10 pathRho; fun_prop
theorem contDiff_pm11 : ContDiff ℝ ∞ (pm11 p q r t) := by
  unfold pm11 pathRho; fun_prop

end GLPath

/-! ## The signed reference reflection as a continuous linear map -/

/-- `signedParameter negative` as a continuous linear map. -/
def signedCLM (negative : Bool) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := signedParameter negative
      map_add' := fun x y => by
        refine PiLp.ext fun i => ?_
        cases negative
        · fin_cases i <;> simp [signedParameter]
        · fin_cases i
          · simp [signedParameter]; ring
          · simp [signedParameter]
      map_smul' := fun c x => by
        refine PiLp.ext fun i => ?_
        cases negative <;> fin_cases i <;> simp [signedParameter] }

theorem signedCLM_apply (negative : Bool) (w : E2) : signedCLM negative w = signedParameter negative w := rfl

theorem det_signedCLM (negative : Bool) :
    LinearMap.det (signedCLM negative : E2 →ₗ[ℝ] E2) = if negative then -1 else 1 := by
  rw [det_eq_ent]
  cases negative <;> simp [ent, signedCLM_apply, signedParameter]

theorem norm_signedParameter (negative : Bool) (w : E2) : ‖signedParameter negative w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [signedParameter, Fin.sum_univ_two]

/-! ## The time family: radial precontraction, then the GL⁺ path at a uniformly small scale -/

section Family
variable (A : E2 →L[ℝ] E2) (δ : ℝ)

/-- The radial precontraction factor, `1` for `t ≤ 0` and `δ` for `t ≥ 1/2`. -/
def ctr (t : ℝ) : ℝ := 1 - (1 - δ) * Real.smoothTransition (2 * t)

/-- The path time, `0` for `t ≤ 1/2` and `1` for `t ≥ 1`. -/
def stime (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

def famK00 (t : ℝ) : ℝ := ctr δ t * pm00 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t)
def famK01 (t : ℝ) : ℝ := ctr δ t * pm01 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t)
def famK10 (t : ℝ) : ℝ := ctr δ t * pm10 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t)
def famK11 (t : ℝ) : ℝ := ctr δ t * pm11 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t)

def famDet (t : ℝ) : ℝ := famK00 A δ t * famK11 A δ t - famK01 A δ t * famK10 A δ t

/-- The linear time family `P(t)`. -/
def famFun (t : ℝ) (v : E2) : E2 :=
  mk2 (famK00 A δ t * v 0 + famK01 A δ t * v 1) (famK10 A δ t * v 0 + famK11 A δ t * v 1)

/-- Its explicit inverse (the adjugate formula). -/
def famInv (t : ℝ) (w : E2) : E2 :=
  mk2 ((famK11 A δ t * w 0 - famK01 A δ t * w 1) / famDet A δ t)
    ((famK00 A δ t * w 1 - famK10 A δ t * w 0) / famDet A δ t)

/-- The GL⁺ path itself, at path time `s`. -/
def pathMap (s : ℝ) (v : E2) : E2 :=
  mk2 (pm00 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) s * v 0 +
      pm01 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) s * v 1)
    (pm10 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) s * v 0 +
      pm11 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) s * v 1)

theorem stime_mem (t : ℝ) : stime t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ctr_bounds {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) : δ ≤ ctr δ t ∧ ctr δ t ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (2 * t)
  have h2 := Real.smoothTransition.le_one (2 * t)
  simp only [ctr]
  constructor <;> nlinarith

theorem famDet_pos (hA : 0 < LinearMap.det (A : E2 →ₗ[ℝ] E2)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    0 < famDet A δ t := by
  have he : famDet A δ t = (ctr δ t) ^ 2 *
      (pm00 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t) *
        pm11 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t) -
      pm01 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t) *
        pm10 (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1) (stime t)) := by
    simp only [famDet, famK00, famK01, famK10, famK11]; ring
  rw [he]
  have hc := (ctr_bounds hδ0 hδ1 t).1
  have hdet := pm_det_pos (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1)
    (by rw [← det_eq_ent]; exact hA) (stime_mem t)
  exact mul_pos (pow_pos (lt_of_lt_of_le hδ0 hc) 2) hdet

theorem famInv_famFun {t : ℝ} (hne : famDet A δ t ≠ 0) (v : E2) : famInv A δ t (famFun A δ t v) = v := by
  have h0 : (famInv A δ t (famFun A δ t v)) 0 = v 0 := by
    simp only [famInv, famFun, mk2_apply_zero, mk2_apply_one]
    rw [div_eq_iff hne]; simp only [famDet]; ring
  have h1 : (famInv A δ t (famFun A δ t v)) 1 = v 1 := by
    simp only [famInv, famFun, mk2_apply_zero, mk2_apply_one]
    rw [div_eq_iff hne]; simp only [famDet]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem famFun_famInv {t : ℝ} (hne : famDet A δ t ≠ 0) (w : E2) : famFun A δ t (famInv A δ t w) = w := by
  have h0 : (famFun A δ t (famInv A δ t w)) 0 = w 0 := by
    simp only [famInv, famFun, mk2_apply_zero, mk2_apply_one]
    field_simp; simp only [famDet]; ring
  have h1 : (famFun A δ t (famInv A δ t w)) 1 = w 1 := by
    simp only [famInv, famFun, mk2_apply_zero, mk2_apply_one]
    field_simp; simp only [famDet]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem famFun_zero_vec (t : ℝ) : famFun A δ t 0 = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [famFun]

theorem famInv_zero_vec (t : ℝ) : famInv A δ t 0 = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [famInv]

theorem famFun_time_zero (v : E2) : famFun A δ 0 v = v := by
  have hc : ctr δ 0 = 1 := by simp [ctr, Real.smoothTransition.zero]
  have hs : stime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  obtain ⟨p0, p1, p2, p3⟩ := pm_zero (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1)
  have h0 : (famFun A δ 0 v) 0 = v 0 := by
    simp only [famFun, mk2_apply_zero, famK00, famK01, hc, hs, p0, p1]; ring
  have h1 : (famFun A δ 0 v) 1 = v 1 := by
    simp only [famFun, mk2_apply_one, famK10, famK11, hc, hs, p2, p3]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem famFun_time_one (v : E2) : famFun A δ 1 v = δ • A v := by
  have hc : ctr δ 1 = δ := by
    show 1 - (1 - δ) * Real.smoothTransition (2 * 1) = δ
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2 * 1)]; ring
  have hs : stime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨p0, p1, p2, p3⟩ := pm_one (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1)
  rw [clm_apply_eq A v]
  have h0 : (famFun A δ 1 v) 0 = (δ • mk2 (ent A 0 0 * v 0 + ent A 0 1 * v 1)
      (ent A 1 0 * v 0 + ent A 1 1 * v 1)) 0 := by
    simp only [famFun, mk2_apply_zero, famK00, famK01, hc, hs, p0, p1, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : (famFun A δ 1 v) 1 = (δ • mk2 (ent A 0 0 * v 0 + ent A 0 1 * v 1)
      (ent A 1 0 * v 0 + ent A 1 1 * v 1)) 1 := by
    simp only [famFun, mk2_apply_one, famK10, famK11, hc, hs, p2, p3, PiLp.smul_apply, smul_eq_mul]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem famFun_early {t : ℝ} (ht : t ≤ 1 / 2) (v : E2) : famFun A δ t v = ctr δ t • v := by
  have hs : stime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨p0, p1, p2, p3⟩ := pm_zero (ent A 0 0) (ent A 0 1) (ent A 1 0) (ent A 1 1)
  have h0 : (famFun A δ t v) 0 = (ctr δ t • v) 0 := by
    simp only [famFun, mk2_apply_zero, famK00, famK01, hs, p0, p1, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : (famFun A δ t v) 1 = (ctr δ t • v) 1 := by
    simp only [famFun, mk2_apply_one, famK10, famK11, hs, p2, p3, PiLp.smul_apply, smul_eq_mul]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem famFun_late {t : ℝ} (ht : 1 / 2 ≤ t) (v : E2) : famFun A δ t v = δ • pathMap A (stime t) v := by
  have hc : ctr δ t = δ := by
    show 1 - (1 - δ) * Real.smoothTransition (2 * t) = δ
    rw [Real.smoothTransition.one_of_one_le (by linarith : (1:ℝ) ≤ 2 * t)]; ring
  have h0 : (famFun A δ t v) 0 = (δ • pathMap A (stime t) v) 0 := by
    simp only [famFun, pathMap, mk2_apply_zero, famK00, famK01, hc, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : (famFun A δ t v) 1 = (δ • pathMap A (stime t) v) 1 := by
    simp only [famFun, pathMap, mk2_apply_one, famK10, famK11, hc, PiLp.smul_apply, smul_eq_mul]; ring
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

theorem contDiff_ctr : ContDiff ℝ ∞ (ctr δ) := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold ctr; fun_prop

theorem contDiff_stime : ContDiff ℝ ∞ stime := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold stime; fun_prop

theorem contDiff_famK (i j : Fin 2) :
    ContDiff ℝ ∞ (fun t => ctr δ t * (![![pm00, pm01], ![pm10, pm11]] i j) (ent A 0 0) (ent A 0 1) (ent A 1 0)
      (ent A 1 1) (stime t)) := by
  fin_cases i <;> fin_cases j
  · exact (contDiff_ctr δ).mul ((contDiff_pm00 _ _ _ _).comp contDiff_stime)
  · exact (contDiff_ctr δ).mul ((contDiff_pm01 _ _ _ _).comp contDiff_stime)
  · exact (contDiff_ctr δ).mul ((contDiff_pm10 _ _ _ _).comp contDiff_stime)
  · exact (contDiff_ctr δ).mul ((contDiff_pm11 _ _ _ _).comp contDiff_stime)

theorem contDiff_famFun : ContDiff ℝ ∞ (fun q : ℝ × E2 => famFun A δ q.1 q.2) := by
  have k00 : ContDiff ℝ ∞ (famK00 A δ) := contDiff_famK A δ 0 0
  have k01 : ContDiff ℝ ∞ (famK01 A δ) := contDiff_famK A δ 0 1
  have k10 : ContDiff ℝ ∞ (famK10 A δ) := contDiff_famK A δ 1 0
  have k11 : ContDiff ℝ ∞ (famK11 A δ) := contDiff_famK A δ 1 1
  have c0 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 0) := (contDiff_coord 0).comp contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 1) := (contDiff_coord 1).comp contDiff_snd
  exact contDiff_mk2 (((k00.comp contDiff_fst).mul c0).add ((k01.comp contDiff_fst).mul c1))
    (((k10.comp contDiff_fst).mul c0).add ((k11.comp contDiff_fst).mul c1))

theorem contDiff_famInv (hpos : ∀ t, famDet A δ t ≠ 0) :
    ContDiff ℝ ∞ (fun q : ℝ × E2 => famInv A δ q.1 q.2) := by
  have k00 : ContDiff ℝ ∞ (famK00 A δ) := contDiff_famK A δ 0 0
  have k01 : ContDiff ℝ ∞ (famK01 A δ) := contDiff_famK A δ 0 1
  have k10 : ContDiff ℝ ∞ (famK10 A δ) := contDiff_famK A δ 1 0
  have k11 : ContDiff ℝ ∞ (famK11 A δ) := contDiff_famK A δ 1 1
  have kd : ContDiff ℝ ∞ (famDet A δ) := (k00.mul k11).sub (k01.mul k10)
  have c0 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 0) := (contDiff_coord 0).comp contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 1) := (contDiff_coord 1).comp contDiff_snd
  exact contDiff_mk2
    ((((k11.comp contDiff_fst).mul c0).sub ((k01.comp contDiff_fst).mul c1)).div (kd.comp contDiff_fst)
      (fun q => hpos q.1))
    ((((k00.comp contDiff_fst).mul c1).sub ((k10.comp contDiff_fst).mul c0)).div (kd.comp contDiff_fst)
      (fun q => hpos q.1))

theorem continuous_pathMap : Continuous (fun q : ℝ × E2 => pathMap A q.1 q.2) := by
  have c0 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 0) := (contDiff_coord 0).comp contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × E2 => q.2 1) := (contDiff_coord 1).comp contDiff_snd
  exact (contDiff_mk2 ((((contDiff_pm00 _ _ _ _).comp contDiff_fst).mul c0).add
      (((contDiff_pm01 _ _ _ _).comp contDiff_fst).mul c1))
    ((((contDiff_pm10 _ _ _ _).comp contDiff_fst).mul c0).add
      (((contDiff_pm11 _ _ _ _).comp contDiff_fst).mul c1))).continuous

/-- The time family as a time-preserving global `PartialDiffeomorph` of `ℝ × E2`. -/
def famPD (hpos : ∀ t, famDet A δ t ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ × E2) (ℝ × E2) (ℝ × E2) ∞ where
  toFun q := (q.1, famFun A δ q.1 q.2)
  invFun q := (q.1, famInv A δ q.1 q.2)
  source := univ
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun q _ => Prod.ext rfl (famInv_famFun A δ (hpos q.1) q.2)
  right_inv' := fun q _ => Prod.ext rfl (famFun_famInv A δ (hpos q.1) q.2)
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_iff_contDiff.mpr (contDiff_fst.prodMk (contDiff_famFun A δ))).contMDiffOn
  contMDiffOn_invFun :=
    (contMDiff_iff_contDiff.mpr (contDiff_fst.prodMk (contDiff_famInv A δ hpos))).contMDiffOn

end Family

/-! ## The leaf -/

theorem signedBeltDiskTarget_holds : signedBeltDiskTarget := by
  intro ξ B e he hdet hBt
  -- the sign is MEASURED from the original block, never chosen
  set negative : Bool := decide (LinearMap.det (B : E2 →ₗ[ℝ] E2) < 0) with hneg
  have hnegiff : negative = true ↔ LinearMap.det (B : E2 →ₗ[ℝ] E2) < 0 := by simp [hneg]
  -- `A = e⁻¹ S B⁻¹`, of POSITIVE determinant
  let Be : E2 ≃L[ℝ] E2 := (LinearMap.equivOfDetNeZero (B : E2 →ₗ[ℝ] E2) hdet).toContinuousLinearEquiv
  have hBe : ∀ v, Be v = B v := fun v => rfl
  let A : E2 →L[ℝ] E2 := e⁻¹ • ((signedCLM negative).comp (Be.symm : E2 →L[ℝ] E2))
  have hAB : ∀ w : E2, A (B (e • w)) = signedParameter negative w := by
    intro w
    show e⁻¹ • signedCLM negative (Be.symm (B (e • w))) = _
    rw [← hBe, Be.symm_apply_apply, map_smul, inv_smul_smul₀ he.ne']
    rfl
  have hBinv : LinearMap.det (B : E2 →ₗ[ℝ] E2) * LinearMap.det ((Be.symm : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = 1 := by
    rw [← LinearMap.det_comp]
    have hid : (B : E2 →ₗ[ℝ] E2) ∘ₗ ((Be.symm : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      show B (Be.symm v) = v
      rw [← hBe, Be.apply_symm_apply]
    rw [hid, LinearMap.det_id]
  have hAdet : 0 < LinearMap.det (A : E2 →ₗ[ℝ] E2) := by
    have hcoe : (A : E2 →ₗ[ℝ] E2) = e⁻¹ • ((signedCLM negative : E2 →ₗ[ℝ] E2) ∘ₗ
        ((Be.symm : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2)) := rfl
    rw [hcoe, LinearMap.det_smul, LinearMap.det_comp, det_signedCLM, finrank_euclideanSpace_fin]
    have he2 : 0 < (e⁻¹) ^ 2 := by positivity
    by_cases hB : LinearMap.det (B : E2 →ₗ[ℝ] E2) < 0
    · have hn : negative = true := hnegiff.mpr hB
      rw [ite_eq_left hn]
      have : LinearMap.det ((Be.symm : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) < 0 := by
        by_contra hc
        have hc' := not_lt.mp hc
        nlinarith
      nlinarith
    · have hn : negative = false := by
        cases h : negative
        · rfl
        · exact absurd (hnegiff.mp h) hB
      rw [ite_eq_right (by rw [hn]; decide)]
      have hBpos : 0 < LinearMap.det (B : E2 →ₗ[ℝ] E2) := lt_of_le_of_ne (not_lt.mp hB) (Ne.symm hdet)
      have : 0 < LinearMap.det ((Be.symm : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) := by
        by_contra hc
        have hc' := not_lt.mp hc
        nlinarith
      nlinarith
  -- the WHOLE original ellipsoid and a ball in the target
  set K₀ : Set E2 := (fun z => B z) '' closedBall (0 : E2) e with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).image B.continuous
  have h0t : (0 : E2) ∈ ξ.target := by
    have h := hBt 0 (by rw [norm_zero]; exact he.le)
    rwa [map_zero] at h
  obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp ξ.open_target 0 h0t
  -- the uniform bound of the GL⁺ path on its compact track, chosen BEFORE `ℓ`
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK₀c).exists_bound_of_continuousOn
    (continuous_pathMap A).continuousOn
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set δ : ℝ := min (1 / 2) (r / (2 * (M' + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδr : δ < r := by
    have h1 : δ ≤ r / (2 * (M' + 1)) := min_le_right _ _
    have h2 : r / (2 * (M' + 1)) < r := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hδM : δ * M' < r := by
    have h1 : δ ≤ r / (2 * (M' + 1)) := min_le_right _ _
    have h2 : r / (2 * (M' + 1)) * M' < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    calc δ * M' ≤ r / (2 * (M' + 1)) * M' := mul_le_mul_of_nonneg_right h1 hM'0
      _ < r := h2
  have hpos : ∀ t, famDet A δ t ≠ 0 := fun t => (famDet_pos A hAdet hδ0 hδ1 t).ne'
  -- the whole compact track lies in the actual `ξ.target`
  have himage : famPD A δ hpos '' (Icc (0:ℝ) 1 ×ˢ K₀) ⊆ univ ×ˢ ξ.target := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    show famFun A δ t v ∈ ξ.target
    obtain ⟨z, hz, rfl⟩ := hv
    rcases le_total t (1 / 2) with htl | htl
    · rw [famFun_early A δ htl, ← map_smul]
      obtain ⟨hc1, hc2⟩ := ctr_bounds hδ0 hδ1 t
      apply hBt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hδ0 hc1)]
      calc ctr δ t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
        _ ≤ e := by rw [one_mul]; exact mem_closedBall_zero_iff.mp hz
    · rw [famFun_late A δ htl]
      apply hrball
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      have hb : ‖pathMap A (stime t) (B z)‖ ≤ M := hM (stime t, B z) ⟨stime_mem t, ⟨z, hz, rfl⟩⟩
      calc δ * ‖pathMap A (stime t) (B z)‖ ≤ δ * M' :=
            mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) hδ0.le
        _ < r := hδM
  have hfixed : ∀ z ∈ (famPD A δ hpos).source, z.2 ∈ ({0} : Set E2) → (famPD A δ hpos z).2 = z.2 := by
    rintro ⟨t, v⟩ _ hv
    have hv0 : v = 0 := hv
    subst hv0
    exact famFun_zero_vec A δ t
  have hreflect : ∀ z ∈ (famPD A δ hpos).source, (famPD A δ hpos z).2 ∈ ({0} : Set E2) →
      z.2 ∈ ({0} : Set E2) := by
    rintro ⟨t, v⟩ _ hv
    have hv0 : famFun A δ t v = 0 := hv
    show v = 0
    rw [← famInv_famFun A δ (hpos t) v, hv0, famInv_zero_vec]
  -- the ALREADY COMPILED compact isotopy with fixed `{0}`, on the WHOLE original ellipsoid
  obtain ⟨V, -, hKV, -, Φ, -, -, -, hΦtrack, hΦA, S, hSc, hSO, hSfix⟩ :=
    PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed (famPD A δ hpos)
      (fun z _ => rfl) hfixed hreflect hK₀c (subset_univ _) ξ.open_target himage
  have hΦ1 : ∀ x ∈ K₀, Φ 1 x = δ • A x := by
    intro x hx
    have h := hΦtrack 1 ⟨zero_le_one, le_rfl⟩ x (hKV hx)
    have h0 : (famPD A δ hpos (0, x)).2 = x := famFun_time_zero A δ x
    have h1 : (famPD A δ hpos (1, x)).2 = δ • A x := famFun_time_one A δ x
    rw [h0, h1] at h
    exact h
  let g : E2 ≃ₜ E2 := (Φ 1).toHomeomorph
  have hg0 : g 0 = 0 := (hΦA 1).1 rfl
  have hgfix : ∀ v ∉ S, g v = v := fun v hv => (hSfix 1).1 hv
  have hgdisk : ∀ w : E2, ‖w‖ ≤ 1 → g (B (e • w)) = δ • signedParameter negative w := by
    intro w hw
    have hmem : B (e • w) ∈ K₀ := ⟨e • w, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos he]
      calc e * ‖w‖ ≤ e * 1 := mul_le_mul_of_nonneg_left hw he.le
        _ = e := mul_one e, rfl⟩
    show Φ 1 (B (e • w)) = _
    rw [hΦ1 _ hmem, hAB]
  -- `K`: glue `g` through the SAME original chart `ξ`
  obtain ⟨K, hKU, hKsU, hCc, hCU, hKfix⟩ := exists_homeomorph_glue ξ.open_source ξ.open_target ξ ξ.symm
    ξ.contMDiffOn_toFun.continuousOn ξ.contMDiffOn_invFun.continuousOn (fun x hx => ξ.map_source hx)
    (fun y hy => ξ.map_target hy) (fun x hx => ActualMarkedTubeGerm.pd_symm_apply_apply ξ hx)
    (fun y hy => ξ.right_inv hy) g hSc hSO hgfix
  have hKξ : ∀ y ∈ ξ.target, K (ξ.symm y) = ξ.symm (g y) := by
    intro y hy
    have h := hKU _ (ξ.map_target hy)
    have hr : ξ (ξ.symm y) = y := ξ.right_inv hy
    exact h.trans (congrArg (fun u => ξ.symm (g u)) hr)
  have hKsξ : ∀ y ∈ ξ.target, K.symm (ξ.symm y) = ξ.symm (g.symm y) := by
    intro y hy
    have h := hKsU _ (ξ.map_target hy)
    have hr : ξ (ξ.symm y) = y := ξ.right_inv hy
    exact h.trans (congrArg (fun u => ξ.symm (g.symm u)) hr)
  have hδball : closedBall (0 : E2) δ ⊆ ξ.target := fun x hx =>
    hrball (by rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) hδr)
  -- `Eb`: the cone over `(y, z) ↦ (K y, z)`, with the factors swapped
  let f : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2) := K.prodCongr (Homeomorph.refl E2)
  obtain ⟨E3, hE2, hE1⟩ := exists_cone_extension f (fun q => rfl) 1
  let Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3 :=
    ((Homeomorph.prodComm (ClosedCell 2) (ClosedCell 3)).trans E3).trans
      (Homeomorph.prodComm (ClosedCell 3) (ClosedCell 2))
  have hEb : ∀ (n : ClosedCell 2) (x : ClosedCell 3), Eb (n, x) = (n, (E3 (x, n)).1) := by
    intro n x
    show ((E3 (x, n)).2, (E3 (x, n)).1) = _
    rw [hE2]
  have hEb1 : ∀ p, (Eb p).1 = p.1 ∧ (Eb.symm p).1 = p.1 := by
    have h : ∀ p, (Eb p).1 = p.1 := fun p => by rw [hEb]
    intro p
    refine ⟨h p, ?_⟩
    have h2 := h (Eb.symm p)
    rw [Eb.apply_symm_apply] at h2
    exact h2.symm
  have hEbsph : ∀ (n : ClosedCell 2) (y : CellBoundary 3),
      Eb (n, cellBoundaryInclusion 3 y) = (n, cellBoundaryInclusion 3 (K y)) := by
    intro n y
    rw [hEb]
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((E3 (cellBoundaryInclusion 3 y, n)).1 : EuclideanSpace ℝ (Fin 3)) = (K y : EuclideanSpace ℝ (Fin 3))
    rw [hE1]
    have hy : ((cellBoundaryInclusion 3 y : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h
      have h1 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := y.2
      have h2 : (y : EuclideanSpace ℝ (Fin 3)) = 0 := h
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    rw [coneMap_of_ne f 1 _ hy]
    have hs : sphereOf _ hy = y := by
      apply Subtype.ext
      show ‖(y : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (y : EuclideanSpace ℝ (Fin 3)) = y
      rw [show ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 from y.2, inv_one, one_smul]
    rw [hs]
    show ‖(y : EuclideanSpace ℝ (Fin 3))‖ • ((K y : CellBoundary 3) : EuclideanSpace ℝ (Fin 3)) = _
    rw [show ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 from y.2, one_smul]
  refine ⟨negative, δ, K, Eb, hnegiff, hδ0, hδball, ?_, ⟨ξ.symm '' S, hCc, hCU, fun y hy => hKfix y hy⟩, ?_,
    hEb1, ?_, ?_, ?_, ?_⟩
  · -- the centre of the original chart is fixed
    rw [hKξ 0 h0t, hg0]
  · -- the WHOLE original closed `e`-ellipsoid, both directions
    intro w hw
    have hv : B (e • w) ∈ ξ.target := hBt _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
      calc e * ‖w‖ ≤ e * 1 := mul_le_mul_of_nonneg_left hw he.le
        _ = e := mul_one e)
    have hgv := hgdisk w hw
    have hu : δ • signedParameter negative w ∈ ξ.target := hδball (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, norm_signedParameter]
      calc δ * ‖w‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hw hδ0.le
        _ = δ := mul_one δ)
    refine ⟨?_, ?_⟩
    · rw [hKξ _ hv, hgv]
    · rw [hKsξ _ hu, ← hgv, g.symm_apply_apply]
  · -- the core is fixed
    intro n
    rw [hEb]
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [hE1, coneMap_of_eq f 1 _ rfl]
    rfl
  · -- the radial norm is preserved
    rintro ⟨n, x⟩
    rw [hEb]
    show ‖((E3 (x, n)).1 : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [hE1, coneMap_norm]
  · -- the attaching boundary moves by `K`, both directions
    intro n y
    refine ⟨hEbsph n y, ?_⟩
    rw [Homeomorph.symm_apply_eq, hEbsph, K.apply_symm_apply]
  · -- the WHOLE attaching region is preserved as a SET (not pointwise)
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show ‖(((Eb q).1 : ClosedCell 2) : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [(hEb1 q).1]; exact hq
    · intro hp
      refine ⟨Eb.symm p, ?_, Eb.apply_symm_apply p⟩
      show ‖(((Eb.symm p).1 : ClosedCell 2) : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [(hEb1 p).2]; exact hp

/-! ## The mandatory adapter on the SAME actual package -/

open Poincare4D.ActualRelativeMarkedNormalCorrection (correctionLaws overlapLaws) in
theorem actualSignedBeltDiskTarget_holds : actualSignedBeltDiskTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε J P V r₁ ρ η H e₂ e₃ hκ₂ hκ₃
    hgerm hcl hov
  -- `det B₀ ≠ 0`, directly from `correctionLaws`
  obtain ⟨_, _, hdet, _⟩ := id hcl
  -- `B₀ (B̄ e₃) ⊆ ξ.target`, from `overlapLaws` at `N = 0`
  obtain ⟨he₂, _, _, _, he₃, _, _, _, hall⟩ := id hov
  have hBt : ∀ z : E2, ‖z‖ ≤ e₃ → ActualMarkedTubeGerm.normalBlock Γ 0 z ∈ ξ.target := by
    intro z hz
    obtain ⟨_, _, _, _, _, _, _, hξt, _⟩ := hall 0 z (by rw [norm_zero]; exact he₂.le) hz
    exact hξt
  exact signedBeltDiskTarget_holds ξ (ActualMarkedTubeGerm.normalBlock Γ 0) e₃ he₃ hdet hBt

/-! ## The raw original-data consumer: ONE replay of the SAME witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeGerm Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualRegularCollarIsotopyExtension Poincare4D.ActualMarkedTubeRadiusTransport
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

set_option maxHeartbeats 4000000 in
/-- **The raw original-data consumer, PROVED.** -/
theorem signedBeltRawTarget_holds :
    Poincare4D.ActualSignedBeltDiskRaw.signedBeltRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u)
      (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  -- ONE replay of the accepted SAME-witness consumer
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, h7, hmeet⟩ :=
    Poincare4D.ActualMarkedAttachingHandleReparam.handleReparamRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂
      hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hΨe, hmk, hW⟩ := hmeet y₀ m₀ h₀ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hΨe, hmk, ?_⟩
  intro W₀ hW₀ hx
  obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hJe, hloc, hN5⟩ := hW W₀ hW₀ hx
  refine ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hJe, hloc, fun hU => ?_⟩
  -- N5 is USED here as the explicit upstream premise; nothing below produces it
  obtain ⟨e₂, e₃, hov, hold, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann, hAe, hlev, α, β, Ocol, Fc, hc1, hc2,
    hc3, hc4, hc5, hc6, sM, sP, χ, Hc, hcol, hg, hHe, hHl, hWiff, Fh, Eh, hrl, hprod, hwhole⟩ := hN5 hU
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s :=
    mul_pos (beltNormalRadius_pos (F.interior.D p₃.val)) (C₃.scales.cut.d (.inl p₃)).s_pos
  -- the mandatory adapter on the SAME `ξ, Γ, e₃` (no rechoice)
  obtain ⟨neg, ell, Kb, Eb, hsb⟩ := actualSignedBeltDiskTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
    (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
    Os Ts h02 h0 hσ m₀ _ _ a b R ξ Ψ c Γ a₁ δ ε J P' V r₁ ρ η H e₂ e₃ hκ₂0 hκ₃0 hgerm hcl hov
  refine ⟨e₂, e₃, hov, hold, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann, hAe, hlev, α, β, Ocol, Fc, hc1, hc2,
    hc3, hc4, hc5, hc6, sM, sP, χ, Hc, hcol, hg, hHe, hHl, hWiff, Fh, Eh, hrl, hprod,
    ⟨neg, ell, Kb, Eb, hsb, ?_⟩, hwhole⟩
  -- the ORIGINAL product incidence, read through `Kb` on the ORIGINAL `Θ₂`
  intro m w
  obtain ⟨hw, h, _, _, hinc⟩ := hwhole m w
  refine ⟨hw, h, fun N' y hκ => ?_⟩
  obtain ⟨_, _, _, _, _, hdisk, _⟩ := id hsb
  obtain ⟨hK1, hK2⟩ := hdisk (w : E2) w.2
  have hsc : (e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2)) = e₃ • (w : E2) := by
    rw [smul_smul, div_mul_cancel₀ _ hκ₃0.ne']
  rw [hinc N' (Kb.symm y) hκ, hsc]
  constructor
  · rintro ⟨hy, hm⟩
    refine ⟨?_, hm⟩
    calc y = Kb (Kb.symm y) := (Kb.apply_symm_apply y).symm
      _ = _ := by rw [hy, hK1]
  · rintro ⟨hy, hm⟩
    refine ⟨?_, hm⟩
    rw [hy, hK2]
end Raw

end Poincare4D.ActualSignedBeltDiskProof

#print axioms Poincare4D.ActualSignedBeltDiskProof.signedBeltDiskTarget_holds
#print axioms Poincare4D.ActualSignedBeltDiskProof.actualSignedBeltDiskTarget_holds
#print axioms Poincare4D.ActualSignedBeltDiskProof.signedBeltRawTarget_holds
