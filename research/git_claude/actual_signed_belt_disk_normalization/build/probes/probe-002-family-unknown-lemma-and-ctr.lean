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
        simp only [signedParameter, PiLp.add_apply]
        cases negative <;> simp <;> split_ifs <;> ring
      map_smul' := fun c x => by
        refine PiLp.ext fun i => ?_
        simp only [signedParameter, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases negative <;> simp <;> split_ifs <;> ring }

theorem signedCLM_apply (negative : Bool) (w : E2) : signedCLM negative w = signedParameter negative w := rfl

theorem det_signedCLM (negative : Bool) :
    LinearMap.det (signedCLM negative : E2 →ₗ[ℝ] E2) = if negative then -1 else 1 := by
  rw [det_eq_ent]
  cases negative <;> simp [ent, signedCLM_apply, signedParameter, EuclideanSpace.single_apply]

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

theorem ctr_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) : δ ≤ ctr δ t ∧ ctr δ t ≤ 1 := by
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
    simp [ctr, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 * 1 by norm_num)]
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
    simp [ctr, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 * t by linarith)]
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

end Poincare4D.ActualSignedBeltDiskProof
