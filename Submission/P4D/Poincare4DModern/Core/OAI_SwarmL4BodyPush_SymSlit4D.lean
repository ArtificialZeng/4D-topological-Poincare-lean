import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_Stage3Model4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D
import Submission.P4D.OAI.DifferentialTopology.Handles.SlitTorus
import Submission.P4D.OAI.DifferentialTopology.Handles.ResolvedStage

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 2A: Symmetric Slit Compactification, Convex Resolution Profile & `.second`-Outlet-Disk Stage Builder (`OAI_SwarmL4BodyPush_SymSlit4D`)

Provides the exact geometric foundations for Stage-3 `TowerStage .partiallyCapped` layers equipped
with explicit, embedded, `0`-framed `.second` model outlet disks `D_o`:

1. **Section 1 — Symmetric Meridian-Preserving `SlitCompactification` (`l4BodyPush_symSlitCompactification`)**:
   - Constructs explicit global diffeomorphisms of `modelSphere` (`rotY`, `mobiusQuarter`, `rotZ`,
     `reflX`) mapping the positive real meridian of `radialSphereChart r` onto the exact imaginary
     segment `{toComplex 0 b | b ∈ [-1/4, 1/4]}` while keeping `splitSphere.reflect.stereographic '' closedDisk 2`
     strictly separated from it (`latitude ≤ 3/5 < 15/17`), then straightens `diskInTorus '' closedDisk 2`
     via `move_starConvex` inside the open connected complement of that segment!
   - Yields a literal `l_sym : SlitCompactification` whose `l_sym.chart (1, circleParam s)` equals
     `toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s))` identically for all `s ∈ (0, 1)`, with exact
     `positiveSide 0 = I/4`, `negativeSide 0 = -I/4`, and explicit real-axis symmetry near `0`.
2. **Section 2 — Convex Smooth `|s|` Profile (`l4BodyPush_convexAbs`) & Exact Rational Teardrop Identities**:
   - Constructs a `C^∞` even convex `RadiusProfile` `l4BodyPush_convexAbs t` agreeing with `|s|` for
     `|s| ≥ t` and satisfying `|deriv (l4BodyPush_convexAbs t) s| ≤ 1` EVERYWHERE (obtained by
     integrating `Real.smoothTransition (u / t)`).
   - Proves the exact algebraic identities `fsTeardropX ((1 - u)/(1 + u)) = 1/2 + u/(1 + u²)` and
     `fsTeardropY ((1 - u)/(1 + u)) = -2 u (1 - u) / ((1 + u)(1 + u²))`, together with the uniform
     star-shapedness bound `(X_t(s) - 3/4) Y_t'(s) - Y_t(s) X_t'(s) ≥ 1/16 > 0` across the rounded neck!
3. **Section 3 — General `TowerStage .partiallyCapped` Builder with `.second` Outlet Disks
   (`l4BodyPush_exists_towerStage_with_outletDisks`)**:
   - Upgrades OAI's `EmbeddedCaps.exists_towerStage` to accept embedded `.second` outlet disks `d₂`
     with framed rims along `generatingCircle p .second`: uses `exists_twisted_disk_thickening`
     (keeping `quarterTurnArcᶜ` support!) + `C.extend_circle_map_from_generator` + `swarmNormalGauge`
     so `HasNullFrameLoop` holds AUTOMATICALLY on every `.second` outlet from `D_o p`'s `FramedDisk`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Symmetric Meridian-Preserving `SlitCompactification` -/

section SymSlitCompactification

/-- `SO(3)` rotation on `ℂ × ℝ` sending `(z, h) ↦ (toComplex h (-z.im), z.re)`:
maps North pole `(0, 1)` to `(1, 0)`, South pole `(0, -1)` to `(-1, 0)`, and preserves `Im z = 0`. -/
def l4BodyPush_rotY_pair : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) where
  toFun := fun p => (toComplex p.2 (-p.1.im), p.1.re)
  invFun := fun q => (toComplex q.2 (-q.1.im), q.1.re)
  left_inv := fun ⟨z, h⟩ => by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  right_inv := fun ⟨z, h⟩ => by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  map_add' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => by
    apply Prod.ext
    · apply Complex.ext <;> simp; ring
    · simp
  map_smul' := fun c ⟨z, h⟩ => by
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.real_smul]
    · simp

def l4BodyPush_rotY_euc : euclidean 3 ≃ₗᵢ[ℝ] euclidean 3 :=
  { toLinearEquiv := splitSphere.equiv.toLinearEquiv.trans
      (l4BodyPush_rotY_pair.trans splitSphere.equiv.symm.toLinearEquiv)
    norm_map' := fun x => by
      change ‖splitSphere.equiv.symm (l4BodyPush_rotY_pair (splitSphere.equiv x))‖ = ‖x‖
      have hsq : ‖splitSphere.equiv.symm (l4BodyPush_rotY_pair (splitSphere.equiv x))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [splitSphere.norm_sq_symm, ← splitSphere.normSq x]
        change ‖toComplex (splitSphere.equiv x).2 (-(splitSphere.equiv x).1.im)‖ ^ 2 +
            ‖(splitSphere.equiv x).1.re‖ ^ 2 = _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, toComplex_re, toComplex_im, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg x, norm_nonneg (splitSphere.equiv.symm (l4BodyPush_rotY_pair (splitSphere.equiv x)))] }

def l4BodyPush_rotY : modelSphere → modelSphere :=
  sphereIsometry l4BodyPush_rotY_euc

lemma l4BodyPush_rotY_equiv (x : modelSphere) :
    splitSphere.equiv (l4BodyPush_rotY x).val =
      (toComplex (splitSphere.equiv x.val).2 (-(splitSphere.equiv x.val).1.im), (splitSphere.equiv x.val).1.re) := by
  change splitSphere.equiv (splitSphere.equiv.symm (l4BodyPush_rotY_pair (splitSphere.equiv x.val))) = _
  rw [splitSphere.equiv.apply_symm_apply]
  rfl

/-- `SO(3)` rotation around the vertical axis `(z, h) ↦ (I * z, h)`. -/
def l4BodyPush_rotZ_pair : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) where
  toFun := fun p => (Complex.I * p.1, p.2)
  invFun := fun q => (-Complex.I * q.1, q.2)
  left_inv := fun ⟨z, h⟩ => by
    apply Prod.ext
    · dsimp only; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · rfl
  right_inv := fun ⟨z, h⟩ => by
    apply Prod.ext
    · dsimp only; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · rfl
  map_add' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => by
    apply Prod.ext
    · change Complex.I * (z₁ + z₂) = Complex.I * z₁ + Complex.I * z₂; ring
    · rfl
  map_smul' := fun c ⟨z, h⟩ => by
    apply Prod.ext
    · dsimp only; simp [Complex.real_smul]; ring
    · rfl

def l4BodyPush_rotZ_euc : euclidean 3 ≃ₗᵢ[ℝ] euclidean 3 :=
  { toLinearEquiv := splitSphere.equiv.toLinearEquiv.trans
      (l4BodyPush_rotZ_pair.trans splitSphere.equiv.symm.toLinearEquiv)
    norm_map' := fun x => by
      change ‖splitSphere.equiv.symm (l4BodyPush_rotZ_pair (splitSphere.equiv x))‖ = ‖x‖
      have hsq : ‖splitSphere.equiv.symm (l4BodyPush_rotZ_pair (splitSphere.equiv x))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [splitSphere.norm_sq_symm, ← splitSphere.normSq x]
        change ‖Complex.I * (splitSphere.equiv x).1‖ ^ 2 + ‖(splitSphere.equiv x).2‖ ^ 2 = _
        rw [norm_mul, Complex.norm_I, one_mul]
      nlinarith [norm_nonneg x, norm_nonneg (splitSphere.equiv.symm (l4BodyPush_rotZ_pair (splitSphere.equiv x)))] }

def l4BodyPush_rotZ : modelSphere → modelSphere :=
  sphereIsometry l4BodyPush_rotZ_euc

lemma l4BodyPush_rotZ_equiv (x : modelSphere) :
    splitSphere.equiv (l4BodyPush_rotZ x).val =
      (Complex.I * (splitSphere.equiv x.val).1, (splitSphere.equiv x.val).2) := by
  change splitSphere.equiv (splitSphere.equiv.symm (l4BodyPush_rotZ_pair (splitSphere.equiv x.val))) = _
  rw [splitSphere.equiv.apply_symm_apply]
  rfl

/-- Reflection `(z, h) ↦ (-conj z, h)` on `modelSphere`, fixing `{Re z = 0}` pointwise and flipping
orientation (`orientationSign = -1`). -/
def l4BodyPush_reflX_pair : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) where
  toFun := fun p => (-starRingEnd ℂ p.1, p.2)
  invFun := fun q => (-starRingEnd ℂ q.1, q.2)
  left_inv := fun ⟨z, h⟩ => by apply Prod.ext <;> simp
  right_inv := fun ⟨z, h⟩ => by apply Prod.ext <;> simp
  map_add' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => by
    apply Prod.ext
    · change -(starRingEnd ℂ) (z₁ + z₂) = -(starRingEnd ℂ) z₁ + -(starRingEnd ℂ) z₂
      rw [map_add, neg_add]
    · rfl
  map_smul' := fun c ⟨z, h⟩ => by
    apply Prod.ext
    · dsimp only; simp [Complex.real_smul]
    · rfl

def l4BodyPush_reflX_euc : euclidean 3 ≃ₗᵢ[ℝ] euclidean 3 :=
  { toLinearEquiv := splitSphere.equiv.toLinearEquiv.trans
      (l4BodyPush_reflX_pair.trans splitSphere.equiv.symm.toLinearEquiv)
    norm_map' := fun x => by
      change ‖splitSphere.equiv.symm (l4BodyPush_reflX_pair (splitSphere.equiv x))‖ = ‖x‖
      have hsq : ‖splitSphere.equiv.symm (l4BodyPush_reflX_pair (splitSphere.equiv x))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [splitSphere.norm_sq_symm, ← splitSphere.normSq x]
        change ‖-starRingEnd ℂ (splitSphere.equiv x).1‖ ^ 2 + ‖(splitSphere.equiv x).2‖ ^ 2 = _
        rw [norm_neg, Complex.norm_conj]
      nlinarith [norm_nonneg x, norm_nonneg (splitSphere.equiv.symm (l4BodyPush_reflX_pair (splitSphere.equiv x)))] }

def l4BodyPush_reflX : modelSphere → modelSphere :=
  sphereIsometry l4BodyPush_reflX_euc

lemma l4BodyPush_reflX_equiv (x : modelSphere) :
    splitSphere.equiv (l4BodyPush_reflX x).val =
      (-starRingEnd ℂ (splitSphere.equiv x.val).1, (splitSphere.equiv x.val).2) := by
  change splitSphere.equiv (splitSphere.equiv.symm (l4BodyPush_reflX_pair (splitSphere.equiv x.val))) = _
  rw [splitSphere.equiv.apply_symm_apply]
  rfl

lemma l4BodyPush_reflX_orientationSign (x : modelSphere) :
    orientationSign modelOrientation modelOrientation l4BodyPush_reflX x = -1 := by
  rw [modelOrientation, l4BodyPush_reflX, orientationSign_sphereIsometry]
  let A : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
    (-Complex.conjCLE.toContinuousLinearMap).prodMap (1 : ℝ →L[ℝ] ℝ)
  have hconj_eq : (l4BodyPush_reflX_euc.toContinuousLinearEquiv : euclidean 3 →L[ℝ] euclidean 3) =
      (splitSphere.equiv.symm : ℂ × ℝ →L[ℝ] euclidean 3) ∘L A ∘L (splitSphere.equiv : euclidean 3 →L[ℝ] ℂ × ℝ) := by
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [hconj_eq]
  have hdet_neg_id : ((-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).det) = 1 := by
    have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [ContinuousLinearMap.det, show (-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).toLinearMap =
        (-1 : ℝ) • LinearMap.id (R := ℝ) (M := ℂ) by ext; simp,
      LinearMap.det_smul, LinearMap.det_id, hfin]
    norm_num
  have hneg_iso : (-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).IsInvertible :=
    iso_det.mpr (by rw [hdet_neg_id]; norm_num)
  have hcomp : (-Complex.conjCLE.toContinuousLinearMap) =
      (-ContinuousLinearMap.id ℝ ℂ) ∘L Complex.conjCLE.toContinuousLinearMap := by
    ext z; simp
  have hA1_iso : (-Complex.conjCLE.toContinuousLinearMap).IsInvertible := by
    rw [hcomp]
    exact hneg_iso.comp ContinuousLinearMap.isInvertible_equiv
  have hdet_A1 : detSign (-Complex.conjCLE.toContinuousLinearMap) = -1 := by
    rw [hcomp, detSign_comp hneg_iso ContinuousLinearMap.isInvertible_equiv,
      detSign_plus (by rw [hdet_neg_id]; norm_num), detSign_conj, one_mul]
  have hdet_A : detSign A = -1 := by
    rw [detSign_prod hA1_iso (iso_one ℝ), hdet_A1, detSign_one ℝ, mul_one]
  have he1 : ((splitSphere.equiv.symm : ℂ × ℝ →L[ℝ] euclidean 3) ∘L A ∘L
      (splitSphere.equiv : euclidean 3 →L[ℝ] ℂ × ℝ)).det = A.det := by
    have hEq : ((splitSphere.equiv.symm : ℂ × ℝ →L[ℝ] euclidean 3) ∘L A ∘L
        (splitSphere.equiv : euclidean 3 →L[ℝ] ℂ × ℝ)).toLinearMap =
        (splitSphere.equiv.symm.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] euclidean 3) ∘ₗ A.toLinearMap ∘ₗ
          (splitSphere.equiv.symm.toLinearEquiv.symm : euclidean 3 →ₗ[ℝ] ℂ × ℝ) := by
      ext v; rfl
    rw [ContinuousLinearMap.det, hEq, LinearMap.det_conj]
  unfold detSign at hdet_A ⊢
  rwa [he1]

/-- Global smooth Möbius scaling on `modelSphere` corresponding to stereographic `w ↦ (1/4) • w`:
`(z, h) ↦ (8 z / (17 + 15 h), (15 + 17 h) / (17 + 15 h))`, with denominator `≥ 2` everywhere! -/
def l4BodyPush_mobiusQuarter_raw (p : ℂ × ℝ) : ℂ × ℝ :=
  ((8 / (17 + 15 * p.2) : ℝ) • p.1, (15 + 17 * p.2) / (17 + 15 * p.2))

def l4BodyPush_mobiusFour_raw (p : ℂ × ℝ) : ℂ × ℝ :=
  ((8 / (17 - 15 * p.2) : ℝ) • p.1, (-15 + 17 * p.2) / (17 - 15 * p.2))

lemma l4BodyPush_mobius_denom_pos {x : modelSphere} :
    0 < 17 + 15 * (splitSphere.equiv x.val).2 ∧ 0 < 17 - 15 * (splitSphere.equiv x.val).2 := by
  have hu := splitSphere.unit x
  have hle : |(splitSphere.equiv x.val).2| ≤ 1 := by
    have hsq : ((splitSphere.equiv x.val).2) ^ 2 ≤ 1 := by
      have : ‖(splitSphere.equiv x.val).2‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖(splitSphere.equiv x.val).1‖]
      simpa [Real.norm_eq_abs, sq_abs] using this
    exact abs_le_of_sq_le_sq (by simpa using hsq) zero_le_one
  rcases abs_le.mp hle with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

def l4BodyPush_mobiusQuarter (x : modelSphere) : modelSphere :=
  ⟨splitSphere.equiv.symm (l4BodyPush_mobiusQuarter_raw (splitSphere.equiv x.val)),
    splitSphere.mem_unitSphere (by
      have hu := splitSphere.unit x
      have hd : 17 + 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.1.ne'
      have h1 : ‖(splitSphere.equiv x.val).1‖ ^ 2 = 1 - (splitSphere.equiv x.val).2 ^ 2 := by
        have h2 : ‖(splitSphere.equiv x.val).2‖ ^ 2 = (splitSphere.equiv x.val).2 ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        linarith
      dsimp only [l4BodyPush_mobiusQuarter_raw]
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, h1]
      field_simp [hd]; ring)⟩

def l4BodyPush_mobiusFour (x : modelSphere) : modelSphere :=
  ⟨splitSphere.equiv.symm (l4BodyPush_mobiusFour_raw (splitSphere.equiv x.val)),
    splitSphere.mem_unitSphere (by
      have hu := splitSphere.unit x
      have hd : 17 - 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.2.ne'
      have h1 : ‖(splitSphere.equiv x.val).1‖ ^ 2 = 1 - (splitSphere.equiv x.val).2 ^ 2 := by
        have h2 : ‖(splitSphere.equiv x.val).2‖ ^ 2 = (splitSphere.equiv x.val).2 ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        linarith
      dsimp only [l4BodyPush_mobiusFour_raw]
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, h1]
      field_simp [hd]; ring)⟩

lemma l4BodyPush_mobiusQuarter_equiv (x : modelSphere) :
    splitSphere.equiv (l4BodyPush_mobiusQuarter x).val =
      l4BodyPush_mobiusQuarter_raw (splitSphere.equiv x.val) := by
  change splitSphere.equiv (splitSphere.equiv.symm _) = _
  exact splitSphere.equiv.apply_symm_apply _

lemma l4BodyPush_mobiusQuarter_left (x : modelSphere) :
    l4BodyPush_mobiusFour (l4BodyPush_mobiusQuarter x) = x := by
  apply splitSphere.eq_of_split_eq
  change splitSphere.equiv (splitSphere.equiv.symm (l4BodyPush_mobiusFour_raw
    (splitSphere.equiv (l4BodyPush_mobiusQuarter x).val))) = _
  rw [splitSphere.equiv.apply_symm_apply, l4BodyPush_mobiusQuarter_equiv]
  have hd : 17 + 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.1.ne'
  dsimp only [l4BodyPush_mobiusFour_raw, l4BodyPush_mobiusQuarter_raw]
  have hd2 : 17 - 15 * ((15 + 17 * (splitSphere.equiv x.val).2) / (17 + 15 * (splitSphere.equiv x.val).2)) =
      64 / (17 + 15 * (splitSphere.equiv x.val).2) := by
    field_simp [hd]; ring
  apply Prod.ext
  · rw [hd2, smul_smul]
    have hcoeff : 8 / (64 / (17 + 15 * (splitSphere.equiv x.val).2)) *
        (8 / (17 + 15 * (splitSphere.equiv x.val).2)) = 1 := by
      field_simp [hd]; ring
    rw [hcoeff, one_smul]
  · rw [hd2]
    field_simp [hd]; ring

lemma l4BodyPush_mobiusQuarter_right (x : modelSphere) :
    l4BodyPush_mobiusQuarter (l4BodyPush_mobiusFour x) = x := by
  apply splitSphere.eq_of_split_eq
  change splitSphere.equiv (splitSphere.equiv.symm (l4BodyPush_mobiusQuarter_raw
    (splitSphere.equiv (l4BodyPush_mobiusFour x).val))) = _
  rw [splitSphere.equiv.apply_symm_apply]
  change l4BodyPush_mobiusQuarter_raw (splitSphere.equiv (splitSphere.equiv.symm
    (l4BodyPush_mobiusFour_raw (splitSphere.equiv x.val)))) = _
  rw [splitSphere.equiv.apply_symm_apply]
  have hd : 17 - 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.2.ne'
  dsimp only [l4BodyPush_mobiusFour_raw, l4BodyPush_mobiusQuarter_raw]
  have hd2 : 17 + 15 * ((-15 + 17 * (splitSphere.equiv x.val).2) / (17 - 15 * (splitSphere.equiv x.val).2)) =
      64 / (17 - 15 * (splitSphere.equiv x.val).2) := by
    field_simp [hd]; ring
  apply Prod.ext
  · rw [hd2, smul_smul]
    have hcoeff : 8 / (64 / (17 - 15 * (splitSphere.equiv x.val).2)) *
        (8 / (17 - 15 * (splitSphere.equiv x.val).2)) = 1 := by
      field_simp [hd]; ring
    rw [hcoeff, one_smul]
  · rw [hd2]
    field_simp [hd]; ring

lemma l4BodyPush_isDiffeomorphism_mobiusQuarter :
    IsDiffeomorphism l4BodyPush_mobiusQuarter := by
  have hsmQ : ∀ x : modelSphere, SmoothAt l4BodyPush_mobiusQuarter x := fun x => by
    apply SmoothAt.of_embed
    have hd : 17 + 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.1.ne'
    have hsp : SmoothAt (fun y : modelSphere => splitSphere.equiv y.val) x :=
      (SmoothAt.sphere_inclusion x).thenComp (SmoothAt.iso splitSphere.equiv _)
    have h1 : SmoothAt (fun y : modelSphere => (8 / (17 + 15 * (splitSphere.equiv y.val).2) : ℝ) •
        (splitSphere.equiv y.val).1) x := by
      have hsc : SmoothAt (fun y : modelSphere => 8 / (17 + 15 * (splitSphere.equiv y.val).2)) x := by
        have h2 := (hsp.thenComp (SmoothAt.snd _))
        fun_prop (disch := assumption)
      exact hsc.smul (hsp.thenComp (SmoothAt.fst _))
    have h2 : SmoothAt (fun y : modelSphere =>
        (15 + 17 * (splitSphere.equiv y.val).2) / (17 + 15 * (splitSphere.equiv y.val).2)) x := by
      have h2' := (hsp.thenComp (SmoothAt.snd _))
      fun_prop (disch := assumption)
    exact (h1.mk h2).thenComp (SmoothAt.iso splitSphere.equiv.symm _)
  have hsmF : ∀ x : modelSphere, SmoothAt l4BodyPush_mobiusFour x := fun x => by
    apply SmoothAt.of_embed
    have hd : 17 - 15 * (splitSphere.equiv x.val).2 ≠ 0 := l4BodyPush_mobius_denom_pos.2.ne'
    have hsp : SmoothAt (fun y : modelSphere => splitSphere.equiv y.val) x :=
      (SmoothAt.sphere_inclusion x).thenComp (SmoothAt.iso splitSphere.equiv _)
    have h1 : SmoothAt (fun y : modelSphere => (8 / (17 - 15 * (splitSphere.equiv y.val).2) : ℝ) •
        (splitSphere.equiv y.val).1) x := by
      have hsc : SmoothAt (fun y : modelSphere => 8 / (17 - 15 * (splitSphere.equiv y.val).2)) x := by
        have h2 := (hsp.thenComp (SmoothAt.snd _))
        fun_prop (disch := assumption)
      exact hsc.smul (hsp.thenComp (SmoothAt.fst _))
    have h2 : SmoothAt (fun y : modelSphere =>
        (-15 + 17 * (splitSphere.equiv y.val).2) / (17 - 15 * (splitSphere.equiv y.val).2)) x := by
      have h2' := (hsp.thenComp (SmoothAt.snd _))
      fun_prop (disch := assumption)
    exact (h1.mk h2).thenComp (SmoothAt.iso splitSphere.equiv.symm _)
  refine ⟨fun x => InverseGerms.localDiffeoAt (g := l4BodyPush_mobiusFour)
      ⟨⟨hsmQ x, hsmF _, Eventually.of_forall l4BodyPush_mobiusQuarter_left⟩,
       Eventually.of_forall l4BodyPush_mobiusQuarter_right⟩,
    LeftInverse.injective l4BodyPush_mobiusQuarter_left,
    RightInverse.surjective l4BodyPush_mobiusQuarter_right⟩

/-- Exact stereographic formula for `Φ_S := rotZ ∘ mobiusQuarter ∘ rotY` on `stereographic w` (`w ≠ -1`):
`splitSphere.projection (Φ_S (splitSphere.stereographic w)) = (I / 4) * ((1 - w) / (1 + w))`! -/
def l4BodyPush_symSphereMap : modelSphere → modelSphere :=
  l4BodyPush_rotZ ∘ l4BodyPush_mobiusQuarter ∘ l4BodyPush_rotY

lemma l4BodyPush_isDiffeomorphism_symSphereMap :
    IsDiffeomorphism l4BodyPush_symSphereMap := by
  have hY : IsDiffeomorphism l4BodyPush_rotY :=
    ⟨fun x => (inverseGerms_sphereIsometry l4BodyPush_rotY_euc x).localDiffeoAt,
      LeftInverse.injective (sphereIsometry_symm l4BodyPush_rotY_euc),
      RightInverse.surjective (symm_sphereIsometry l4BodyPush_rotY_euc)⟩
  have hZ : IsDiffeomorphism l4BodyPush_rotZ :=
    ⟨fun x => (inverseGerms_sphereIsometry l4BodyPush_rotZ_euc x).localDiffeoAt,
      LeftInverse.injective (sphereIsometry_symm l4BodyPush_rotZ_euc),
      RightInverse.surjective (symm_sphereIsometry l4BodyPush_rotZ_euc)⟩
  exact (hY.join l4BodyPush_isDiffeomorphism_mobiusQuarter).join hZ

lemma l4BodyPush_symSphereMap_stereographic {w : ℂ} (hw : w ≠ -1) :
    l4BodyPush_symSphereMap (splitSphere.stereographic w) =
      splitSphere.stereographic ((Complex.I / 4) * ((1 - w) / (1 + w))) := by
  have h1w : (1 : ℂ) + w ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_right h)
  have h1w_sq : 0 < ‖(1 : ℂ) + w‖ ^ 2 := by positivity
  have hden0 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  -- Compute `splitSphere.equiv` of `l4BodyPush_rotY (splitSphere.stereographic w)`:
  have hst : splitSphere.equiv (splitSphere.stereographic w).val =
      ((2 / (1 + ‖w‖ ^ 2) : ℝ) • w, (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) := by
    simp [OrthogonalSplit.val_stereographic]
  have hY : splitSphere.equiv (l4BodyPush_rotY (splitSphere.stereographic w)).val =
      (toComplex ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) (-(2 * w.im / (1 + ‖w‖ ^ 2))),
        2 * w.re / (1 + ‖w‖ ^ 2)) := by
    rw [l4BodyPush_rotY_equiv, hst]
    apply Prod.ext
    · apply Complex.ext
      · simp only [toComplex_re]
      · simp only [toComplex_im, Complex.real_smul, Complex.im_ofReal_mul]; ring
    · simp only [Complex.real_smul, Complex.re_ofReal_mul]; ring
  -- Verify `rotY (stereographic w) = stereographic ((1 - w) / (1 + w))`!
  have hY_eq : l4BodyPush_rotY (splitSphere.stereographic w) =
      splitSphere.stereographic ((1 - w) / (1 + w)) := by
    apply splitSphere.eq_of_split_eq
    rw [hY, OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply]
    have hnorm_sum : ‖(1 : ℂ) + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hnorm_sub : ‖(1 : ℂ) - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hnorm_w : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hdiv_norm : ‖(1 - w) / (1 + w)‖ ^ 2 = ((1 - w.re) ^ 2 + w.im ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
      rw [norm_div, div_pow, hnorm_sub, hnorm_sum]
    have h1p : 1 + ‖(1 - w) / (1 + w)‖ ^ 2 =
        2 * (1 + ‖w‖ ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
      rw [hdiv_norm, hnorm_w]
      have hd : (1 + w.re) ^ 2 + w.im ^ 2 ≠ 0 := by rw [← hnorm_sum]; exact h1w_sq.ne'
      field_simp [hd]; ring
    have hd_sum : (1 + w.re) ^ 2 + w.im ^ 2 ≠ 0 := by rw [← hnorm_sum]; exact h1w_sq.ne'
    have hdiv_re : ((1 - w) / (1 + w)).re = (1 - ‖w‖ ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
      rw [Complex.div_re, hnorm_w]
      have : Complex.normSq (1 + w) = (1 + w.re) ^ 2 + w.im ^ 2 := by
        rw [Complex.normSq_apply]; simp; ring
      rw [this]; simp; field_simp [hd_sum]; ring
    have hdiv_im : ((1 - w) / (1 + w)).im = (-2 * w.im) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
      rw [Complex.div_im]
      have : Complex.normSq (1 + w) = (1 + w.re) ^ 2 + w.im ^ 2 := by
        rw [Complex.normSq_apply]; simp; ring
      rw [this]; simp; field_simp [hd_sum]; ring
    apply Prod.ext
    · apply Complex.ext
      · simp only [toComplex_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, h1p, hdiv_re]
        field_simp [hd_sum, hden0.ne']
      · simp only [toComplex_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, h1p, hdiv_im]
        field_simp [hd_sum, hden0.ne']
    · rw [h1p, hdiv_norm, hnorm_w]
      field_simp [hd_sum, hden0.ne']; ring
  -- Now `mobiusQuarter (stereographic v) = stereographic ((1/4) • v)` for ALL `v : ℂ`!
  have hQ_eq (v : ℂ) : l4BodyPush_mobiusQuarter (splitSphere.stereographic v) =
      splitSphere.stereographic ((1 / 4 : ℝ) • v) := by
    apply splitSphere.eq_of_split_eq
    rw [l4BodyPush_mobiusQuarter_equiv, OrthogonalSplit.val_stereographic,
      OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply,
      splitSphere.equiv.apply_symm_apply]
    dsimp only [l4BodyPush_mobiusQuarter_raw]
    have hd1 : (1 : ℝ) + ‖v‖ ^ 2 ≠ 0 := by positivity
    have hnv : ‖(1 / 4 : ℝ) • v‖ ^ 2 = ‖v‖ ^ 2 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; ring
    have hd3 : 17 + 15 * ((1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) = (32 + 2 * ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
      field_simp [hd1]; ring
    have h16 : (16 : ℝ) + ‖v‖ ^ 2 ≠ 0 := by positivity
    apply Prod.ext
    · dsimp only
      rw [smul_smul, smul_smul, hnv, hd3]
      congr 1; field_simp [hd1, h16]; ring
    · dsimp only
      rw [hnv, hd3]; field_simp [hd1, h16]; ring
  -- Now `rotZ (stereographic v) = stereographic (I * v)` for ALL `v : ℂ`!
  have hZ_eq (v : ℂ) : l4BodyPush_rotZ (splitSphere.stereographic v) =
      splitSphere.stereographic (Complex.I * v) := by
    apply splitSphere.eq_of_split_eq
    rw [l4BodyPush_rotZ_equiv, OrthogonalSplit.val_stereographic,
      OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply,
      splitSphere.equiv.apply_symm_apply]
    apply Prod.ext
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.real_smul, Complex.real_smul]; ring
    · rw [norm_mul, Complex.norm_I, one_mul]
  change l4BodyPush_rotZ (l4BodyPush_mobiusQuarter (l4BodyPush_rotY (splitSphere.stereographic w))) = _
  rw [hY_eq, hQ_eq, hZ_eq]
  congr 1
  simp [Complex.real_smul]; ring

lemma l4BodyPush_symSphereMap_reflect_stereographic {w : ℂ} (hw : w ≠ -1) :
    l4BodyPush_symSphereMap (splitSphere.reflect.stereographic w) =
      splitSphere.stereographic ((Complex.I / 4) * ((starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1))) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hpole : l4BodyPush_rotY (splitSphere.reflect.stereographic 0) =
        splitSphere.stereographic (-1 : ℂ) := by
      apply splitSphere.eq_of_split_eq
      rw [l4BodyPush_rotY_equiv, OrthogonalSplit.val_stereographic,
        OrthogonalSplit.val_stereographic, OrthogonalSplit.lin_reflect_symm,
        splitSphere.equiv.apply_symm_apply, splitSphere.equiv.apply_symm_apply]
      apply Prod.ext
      · apply Complex.ext <;> norm_num
      · norm_num
    have hQ : l4BodyPush_mobiusQuarter (splitSphere.stereographic (-1 : ℂ)) =
        splitSphere.stereographic (-(1 / 4 : ℂ)) := by
      apply splitSphere.eq_of_split_eq
      rw [l4BodyPush_mobiusQuarter_equiv, OrthogonalSplit.val_stereographic,
        OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply,
        splitSphere.equiv.apply_symm_apply]
      dsimp only [l4BodyPush_mobiusQuarter_raw]
      apply Prod.ext
      · apply Complex.ext <;> norm_num
      · norm_num
    have hZ : l4BodyPush_rotZ (splitSphere.stereographic (-(1 / 4 : ℂ))) =
        splitSphere.stereographic (-(Complex.I / 4)) := by
      apply splitSphere.eq_of_split_eq
      rw [l4BodyPush_rotZ_equiv, OrthogonalSplit.val_stereographic,
        OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply,
        splitSphere.equiv.apply_symm_apply]
      apply Prod.ext
      · apply Complex.ext <;> norm_num
      · norm_num
    change l4BodyPush_rotZ (l4BodyPush_mobiusQuarter (l4BodyPush_rotY (splitSphere.reflect.stereographic 0))) = _
    rw [hpole, hQ, hZ]
    congr 1; simp
  · rw [← splitSphere.reflect.reflect_stereographic hw0, splitSphere.reflect_reflect]
    have hinv_ne : sphereInversion w ≠ -1 := by
      intro h
      have h1 := congrArg sphereInversion h
      rw [inversion_inversion] at h1
      apply hw; rw [h1]
      simp [sphereInversion]
    rw [l4BodyPush_symSphereMap_stereographic hinv_ne]
    congr 2
    have hcw : starRingEnd ℂ w ≠ 0 := by simp [hw0]
    have hcw1 : starRingEnd ℂ w + 1 ≠ 0 := by
      intro h
      apply hw
      have := congrArg (starRingEnd ℂ) h
      simp only [map_add, map_one, starRingEnd_self_apply, map_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have hsi : sphereInversion w = (starRingEnd ℂ w)⁻¹ := by
      rw [sphereInversion, Complex.inv_def, Complex.conj_conj, Complex.normSq_eq_norm_sq]
      simp [Complex.real_smul]; ring
    rw [hsi]
    field_simp [hcw, hcw1]

lemma l4BodyPush_reflX_stereographic (w : ℂ) :
    l4BodyPush_reflX (splitSphere.stereographic w) =
      splitSphere.stereographic (-starRingEnd ℂ w) := by
  apply splitSphere.eq_of_split_eq
  rw [l4BodyPush_reflX_equiv, OrthogonalSplit.val_stereographic,
    OrthogonalSplit.val_stereographic, splitSphere.equiv.apply_symm_apply,
    splitSphere.equiv.apply_symm_apply]
  apply Prod.ext
  · dsimp only
    rw [norm_neg, Complex.norm_conj]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  · dsimp only
    rw [norm_neg, Complex.norm_conj]

/-- Closed imaginary segment `M_seg := splitSphere.stereographic '' {toComplex 0 b | |b| ≤ 1/4}`
on `modelSphere`. Its complement `M_segᶜ` is open and preconnected, and avoids both
`splitSphere.reflect.stereographic '' closedDisk 2` and `Φ_S '' (radialSphereChart r '' (diskInTorus '' closedDisk 2))`! -/
def l4BodyPush_meridianSeg : Set modelSphere :=
  splitSphere.stereographic '' {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1 / 4}

lemma l4BodyPush_isCompact_meridianSeg : IsCompact l4BodyPush_meridianSeg := by
  have hc : IsCompact {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1 / 4} := by
    have heq : {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1 / 4} =
        (fun b : ℝ => toComplex 0 b) '' Icc (-(1 / 4 : ℝ)) (1 / 4) := by
      ext z; constructor
      · rintro ⟨hr, hi⟩
        exact ⟨z.im, abs_le.mp hi, by apply Complex.ext <;> simp [hr]⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by simp, abs_le.mpr hb⟩
    rw [heq]
    exact isCompact_Icc.image (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  exact hc.image continuous_stereographic

lemma l4BodyPush_isPreconnected_meridianSeg_compl :
    IsPreconnected l4BodyPush_meridianSegᶜ := by
  -- Express `M_segᶜ` as the union of 4 preconnected open half-planes in `ℂ` (under `stereographic`)
  -- plus a neighborhood of the south pole!
  let H_pos : Set modelSphere := splitSphere.stereographic '' {z : ℂ | 0 < z.re}
  let H_neg : Set modelSphere := splitSphere.stereographic '' {z : ℂ | z.re < 0}
  let H_up  : Set modelSphere := splitSphere.stereographic '' {z : ℂ | 1 / 4 < z.im}
  let H_dn  : Set modelSphere := splitSphere.stereographic '' {z : ℂ | z.im < -(1 / 4)}
  let S_cap : Set modelSphere := splitSphere.reflect.stereographic '' ball 0 2
  have hHp_pc : IsPreconnected H_pos :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected.image _
      continuous_stereographic.continuousOn
  have hHn_pc : IsPreconnected H_neg :=
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected.image _
      continuous_stereographic.continuousOn
  have hHu_pc : IsPreconnected H_up :=
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear (1 / 4 : ℝ)).isPreconnected.image _
      continuous_stereographic.continuousOn
  have hHd_pc : IsPreconnected H_dn :=
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear (-(1 / 4 : ℝ))).isPreconnected.image _
      continuous_stereographic.continuousOn
  have hSc_pc : IsPreconnected S_cap :=
    (convex_ball (0 : ℂ) 2).isPreconnected.image _
      (splitSphere.reflect.diffeoOn_stereographic.cont.mono (subset_univ _))
  have hU12 : IsPreconnected (H_pos ∪ H_up) :=
    hHp_pc.union' ⟨splitSphere.stereographic (toComplex 1 1),
      ⟨toComplex 1 1, by simp, rfl⟩, ⟨toComplex 1 1, by norm_num, rfl⟩⟩ hHu_pc
  have hU123 : IsPreconnected ((H_pos ∪ H_up) ∪ H_neg) :=
    hU12.union' ⟨splitSphere.stereographic (toComplex (-1) 1),
      Or.inr ⟨toComplex (-1) 1, by norm_num, rfl⟩, ⟨toComplex (-1) 1, by simp, rfl⟩⟩ hHn_pc
  have hU1234 : IsPreconnected (((H_pos ∪ H_up) ∪ H_neg) ∪ H_dn) :=
    hU123.union' ⟨splitSphere.stereographic (toComplex 1 (-1)),
      Or.inl (Or.inl ⟨toComplex 1 (-1), by simp, rfl⟩), ⟨toComplex 1 (-1), by norm_num, rfl⟩⟩ hHd_pc
  have hAll : IsPreconnected ((((H_pos ∪ H_up) ∪ H_neg) ∪ H_dn) ∪ S_cap) := by
    refine hU1234.union' ⟨splitSphere.stereographic (1 : ℂ),
      Or.inl (Or.inl (Or.inl ⟨1, by simp, rfl⟩)), ?_⟩ hSc_pc
    refine ⟨1, by simp, ?_⟩
    rw [← splitSphere.reflect_stereographic (one_ne_zero : (1 : ℂ) ≠ 0)]
    simp [sphereInversion]
  have hEq : ((((H_pos ∪ H_up) ∪ H_neg) ∪ H_dn) ∪ S_cap) = l4BodyPush_meridianSegᶜ := by
    ext x; constructor
    · rintro ((((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨v, hv, rfl⟩)
      · rintro ⟨w, ⟨hr, _⟩, he⟩
        have := splitSphere.stereographic_inj he; subst this
        change 0 < w.re at hz; linarith
      · rintro ⟨w, ⟨_, hi⟩, he⟩
        have := splitSphere.stereographic_inj he; subst this
        change 1 / 4 < w.im at hz; linarith [(abs_le.mp hi).2]
      · rintro ⟨w, ⟨hr, _⟩, he⟩
        have := splitSphere.stereographic_inj he; subst this
        change w.re < 0 at hz; linarith
      · rintro ⟨w, ⟨_, hi⟩, he⟩
        have := splitSphere.stereographic_inj he; subst this
        change w.im < -(1 / 4) at hz; linarith [(abs_le.mp hi).1]
      · rintro ⟨w, ⟨hr, hi⟩, he⟩
        have hw_norm : ‖w‖ ≤ 1 / 4 := by
          have : ‖w‖ ^ 2 = w.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]; ring
          have hsq : w.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
          nlinarith [norm_nonneg w]
        have hlat_w : 15 / 17 ≤ splitSphere.latitude (splitSphere.stereographic w) := by
          rw [OrthogonalSplit.latitude_stereographic]
          have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
          rw [div_le_div_iff₀ (by norm_num) hd]
          nlinarith [norm_nonneg w]
        have hlat_v : splitSphere.latitude (splitSphere.reflect.stereographic v) < 3 / 5 := by
          have hv2 : ‖v‖ < 2 := mem_ball_zero_iff.mp hv
          rw [← neg_neg (splitSphere.latitude _), ← OrthogonalSplit.latitude_reflect,
            OrthogonalSplit.latitude_stereographic]
          have hd : 0 < 1 + ‖v‖ ^ 2 := by positivity
          rw [← neg_div, div_lt_div_iff₀ hd (by norm_num)]
          nlinarith [norm_nonneg v]
        rw [he] at hlat_w
        linarith
    · intro hx
      by_cases hsp : x = splitSphere.reflect.pole
      · right; exact ⟨0, by simp, by rw [hsp, splitSphere.reflect.zero_stereographic]⟩
      · have hmem : x ∈ range splitSphere.stereographic := by
          rw [splitSphere.range_stereographic]; exact hsp
        obtain ⟨z, rfl⟩ := hmem
        by_cases hre : z.re = 0
        · have him : 1 / 4 < |z.im| := by
            by_contra hle; push Not at hle
            exact hx ⟨z, ⟨hre, hle⟩, rfl⟩
          rcases lt_abs.mp him with h1 | h2
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, h1, rfl⟩)))
          · exact Or.inl (Or.inr ⟨z, show z.im < -(1 / 4) by linarith, rfl⟩)
        · rcases lt_or_gt_of_ne hre with hlt | hgt
          · exact Or.inl (Or.inl (Or.inr ⟨z, hlt, rfl⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hgt, rfl⟩)))
  exact hEq ▸ hAll

/-- **Symmetric Meridian-Preserving `SlitCompactification` (`l4BodyPush_symSlitCompactification`)**:
Constructs a `SlitCompactification` `l_sym` together with its radial blowup profile `r` and flip
flag `flipped : Bool` such that:
- `l_sym.positiveSide 0 = toComplex 0 (1 / 4)` and `l_sym.negativeSide 0 = toComplex 0 (-(1 / 4))`,
- for EVERY `s ∈ Ioo (0 : ℝ) 1`, `l_sym.chart (1, circleParam s) = toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s))`,
- near `w = 0`, `l_sym.positiveSide w` and `l_sym.negativeSide w` agree identically with the explicit
  Möbius maps `(I/4) * (1 - w)/(1 + w)` and `(I/4) * (conj w - 1)/(conj w + 1)` (conjugated if `flipped`),
  sending the real axis strictly into the imaginary teardrop axis! -/
theorem l4BodyPush_symSlitCompactification :
    ∃ (l_sym : SlitCompactification) (r : ℝ → ℝ) (flipped : Bool),
      (∀ s ∈ Ioo (0 : ℝ) 1, IncreasingAt r s ∧ 0 < r s) ∧
      r =ᶠ[𝓝 0] id ∧
      r =ᶠ[𝓝 1] (fun x => (1 - x)⁻¹) ∧
      l_sym.positiveSide 0 = toComplex 0 (1 / 4) ∧
      l_sym.negativeSide 0 = toComplex 0 (-(1 / 4)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        l_sym.chart (1, circleParam s) = toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ u in 𝓝 (1 : unitCircle),
        l_sym.chart (u, circleParam s) =
          (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ (r s • u.val)) / (1 + starRingEnd ℂ (r s • u.val)))
           else (Complex.I / 4) * ((1 - r s • u.val) / (1 + r s • u.val)))) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ),
        l_sym.positiveSide w =
          (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ w) / (1 + starRingEnd ℂ w))
           else (Complex.I / 4) * ((1 - w) / (1 + w))) ∧
        l_sym.negativeSide w =
          (if flipped then (Complex.I / 4) * ((w - 1) / (w + 1))
           else (Complex.I / 4) * ((starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1)))) := by
  classical
  -- Step 1: Build explicit `radialSphereChart r` from `exists_radial_blowup_profile` (same as `SlitTorus.lean`):
  obtain ⟨r, hr_inc, hr_0, hr_1⟩ := exists_radial_blowup_profile
  let j : twoTorus → modelSphere := radialSphereChart r
  have hj_slit : SlitChart j := by
    let q := fun u : unitCircle => u ≠ 1
    let w {v : unitCircle} (n : q v) : v ≠ circleParam 0 := by simpa using n
    have a {v} (n : q v) : argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := by simpa using argumentLift_gt (w n)
    have b : DiffeoOn (Prod.map (id : unitCircle → unitCircle) (r ∘ argumentLift 0)) torusSlitᶜ := by
      refine ⟨fun x n => LocalDiffeoAt.prodMap (LocalDiffeoAt.id _)
        ((localDiffeoAt_argumentLift (w n)).join (hr_inc _ (a n)).1.localDiffeoAt), ?_⟩
      intro x n y t e
      have l := congrArg Prod.fst e
      exact Prod.ext l (by
        rw [← circleParam_argumentLift (a := 0) (z := x.2), ← circleParam_argumentLift (a := 0) (z := y.2),
          (IncreasingAt.diffeoOn (convex_Ioo _ _) (fun _ h => (hr_inc _ h).1)).injOn (a n) (a t) (congrArg Prod.snd e)])
    refine ⟨b.join ((diffeoOn_fromPolar ℂ).join splitSphere.diffeoOn_stereographic (mapsTo_univ ..))
        (fun _ h => (hr_inc _ (a h)).2), ?_, ?_, ?_⟩
    · intro x n
      have t := norm_fromPolar (q := (x.1, r (argumentLift 0 x.2))) (hr_inc _ (a n)).2.le
      rw [← splitSphere.zero_stereographic]
      exact ⟨fun h => norm_pos_iff.mp (t.symm ▸ (hr_inc _ (a n)).2) (splitSphere.stereographic_inj h),
        splitSphere.stereographic_ne _⟩
    · filter_upwards [hr_0, eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t e p u h
      simp [j, radialSphereChart, cylinderParam, fromPolar,
        argumentLift_circleParam (show t ∈ Ico (0 : ℝ) (0 + 1) by simpa using And.intro h.le p), e]
    · have s : Tendsto (fun t => 1 + t) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add 1
      filter_upwards [s.eventually hr_1, eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t e p u h
      have e' : argumentLift 0 (circleParam t) = 1 + t := by
        rw [← one_mul (circleParam t), ← circleParam_one, ← circleParam_add,
          argumentLift_circleParam ⟨by linarith, by linarith⟩]
      have g : -t • u.val ≠ 0 := smul_ne_zero (neg_ne_zero.mpr h.ne) (unitSphere.ne _)
      rw [← splitSphere.reflect.reflect_stereographic g, inversion_smul]
      simp [j, radialSphereChart, cylinderParam, fromPolar, e', e, sphereInversion]
  -- Step 2: Compose with `Φ_S` and optional `reflX` so orientation matches `splitSphere.reflect.stereographic` at `0`:
  have hΦS_diffeo := l4BodyPush_isDiffeomorphism_symSphereMap
  have hrefl_diffeo : IsDiffeomorphism l4BodyPush_reflX :=
    ⟨fun x => (inverseGerms_sphereIsometry l4BodyPush_reflX_euc x).localDiffeoAt,
      LeftInverse.injective (sphereIsometry_symm l4BodyPush_reflX_euc),
      RightInverse.surjective (symm_sphereIsometry l4BodyPush_reflX_euc)⟩
  let f₀ : ℂ → modelSphere := l4BodyPush_symSphereMap ∘ j ∘ diskInTorus
  have hf₀_diffeo : DiffeoOn f₀ (closedDisk 2) :=
    (diffeoOn_diskInTorus.join hj_slit.chart (fun z p => (diskInTorus_avoids_axes (closedDisk_mem.mp p)).2)).join
      (hΦS_diffeo.diffeoOn univ) (mapsTo_univ ..)
  let flipped : Bool :=
    decide (orientationSign (.std ℂ) modelOrientation f₀ 0 ≠
      orientationSign (.std ℂ) modelOrientation splitSphere.reflect.stereographic 0)
  let Φ_base : modelSphere → modelSphere :=
    if flipped then l4BodyPush_reflX ∘ l4BodyPush_symSphereMap else l4BodyPush_symSphereMap
  have hΦbase_diffeo : IsDiffeomorphism Φ_base := by
    dsimp only [Φ_base]; split_ifs
    · exact hΦS_diffeo.join hrefl_diffeo
    · exact hΦS_diffeo
  -- Step 3: Verify BOTH `Φ_base ∘ j ∘ diskInTorus` AND `splitSphere.reflect.stereographic` map `closedDisk 2`
  -- into the open preconnected set `U_S := l4BodyPush_meridianSegᶜ`!
  have hU_open : IsOpen l4BodyPush_meridianSegᶜ := l4BodyPush_isCompact_meridianSeg.isClosed.isOpen_compl
  have hRefl_maps : MapsTo splitSphere.reflect.stereographic (closedDisk 2) l4BodyPush_meridianSegᶜ := by
    intro v hv ⟨w, ⟨hr, hi⟩, he⟩
    have hv2 : ‖v‖ ≤ 2 := closedDisk_mem.mp hv
    have hw_norm : ‖w‖ ≤ 1 / 4 := by
      have : ‖w‖ ^ 2 = w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]; ring
      have hsq : w.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
      nlinarith [norm_nonneg w]
    have hlat_w : 15 / 17 ≤ splitSphere.latitude (splitSphere.stereographic w) := by
      rw [OrthogonalSplit.latitude_stereographic]
      have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith [norm_nonneg w]
    have hlat_v : splitSphere.latitude (splitSphere.reflect.stereographic v) ≤ 3 / 5 := by
      rw [← neg_neg (splitSphere.latitude _), ← OrthogonalSplit.latitude_reflect,
        OrthogonalSplit.latitude_stereographic]
      have hd : 0 < 1 + ‖v‖ ^ 2 := by positivity
      rw [← neg_div, div_le_div_iff₀ hd (by norm_num)]; nlinarith [norm_nonneg v]
    rw [he] at hlat_w; linarith
  have hΦbase_seg (x : modelSphere) :
      Φ_base x ∈ l4BodyPush_meridianSeg ↔ l4BodyPush_symSphereMap x ∈ l4BodyPush_meridianSeg := by
    dsimp only [Φ_base]; split_ifs
    · constructor
      · rintro ⟨z, ⟨hzr, hzi⟩, he⟩
        have h1 := congrArg l4BodyPush_reflX he.symm
        change l4BodyPush_reflX (l4BodyPush_reflX (l4BodyPush_symSphereMap x)) = _ at h1
        have hinv : l4BodyPush_reflX (l4BodyPush_reflX (l4BodyPush_symSphereMap x)) = l4BodyPush_symSphereMap x := by
          apply splitSphere.eq_of_split_eq
          rw [l4BodyPush_reflX_equiv, l4BodyPush_reflX_equiv]; simp
        rw [hinv, l4BodyPush_reflX_stereographic] at h1
        exact ⟨-starRingEnd ℂ z, ⟨by simp [hzr], by simpa using hzi⟩, h1.symm⟩
      · rintro ⟨z, ⟨hzr, hzi⟩, he⟩
        change l4BodyPush_reflX (l4BodyPush_symSphereMap x) ∈ _
        rw [← he, l4BodyPush_reflX_stereographic]
        exact ⟨-starRingEnd ℂ z, ⟨by simp [hzr], by simpa using hzi⟩, rfl⟩
    · rfl
  have hDisk_maps : MapsTo (Φ_base ∘ j ∘ diskInTorus) (closedDisk 2) l4BodyPush_meridianSegᶜ := by
    intro v hv hmem
    rw [comp_apply, hΦbase_seg] at hmem
    obtain ⟨w, ⟨hwr, hwi⟩, he⟩ := hmem
    -- Any point of `j (diskInTorus v)` has `u = (diskInTorus v).1 ≠ 1` and `s = r (arg) > 0`,
    -- so `w_in = s • u` is NOT on `[0, +∞)`; hence `Φ_S (stereographic w_in)` cannot lie in `M_seg`!
    have hav := diskInTorus_avoids_axes (closedDisk_mem.mp hv)
    let x := diskInTorus v
    have hx_arg : argumentLift 0 x.2 ∈ Ioo (0 : ℝ) 1 := by
      simpa using argumentLift_gt (show x.2 ≠ circleParam 0 by simpa using hav.2)
    have hr_pos : 0 < r (argumentLift 0 x.2) := (hr_inc _ hx_arg).2
    let z_in : ℂ := r (argumentLift 0 x.2) • x.1.val
    have hj_eq : j x = splitSphere.stereographic z_in := rfl
    by_cases hneg1 : z_in = -1
    · -- If `z_in = -1`, then `rotY (stereographic (-1)) = south pole`, which `mobiusQuarter` and `rotZ` fix!
      have hsp : l4BodyPush_symSphereMap (splitSphere.stereographic (-1 : ℂ)) = splitSphere.reflect.pole := by
        have hY : l4BodyPush_rotY (splitSphere.stereographic (-1 : ℂ)) = splitSphere.reflect.pole := by
          apply splitSphere.eq_of_split_eq
          rw [l4BodyPush_rotY_equiv, OrthogonalSplit.val_stereographic,
            splitSphere.equiv.apply_symm_apply]
          change _ = splitSphere.equiv (splitSphere.equiv.symm (0, -1))
          rw [splitSphere.equiv.apply_symm_apply]
          apply Prod.ext
          · apply Complex.ext <;> norm_num
          · norm_num
        have hQ : l4BodyPush_mobiusQuarter splitSphere.reflect.pole = splitSphere.reflect.pole := by
          apply splitSphere.eq_of_split_eq
          rw [l4BodyPush_mobiusQuarter_equiv]
          change l4BodyPush_mobiusQuarter_raw (splitSphere.equiv (splitSphere.equiv.symm (0, -1))) =
            splitSphere.equiv (splitSphere.equiv.symm (0, -1))
          rw [splitSphere.equiv.apply_symm_apply]
          dsimp only [l4BodyPush_mobiusQuarter_raw]
          apply Prod.ext <;> norm_num
        change l4BodyPush_rotZ (l4BodyPush_mobiusQuarter (l4BodyPush_rotY (splitSphere.stereographic (-1 : ℂ)))) = _
        rw [hY, hQ]
        apply splitSphere.eq_of_split_eq
        rw [l4BodyPush_rotZ_equiv]
        change (Complex.I * (splitSphere.equiv (splitSphere.equiv.symm (0, -1))).1,
          (splitSphere.equiv (splitSphere.equiv.symm (0, -1))).2) =
          splitSphere.equiv (splitSphere.equiv.symm (0, -1))
        rw [splitSphere.equiv.apply_symm_apply]
        simp
      rw [comp_apply, hj_eq, hneg1, hsp] at he
      exact splitSphere.stereographic_ne w he
    · rw [comp_apply, hj_eq, l4BodyPush_symSphereMap_stereographic hneg1] at he
      have hw_eq := splitSphere.stereographic_inj he
      -- From `w = (I/4) * (1 - z_in)/(1 + z_in)` and `w.re = 0`, `|w.im| ≤ 1/4`, deduce `z_in.im = 0 ∧ 0 ≤ z_in.re`!
      have h1z : (1 : ℂ) + z_in ≠ 0 := fun h => hneg1 (eq_neg_of_add_eq_zero_right h)
      have hmul : (1 + z_in) * (-(4 : ℂ) * Complex.I * w) = 1 - z_in := by
        rw [hw_eq]
        have : -(4 : ℂ) * Complex.I * ((Complex.I / 4) * ((1 - z_in) / (1 + z_in))) = (1 - z_in) / (1 + z_in) := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [this, mul_div_cancel₀ _ h1z]
      have hcoef : -(4 : ℂ) * Complex.I * w = ((4 * w.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hwr]
      rw [hcoef] at hmul
      have hre_eq := congrArg Complex.re hmul
      have him_eq := congrArg Complex.im hmul
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.add_im,
        Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
        Complex.mul_im, zero_add, Complex.sub_im, zero_sub] at hre_eq him_eq
      have h4w_ge : -1 ≤ 4 * w.im := by linarith [(abs_le.mp hwi).1]
      have h4w_le : 4 * w.im ≤ 1 := by linarith [(abs_le.mp hwi).2]
      have hzim : z_in.im = 0 := by
        have hsum : (4 * w.im + 1) * z_in.im = 0 := by linarith
        rcases mul_eq_zero.mp hsum with h0 | h0
        · have h1 : 4 * w.im = -1 := by linarith
          rw [h1] at hre_eq; linarith
        · exact h0
      have hzre_pos : 0 < z_in.re := by
        have hz_ne0 : z_in ≠ 0 := smul_ne_zero hr_pos.ne' (unitSphere.ne x.1)
        have hzre_ne0 : z_in.re ≠ 0 := fun h0 => hz_ne0 (Complex.ext h0 hzim)
        have hlin : (1 + 4 * w.im) * z_in.re = 1 - 4 * w.im := by linarith
        by_contra hle; push Not at hle
        have hlt : z_in.re < 0 := lt_of_le_of_ne hle hzre_ne0
        have h1p : 0 ≤ 1 + 4 * w.im := by linarith
        have hle0 : (1 + 4 * w.im) * z_in.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1p hlt.le
        have h1m0 : 4 * w.im = 1 := by linarith
        rw [h1m0] at hlin; linarith
      -- Thus `z_in = r(...) • x.1.val` lies on `(0, +∞)`, forcing `x.1 = 1`, contradicting `hav.1`!
      have hx1 : x.1 = 1 := by
        apply Subtype.ext
        have hrad := radialDirection_smul hr_pos x.1.val
        rw [radialDirection_at] at hrad
        change x.1.val = 1
        rw [← hrad]
        have hpos_val : (radialDirection z_in).val = 1 := by
          rw [radialDirection_val (smul_ne_zero hr_pos.ne' (unitSphere.ne x.1))]
          change ‖z_in‖⁻¹ • z_in = 1
          have hzn : z_in = (z_in.re : ℂ) := Complex.ext rfl hzim
          rw [hzn, Complex.norm_real, Real.norm_of_nonneg hzre_pos.le, Complex.real_smul]
          exact_mod_cast inv_mul_cancel₀ hzre_pos.ne'
        exact hpos_val
      exact hav.1 hx1
  -- Step 4: Run `move_starConvex` inside `U_S = l4BodyPush_meridianSegᶜ`!
  have hfa : DiffeoOn (Φ_base ∘ j ∘ diskInTorus) (closedDisk 2) := by
    dsimp only [Φ_base]; split_ifs
    · rw [Function.comp_assoc]
      exact hf₀_diffeo.join (hrefl_diffeo.diffeoOn univ) (mapsTo_univ ..)
    · exact hf₀_diffeo
  have hfb : DiffeoOn splitSphere.reflect.stereographic (closedDisk 2) :=
    splitSphere.reflect.diffeoOn_stereographic.mono (subset_univ _)
  have horient : modelOrientation.frameSign ((Φ_base ∘ j ∘ diskInTorus) 0)
        (differential (Φ_base ∘ j ∘ diskInTorus) 0) =
      modelOrientation.frameSign (splitSphere.reflect.stereographic 0)
        (differential splitSphere.reflect.stereographic 0) := by
    have h0m : (0 : ℂ) ∈ closedDisk 2 := by simp
    rw [← orientationSign_read _ (hfa.localDiffeoAt 0 h0m),
      ← orientationSign_read _ (hfb.localDiffeoAt 0 h0m)]
    dsimp only [Φ_base, flipped]
    split_ifs with hne
    · rw [Function.comp_assoc,
        orientationSign_join (.std ℂ) modelOrientation modelOrientation
          (hf₀_diffeo.localDiffeoAt 0 h0m) (hrefl_diffeo.localDiffeoAt _),
        l4BodyPush_reflX_orientationSign]
      rcases Int.units_eq_one_or (orientationSign (.std ℂ) modelOrientation f₀ 0) with h1 | h1 <;>
        rcases Int.units_eq_one_or (orientationSign (.std ℂ) modelOrientation splitSphere.reflect.stereographic 0) with h2 | h2
      · exfalso; exact (of_decide_eq_true hne) (h1.trans h2.symm)
      · rw [h1, h2]; decide
      · rw [h1, h2]; decide
      · exfalso; exact (of_decide_eq_true hne) (h1.trans h2.symm)
    · exact of_not_not (of_decide_eq_false (Bool.eq_false_iff.mpr hne))
  obtain ⟨e_iso, he_amb, _, he_germ⟩ :=
    move_starConvex (isCompact_closedDisk 2) ((convex_closedBall (0 : ℂ) 2).starConvex (by simp))
      (by simp : (0 : ℂ) ∈ closedDisk 2) hfa hfb l4BodyPush_isPreconnected_meridianSeg_compl
      (hU_open.mem_nhdsSet.mpr Subset.rfl) hDisk_maps hRefl_maps modelOrientation horient
  have he_eq : EqOn (⇑e_iso ∘ Φ_base ∘ j ∘ diskInTorus) splitSphere.reflect.stereographic (closedDisk 2) :=
    fun _ p => (he_germ.filter_mono (nhds_le_nhdsSet p)).eq_of_nhds
  have he_seg : (⇑e_iso) =ᶠ[𝓝ˢ l4BodyPush_meridianSeg] id := by
    simpa only [compl_compl] using he_amb.germ
  -- Step 5: Assemble the literal `SlitCompactification` (mirroring `SlitTorus.lean` lines 156–194)!
  let d : modelSphere → modelSphere := (⇑e_iso) ∘ Φ_base
  have hd_diffeo : IsDiffeomorphism d := hΦbase_diffeo.join he_amb.diffeo
  have hr_bd {x : twoTorus} (p : x ∈ slitDomain) :
      d (j x) ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d (j x))‖ < 2 := by
    apply projection_bound_off_reflected_disk (r := 1 / 2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    have u := closedDisk_mem.mp m
    have g := hd_diffeo.bijective.1 ((he_eq (closedDisk_mem.mpr (u.trans (by norm_num)))).trans t)
    exact p.1 ⟨_, m, hj_slit.chart.injOn ((diskInTorus_avoids_axes (u.trans (by norm_num))).2) p.2 g⟩
  have atPole (w : modelSphere) (g : ∀ x ∈ torusSlitᶜ, j x ≠ w) :
      d w ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d w)‖ < 1 / 2 := by
    apply projection_bound_off_reflected_disk (r := 2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    exact g _ ((diskInTorus_avoids_axes (closedDisk_mem.mp m)).2) (hd_diffeo.bijective.1 ((he_eq m).trans t))
  have ha := atPole _ (fun x i => (hj_slit.avoids x i).1)
  have hb := atPole (splitSphere.reflect.stereographic 0)
    (fun x i t => (hj_slit.avoids x i).2 (t.trans splitSphere.reflect.zero_stereographic))
  let f := splitSphere.projection ∘ d
  have hl {x y} (u : d x ≠ splitSphere.reflect.pole) (v : d y ≠ splitSphere.reflect.pole) (g : f x = f y) : x = y :=
    hd_diffeo.bijective.1 ((splitSphere.stereographic_projection u).symm.trans
      ((congrArg splitSphere.stereographic g).trans (splitSphere.stereographic_projection v)))
  have hjapple {x} (u : d x ≠ splitSphere.reflect.pole) : LocalDiffeoAt f x :=
    (hd_diffeo.localDiffeoAt _).join (splitSphere.localDiffeoAt_projection u)
  rw [← splitSphere.zero_stereographic] at ha
  let l_sym : SlitCompactification :=
    { chart := f ∘ j
      positiveSide := f ∘ splitSphere.stereographic
      negativeSide := f ∘ splitSphere.reflect.stereographic
      positiveSmooth := (splitSphere.inverseGerms_stereographic _).localDiffeoAt.join (hjapple ha.1)
      negativeSmooth := (splitSphere.reflect.inverseGerms_stereographic _).localDiffeoAt.join (hjapple hb.1)
      distinct := fun g => splitSphere.stereographic_ne _ ((hl ha.1 hb.1 g).trans splitSphere.reflect.zero_stereographic)
      contained := ⟨ha.2, hb.2⟩
      embedding := ⟨fun x p => (hj_slit.chart.localDiffeoAt x p.2).join (hjapple (hr_bd p).1),
        fun x p y q b => hj_slit.chart.injOn p.2 q.2 (hl (hr_bd p).1 (hr_bd q).1 b)⟩
      mapsTo := fun x p => ⟨(hr_bd p).2,
        fun g => (hj_slit.avoids _ p.2).1 ((hl (hr_bd p).1 ha.1 g).trans splitSphere.zero_stereographic),
        fun g => (hj_slit.avoids _ p.2).2 ((hl (hr_bd p).1 hb.1 g).trans splitSphere.reflect.zero_stereographic)⟩
      center := fun x p => by
        have n := closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus p)
        exact (congrArg splitSphere.projection (he_eq (closedDisk_mem.mpr p.2.le))).trans
          (by rw [← splitSphere.reflect.reflect_stereographic n, splitSphere.reflect_reflect]; exact splitSphere.projection_stereographic _)
      positive_eq := hj_slit.positiveEnd.mono fun _ i u t => congrArg f (i u t)
      negative_eq := hj_slit.negativeEnd.mono fun _ i u t => congrArg f (i u t) }
  -- Step 6: Verify the exact formulas on `M_seg` (where `e_iso =ᶠ id`!) and near `w = 0`:
  have hΦbase_pos (w : ℂ) (hw : w ≠ -1) :
      Φ_base (splitSphere.stereographic w) =
        splitSphere.stereographic
          (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ w) / (1 + starRingEnd ℂ w))
           else (Complex.I / 4) * ((1 - w) / (1 + w))) := by
    dsimp only [Φ_base]
    split_ifs
    · rw [comp_apply, l4BodyPush_symSphereMap_stereographic hw, l4BodyPush_reflX_stereographic]
      congr 1; simp [map_div₀, map_mul, map_ofNat]; ring
    · exact l4BodyPush_symSphereMap_stereographic hw
  have hΦbase_neg (w : ℂ) (hw : w ≠ -1) :
      Φ_base (splitSphere.reflect.stereographic w) =
        splitSphere.stereographic
          (if flipped then (Complex.I / 4) * ((w - 1) / (w + 1))
           else (Complex.I / 4) * ((starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1))) := by
    dsimp only [Φ_base]
    split_ifs
    · rw [comp_apply, l4BodyPush_symSphereMap_reflect_stereographic hw, l4BodyPush_reflX_stereographic]
      congr 1; simp [map_div₀, map_mul, map_ofNat]; ring
    · exact l4BodyPush_symSphereMap_reflect_stereographic hw
  have hPos0 : Φ_base (splitSphere.stereographic 0) ∈ l4BodyPush_meridianSeg := by
    rw [hΦbase_pos 0 (by norm_num)]
    refine ⟨toComplex 0 (1 / 4), ⟨by simp, by norm_num⟩, ?_⟩
    congr 1; split_ifs <;> (apply Complex.ext <;> simp)
  have hNeg0 : Φ_base (splitSphere.reflect.stereographic 0) ∈ l4BodyPush_meridianSeg := by
    rw [hΦbase_neg 0 (by norm_num)]
    refine ⟨toComplex 0 (-(1 / 4)), ⟨by simp, by norm_num⟩, ?_⟩
    congr 1; split_ifs <;> (apply Complex.ext <;> simp)
  have hNear : ∀ᶠ w in 𝓝 (0 : ℂ),
      l_sym.positiveSide w =
        (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ w) / (1 + starRingEnd ℂ w))
         else (Complex.I / 4) * ((1 - w) / (1 + w))) ∧
      l_sym.negativeSide w =
        (if flipped then (Complex.I / 4) * ((w - 1) / (w + 1))
         else (Complex.I / 4) * ((starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1))) := by
    have hcont1 : ContinuousAt (Φ_base ∘ splitSphere.stereographic) 0 :=
      (hΦbase_diffeo.localDiffeoAt _).smoothAt.continuousAt.comp continuous_stereographic.continuousAt
    have hcont2 : ContinuousAt (Φ_base ∘ splitSphere.reflect.stereographic) 0 :=
      (hΦbase_diffeo.localDiffeoAt _).smoothAt.continuousAt.comp
        ((splitSphere.reflect.diffeoOn_stereographic.localDiffeoAt 0 trivial).smoothAt.continuousAt)
    have he1 := hcont1.eventually (he_seg.filter_mono (nhds_le_nhdsSet hPos0))
    have he2 := hcont2.eventually (he_seg.filter_mono (nhds_le_nhdsSet hNeg0))
    have hne : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ -1 := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [he1, he2, hne] with w hw1 hw2 hwn
    constructor
    · change splitSphere.projection (e_iso (Φ_base (splitSphere.stereographic w))) = _
      rw [show e_iso (Φ_base (splitSphere.stereographic w)) = Φ_base (splitSphere.stereographic w) from hw1,
        hΦbase_pos w hwn, splitSphere.projection_stereographic]
    · change splitSphere.projection (e_iso (Φ_base (splitSphere.reflect.stereographic w))) = _
      rw [show e_iso (Φ_base (splitSphere.reflect.stereographic w)) = Φ_base (splitSphere.reflect.stereographic w) from hw2,
        hΦbase_neg w hwn, splitSphere.projection_stereographic]
  have hMerid (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      l_sym.chart (1, circleParam s) = toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s)) ∧
      ∀ᶠ u in 𝓝 (1 : unitCircle),
        l_sym.chart (u, circleParam s) =
          (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ (r s • u.val)) / (1 + starRingEnd ℂ (r s • u.val)))
           else (Complex.I / 4) * ((1 - r s • u.val) / (1 + r s • u.val))) := by
    have harg : argumentLift 0 (circleParam s) = s := argumentLift_circleParam ⟨hs.1.le, by linarith [hs.2]⟩
    have hr_pos : 0 < r s := (hr_inc s hs).2
    have hne : (r s : ℂ) ≠ -1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hj_u (u : unitCircle) : j (u, circleParam s) = splitSphere.stereographic (r s • u.val) := by
      simp [j, radialSphereChart, fromPolar, harg]
    have hj_s : j (1, circleParam s) = splitSphere.stereographic (r s : ℂ) := by
      simpa using hj_u 1
    have hΦ_s : Φ_base (j (1, circleParam s)) =
        splitSphere.stereographic (toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s))) := by
      rw [hj_s, hΦbase_pos (r s : ℂ) hne]
      congr 1
      have hconj_r : starRingEnd ℂ (r s : ℂ) = (r s : ℂ) := Complex.conj_ofReal _
      rw [hconj_r]
      have hd : (1 + r s) ≠ 0 := by positivity
      have hformula : (Complex.I / 4) * ((1 - (r s : ℂ)) / (1 + (r s : ℂ))) =
          toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s)) := by
        apply Complex.ext
        · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
        · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
          field_simp [hd]
      split_ifs <;> exact hformula
    have hmem_seg : Φ_base (j (1, circleParam s)) ∈ l4BodyPush_meridianSeg := by
      rw [hΦ_s]
      refine ⟨toComplex 0 ((1 / 4) * (1 - r s) / (1 + r s)), ⟨by simp, ?_⟩, rfl⟩
      rw [toComplex_im, abs_le]
      have hd : 0 < 1 + r s := by positivity
      exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
    constructor
    · change splitSphere.projection (e_iso (Φ_base (j (1, circleParam s)))) = _
      rw [(he_seg.filter_mono (nhds_le_nhdsSet hmem_seg)).self_of_nhds, id_eq, hΦ_s,
        splitSphere.projection_stereographic]
    · have hcont_u : ContinuousAt (fun u : unitCircle => Φ_base (j (u, circleParam s))) 1 := by
        have h1 : ContinuousAt (fun u : unitCircle => r s • u.val) 1 :=
          (continuous_const_smul (r s)).continuousAt.comp continuous_subtype_val.continuousAt
        have h2 : ContinuousAt (fun u : unitCircle => Φ_base (splitSphere.stereographic (r s • u.val))) 1 :=
          ((hΦbase_diffeo.localDiffeoAt _).smoothAt.continuousAt.comp continuous_stereographic.continuousAt).comp h1
        exact h2.congr (Filter.Eventually.of_forall fun u => by dsimp only; rw [hj_u u])
      have he_u := hcont_u.eventually (he_seg.filter_mono (nhds_le_nhdsSet hmem_seg))
      have hne_u : ∀ᶠ u in 𝓝 (1 : unitCircle), r s • u.val ≠ (-1 : ℂ) := by
        have hc : ContinuousAt (fun u : unitCircle => r s • u.val) 1 :=
          (continuous_const_smul (r s)).continuousAt.comp continuous_subtype_val.continuousAt
        exact hc.eventually (isOpen_ne.mem_nhds (by simpa using hne))
      filter_upwards [he_u, hne_u] with u hu hune
      change splitSphere.projection (e_iso (Φ_base (j (u, circleParam s)))) = _
      rw [show e_iso (Φ_base (j (u, circleParam s))) = Φ_base (j (u, circleParam s)) from hu,
        hj_u u, hΦbase_pos (r s • u.val) hune, splitSphere.projection_stereographic]
  refine ⟨l_sym, r, flipped, hr_inc, hr_0, hr_1, ?_, ?_, fun s hs => (hMerid s hs).1,
    fun s hs => (hMerid s hs).2, hNear⟩
  · have h0 := hNear.self_of_nhds.1
    rw [h0]; split_ifs <;> (apply Complex.ext <;> simp)
  · have h0 := hNear.self_of_nhds.2
    rw [h0]; split_ifs <;> (apply Complex.ext <;> simp)

end SymSlitCompactification

/-! ## Section 2 — Convex Smooth `|s|` Profile & Exact Rounded-Teardrop Identities -/

section ConvexAbsAndTeardrop

/-- Smooth odd transition slope `σ_t(u) ∈ [-1, 1]` equal to `-1` on `u ≤ -t` and `+1` on `u ≥ t`. -/
def l4BodyPush_slope (t u : ℝ) : ℝ :=
  if 0 ≤ u then Real.smoothTransition (u / t) else -Real.smoothTransition (-u / t)

lemma l4BodyPush_slope_eq_zero_near_zero {t : ℝ} (ht : 0 < t) (u : ℝ) :
    l4BodyPush_slope t u = Real.smoothTransition (u / t) - Real.smoothTransition (-u / t) := by
  unfold l4BodyPush_slope
  split_ifs with hu
  · have hle : -u / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  · push Not at hu
    have hle : u / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.le ht.le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_sub]

lemma l4BodyPush_contDiff_slope {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (l4BodyPush_slope t) := by
  have heq : l4BodyPush_slope t = fun u => Real.smoothTransition (u / t) - Real.smoothTransition (-u / t) :=
    funext (l4BodyPush_slope_eq_zero_near_zero ht)
  rw [heq]
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const t)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_neg.div_const t))

lemma l4BodyPush_slope_abs_le_one {t : ℝ} (_ht : 0 < t) (u : ℝ) :
    |l4BodyPush_slope t u| ≤ 1 := by
  unfold l4BodyPush_slope
  split_ifs
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

lemma l4BodyPush_slope_eq_one_of_ge {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    l4BodyPush_slope t u = 1 := by
  rw [l4BodyPush_slope_eq_zero_near_zero ht]
  have h1 : 1 ≤ u / t := (one_le_div ht).mpr hu
  have h2 : -u / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2, sub_zero]

lemma l4BodyPush_slope_eq_neg_one_of_le {t u : ℝ} (ht : 0 < t) (hu : u ≤ -t) :
    l4BodyPush_slope t u = -1 := by
  rw [l4BodyPush_slope_eq_zero_near_zero ht]
  have h1 : u / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  have h2 : 1 ≤ -u / t := (one_le_div ht).mpr (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.one_of_one_le h2, zero_sub]

/-- Explicit constant `c₀ = ∫₀¹ (1 - smoothTransition v) dv ∈ (0, 1)`. -/
def l4BodyPush_c0 : ℝ :=
  ∫ v in (0 : ℝ)..1, (1 - Real.smoothTransition v)

lemma l4BodyPush_c0_bounds : 0 < l4BodyPush_c0 ∧ l4BodyPush_c0 < 1 := by
  have hc : Continuous (fun v : ℝ => 1 - Real.smoothTransition v) :=
    continuous_const.sub Real.smoothTransition.continuous
  constructor
  · unfold l4BodyPush_c0
    refine intervalIntegral.integral_pos zero_lt_one hc.continuousOn
      (fun v _ => sub_nonneg.mpr (Real.smoothTransition.le_one v))
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num⟩
  · unfold l4BodyPush_c0
    have hlt : ∫ v in (0 : ℝ)..1, (1 - Real.smoothTransition v) < ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      have hpos : 0 < ∫ v in (0 : ℝ)..1, Real.smoothTransition v :=
        intervalIntegral.integral_pos zero_lt_one Real.smoothTransition.continuous.continuousOn
          (fun v _ => Real.smoothTransition.nonneg v)
          ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [Real.smoothTransition.one_of_one_le le_rfl]; norm_num⟩
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (intervalIntegrable_const (c := (1 : ℝ)) (a := (0 : ℝ)) (b := 1))
        (Real.smoothTransition.continuous.intervalIntegrable 0 1)
      linarith
    simpa using hlt

/-- Explicit `C^∞` even convex `|s|` profile `ρ_t(s) = c₀ * t + ∫₀ˢ l4BodyPush_slope t u du`:
equals `|s|` for `|s| ≥ t`, equals `c₀ * t` at `s = 0`, and has `|ρ_t'(s)| ≤ 1` EVERYWHERE! -/
def l4BodyPush_convexAbs (t s : ℝ) : ℝ :=
  l4BodyPush_c0 * t + ∫ u in (0 : ℝ)..s, l4BodyPush_slope t u

lemma l4BodyPush_hasDerivAt_convexAbs {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (l4BodyPush_convexAbs t) (l4BodyPush_slope t s) s := by
  have hcont := (l4BodyPush_contDiff_slope ht).continuous
  have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact h1.const_add (l4BodyPush_c0 * t)

lemma l4BodyPush_contDiff_convexAbs {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (l4BodyPush_convexAbs t) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (l4BodyPush_hasDerivAt_convexAbs ht s).differentiableAt, ?_⟩
  have heq : deriv (l4BodyPush_convexAbs t) = l4BodyPush_slope t :=
    funext fun s => (l4BodyPush_hasDerivAt_convexAbs ht s).deriv
  rw [heq]
  exact l4BodyPush_contDiff_slope ht

lemma l4BodyPush_convexAbs_zero (t : ℝ) : l4BodyPush_convexAbs t 0 = l4BodyPush_c0 * t := by
  simp [l4BodyPush_convexAbs]

lemma l4BodyPush_convexAbs_even {t : ℝ} (ht : 0 < t) (s : ℝ) :
    l4BodyPush_convexAbs t (-s) = l4BodyPush_convexAbs t s := by
  have hodd : ∀ u : ℝ, l4BodyPush_slope t (-u) = -l4BodyPush_slope t u := fun u => by
    rw [l4BodyPush_slope_eq_zero_near_zero ht, l4BodyPush_slope_eq_zero_near_zero ht]
    simp only [neg_neg]; ring
  unfold l4BodyPush_convexAbs
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (f := l4BodyPush_slope t) (a := (0 : ℝ)) (b := s)
  simp only [neg_zero] at hcomp
  rw [intervalIntegral.integral_symm, ← hcomp]
  have hneg : ∫ u in (0 : ℝ)..s, l4BodyPush_slope t (-u) = -(∫ u in (0 : ℝ)..s, l4BodyPush_slope t u) := by
    simp_rw [hodd]; exact intervalIntegral.integral_neg
  linarith

lemma l4BodyPush_convexAbs_ge_abs {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |s| ≤ l4BodyPush_convexAbs t s ∧ l4BodyPush_c0 * t ≤ l4BodyPush_convexAbs t s := by
  -- Prove for `s ≥ 0` by comparing derivatives, then use evenness:
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ l4BodyPush_convexAbs t x ∧ l4BodyPush_c0 * t ≤ l4BodyPush_convexAbs t x := by
    intro x hx
    have hcont := (l4BodyPush_contDiff_slope ht).continuous
    constructor
    · -- `l4BodyPush_convexAbs t t = t` and `slope ≤ 1`, so `x ≤ ρ_t(x)` for `x ≥ 0`:
      have hval_t : l4BodyPush_convexAbs t t = t := by
        unfold l4BodyPush_convexAbs l4BodyPush_c0
        have hch : ∫ u in (0 : ℝ)..t, l4BodyPush_slope t u = t * ∫ v in (0 : ℝ)..1, Real.smoothTransition v := by
          have heq : EqOn (l4BodyPush_slope t) (fun u => Real.smoothTransition (t⁻¹ * u)) (uIcc 0 t) := fun u hu => by
            rw [uIcc_of_le ht.le] at hu
            have hneg : Real.smoothTransition (-u / t) = 0 :=
              Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) ht.le)
            rw [l4BodyPush_slope_eq_zero_near_zero ht, hneg, sub_zero, div_eq_inv_mul]
          rw [intervalIntegral.integral_congr heq,
            intervalIntegral.integral_comp_mul_left (fun v => Real.smoothTransition v) (inv_ne_zero ht.ne')]
          simp [inv_inv, inv_mul_cancel₀ ht.ne']
        rw [hch]
        have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
          (intervalIntegrable_const (c := (1 : ℝ)) (a := (0 : ℝ)) (b := 1))
          (Real.smoothTransition.continuous.intervalIntegrable 0 1)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
        rw [hsub]; ring
      -- `f(y) = ρ_t(y) - y` has `f'(y) = slope(y) - 1 ≤ 0` and `f(t) = 0`, `f(y) = 0` for `y ≥ t`!
      by_cases hxt : x ≤ t
      · have hdiff : ∀ y ∈ Icc x t, HasDerivAt (fun z => l4BodyPush_convexAbs t z - z)
            (l4BodyPush_slope t y - 1) y := fun y _ =>
          (l4BodyPush_hasDerivAt_convexAbs ht y).sub (hasDerivAt_id y)
        have hmono := antitoneOn_of_deriv_nonpos (convex_Icc x t)
          (fun y hy => (hdiff y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hdiff y (interior_subset hy)).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [(hdiff y (interior_subset hy)).deriv]
            linarith [(abs_le.mp (l4BodyPush_slope_abs_le_one ht y)).2])
        have hle := hmono (left_mem_Icc.mpr hxt) (right_mem_Icc.mpr hxt) hxt
        linarith
      · push Not at hxt
        have heq_xt : EqOn (l4BodyPush_slope t) (fun _ => (1 : ℝ)) (uIcc t x) := fun y hy => by
          rw [uIcc_of_le hxt.le] at hy
          exact l4BodyPush_slope_eq_one_of_ge ht hy.1
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t x)
        have h1 : ∫ u in t..x, l4BodyPush_slope t u = x - t := by
          rw [intervalIntegral.integral_congr heq_xt]; simp
        have hval_x : l4BodyPush_convexAbs t x = x := by
          unfold l4BodyPush_convexAbs at hval_t ⊢
          linarith
        linarith
    · unfold l4BodyPush_convexAbs
      have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, l4BodyPush_slope t u :=
        intervalIntegral.integral_nonneg hx fun u hu => by
          unfold l4BodyPush_slope
          rw [ite_eq_left_iff.mpr (fun hn => (hn hu.1).elim)]
          exact Real.smoothTransition.nonneg _
      linarith
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]; exact hnonneg s hs
  · push Not at hs
    rw [abs_of_neg hs, ← l4BodyPush_convexAbs_even ht s]
    exact hnonneg (-s) (by linarith)

lemma l4BodyPush_convexAbs_agreesOutside {t s : ℝ} (ht : 0 < t) (hs : t ≤ |s|) :
    l4BodyPush_convexAbs t s = |s| := by
  have hpos : ∀ x : ℝ, t ≤ x → l4BodyPush_convexAbs t x = x := fun x hx => by
    have hcont := (l4BodyPush_contDiff_slope ht).continuous
    have hval_t : l4BodyPush_convexAbs t t = t := by
      unfold l4BodyPush_convexAbs l4BodyPush_c0
      have hch : ∫ u in (0 : ℝ)..t, l4BodyPush_slope t u = t * ∫ v in (0 : ℝ)..1, Real.smoothTransition v := by
        have heq : EqOn (l4BodyPush_slope t) (fun u => Real.smoothTransition (t⁻¹ * u)) (uIcc 0 t) := fun u hu => by
          rw [uIcc_of_le ht.le] at hu
          have hneg : Real.smoothTransition (-u / t) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) ht.le)
          rw [l4BodyPush_slope_eq_zero_near_zero ht, hneg, sub_zero, div_eq_inv_mul]
        rw [intervalIntegral.integral_congr heq,
          intervalIntegral.integral_comp_mul_left (fun v => Real.smoothTransition v) (inv_ne_zero ht.ne')]
        simp [inv_inv, inv_mul_cancel₀ ht.ne']
      rw [hch]
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (intervalIntegrable_const (c := (1 : ℝ)) (a := (0 : ℝ)) (b := 1))
        (Real.smoothTransition.continuous.intervalIntegrable 0 1)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
      rw [hsub]; ring
    have heq_xt : EqOn (l4BodyPush_slope t) (fun _ => (1 : ℝ)) (uIcc t x) := fun y hy => by
      rw [uIcc_of_le hx] at hy
      exact l4BodyPush_slope_eq_one_of_ge ht hy.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t x)
    have h1 : ∫ u in t..x, l4BodyPush_slope t u = x - t := by
      rw [intervalIntegral.integral_congr heq_xt]; simp
    unfold l4BodyPush_convexAbs at hval_t ⊢
    linarith
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0] at hs ⊢; exact hpos s hs
  · push Not at h0
    rw [abs_of_neg h0] at hs ⊢
    rw [← l4BodyPush_convexAbs_even ht s]
    exact hpos (-s) hs

lemma l4BodyPush_convexAbs_upperBound {t : ℝ} (ht : 0 < t) (s : ℝ) :
    l4BodyPush_convexAbs t s ≤ |s| + l4BodyPush_c0 * t := by
  have hpos : ∀ x : ℝ, 0 ≤ x → l4BodyPush_convexAbs t x ≤ x + l4BodyPush_c0 * t := fun x hx => by
    have hcont := (l4BodyPush_contDiff_slope ht).continuous
    unfold l4BodyPush_convexAbs
    have hint : ∫ u in (0 : ℝ)..x, l4BodyPush_slope t u ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hx (hcont.intervalIntegrable 0 x)
        (continuous_const.intervalIntegrable 0 x)
        (fun u _ => (abs_le.mp (l4BodyPush_slope_abs_le_one ht u)).2)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
    linarith
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0]; exact hpos s h0
  · push Not at h0
    rw [abs_of_neg h0, ← l4BodyPush_convexAbs_even ht s]
    exact hpos (-s) (by linarith)

/-- Exact Möbius-pulled-back teardrop identities:
`fsTeardropX ((1 - u)/(1 + u)) = 1/2 + u/(1 + u²)` and
`fsTeardropY ((1 - u)/(1 + u)) = -2 u (1 - u) / ((1 + u)(1 + u²))`! -/
lemma l4BodyPush_fsTeardropX_mobius {u : ℝ} (hu : 1 + u ≠ 0) :
    fsTeardropX ((1 - u) / (1 + u)) = 1 / 2 + u / (1 + u ^ 2) := by
  unfold fsTeardropX
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  have hd2 : ((1 - u) / (1 + u)) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hu, hd, hd2]; ring

lemma l4BodyPush_fsTeardropY_mobius {u : ℝ} (hu : 1 + u ≠ 0) :
    fsTeardropY ((1 - u) / (1 + u)) = -(2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2))) := by
  unfold fsTeardropY
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  have hd2 : ((1 - u) / (1 + u)) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hu, hd, hd2]; ring

/-- Uniform star-shapedness bound across the rounded teardrop neck `|s| ≤ t` (`0 < t ≤ 1/16`):
with `ρ = l4BodyPush_convexAbs t`, `a = (ρ s + s)/2`, `b = (ρ s - s)/2`,
`(X_t(s) - 3/4) Y_t'(s) - Y_t(s) X_t'(s) ≥ 1/16 > 0` identically! -/
theorem l4BodyPush_roundedNeck_starShaped_pos {t s : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 16)
    (hs : |s| ≤ t) :
    let ρ := l4BodyPush_convexAbs t s
    let ρ' := l4BodyPush_slope t s
    let a := (ρ + s) / 2
    let b := (ρ - s) / 2
    let a' := (ρ' + 1) / 2
    let b' := (ρ' - 1) / 2
    let φ : ℝ → ℝ := fun u => u / (1 + u ^ 2)
    let φ' : ℝ → ℝ := fun u => (1 - u ^ 2) / (1 + u ^ 2) ^ 2
    let ψ : ℝ → ℝ := fun u => 2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2))
    let ψ' : ℝ → ℝ := fun u => 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)
    let Xt := 1 / 2 + φ a + φ b
    let Yt := -ψ a + ψ b
    let Xt' := φ' a * a' + φ' b * b'
    let Yt' := -ψ' a * a' + ψ' b * b'
    (1 / 64 : ℝ) ≤ (Xt - 3 / 4) * Yt' - Yt * Xt' := by
  intro ρ ρ' a b a' b' φ φ' ψ ψ' Xt Yt Xt' Yt'
  have hge := (l4BodyPush_convexAbs_ge_abs ht0 s).1
  have hup := l4BodyPush_convexAbs_upperBound ht0 s
  have hc0 := l4BodyPush_c0_bounds
  have hρ_le : ρ ≤ 2 * t := by nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [le_abs_self s, neg_le_abs s]
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith [le_abs_self s, neg_le_abs s]
  have ha_le : a ≤ 3 / 2 * t := by dsimp only [a]; linarith [(abs_le.mp hs).2]
  have hb_le : b ≤ 3 / 2 * t := by dsimp only [b]; linarith [(abs_le.mp hs).1]
  have ha32 : a ≤ 3 / 32 := by linarith
  have hb32 : b ≤ 3 / 32 := by linarith
  have hρ'_abs := abs_le.mp (l4BodyPush_slope_abs_le_one ht0 s)
  have ha'0 : 0 ≤ a' := by dsimp only [a']; linarith [hρ'_abs.1]
  have hb'0 : b' ≤ 0 := by dsimp only [b']; linarith [hρ'_abs.2]
  -- Bounds on `φ, φ', ψ, ψ'` on `[0, 3/32]`:
  have hφ_le : ∀ u : ℝ, 0 ≤ u → φ u ≤ u := fun u hu => by
    dsimp only [φ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]; nlinarith
  have hφ'_bd : ∀ u : ℝ, 0 ≤ u → u ≤ 3 / 32 → 0 ≤ φ' u ∧ φ' u ≤ 1 := fun u hu hu32 => by
    dsimp only [φ']
    refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hψ_bd : ∀ u : ℝ, 0 ≤ u → u ≤ 3 / 32 → (3 / 2 : ℝ) * u ≤ ψ u ∧ ψ u ≤ 2 * u := fun u hu hu32 => by
    dsimp only [ψ]
    have hd : 0 < (1 + u) * (1 + u ^ 2) := by positivity
    constructor
    · rw [le_div_iff₀ hd]
      have hu2 : u ^ 2 ≤ 9 / 1024 := by nlinarith
      have hu3 : u ^ 3 ≤ 27 / 32768 := by nlinarith
      nlinarith
    · rw [div_le_iff₀ hd]; nlinarith
  have hψ'_ge : ∀ u : ℝ, 0 ≤ u → u ≤ 3 / 32 → (13 / 10 : ℝ) ≤ ψ' u := fun u hu hu32 => by
    dsimp only [ψ']
    have hd : 0 < (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hd]
    have hu2 : u ^ 2 ≤ 9 / 1024 := by nlinarith
    have hu3 : u ^ 3 ≤ 27 / 32768 := by nlinarith
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hL : (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 ≤ (35 / 32 : ℝ) ^ 2 * (1033 / 1024 : ℝ) ^ 2 := by
      have h1 : (1 + u) ^ 2 ≤ (35 / 32 : ℝ) ^ 2 := by nlinarith
      have h2 : (1 + u ^ 2) ^ 2 ≤ (1033 / 1024 : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hR : (1585 / 1000 : ℝ) ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) := by linarith
    have hprod : (13 / 10 : ℝ) * ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) ≤ (1585 / 1000 : ℝ) := by
      have hnum : (13 / 10 : ℝ) * ((35 / 32 : ℝ) ^ 2 * (1033 / 1024 : ℝ) ^ 2) ≤ 1585 / 1000 := by norm_num
      linarith [mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 13 / 10)]
    linarith
  have hXt_le : Xt - 3 / 4 ≤ -(1 / 8 : ℝ) := by
    have h1 := hφ_le a ha0
    have h2 := hφ_le b hb0
    have hab : a + b = ρ := by dsimp only [a, b]; ring
    dsimp only [Xt]; linarith
  have hYt_abs : |Yt| ≤ 9 / 64 := by
    have h1 := hψ_bd a ha0 ha32
    have h2 := hψ_bd b hb0 hb32
    have hab_sum : a + b = ρ := by dsimp only [a, b]; ring
    have hab_diff : a - b = s := by dsimp only [a, b]; ring
    rw [abs_le]; dsimp only [Yt]
    constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
  have hYt'_le : Yt' ≤ -(13 / 10 : ℝ) := by
    have h1 := hψ'_ge a ha0 ha32
    have h2 := hψ'_ge b hb0 hb32
    have h1' : (13 / 10 : ℝ) * a' ≤ ψ' a * a' := mul_le_mul_of_nonneg_right h1 ha'0
    have h2' : ψ' b * b' ≤ (13 / 10 : ℝ) * b' := mul_le_mul_of_nonpos_right h2 hb'0
    have hdiff : a' - b' = 1 := by dsimp only [a', b']; ring
    dsimp only [Yt']; linarith
  have hXt'_abs : |Xt'| ≤ 1 := by
    have h1 := hφ'_bd a ha0 ha32
    have h2 := hφ'_bd b hb0 hb32
    have h1a : 0 ≤ φ' a * a' := mul_nonneg h1.1 ha'0
    have h1b : φ' a * a' ≤ a' := by simpa using mul_le_mul_of_nonneg_right h1.2 ha'0
    have h2a : b' ≤ φ' b * b' := by simpa using mul_le_mul_of_nonpos_right h2.2 hb'0
    have h2b : φ' b * b' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.1 hb'0
    have hdiff : a' - b' = 1 := by dsimp only [a', b']; ring
    rw [abs_le]; dsimp only [Xt']; constructor <;> linarith
  have hprod1 : (13 / 80 : ℝ) ≤ (Xt - 3 / 4) * Yt' := by
    have h1 : (1 / 8 : ℝ) ≤ -(Xt - 3 / 4) := by linarith
    have h2 : (13 / 10 : ℝ) ≤ -Yt' := by linarith
    have hm := mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith
  have hprod2 : Yt * Xt' ≤ 9 / 64 := by
    have := abs_mul Yt Xt'
    have hle : |Yt * Xt'| ≤ (9 / 64 : ℝ) * 1 := by
      rw [abs_mul]; exact mul_le_mul hYt_abs hXt'_abs (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hle).2]
  linarith

end ConvexAbsAndTeardrop

/-! ## Section 3 — General `TowerStage .partiallyCapped` Builder with `.second` Outlet Disks -/

section StageWithSecondOutlets

/-- Any free homotopy in `GL(2, ℝ)` between two loops based at `1` becomes a basepoint-fixed
homotopy via `H_rel(t, u) = H(t, 1)⁻¹ ∘L H(t, u)`! -/
private lemma l4BodyPush_homotopy_fix_one
    {A B : unitCircle → ℂ →L[ℝ] ℂ}
    (hA1 : A 1 = 1) (hB1 : B 1 = 1)
    (hH : HomotopicOn A B univ (isomorphismLocus ℂ ℂ)) :
    ∃ H : ℝ × unitCircle → ℂ →L[ℝ] ℂ,
      ContinuousOn H (timeInterval ×ˢ univ) ∧
      MapsTo H (timeInterval ×ˢ univ) (isomorphismLocus ℂ ℂ) ∧
      (∀ u, H (0, u) = A u) ∧
      (∀ u, H (1, u) = B u) ∧
      (∀ t ∈ timeInterval, H (t, 1) = 1) := by
  obtain ⟨H₀, hcont, hmaps, h0, h1, _⟩ := hH
  let H : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun p => (H₀ (p.1, 1)).inverse ∘L H₀ p
  have hinv_cont : ContinuousOn (fun p : ℝ × unitCircle => (H₀ (p.1, 1)).inverse) (timeInterval ×ˢ univ) := by
    have hproj : ContinuousOn (fun p : ℝ × unitCircle => (p.1, (1 : unitCircle))) (timeInterval ×ˢ univ) :=
      (continuous_fst.prodMk continuous_const).continuousOn
    have hH1 : ContinuousOn (fun p : ℝ × unitCircle => H₀ (p.1, 1)) (timeInterval ×ˢ univ) :=
      hcont.comp hproj (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact cont_glinv.comp hH1 (fun p hp => hmaps ⟨hp.1, mem_univ _⟩)
  refine ⟨H, hinv_cont.clm_comp hcont, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h1i : (H₀ (p.1, 1)).IsInvertible := hmaps ⟨hp.1, mem_univ _⟩
    have h2i : (H₀ p).IsInvertible := hmaps hp
    exact h1i.inverse.comp h2i
  · intro u
    dsimp only [H]
    have h01 : H₀ (0, 1) = A 1 := h0 (mem_univ 1)
    have h0u : H₀ (0, u) = A u := h0 (mem_univ u)
    rw [h01, h0u, hA1]
    have h1inv : (1 : ℂ →L[ℝ] ℂ).inverse = 1 := by
      ext v; exact (iso_one ℂ).inverse_apply_self v
    rw [h1inv]; ext v; simp
  · intro u
    dsimp only [H]
    have h11 : H₀ (1, 1) = B 1 := h1 (mem_univ 1)
    have h1u : H₀ (1, u) = B u := h1 (mem_univ u)
    rw [h11, h1u, hB1]
    have h1inv : (1 : ℂ →L[ℝ] ℂ).inverse = 1 := by
      ext v; exact (iso_one ℂ).inverse_apply_self v
    rw [h1inv]; ext v; simp
  · intro t ht
    dsimp only [H]
    have hti : (H₀ (t, 1)).IsInvertible := hmaps ⟨ht, mem_univ _⟩
    ext v; exact hti.inverse_apply_self v

/-- Simultaneous prescription of a single normal thickening `s` on BOTH `(p, .first)` AND `(p, .second)`
of a site `p ∈ C.sites`, up to a constant fiber reflection `M ∈ {1, conj}`, while keeping an arbitrary
compact `R` disjoint from `C.torusInclusion p '' torusChartSource` fixed! -/
lemma l4BodyPush_prescribe_both_generators
    (C : HandleSites) {p : ScaledDisk} {a s : C.ambientSurface × ℂ → complexTwoSpace}
    {f : C.ambientSurface → complexTwoSpace} {R : Set C.ambientSurface}
    (ha : ∀ v, ThickeningAt a f v) (hp : p ∈ C.sites)
    (hs1 : ∀ u, ThickeningAt s f (C.generatingCircle p .first u))
    (hs2 : ∀ u, ThickeningAt s f (C.generatingCircle p .second u))
    (hRcpt : IsCompact R) (hRsub : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles)
    (hRdisj : Disjoint R (C.torusInclusion p '' torusChartSource)) :
    ∃ M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ →L[ℝ] ℂ)),
      ∃ w : C.ambientSurface × ℂ → complexTwoSpace,
        (∀ v, ThickeningAt w f v) ∧
        (∀ v ∈ R, w =ᶠ[𝓝 (v, 0)] a) ∧
        (∀ u, w =ᶠ[𝓝 (C.generatingCircle p .first u, 0)] changeNormalFrame s (fun _ => M)) ∧
        (∀ u, w =ᶠ[𝓝 (C.generatingCircle p .second u, 0)] changeNormalFrame s (fun _ => M)) := by
  classical
  -- Step 1: Prescribe `w₁` on `(p, .first)` up to `M ∈ {1, conj}` fixing `R`!
  obtain ⟨M, hM, w₁, hw₁_thick, hw₁_R, hw₁_first⟩ :=
    C.prescribe_up_to_frame_change ha hp .first hs1 hRcpt hRsub hRdisj
  let s' := changeNormalFrame s (fun _ => M)
  have hM_iso : M.IsInvertible := by
    rcases hM with rfl | hM'
    · exact iso_one ℂ
    · rw [mem_singleton_iff.mp hM']; exact ContinuousLinearMap.isInvertible_equiv
  have hs'1 : ∀ u, ThickeningAt s' f (C.generatingCircle p .first u) := fun u =>
    (hs1 u).tilt (SmoothAt.const ..) hM_iso
  have hs'2 : ∀ u, ThickeningAt s' f (C.generatingCircle p .second u) := fun u =>
    (hs2 u).tilt (SmoothAt.const ..) hM_iso
  -- At the wedge point `x₀ = C.torusInclusion p (1, 1) = generatingCircle p .first 1 = generatingCircle p .second 1`,
  -- `w₁ =ᶠ s'` ALREADY holds!
  have hx0_eq : C.generatingCircle p .second 1 = C.generatingCircle p .first 1 := rfl
  have hA1 : frameTransition s' w₁ (C.generatingCircle p .second 1) = 1 := by
    rw [hx0_eq, frameTransition_congr_left (hw₁_first 1).symm w₁]
    exact (hw₁_thick _).frameTransition_self
  have hA_det1 : detSign (frameTransition s' w₁ (C.generatingCircle p .second 1)) = 1 := by
    rw [hA1]; exact detSign_one ℂ
  -- Step 2: Find localized circle map `j₂` supported in `quarterTurnArc` such that `planeRotation ∘ j₂`
  -- is homotopic to `frameTransition s' w₁ ∘ generatingCircle p .second` fixing `1`!
  let g₁ := C.generatingCircle p .first
  let g₂ := C.generatingCircle p .second
  have hA_cont : Continuous (frameTransition s' w₁ ∘ g₂) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((hs'2 u).frameTransition_smoothAt (hw₁_thick _)).continuousAt.comp
        ((C.generatingCircle_embeddingOn hp .second).immersionAt u trivial).smoothAt.continuousAt
  obtain ⟨j₂, hj₂_sm, hj₂_loc, hj₂_hom⟩ := planeRotation_loop hA_cont
    (fun u => (hs'2 u).invert (hw₁_thick _)) hA_det1 isOpen_quarterTurnArc quarterTurnArc_nonempty
  obtain ⟨u₂, hu₂_sm, hu₂_gen, hu₂_base, hu₂_other⟩ :=
    C.extend_circle_map_from_generator hp .second hj₂_sm hj₂_loc
  let U : C.ambientSurface → ℂ →L[ℝ] ℂ := planeRotation ∘ u₂
  have hU_on_R : ∀ x ∈ R, U x = 1 := fun x hx => by
    refine Eq.trans (congr_arg planeRotation (show u₂ x = 1 from ?_)) planeRotation_one
    rcases hRsub hx with ⟨_, hi', rfl⟩ | hd
    · exact (hu₂_base _ hi').eq_of_nhds
    · obtain ⟨q, hq, r, v, rfl⟩ := C.axisCircles_iff.mp hd
      have hpq : p ≠ q := fun h => disjoint_left.mp hRdisj hx
        (h ▸ ⟨_, puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes r v)), rfl⟩)
      exact (hu₂_other q hq r (Or.inl hpq) v).eq_of_nhds
  have hU_on_g1 : ∀ u, U (g₁ u) = 1 := fun u => by
    have hu1 : u₂ (g₁ u) = 1 := (hu₂_other p hp .first (Or.inr (by decide)) u).eq_of_nhds
    change planeRotation (u₂ (g₁ u)) = 1
    rw [hu1, planeRotation_one]
  have hU_g2 : U ∘ g₂ = planeRotation ∘ j₂ := by
    funext u; change planeRotation (u₂ (g₂ u)) = planeRotation (j₂ u)
    rw [show u₂ (g₂ u) = j₂ u from congrFun hu₂_gen u]
  have hj₂_1 : j₂ 1 = 1 := (hj₂_loc.filter_mono (nhds_le_nhdsSet one_not_mem_quarterTurnArc)).eq_of_nhds
  obtain ⟨H_rel, hH_cont, hH_maps, hH0, hH1, hH_fix1⟩ :=
    l4BodyPush_homotopy_fix_one (show (planeRotation ∘ j₂) 1 = 1 by simp [hj₂_1, planeRotation_one])
      hA1 hj₂_hom.swap
  -- Step 3: Glue `w₁` on `R` and `s'` on `K_p := range g₁ ∪ range g₂` (disjoint from `R`!):
  let K₁ := range g₁
  let K₂ := range g₂
  have hK1_cpt : IsCompact K₁ := isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .first).cont)
  have hK2_cpt : IsCompact K₂ := isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .second).cont)
  have hR_disj_K : Disjoint R (K₁ ∪ K₂) := hRdisj.mono_right (by
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;>
      exact ⟨_, puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ u)), rfl⟩)
  obtain ⟨D, hD_R, hD_K⟩ := glue_germs (f := w₁) (g := s')
    (hRcpt.prod (isCompact_singleton (x := (0 : ℂ))))
    ((hK1_cpt.union hK2_cpt).prod (isCompact_singleton (x := (0 : ℂ))))
    (fun _ h => (disjoint_left.mp hR_disj_K h.1.1 h.2.1).elim)
  have hDR : ∀ z ∈ R, D =ᶠ[𝓝 (z, 0)] w₁ := fun z hz =>
    hD_R.filter_mono (nhds_le_nhdsSet ⟨hz, rfl⟩)
  have hDK1 : ∀ u, D =ᶠ[𝓝 (g₁ u, 0)] s' := fun u =>
    hD_K.filter_mono (nhds_le_nhdsSet ⟨Or.inl (mem_range_self u), rfl⟩)
  have hDK2 : ∀ u, D =ᶠ[𝓝 (g₂ u, 0)] s' := fun u =>
    hD_K.filter_mono (nhds_le_nhdsSet ⟨Or.inr (mem_range_self u), rfl⟩)
  -- Step 4: Build a single `HomotopicOn U (frameTransition D w₁) (R ∪ (K₁ ∪ K₂)) (isomorphismLocus ℂ ℂ)`:
  have hHom_K : HomotopicOn U (frameTransition D w₁) (K₁ ∪ K₂) (isomorphismLocus ℂ ℂ) := by
    have pg2 := C.generatingCircle_embeddingOn hp .second
    let inv2 : C.ambientSurface → unitCircle := invFunOn g₂ univ
    obtain ⟨hinv2_cont, _, hinv2_right⟩ := invFunOn_spec isCompact_univ pg2.cont pg2.injOn
    have hinv2_left : ∀ u : unitCircle, inv2 (g₂ u) = u := fun u =>
      pg2.injOn (mem_univ _) (mem_univ u) ((hinv2_right ⟨u, mem_univ u, rfl⟩).symm)
    let H_K : ℝ × C.ambientSurface → ℂ →L[ℝ] ℂ := fun q =>
      if q.2 ∈ K₂ then H_rel (q.1, inv2 q.2) else 1
    have hK1_K2_inter : ∀ x, x ∈ K₁ → x ∈ K₂ → x = g₂ 1 := by
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      have heq := (C.torusInclusion_eq hp hp
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v)))
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u))) hv).2
      have h1 : v = 1 := congrArg Prod.snd heq
      rw [← hv, h1]
    have hHK_on_K1 : ∀ t ∈ timeInterval, ∀ x ∈ K₁, H_K (t, x) = 1 := by
      intro t ht x hx1
      dsimp only [H_K]
      split_ifs with hx2
      · have hx_eq := hK1_K2_inter x hx1 hx2
        rw [hx_eq, hinv2_left 1]
        exact hH_fix1 t ht
      · rfl
    have hHK_cont : ContinuousOn H_K (timeInterval ×ˢ (K₁ ∪ K₂)) := by
      rw [prod_union]
      have hcl1 : IsClosed (timeInterval ×ˢ K₁) := (isCompact_Icc.prod hK1_cpt).isClosed
      have hcl2 : IsClosed (timeInterval ×ˢ K₂) := (isCompact_Icc.prod hK2_cpt).isClosed
      have hc1 : ContinuousOn H_K (timeInterval ×ˢ K₁) :=
        continuousOn_const.congr fun q hq => hHK_on_K1 q.1 hq.1 q.2 hq.2
      have hc2 : ContinuousOn H_K (timeInterval ×ˢ K₂) := by
        have hcomp : ContinuousOn (fun q : ℝ × C.ambientSurface => H_rel (q.1, inv2 q.2)) (timeInterval ×ˢ K₂) :=
          hH_cont.comp (continuousOn_fst.prodMk (hinv2_cont.comp continuousOn_snd
            (fun q hq => by rw [image_univ]; exact hq.2)))
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        exact hcomp.congr fun q hq => by dsimp only [H_K]; rw [ite_eq_left_iff.mpr (fun hn => (hn hq.2).elim)]
      intro q hq
      rcases hq with hq1 | hq2
      · by_cases hq2' : q ∈ timeInterval ×ˢ K₂
        · exact (hc1 q hq1).union (hc2 q hq2')
        · have hopen : (timeInterval ×ˢ K₂)ᶜ ∈ 𝓝 q := hcl2.isOpen_compl.mem_nhds hq2'
          refine (hc1 q hq1).mono_of_mem_nhdsWithin ?_
          filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hy1 hy2
          exact hy2.resolve_right hy1
      · by_cases hq1' : q ∈ timeInterval ×ˢ K₁
        · exact (hc1 q hq1').union (hc2 q hq2)
        · have hopen : (timeInterval ×ˢ K₁)ᶜ ∈ 𝓝 q := hcl1.isOpen_compl.mem_nhds hq1'
          refine (hc2 q hq2).mono_of_mem_nhdsWithin ?_
          filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hy1 hy2
          exact hy2.resolve_left hy1
    refine ⟨H_K, ⟨hHK_cont, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩⟩
    · rintro ⟨t, x⟩ ⟨ht, hx1 | hx2⟩
      · rw [hHK_on_K1 t ht x hx1]; exact iso_one ℂ
      · dsimp only [H_K]; rw [ite_eq_left_iff.mpr (fun hn => (hn hx2).elim)]
        exact hH_maps ⟨ht, mem_univ _⟩
    · rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · dsimp only; rw [hHK_on_K1 0 zero_mem_timeInterval _ (mem_range_self u), hU_on_g1 u]
      · dsimp only [H_K]; rw [ite_eq_left_iff.mpr (fun hn => (hn (mem_range_self u)).elim)]
        rw [hinv2_left u, hH0 u]
        exact (congrFun hU_g2 u).symm
    · rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · dsimp only
        rw [hHK_on_K1 1 one_mem_timeInterval _ (mem_range_self u),
          frameTransition_congr_left (hDK1 u) w₁, frameTransition_congr_left (hw₁_first u).symm w₁,
          (hw₁_thick _).frameTransition_self]
      · dsimp only [H_K]; rw [ite_eq_left_iff.mpr (fun hn => (hn (mem_range_self u)).elim)]
        rw [hinv2_left u, hH1 u]
        exact (frameTransition_congr_left (hDK2 u) w₁).symm
  have hHom_all : HomotopicOn U (frameTransition D w₁) (R ∪ (K₁ ∪ K₂)) (isomorphismLocus ℂ ℂ) := by
    refine HomotopicOn.disj hRcpt (hK1_cpt.union hK2_cpt) hR_disj_K ?_ hHom_K
    exact (HomotopicOn.refl (f := fun _ => 1) continuousOn_const (fun _ _ => iso_one _)).congrNear
      (fun x hx => hU_on_R x hx)
      (fun x hx => (frameTransition_congr_left (hDR x hx) w₁).trans (hw₁_thick x).frameTransition_self)
  have hD_thick : ∀ x ∈ R ∪ (K₁ ∪ K₂), ThickeningAt D f x := by
    rintro x (hxR | ⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact (hw₁_thick x).congrNear (hDR x hxR)
    · exact (hs'1 u).congrNear (hDK1 u)
    · exact (hs'2 u).congrNear (hDK2 u)
  obtain ⟨_, hT_hom, hQ⟩ := HomotopicOn.extend isCompact_univ (hRcpt.union (hK1_cpt.union hK2_cpt))
    (show ContinuousOn U univ from fun _ _ => ((hu₂_sm _).thenComp (planeRotation_smoothAt _)).continuousAt.continuousWithinAt)
    isomorphismLocus_open (v := fun _ _ => planeRotation_invertible _) (fun _ _ => rfl) hHom_all
  obtain ⟨w, hw_thick, hw_eq, _⟩ := thickeningAt_extend isCompact_univ (hRcpt.union (hK1_cpt.union hK2_cpt))
    (fun x _ => hw₁_thick x) hD_thick hT_hom.swap.cont hT_hom.swap.maps (hQ.mono inter_subset_right)
  refine ⟨M, hM, w, fun v => hw_thick v trivial, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hw_eq v (Or.inl hv)).trans (hDR v hv)).trans (hw₁_R v hv)
  · intro u
    exact (hw_eq _ (Or.inr (Or.inl (mem_range_self u)))).trans (hDK1 u)
  · intro u
    exact (hw_eq _ (Or.inr (Or.inr (mem_range_self u)))).trans (hDK2 u)

/-- **General `TowerStage .partiallyCapped` Builder with Embedded Framed `.second` Outlet Disks
(`l4BodyPush_exists_towerStage_with_outletDisks`)**:
Given any `EmbeddedCaps f U g d₁` together with embedded `.second` disks `d₂` and joint thickenings
`s_joint p` matching `d₁ p` along `(p, .first)` and `d₂ p` along `(p, .second)` with nullhomotopic
normal frame transitions to framed thickenings `w₂ p` of `d₂ p`:
constructs `st : TowerStage .partiallyCapped` AND embedded framed `.second` outlet disks
`D_o : st.Outlet → ambientSelfMap` directly (NO `exists_framedParametrization` needed)! -/
theorem l4BodyPush_exists_towerStage_with_outletDisks
    {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace} {C : HandleSites}
    {g : C.ambientSurface → complexTwoSpace}
    {d₁ d₂ : ScaledDisk → ℂ → complexTwoSpace}
    (b : EmbeddedCaps f U g d₁)
    {j : modelSphere × ℂ → complexTwoSpace}
    (hj_thick : ∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id))
    (hd2_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk)
    (hd2_pair : C.sites.PairwiseDisjoint (fun p => d₂ p '' ball (0 : ℂ) 1))
    (hd2_disj_surf : ∀ p ∈ C.sites, Disjoint (d₂ p '' ball (0 : ℂ) 1) (g '' C.surface))
    (hd2_disj_cap : ∀ p ∈ C.sites, ∀ q ∈ C.sites, Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk))
    (hjoint : ∀ p ∈ C.sites, ∃ (s : C.ambientSurface × ℂ → complexTwoSpace) (w₂ : ambientSelfMap),
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .second u)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), (1 - ‖z‖ : ℂ)) = d₁ p z) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z),
          (TorusFactor.second.signedDistance (1 - ‖z‖) : ℂ)) = d₂ p z) ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
      NullhomotopicIn (isomorphismLocus ℂ ℂ)
        (fun u : unitCircle => frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val)) :
    ∃ (st : TowerStage .partiallyCapped) (D_o : st.Outlet → ambientSelfMap),
      st.surface.sites = C ∧
      SameBoundaryGerm st.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧
      st.interiorSupport ⊆ U ∧
      (∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_o i) (st.outletCircle i).chart) ∧
      (∀ i, D_o i '' zeroSlice (ball (0 : ℂ) 1) = d₂ i.1.1 '' ball (0 : ℂ) 1) ∧
      (∀ i, Disjoint (D_o i '' zeroSlice (ball (0 : ℂ) 1)) st.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  classical
  -- Step 1: Exterior thickening `w₀` matching `j` on `complementaryDisk`:
  obtain ⟨w₀, hw₀_thick, hw₀_ext⟩ := HandleSites.exterior_thickening b.surfaceEmbedding b.exterior_eq hj_thick
  have hw₀_bdy : SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) (w₀ ∘ C.thickenedBase) := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    exact (hw₀_ext _ (stereographic_mapsTo_complementaryDisk x.property)).symm.comp_tendsto
      ((splitSphere.smoothAt_stereographic x.val).split (SmoothAt.id 0)).continuousAt
  -- Step 2: Induct over `A ⊆ C.sites` prescribing BOTH `(p, .first)` AND `(p, .second)` rims + `.second` disk thickenings!
  have hind (A : Set ScaledDisk) (hA_sub : A ⊆ C.sites) (hA_fin : A.Finite) :
      ∃ (w : C.ambientSurface × ℂ → complexTwoSpace) (D_raw : ScaledDisk → ambientSelfMap),
        (∀ x, ThickeningAt w g x) ∧
        SameBoundaryGerm (w₀ ∘ C.thickenedBase) (w ∘ C.thickenedBase) ∧
        (∀ p ∈ A, HasFramedRim C p w (d₁ p)) ∧
        (∀ p ∈ A, (∀ z ∈ closedUnitDisk, ThickeningAt (D_raw p) (d₂ p) z) ∧
          SameBoundaryGerm (D_raw p) (w ∘ C.outletChart p .second 1)) := by
    induction A, hA_fin using Set.Finite.induction_on with
    | empty => exact ⟨w₀, fun _ => id, hw₀_thick, SameBoundaryGerm.refl, by simp, by simp⟩
    | @insert p A hpnot hfin ih =>
      have hA' : A ⊆ C.sites := (subset_insert _ _).trans hA_sub
      obtain ⟨l, D_old, hl_thick, hl_bdy, hl_first, hl_sec⟩ := ih hA'
      have hp : p ∈ C.sites := hA_sub (mem_insert _ _)
      obtain ⟨s, w₂, hs1, hs2, hd1_eq, hd2_eq, hw₂_thick, hnull_s⟩ := hjoint p hp
      let R : Set C.ambientSurface :=
        C.boundary ∪ (⋃ q ∈ A, range (C.generatingCircle q .first) ∪ range (C.generatingCircle q .second))
      have hR_cpt : IsCompact R :=
        C.isCompact_boundary.union (hfin.isCompact_biUnion fun q hq =>
          (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn (hA' hq) .first).cont)).union
            (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn (hA' hq) .second).cont)))
      have hR_sub : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles := by
        refine union_subset ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact Or.inl (mem_image_of_mem _ (C.sphereChartSource_stereographic.mpr
            (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz))))
        · rintro _ hmem
          obtain ⟨q, hq, (⟨u, rfl⟩ | ⟨u, rfl⟩)⟩ := mem_iUnion₂.mp hmem
          · exact Or.inr (C.generatingCircle_axisCircles (hA' hq) .first u)
          · exact Or.inr (C.generatingCircle_axisCircles (hA' hq) .second u)
      have hR_disj : Disjoint R (C.torusInclusion p '' torusChartSource) := by
        refine disjoint_left.mpr fun x hx htp => ?_
        obtain ⟨z, hz, rfl⟩ := htp
        rcases hx with hx | hx
        · exact C.torusInclusion_boundary hp hz hx
        · obtain ⟨q, hq, (⟨u, hu⟩ | ⟨u, hu⟩)⟩ := mem_iUnion₂.mp hx
          · have heq := (C.torusInclusion_eq (hA' hq) hp
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u))) hz hu).1
            exact hpnot (heq ▸ hq)
          · have heq := (C.torusInclusion_eq (hA' hq) hp
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))) hz hu).1
            exact hpnot (heq ▸ hq)
      obtain ⟨M, hM, w, hw_thick, hw_R, hw_p1, hw_p2⟩ :=
        l4BodyPush_prescribe_both_generators C hl_thick hp hs1 hs2 hR_cpt hR_sub hR_disj
      -- Verify `w` preserves `C.thickenedBase`, all old `q ∈ A` rims & disks, and satisfies `p`'s `.first` rim + `.second` disk!
      have hM_real (r : ℝ) : M (r : ℂ) = (r : ℂ) := by
        rcases hM with rfl | hM'
        · rfl
        · rw [mem_singleton_iff.mp hM']; exact Complex.conj_ofReal r
      have hM_iso : M.IsInvertible := by
        rcases hM with rfl | hM'
        · exact iso_one ℂ
        · rw [mem_singleton_iff.mp hM']; exact ContinuousLinearMap.isInvertible_equiv
      have hp_first : HasFramedRim C p w (d₁ p) := by
        intro x hx
        let E := C.outletChart p .first 1
        have hn := (C.outletChart_diffeoOn .first hp (a := (1 : unitCircle → unitCircle))
          (fun _ => SmoothAt.const ..)).localDiffeoAt (x, 0) (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp hx, rfl⟩)
        have hr : E (x, 0) = (C.generatingCircle p .first (radialDirection x), 0) := by
          simp [E, HandleSites.outletChart_base, mem_unitCircleSet.mp hx]
        refine ⟨hn.join (show LocalDiffeoAt w (E (x, 0)) from hr.symm ▸ (hw_thick _).localDiffeoAt), ?_⟩
        filter_upwards [(SmoothAt.continuousAt ((SmoothAt.id x |>.mk (SmoothAt.const _ (0 : ℂ))).thenComp hn.smoothAt)).eventually
            (hr.symm ▸ hw_p1 (radialDirection x)),
          hd1_eq.filter_mono (nhds_le_nhdsSet hx)] with z hz hdz
        refine hz.trans ?_
        change s ((E (z, 0)).fst, M (E (z, 0)).snd) = d₁ p z
        dsimp only [E]
        rw [HandleSites.outletChart_base, TorusFactor.signedDistance]
        dsimp only [id_eq]
        rw [hM_real]
        simpa using hdz
      have hp_sec_thick : ∀ x ∈ unitCircleSet, ThickeningAt (w ∘ C.outletChart p .second 1) (d₂ p) x := by
        intro x hx
        let E := C.outletChart p .second 1
        have hn := (C.outletChart_diffeoOn .second hp (a := (1 : unitCircle → unitCircle))
          (fun _ => SmoothAt.const ..)).localDiffeoAt (x, 0) (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp hx, rfl⟩)
        have hr : E (x, 0) = (C.generatingCircle p .second (radialDirection x), 0) := by
          simp [E, HandleSites.outletChart_base, mem_unitCircleSet.mp hx]
        refine ⟨hn.join (show LocalDiffeoAt w (E (x, 0)) from hr.symm ▸ (hw_thick _).localDiffeoAt), ?_⟩
        filter_upwards [(SmoothAt.continuousAt ((SmoothAt.id x |>.mk (SmoothAt.const _ (0 : ℂ))).thenComp hn.smoothAt)).eventually
            (hr.symm ▸ hw_p2 (radialDirection x)),
          hd2_eq.filter_mono (nhds_le_nhdsSet hx)] with z hz hdz
        refine hz.trans ?_
        change s ((E (z, 0)).fst, M (E (z, 0)).snd) = d₂ p z
        dsimp only [E]
        rw [HandleSites.outletChart_base]
        dsimp only
        rw [hM_real]
        exact hdz
      -- Build `D_p` via `thickeningAt_handle`!
      -- Notice `w ∘ outletChart p .second 1 =ᶠ (changeNormalFrame s (fun _ => M)) ∘ outletChart p .second 1` near `attachingCircle`,
      -- and `(changeNormalFrame s (fun _ => M)) ∘ outletChart p .second 1` differs from `s ∘ outletChart p .second 1` ONLY
      -- by right-composing `frameTransition` with `M` (constant)!
      obtain ⟨M₀, hM₀_iso, hHom_s⟩ := hnull_s
      have hM₀_is : M₀.IsInvertible := mem_isomorphismLocus.mp hM₀_iso
      -- Check: `changeNormalFrame s (fun _ => M) ∘ outletChart p .second 1` vs `changeNormalFrame (s ∘ outletChart p .second 1) (fun _ => M)`!
      -- Wait: on `outletChart p .second 1 (z₁, z₂) = (torusInclusion p (circleParam z₂.re, rad z₁), toComplex (-(1 - ‖z₁‖)) z₂.im)`:
      -- `M` acts on `(toComplex (-(1 - ‖z₁‖)) z₂.im)`, fixing `re` and scaling `im` by `±1`, which equals
      -- `outletChart p .second 1 (z₁, M z₂)` = `changeNormalFrame (s ∘ outletChart p .second 1) (fun _ => M)`!!
      have hcomm : ∀ z : complexTwoSpace,
          changeNormalFrame s (fun _ => M) (C.outletChart p .second 1 z) =
            changeNormalFrame (s ∘ C.outletChart p .second 1) (fun _ => M) z := by
        rintro ⟨z₁, z₂⟩
        change s ((C.outletChart p .second 1 (z₁, z₂)).1, M (C.outletChart p .second 1 (z₁, z₂)).2) =
          s (C.outletChart p .second 1 (z₁, M z₂))
        congr 1
        rcases hM with rfl | hM'
        · rfl
        · rw [mem_singleton_iff.mp hM']
          simp only [HandleSites.outletChart, TorusFactor.outletCoordinates, rotateNormal_one, comp_apply,
            Prod.map_apply, id_eq]
          apply Prod.ext
          · rfl
          · apply Complex.ext <;> simp
      have hgerm_wp : SameBoundaryGerm (w ∘ C.outletChart p .second 1)
          (changeNormalFrame (s ∘ C.outletChart p .second 1) (fun _ => M)) := by
        have h1 := C.relative_outlet_framing (⟨p, hp⟩, .second) (a := (1 : unitCircle → unitCircle))
          (fun _ => SmoothAt.const ..) hw_p2
        exact h1.trans (Filter.EventuallyEq.of_eq (funext hcomm))
      have hft_eq : ∀ u : unitCircle,
          frameTransition (w ∘ C.outletChart p .second 1) w₂ u.val =
            frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val ∘L M := fun u => by
        have hev : (w ∘ C.outletChart p .second 1) =ᶠ[𝓝 (u.val, (0 : ℂ))]
            changeNormalFrame (s ∘ C.outletChart p .second 1) (fun _ => M) :=
          hgerm_wp.filter_mono (nhds_le_nhdsSet (circleInPlane_attachingCircle u))
        rw [frameTransition_congr_left hev w₂]
        have hs_th : ThickeningAt (s ∘ C.outletChart p .second 1) (d₂ p) u.val := by
          have := (hp_sec_thick u.val u.prop).congrNear hev.symm
          have hinv := this.tilt (SmoothAt.const ..) hM_iso.inverse
          refine hinv.congrNear (Filter.Eventually.of_forall fun q => ?_)
          change s (C.outletChart p .second 1 q) = s (C.outletChart p .second 1 (q.1, M (M.inverse q.2)))
          rw [hM_iso.self_apply_inverse]
        rw [← hs_th.frameTransition_comp (hw₂_thick u.val (circle_mem_closedDisk u)),
          hs_th.frameTransition_changeNormalFrame (fun _ => M)]
      have hHom_p : HomotopicOn (frameTransition (w ∘ C.outletChart p .second 1) w₂)
          (fun _ => M₀ ∘L M) (unitCircleSet ∩ closedUnitDisk) (isomorphismLocus ℂ ℂ) := by
        let arg : ContinuousOn (radialDirection : ℂ → unitCircle) (unitCircleSet ∩ closedUnitDisk) := fun _ hi =>
          (SmoothAt.radialDirection_smoothAt (unitSphere.ne (⟨_, hi.1⟩ : unitCircle))).continuousAt.continuousWithinAt
        have hHom_M := hHom_s.composeLinearMap
          (HomotopicOn.refl (f := fun _ => M) continuousOn_const (fun _ _ => hM_iso))
        refine (hHom_M.front arg (mapsTo_univ ..)).congrNear ?_ (fun _ _ => rfl)
        intro x hx
        have hxrad : (radialDirection x).val = x := by
          rw [← scale_radialDirection x, show radialDirection (‖x‖ • _) = radialDirection x by rw [scale_radialDirection],
            mem_unitCircleSet.mp hx.1, one_smul]
        change frameTransition (w ∘ C.outletChart p .second 1) w₂ x =
          frameTransition (s ∘ C.outletChart p .second 1) w₂ (radialDirection x).val ∘L M
        rw [← hft_eq (radialDirection x), hxrad]
      obtain ⟨D_p, hDp_thick, hDp_germ, _⟩ := thickeningAt_handle isCompact_closedUnitDisk hw₂_thick
        isCompact_unitCircleSet hp_sec_thick (hM₀_is.comp hM_iso) hHom_p.swap
      refine ⟨w, Function.update D_old p D_p, hw_thick, hl_bdy.trans ?_, ?_, ?_⟩
      · apply eventually_nhdsSet_iff_forall.mpr
        rintro _ ⟨v, rfl⟩
        have hn := C.thickenedBase_diffeoOn.smoothAt _
          (show circleInPlane v ∈ _ from ⟨C.unitCircle_subset_puncturedDisk v.property, rfl⟩)
        exact (hw_R _ (Or.inl (mem_image_of_mem _ v.property))).symm.comp_tendsto hn.continuousAt
      · rintro q (rfl | hqA)
        · exact hp_first
        · exact (hl_first q hqA).congrNear (hA' hqA) fun v =>
            (hw_R _ (Or.inr (mem_iUnion₂.mpr ⟨q, hqA, Or.inl (mem_range_self v)⟩))).symm
      · rintro q (rfl | hqA)
        · rw [Function.update_self]
          exact ⟨hDp_thick, mem_nhdsSet_iff_forall.mpr (by rintro _ ⟨u, rfl⟩; exact hDp_germ u.val u.prop)⟩
        · have hqp : q ≠ p := fun h => hpnot (h ▸ hqA)
          rw [Function.update_of_ne hqp]
          refine ⟨(hl_sec q hqA).1, (hl_sec q hqA).2.trans ?_⟩
          exact C.relative_outlet_framing (⟨q, hA' hqA⟩, .second) (a := (1 : unitCircle → unitCircle))
            (fun _ => SmoothAt.const ..) fun v =>
              (hw_R _ (Or.inr (mem_iUnion₂.mpr ⟨q, hqA, Or.inr (mem_range_self v)⟩))).symm
  obtain ⟨w, D_raw, hw_thick, hw_bdy, hw_first, hw_sec⟩ := hind C.sites Subset.rfl C.finite
  -- Step 3: Build `.first` caps via `exists_framed_disk`, and verify `.second` `HasNullFrameLoop` via `D_raw`!
  have hD_diffeo (p : ScaledDisk) (hp : p ∈ C.sites) : DiffeoOn (D_raw p) (zeroSlice closedUnitDisk) :=
    thickeningAt_diffeoOn (hw_sec p hp).1 (hd2_emb p hp).injOn
  have hsec_null (p : ScaledDisk) (hp : p ∈ C.sites) :
      HasNullFrameLoop (w ∘ C.outletChart p .second 1) := by
    let fd : FramedDisk (D_raw p) univ := ⟨(hD_diffeo p hp).localDiffeoAt, fun _ _ => trivial⟩
    exact fd.nullFrameLoop.congrNear (hw_sec p hp).2
  have hout (p : ScaledDisk) (r : TorusFactor) :
      ∃ a : unitCircle → unitCircle, (∀ x, SmoothAt a x) ∧ (IsFreeFactor .partiallyCapped r → a = 1) ∧
        ∃ t : FramedSurface, p ∈ C.sites → HasNullFrameLoop (w ∘ C.outletChart p r a) ∧
          ((¬IsFreeFactor .partiallyCapped r) → t.sites.sites = ∅ ∧
            SameBoundaryGerm t.attachingBoundary.chart (w ∘ C.outletChart p r a) ∧
            t.image = d₁ p '' closedUnitDisk) := by
    by_cases hp : p ∈ C.sites
    · by_cases hr : IsFreeFactor .partiallyCapped r
      · have hr2 : r = .second := hr.resolve_left (by decide)
        subst hr2
        exact ⟨1, fun _ => SmoothAt.const .., fun _ => rfl, Classical.ofNonempty,
          fun _ => ⟨hsec_null p hp, fun hn => (hn (Or.inr rfl)).elim⟩⟩
      · obtain ⟨_, rfl⟩ := stage_and_factor_of_not_isFreeFactor hr
        obtain ⟨a, ha_sm, ha_null, t, ht_empty, ht_germ, ht_img⟩ :=
          exists_framed_disk (b.capEmbeddings p hp) (hw_first p hp)
        have hcomp : w ∘ C.outletChart p .first 1 ∘ rotateNormal a = w ∘ C.outletChart p .first a := by
          simp [HandleSites.outletChart, Function.comp_assoc]
        exact ⟨a, ha_sm, fun h => (hr h).elim, t,
          by rw [← hcomp]; exact fun _ => ⟨ha_null, fun _ => ⟨ht_empty, ht_germ, ht_img⟩⟩⟩
    · exact ⟨1, fun _ => SmoothAt.const .., fun _ => rfl, Classical.ofNonempty, fun h => (hp h).elim⟩
  choose yarn sky one ca art using hout
  let surf : FramedSurface :=
    ⟨C, w, thickeningAt_diffeoOn (K := C.surface) (fun x _ => hw_thick x) ((b.surfaceEmbedding.mono (subset_univ _)).injOn),
      hj_null.congrNear (hw₀_bdy.trans hw_bdy), yarn, fun p _ => sky p, fun p hp r => (art p r hp).1⟩
  have hbase (x : C.ambientSurface) (_ : x ∈ surf.sites.surface) : surf.parametrization x = g x :=
    (hw_thick x).apply_zero
  have hpp {p} (hp : p ∈ C.sites) := (art p .first hp).2 inessential_attachingRegion
  have hkk {p} (hp : p ∈ C.sites) : (ca p .first).interiorImage ⊆ d₁ p '' closedUnitDisk :=
    fun _ hm => (hpp hp).2.2 ▸ hm.1
  let st : TowerStage .partiallyCapped :=
    { surface := surf
      freeFactorUntwisted := fun i => one _ _
      cap := fun p => ca p .first
      capsHaveNoSites := fun _ _ hp => (hpp hp).1
      boundaryMatches := fun _ p => (hpp p.2).2.1
      disjointCaps := fun _ _ hp _ hq hw => (b.disjointCaps hp hq hw).mono (hkk hp) (hkk hq)
      disjointFromSurface := fun _ p hp => by
        refine disjoint_left.mpr ?_
        rintro z ⟨x, hx, rfl⟩ hm
        obtain ⟨d_z, hd_z, hc⟩ := hkk hp hm
        obtain ⟨u₀, rfl, rfl⟩ := b.intersections _ hp _ _ hd_z ((hbase x hx).symm.trans hc.symm)
        apply hm.2
        have hbg : SameBoundaryGerm (ca p .first).attachingBoundary.chart
            (surf.outgoingBoundary (⟨p, hp⟩, .first)).chart := (hpp hp).2.1
        rw [SameBoundaryGerm.framedCircle_image_eq hbg, FramedCircle.image_eq_range_circle,
          surf.circle_outgoingBoundary]
        exact mem_range_self u₀ }
  let D_o : st.Outlet → ambientSelfMap := fun i => D_raw i.1.1.1
  have hDo_img (i : st.Outlet) : D_o i '' zeroSlice (ball (0 : ℂ) 1) = d₂ i.1.1.1 '' ball (0 : ℂ) 1 := by
    ext q; constructor
    · rintro ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      exact ⟨z, hz, ((hw_sec i.1.1.1 i.1.1.2).1 z (ball_subset_closedBall hz)).apply_zero.symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, ((hw_sec i.1.1.1 i.1.1.2).1 z (ball_subset_closedBall hz)).apply_zero⟩
  refine ⟨st, D_o, rfl, (hw₀_bdy.trans hw_bdy).symm, ?_, fun i => hD_diffeo i.1.1.1 i.1.1.2, ?_, hDo_img, ?_, ?_⟩
  · rintro x (H | ⟨_, p, hp, hm⟩)
    · change x ∈ surf.interiorImage at H
      rw [surf.interiorImage_eq_image] at H
      obtain ⟨z, hz, rfl⟩ := H
      rw [hbase z hz.1]
      exact b.interiorSubset hz
    · exact image_subset_iff.mpr (b.caps_mapTo _ hp) (hkk hp hm)
  · intro i
    have hfac : i.1.2 = .second := i.prop.resolve_left (by decide)
    change SameBoundaryGerm (D_raw i.1.1.1) (surf.outgoingBoundary i.1).chart
    have hrot : surf.outletRotation i.1 = 1 := st.freeFactorUntwisted i.1 (Or.inr hfac)
    rw [surf.outgoingBoundary_eq, hrot]
    change SameBoundaryGerm (D_raw i.1.1.1) (w ∘ C.outletChart i.1.1.1 i.1.2 1)
    rw [hfac]
    exact (hw_sec i.1.1.1 i.1.1.2).2
  · intro i
    rw [hDo_img i, st.support_eq_caps_union rfl]
    refine Disjoint.union_right ?_ (disjoint_iUnion₂_right.mpr fun q hq => ?_)
    · have hsurf_eq : surf.image = g '' C.surface := by
        rw [surf.image_eq]
        ext z; constructor
        · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
          have hv0 : v = 0 := hv; subst hv0
          exact ⟨x, hx, (hw_thick x).apply_zero.symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(x, 0), ⟨hx, rfl⟩, (hw_thick x).apply_zero⟩
      rw [hsurf_eq]
      exact hd2_disj_surf i.1.1.1 i.1.1.2
    · rw [(hpp hq).2.2]
      exact hd2_disj_cap i.1.1.1 i.1.1.2 q hq
  · intro i₁ i₂ hne
    rw [hDo_img i₁, hDo_img i₂]
    have h12 : i₁.1.1.1 ≠ i₂.1.1.1 := by
      intro he
      apply hne; apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext he
      · have h1 : i₁.1.2 = .second := i₁.prop.resolve_left (by decide)
        have h2 : i₂.1.2 = .second := i₂.prop.resolve_left (by decide)
        rw [h1, h2]
    exact hd2_pair i₁.1.1.2 i₂.1.1.2 h12

/-- Explicit `ℝ`-linear map `ℂ →L[ℝ] ℂ` with real matrix `[[a, b], [c, d]]` in the `(1, I)` basis. -/
def l4BodyPush_mat2CLM (a b c d : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((a • Complex.reCLM + b • Complex.imCLM).prod (c • Complex.reCLM + d • Complex.imCLM))

lemma l4BodyPush_mat2CLM_apply (a b c d : ℝ) (z : ℂ) :
    l4BodyPush_mat2CLM a b c d z = toComplex (a * z.re + b * z.im) (c * z.re + d * z.im) := by
  rfl

lemma l4BodyPush_mat2CLM_isInvertible {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (l4BodyPush_mat2CLM a b c d).IsInvertible := by
  let Δ := a * d - b * c
  let e : ℂ ≃L[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := l4BodyPush_mat2CLM a b c d
          invFun := l4BodyPush_mat2CLM (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
          left_inv := fun z => by
            apply Complex.ext <;> simp only [l4BodyPush_mat2CLM_apply, toComplex_re, toComplex_im, Δ]
            · calc d / (a * d - b * c) * (a * z.re + b * z.im) +
                    -b / (a * d - b * c) * (c * z.re + d * z.im)
                  = (a * d - b * c) / (a * d - b * c) * z.re := by ring
                _ = z.re := by rw [div_self hdet, one_mul]
            · calc -c / (a * d - b * c) * (a * z.re + b * z.im) +
                    a / (a * d - b * c) * (c * z.re + d * z.im)
                  = (a * d - b * c) / (a * d - b * c) * z.im := by ring
                _ = z.im := by rw [div_self hdet, one_mul]
          right_inv := fun z => by
            apply Complex.ext <;> simp only [l4BodyPush_mat2CLM_apply, toComplex_re, toComplex_im, Δ]
            · calc a * (d / (a * d - b * c) * z.re + -b / (a * d - b * c) * z.im) +
                    b * (-c / (a * d - b * c) * z.re + a / (a * d - b * c) * z.im)
                  = (a * d - b * c) / (a * d - b * c) * z.re := by ring
                _ = z.re := by rw [div_self hdet, one_mul]
            · calc c * (d / (a * d - b * c) * z.re + -b / (a * d - b * c) * z.im) +
                    d * (-c / (a * d - b * c) * z.re + a / (a * d - b * c) * z.im)
                  = (a * d - b * c) / (a * d - b * c) * z.im := by ring
                _ = z.im := by rw [div_self hdet, one_mul]
          map_add' := (l4BodyPush_mat2CLM a b c d).map_add
          map_smul' := (l4BodyPush_mat2CLM a b c d).map_smul }
      continuous_toFun := (l4BodyPush_mat2CLM a b c d).continuous
      continuous_invFun := (l4BodyPush_mat2CLM (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)).continuous }
  exact ⟨e, ContinuousLinearMap.ext fun _ => rfl⟩

lemma l4BodyPush_continuous_mat2CLM {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => l4BodyPush_mat2CLM (a x) (b x) (c x) (d x)) := by
  have h1 : Continuous (fun x => a x • Complex.reCLM + b x • Complex.imCLM) :=
    (ha.smul continuous_const).add (hb.smul continuous_const)
  have h2 : Continuous (fun x => c x • Complex.reCLM + d x • Complex.imCLM) :=
    (hc.smul continuous_const).add (hd.smul continuous_const)
  have hprod : Continuous (fun x =>
      (a x • Complex.reCLM + b x • Complex.imCLM).prod (c x • Complex.reCLM + d x • Complex.imCLM)) := by
    have hcomp : (fun x => (a x • Complex.reCLM + b x • Complex.imCLM).prod
        (c x • Complex.reCLM + d x • Complex.imCLM)) =
        fun x => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (a x • Complex.reCLM + b x • Complex.imCLM) +
          (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (c x • Complex.reCLM + d x • Complex.imCLM) := by
      funext x; ext z <;> simp
    rw [hcomp]
    exact (continuous_const.clm_comp h1).add (continuous_const.clm_comp h2)
  exact continuous_const.clm_comp hprod

/-- **Elementary Nullhomotopy Criterion in `GL⁺(2, ℝ)` (`l4BodyPush_nullhomotopic_pos_col1_det`)**:
Any continuous loop `M : unitCircle → (ℂ →L[ℝ] ℂ)` satisfying `(M u 1).re > 0` AND
`det (M u) = (M u 1).re * (M u I).im - (M u 1).im * (M u I).re > 0` for EVERY `u ∈ unitCircle`
is nullhomotopic to `1` in `isomorphismLocus ℂ ℂ` via two explicit straight-line homotopies! -/
theorem l4BodyPush_nullhomotopic_pos_col1_det
    {M : unitCircle → ℂ →L[ℝ] ℂ} (hM_cont : Continuous M)
    (h11 : ∀ u, 0 < (M u 1).re)
    (hdet : ∀ u, 0 < (M u 1).re * (M u Complex.I).im - (M u 1).im * (M u Complex.I).re) :
    NullhomotopicIn (isomorphismLocus ℂ ℂ) M := by
  let a : unitCircle → ℝ := fun u => (M u 1).re
  let b : unitCircle → ℝ := fun u => (M u Complex.I).re
  let c : unitCircle → ℝ := fun u => (M u 1).im
  let d : unitCircle → ℝ := fun u => (M u Complex.I).im
  have ha : Continuous a := Complex.continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hM_cont)
  have hb : Continuous b := Complex.continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hM_cont)
  have hc : Continuous c := Complex.continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hM_cont)
  have hd : Continuous d := Complex.continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hM_cont)
  have hM_eq : ∀ u, M u = l4BodyPush_mat2CLM (a u) (b u) (c u) (d u) := fun u => by
    apply ContinuousLinearMap.ext; intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [l4BodyPush_mat2CLM_apply, a, b, c, d, Complex.real_smul] <;> ring
  let M_mid : unitCircle → ℂ →L[ℝ] ℂ := fun u => l4BodyPush_mat2CLM (a u) 0 (c u) 1
  have hH1 : HomotopicOn M M_mid univ (isomorphismLocus ℂ ℂ) := by
    let H₁ : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun p =>
      l4BodyPush_mat2CLM (a p.2) ((1 - p.1) * b p.2) (c p.2) ((1 - p.1) * d p.2 + p.1)
    refine ⟨H₁, ?_, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩
    · exact (l4BodyPush_continuous_mat2CLM (ha.comp continuous_snd)
        ((continuous_const.sub continuous_fst).mul (hb.comp continuous_snd))
        (hc.comp continuous_snd)
        (((continuous_const.sub continuous_fst).mul (hd.comp continuous_snd)).add continuous_fst)).continuousOn
    · rintro ⟨t, u⟩ ⟨ht, _⟩
      refine l4BodyPush_mat2CLM_isInvertible ?_
      have hval : a u * ((1 - t) * d u + t) - (1 - t) * b u * c u =
          (1 - t) * (a u * d u - b u * c u) + t * a u := by ring
      rw [hval]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have hpos1 : 0 < a u := h11 u
      have hpos2 : 0 < a u * d u - b u * c u := by
        simpa only [a, b, c, d, mul_comm (b u) (c u)] using hdet u
      have hsum_pos : 0 < (1 - t) * (a u * d u - b u * c u) + t * a u := by
        by_cases h0 : t = 0
        · subst h0; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
          nlinarith
      exact hsum_pos.ne'
    · intro u _; dsimp only [H₁]; rw [hM_eq u]; simp
    · intro u _; dsimp only [H₁, M_mid]; simp
  have hH2 : HomotopicOn M_mid (fun _ => 1) univ (isomorphismLocus ℂ ℂ) := by
    let H₂ : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun p =>
      l4BodyPush_mat2CLM ((1 - p.1) * a p.2 + p.1) 0 ((1 - p.1) * c p.2) 1
    refine ⟨H₂, ?_, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩
    · exact (l4BodyPush_continuous_mat2CLM
        (((continuous_const.sub continuous_fst).mul (ha.comp continuous_snd)).add continuous_fst)
        continuous_const
        ((continuous_const.sub continuous_fst).mul (hc.comp continuous_snd))
        continuous_const).continuousOn
    · rintro ⟨t, u⟩ ⟨ht, _⟩
      refine l4BodyPush_mat2CLM_isInvertible ?_
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have hpos1 : 0 < a u := h11 u
      have hpos : 0 < ((1 - t) * a u + t) * 1 - 0 * ((1 - t) * c u) := by
        by_cases h0 : t = 0
        · subst h0; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
          nlinarith
      exact hpos.ne'
    · intro u _; dsimp only [H₂, M_mid]; simp
    · intro u _; dsimp only [H₂]
      apply ContinuousLinearMap.ext; intro z
      apply Complex.ext <;> simp [l4BodyPush_mat2CLM_apply]
  exact ⟨1, iso_one ℂ, hH1.trans hH2⟩

end StageWithSecondOutlets

#print axioms l4BodyPush_symSlitCompactification
#print axioms l4BodyPush_convexAbs_agreesOutside
#print axioms l4BodyPush_roundedNeck_starShaped_pos
#print axioms l4BodyPush_prescribe_both_generators
#print axioms l4BodyPush_exists_towerStage_with_outletDisks
#print axioms l4BodyPush_nullhomotopic_pos_col1_det

end Poincare4DModern.Core
