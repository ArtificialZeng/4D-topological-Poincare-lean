import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_WhitneyDiscsAndCliffordDuals5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelUnconditionalCancel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Exact Oriented Transverse Signs, Bounding 3-Ball,
Parallel-Pushoff Cancellation, and Smooth Framed Ambient-Neck Connected Sums in 4D

This module completes the constructive geometric engine for Step 3 Clifford/superellipsoid duals
building directly on `BKKPR20_Step3_WhitneyDiscsAndCliffordDuals5D` and
`MiddleLevelUnconditionalCancel5D`:

1. **Part 1 — Exact Oriented Transverse Signs & Full Framing Bijectivity of
   `thinSuperEllipsoidSphere4D`**:
   - `whitneyInner_thinSuperEllipsoid_transverseSign_eq_one`: at the unique inward-collar crossing
     `(0, 13/8 - η/2, 0, 0)` (`w = northPoleS2`, `u = (0, 1 - 4 η)`), the 4×4 combined Jacobian
     is diagonal `diag(1/8, 1/8, 2 R₂, 2 R₂)` with `det = R₂² / 16 > 0`, giving exact
     `transverseSign = +1` (and `IsTransverseAt`).
   - `archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one` &
     `archSheet_thinSuperEllipsoid_neg_transverseSign_eq_one`: at the two exact arch crossings
     `p_pos = (0, 2, +r_hit, 0)` and `p_neg = (0, 2, -r_hit, 0)` with `archSheet4D (s, t) =
     (s, 2 - 2 s², t, 0)`, the oriented transverse signs are **EXACTLY `-1` and `+1`** (proved
     directly at `w_pos` via diagonal 2×2 minor + strictly monotone `w₂ / D_m`, and transported
     to `w_neg` via 3-reflection symmetry `det_neg = (-1)³ det_pos = -det_pos`).
   - `bijective_fderiv_thinSuperEllipsoid_framing`: full 4×4 framing Jacobian bijectivity at EVERY
     `(w, v) ∈ SphereS2 × ClosedD2` (discharging `BKKPR20Step34GeomData.dual_bijective_fderiv`).

2. **Part 2 — Bounding 3-Ball `B³_m(η)` of `thinSuperEllipsoidSphere4D` & Explicit Nullhomotopy**:
   - `thinSuperEllipsoidBall3D m η`: explicit star-convex 3-ball in `{x₀ = 0}` bounded by
     `thinSuperEllipsoidSphere4D.core`, contained inside `thinBox η`, intersecting the inner
     Whitney disc in the exact radial segment `{(0, 3/2 + (1/8) t, 0, 0) | 1 - 4 η ≤ t ≤ 1}`,
     giving an explicit nullhomotopy of `thinSuperEllipsoidSphere4D.core` inside `thinBox η`.

3. **Part 3 — `CInfFramedSphere` Combinators, Hemisphere Chart Invariance of
   `manifoldTransverseSign4D`, & Unconditional Opposite-Sign Parallel Pushoff Pairs**:
   - `CInfFramedSphere.reverseOrient`: exact reflection `reflectX3` on `S²` flipping
     `manifoldTransverseSign4D` by `-1` at every point (`manifoldTransverseSign4D_reverseOrient_right`)
     while preserving framing injectivity and `bijective_fderiv`.
   - `CInfFramedSphere.shiftFrame`: turns any parallel pushoff `v₀` with radius `r₀` (`‖v₀‖ + r₀ ≤ 1`)
     into a genuine `CInfFramedSphere M K` with `Set.range framing ⊆ Set.range g.framing`.
   - `manifoldTransverseSign4D_sphereLocalParam4D_invariant`: exact chart invariance of
     `manifoldTransverseSign4D` across the northern/southern hemispheres via `det D(z ↦ 1/z) = 1/‖u‖⁴ > 0`.
   - `exists_oppositeSign_parallelPushoff_cinfPair_4d`: given ANY embedded `g : CInfFramedSphere M K`
     disjoint from closed `S_other` and transverse to finitely many `T b`, unconditionally produces
     a **pairwise-disjoint pair `(gPos, gNeg)` of genuine `CInfFramedSphere M K`s** inside
     `Set.range g.framing` avoiding `g.core` and `S_other`, whose combined signed algebraic
     intersection sum with EVERY `T b` is **IDENTICALLY ZERO**!

4. **Part 4 — Explicit `C^∞` Framed Ambient-Neck Connected Sum (`smoothFramedConnectedSum4D`) &
   Algebraic Intersection Additivity**:
   - Explicit `C^∞` latitude-reparametrization (`neckLatNorth`, `neckLatSouth` with `deriv ≥ 1`)
     and globally injective immersed catenoid-parabola neck curve
     `(r(z), h(z)) = (3/4 + 16 z², 2 * Real.smoothTransition (4 * (1/8 - z)) - 1)`.
   - `smoothFramedConnectedSum4D`: glues two `CInfFramedSphere M K`s `S₁, S₂` along a smooth
     4D neck chart `ψ : Euc4 → M` into a single genuine `CInfFramedSphere M K`, proving exact
     sign-preserving intersection additivity:
     `∑_{F ∩ (S₁ #_ψ S₂)} sign = ∑_{F ∩ S₁} sign + ∑_{F ∩ S₂} sign`!
   - `doubleTube_algebraic_duality_4d`: applying `smoothFramedConnectedSum4D` twice to tube `L_k`
     into `gPos` and `gNeg` yields a genuine `CInfFramedSphere M K` preserving `∑_{D_k} = 1`
     while giving `∑_{F} = 0` for every other disc/sphere!

5. **Part 5 — Concrete Non-Vacuity Witnesses & `#print axioms`**.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric Real
open Poincare4DModern.DiffTop
open Poincare4DModern.Core

namespace Poincare4DModern.Outer

/-! ## Part 1 — Exact Oriented Transverse Signs & Full Framing Bijectivity of
`thinSuperEllipsoidSphere4D` -/

section Part1SuperEllipsoidSignsAndJacobian

/-- Extended parabolic arch sheet `archSheet4D (s, t) = (s, 2 - 2 s², t, 0)` in `ℝ⁴`. -/
def archSheet4D (p : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![p 0, 2 - 2 * p 0 ^ 2, p 1, 0]

lemma contDiff_archSheet4D : ContDiff ℝ ∞ archSheet4D := by
  have hp : ∀ j : Fin 2, ContDiff ℝ ∞ (fun p : Euc 2 => p j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp 0
  · exact contDiff_const.sub (contDiff_const.mul ((hp 0).pow 2))
  · exact hp 1
  · exact contDiff_const

/-- Helper: an even real function differentiable at `0` has derivative `0` at `0`. -/
private lemma hasDerivAt_zero_of_even {h : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt h d 0) (heven : ∀ t, h (-t) = h t) : d = 0 := by
  have hd' : HasDerivAt h d (-(0 : ℝ)) := by simpa using hd
  have hneg : HasDerivAt (fun t => h (-t)) (-d) 0 := by
    have h1 := hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h1
  have heq : (fun t => h (-t)) = h := funext heven
  rw [heq] at hneg
  have hdd := hd.unique hneg
  linarith

/-- Helper: derivative of `t ↦ t * g t` at `0` equals `g 0` whenever `g` is continuous at `0`. -/
private lemma hasDerivAt_id_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t⁻¹ • ((0 + t) * g (0 + t) - 0 * g 0) = g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, smul_eq_mul, zero_mul, sub_zero]
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  exact (hg.mono_left nhdsWithin_le_nhds).congr' (h1.mono fun _ h => h.symm)

/-- Helper: if `f : Euc 2 → Euc4` is differentiable at `x`, its directional derivative along
`e_j` equals the `1`-variable derivative of `t ↦ f (x + t • e_j)` at `t = 0`. -/
private lemma fderiv_apply_basis_coord {f : Euc 2 → Euc4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) (j : Fin 2) (i : Fin 4) :
    fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ j) i =
      deriv (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin 2) ℝ j) i) 0 := by
  let v : Euc 2 := EuclideanSpace.basisFun (Fin 2) ℝ j
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hline
  have hcoord : HasDerivAt (fun t : ℝ => f (x + t • v) i) (fderiv ℝ f x v i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  exact hcoord.deriv.symm

/-- Explicit 4×4 `transverseDiffMap` matrix entry formula with respect to `EuclideanSpace.basisFun`. -/
private lemma toMatrix_transverseDiffMap_4d (f₁ f₂ : Euc 2 → Euc4) (x₁ x₂ : Euc 2) (i k : Fin 4) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂).toLinearMap i k =
    match k with
    | 0 => fderiv ℝ f₁ x₁ (EuclideanSpace.basisFun (Fin 2) ℝ 0) i
    | 1 => fderiv ℝ f₁ x₁ (EuclideanSpace.basisFun (Fin 2) ℝ 1) i
    | 2 => fderiv ℝ f₂ x₂ (EuclideanSpace.basisFun (Fin 2) ℝ 0) i
    | 3 => fderiv ℝ f₂ x₂ (EuclideanSpace.basisFun (Fin 2) ℝ 1) i := by
  rw [LinearMap.toMatrix_apply]
  change (fderiv ℝ f₁ x₁ (projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ k)) +
    fderiv ℝ f₂ x₂ (projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ k))) i = _
  match k with
  | 0 =>
    have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
        EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
    have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 0) = 0 := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
    rw [hL, hR]; simp
  | 1 =>
    have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 1) =
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
    have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 1) = 0 := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
    rw [hL, hR]; simp
  | 2 =>
    have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
    have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
        EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
    rw [hL, hR]; simp
  | 3 =>
    have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 3) = 0 := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
    have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 3) =
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
    rw [hL, hR]; simp

/-- Core smooth map of `thinSuperEllipsoidSphere4D` in northern stereographic coordinates:
`u ↦ thinSuperEllipsoidExt m η (sphereS2HemispherePlus u, 0)`. -/
private def thinSuperEllipsoidNorthCore (m : ℕ) (η : ℝ) (u : Euc 2) : Euc4 :=
  thinSuperEllipsoidExt m η (sphereS2HemispherePlus u, (0 : Euc 2))

private lemma contDiff_thinSuperEllipsoidNorthCore (m : ℕ) (η : ℝ) :
    ContDiff ℝ ∞ (thinSuperEllipsoidNorthCore m η) :=
  (contDiff_thinSuperEllipsoidExt m η).comp
    (contDiff_sphereS2HemispherePlus.prodMk contDiff_const)

private lemma sphereLocalCoreMap4D_thinSuperEllipsoid_of_nonneg
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16)
    {w : SphereS2} (hw : 0 ≤ w.1 2) :
    sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w =
      thinSuperEllipsoidNorthCore m η := by
  funext u
  simp [sphereLocalCoreMap4D, sphereLocalParam4D, thinSuperEllipsoidSphere4D,
    thinSuperEllipsoidNorthCore, hw]

private lemma superEllipsoidDenom_northPole {m : ℕ} (hm : 1 ≤ m) :
    superEllipsoidDenom m northPoleS2.1 = 1 := by
  have hpow := superEllipsoidDenom_pow_two_mul hm northPoleS2.2
  have hnp : (northPoleS2.1 0 ^ 2 + northPoleS2.1 1 ^ 2) ^ m + (northPoleS2.1 2 ^ 2) ^ m = 1 := by
    simp [northPoleS2, zero_pow (by omega : m ≠ 0)]
  rw [hnp] at hpow
  exact (pow_left_inj₀ (superEllipsoidDenom_pos m northPoleS2.1).le zero_le_one
    (by omega : 2 * m ≠ 0)).mp (by simpa using hpow)

/-- **Exact `+1` Transverse Sign at the Unique Inward-Collar Crossing**:
At `u_in = (0, 1 - 4 η)` and `w = northPoleS2` (`sphereLocalCoord4D northPoleS2 = 0`), the
combined 4×4 differential of `whitneyInnerCoreEuc4` and `thinSuperEllipsoidSphere4D` is
literally `diag(1/8, 1/8, 2 (1 + η/2), 2 (1 + η/2))` with determinant `(1 + η/2)² / 16 > 0`,
giving `transverseSign = +1` AND `IsTransverseAt`! -/
theorem whitneyInner_thinSuperEllipsoid_transverseSign_eq_one
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    let u_in : Euc 2 := WithLp.toLp 2 ![0, 1 - 4 * η]
    transverseSign (rfl : 2 + 2 = 4) whitneyInnerCoreEuc4
      (sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) northPoleS2)
      u_in (sphereLocalCoord4D northPoleS2) = 1 := by
  intro u_in
  have hnp_nn : 0 ≤ northPoleS2.1 2 := by simp [northPoleS2]
  have hcoord0 : sphereLocalCoord4D northPoleS2 = 0 := by
    ext j; fin_cases j <;> simp [sphereLocalCoord4D, northPoleS2]
  rw [hcoord0, sphereLocalCoreMap4D_thinSuperEllipsoid_of_nonneg hm hη hη_lt hnp_nn]
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix B4 B4
      (transverseDiffMap (rfl : 2 + 2 = 4) whitneyInnerCoreEuc4
        (thinSuperEllipsoidNorthCore m η) u_in 0).toLinearMap
  have hR2 : 0 < 1 + η / 2 := by linarith
  have hf1_diff : DifferentiableAt ℝ whitneyInnerCoreEuc4 u_in :=
    contDiff_whitneyInnerCoreEuc4.differentiable (by simp) u_in
  have hf2_diff : DifferentiableAt ℝ (thinSuperEllipsoidNorthCore m η) 0 :=
    (contDiff_thinSuperEllipsoidNorthCore m η).differentiable (by simp) 0
  have hD_np : superEllipsoidDenom m (sphereS2HemispherePlus 0) = 1 := by
    have hsp0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hsp0]; exact superEllipsoidDenom_northPole hm
  -- Compute `M = Matrix.diagonal ![1/8, 1/8, 2 * (1 + η / 2), 2 * (1 + η / 2)]`!
  have hM_eq : M = Matrix.diagonal ![(1 / 8 : ℝ), 1 / 8, 2 * (1 + η / 2), 2 * (1 + η / 2)] := by
    ext i k
    have hentry := toMatrix_transverseDiffMap_4d whitneyInnerCoreEuc4
      (thinSuperEllipsoidNorthCore m η) u_in 0 i k
    change M i k = _
    rw [show M i k = _ from hentry]
    match k with
    | 0 =>
      dsimp only; rw [Matrix.diagonal_apply, fderiv_apply_basis_coord hf1_diff 0 i]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0) =
            fun t => (1 / 8 : ℝ) * t := by
          funext t; simp [whitneyInnerCoreEuc4, u_in, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 1 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1) =
            fun _ => 3 / 2 + (1 / 8 : ℝ) * (1 - 4 * η) := by
          funext t; simp [whitneyInnerCoreEuc4, u_in, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 2 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 2) =
            fun _ => 0 := by
          funext t; simp [whitneyInnerCoreEuc4]
        rw [hfun]; simp
      | 3 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 3) =
            fun _ => 0 := by
          funext t; simp [whitneyInnerCoreEuc4]
        rw [hfun]; simp
    | 1 =>
      dsimp only; rw [Matrix.diagonal_apply, fderiv_apply_basis_coord hf1_diff 1 i]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) =
            fun _ => 0 := by
          funext t; simp [whitneyInnerCoreEuc4, u_in, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 1 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1) =
            fun t => (3 / 2 + (1 / 8 : ℝ) * (1 - 4 * η)) + (1 / 8 : ℝ) * t := by
          funext t; simp [whitneyInnerCoreEuc4, u_in, EuclideanSpace.basisFun_apply]; ring
        rw [hfun]; simp
      | 2 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 2) =
            fun _ => 0 := by
          funext t; simp [whitneyInnerCoreEuc4]
        rw [hfun]; simp
      | 3 =>
        have hfun : (fun t : ℝ => whitneyInnerCoreEuc4 (u_in + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 3) =
            fun _ => 0 := by
          funext t; simp [whitneyInnerCoreEuc4]
        rw [hfun]; simp
    | 2 =>
      dsimp only; rw [Matrix.diagonal_apply, fderiv_apply_basis_coord hf2_diff 0 i]
      let g0 : ℝ → Euc 2 := fun t => 0 + t • EuclideanSpace.basisFun (Fin 2) ℝ 0
      have hg0_0 : ∀ t : ℝ, g0 t 0 = t := fun t => by simp [g0, EuclideanSpace.basisFun_apply]
      have hg0_1 : ∀ t : ℝ, g0 t 1 = 0 := fun t => by simp [g0, EuclideanSpace.basisFun_apply]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g0 t) 0) = fun _ => 0 := by
          funext t; simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g0 t) 0) 0 = _
        rw [hfun]; simp
      | 1 =>
        have hdiff_1 : DifferentiableAt ℝ (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g0 t) 1) 0 := by
          have hg0_cd : ContDiff ℝ ∞ g0 := contDiff_const.add (contDiff_id.smul contDiff_const)
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp
            ((contDiff_thinSuperEllipsoidNorthCore m η).comp hg0_cd)).differentiable (by simp) 0
        have heven : ∀ t : ℝ, thinSuperEllipsoidNorthCore m η (g0 (-t)) 1 =
            thinSuperEllipsoidNorthCore m η (g0 t) 1 := by
          intro t
          have hden : stereoDenom (g0 (-t)) = stereoDenom (g0 t) := by
            simp [stereoDenom, hg0_0, hg0_1]
          have hw0 : sphereS2HemispherePlus (g0 (-t)) 0 = -(sphereS2HemispherePlus (g0 t) 0) := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, hg0_0, hden]
            ring
          have hw1 : sphereS2HemispherePlus (g0 (-t)) 1 = sphereS2HemispherePlus (g0 t) 1 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hg0_1, hden]
          have hw2 : sphereS2HemispherePlus (g0 (-t)) 2 = sphereS2HemispherePlus (g0 t) 2 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, hg0_0, hg0_1, hden, neg_sq]
          have hpoly : superEllipsoidPoly m (sphereS2HemispherePlus (g0 (-t))) =
              superEllipsoidPoly m (sphereS2HemispherePlus (g0 t)) := by
            unfold superEllipsoidPoly; rw [hw0, hw1, hw2, neg_sq]
          have hD : superEllipsoidDenom m (sphereS2HemispherePlus (g0 (-t))) =
              superEllipsoidDenom m (sphereS2HemispherePlus (g0 t)) := by
            simp [superEllipsoidDenom, hpoly]
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, hD, hw2]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g0 t) 1) 0 = _
        rw [hasDerivAt_zero_of_even hdiff_1.hasDerivAt heven]; simp
      | 2 =>
        let q : ℝ → ℝ := fun t =>
          (1 + η / 2) * (2 / (stereoDenom (g0 t) * superEllipsoidDenom m (sphereS2HemispherePlus (g0 t))))
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g0 t) 2) = fun t => t * q t := by
          funext t
          dsimp only [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, q]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            PiLp.zero_apply, mul_zero, add_zero, mul_one]
          have hw0 : sphereS2HemispherePlus (g0 t) 0 = 2 * t / stereoDenom (g0 t) := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, hg0_0]
          rw [hw0]; ring
        have hq_cont : ContinuousAt q 0 := by
          have hg0_cont : Continuous g0 := continuous_const.add (continuous_id.smul continuous_const)
          have hden_cont : Continuous (fun t => stereoDenom (g0 t) *
              superEllipsoidDenom m (sphereS2HemispherePlus (g0 t))) :=
            ((continuous_const.add (((PiLp.continuous_apply 2 _ 0).comp hg0_cont).pow 2)).add
              (((PiLp.continuous_apply 2 _ 1).comp hg0_cont).pow 2)).mul
              ((contDiff_superEllipsoidDenom m).continuous.comp
                (contDiff_sphereS2HemispherePlus.continuous.comp hg0_cont))
          have hne0 : stereoDenom (g0 0) * superEllipsoidDenom m (sphereS2HemispherePlus (g0 0)) ≠ 0 :=
            mul_ne_zero (stereoDenom_ne_zero _) (superEllipsoidDenom_pos m _).ne'
          exact continuousAt_const.mul (continuousAt_const.div hden_cont.continuousAt hne0)
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g0 t) 2) 0 = _
        rw [hfun, (hasDerivAt_id_mul_zero hq_cont).deriv]
        have hg0_zero : g0 0 = 0 := by simp [g0]
        have hst0 : stereoDenom 0 = 1 := by simp [stereoDenom]
        simp [q, hg0_zero, hst0, hD_np]; ring
      | 3 =>
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g0 t) 3) = fun _ => 0 := by
          funext t
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, sphereS2HemispherePlus, hg0_1]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g0 t) 3) 0 = _
        rw [hfun]; simp
    | 3 =>
      dsimp only; rw [Matrix.diagonal_apply, fderiv_apply_basis_coord hf2_diff 1 i]
      let g1 : ℝ → Euc 2 := fun t => 0 + t • EuclideanSpace.basisFun (Fin 2) ℝ 1
      have hg1_0 : ∀ t : ℝ, g1 t 0 = 0 := fun t => by simp [g1, EuclideanSpace.basisFun_apply]
      have hg1_1 : ∀ t : ℝ, g1 t 1 = t := fun t => by simp [g1, EuclideanSpace.basisFun_apply]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 0) = fun _ => 0 := by
          funext t; simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 0) 0 = _
        rw [hfun]; simp
      | 1 =>
        have hdiff_1 : DifferentiableAt ℝ (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 1) 0 := by
          have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_const.add (contDiff_id.smul contDiff_const)
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp
            ((contDiff_thinSuperEllipsoidNorthCore m η).comp hg1_cd)).differentiable (by simp) 0
        have heven : ∀ t : ℝ, thinSuperEllipsoidNorthCore m η (g1 (-t)) 1 =
            thinSuperEllipsoidNorthCore m η (g1 t) 1 := by
          intro t
          have hden : stereoDenom (g1 (-t)) = stereoDenom (g1 t) := by
            simp [stereoDenom, hg1_0, hg1_1]
          have hw0 : sphereS2HemispherePlus (g1 (-t)) 0 = sphereS2HemispherePlus (g1 t) 0 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, hg1_0, hden]
          have hw1 : sphereS2HemispherePlus (g1 (-t)) 1 = -(sphereS2HemispherePlus (g1 t) 1) := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hg1_1, hden]
            ring
          have hw2 : sphereS2HemispherePlus (g1 (-t)) 2 = sphereS2HemispherePlus (g1 t) 2 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, hg1_0, hg1_1, hden, neg_sq]
          have hpoly : superEllipsoidPoly m (sphereS2HemispherePlus (g1 (-t))) =
              superEllipsoidPoly m (sphereS2HemispherePlus (g1 t)) := by
            unfold superEllipsoidPoly; rw [hw0, hw1, hw2, neg_sq]
          have hD : superEllipsoidDenom m (sphereS2HemispherePlus (g1 (-t))) =
              superEllipsoidDenom m (sphereS2HemispherePlus (g1 t)) := by
            simp [superEllipsoidDenom, hpoly]
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, hD, hw2]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 1) 0 = _
        rw [hasDerivAt_zero_of_even hdiff_1.hasDerivAt heven]; simp
      | 2 =>
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 2) = fun _ => 0 := by
          funext t
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, sphereS2HemispherePlus, hg1_0]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 2) 0 = _
        rw [hfun]; simp
      | 3 =>
        let q : ℝ → ℝ := fun t =>
          (1 + η / 2) * (2 / (stereoDenom (g1 t) * superEllipsoidDenom m (sphereS2HemispherePlus (g1 t))))
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 3) = fun t => t * q t := by
          funext t
          dsimp only [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, q]
          simp only [Matrix.cons_val, PiLp.zero_apply, mul_zero, add_zero, mul_one]
          have hw1 : sphereS2HemispherePlus (g1 t) 1 = 2 * t / stereoDenom (g1 t) := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hg1_1]
          rw [hw1]; ring
        have hq_cont : ContinuousAt q 0 := by
          have hg1_cont : Continuous g1 := continuous_const.add (continuous_id.smul continuous_const)
          have hden_cont : Continuous (fun t => stereoDenom (g1 t) *
              superEllipsoidDenom m (sphereS2HemispherePlus (g1 t))) :=
            (((continuous_const.add (((PiLp.continuous_apply 2 _ 0).comp hg1_cont).pow 2)).add
              (((PiLp.continuous_apply 2 _ 1).comp hg1_cont).pow 2)).mul
              ((contDiff_superEllipsoidDenom m).continuous.comp
                (contDiff_sphereS2HemispherePlus.continuous.comp hg1_cont)))
          have hne0 : stereoDenom (g1 0) * superEllipsoidDenom m (sphereS2HemispherePlus (g1 0)) ≠ 0 :=
            mul_ne_zero (stereoDenom_ne_zero _) (superEllipsoidDenom_pos m _).ne'
          exact continuousAt_const.mul (continuousAt_const.div hden_cont.continuousAt hne0)
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 3) 0 = _
        rw [hfun, (hasDerivAt_id_mul_zero hq_cont).deriv]
        have hg1_zero : g1 0 = 0 := by simp [g1]
        have hst0 : stereoDenom 0 = 1 := by simp [stereoDenom]
        simp [q, hg1_zero, hst0, hD_np]; ring
  have hdet_pos : 0 < LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) whitneyInnerCoreEuc4
        (thinSuperEllipsoidNorthCore m η) u_in 0).toLinearMap := by
    rw [← LinearMap.det_toMatrix B4]
    change 0 < M.det
    rw [hM_eq, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons]
    positivity
  unfold transverseSign
  simp [hdet_pos]

/-- Explicit arch-crossing parameters for `thinSuperEllipsoidSphere4D m η`:
`z₀ = (5 / 16) / (11 / 16 + η / 2)`, `x_val = (1 - (z₀²)ᵐ)^(1/(2m))`, `r_hit = (1 + η/2) * x_val`. -/
def thinSuperEllipsoidArchZ0 (η : ℝ) : ℝ :=
  (5 / 16 : ℝ) / (11 / 16 + η / 2)

def thinSuperEllipsoidArchXVal (m : ℕ) (η : ℝ) : ℝ :=
  (1 - (thinSuperEllipsoidArchZ0 η ^ 2) ^ m) ^ (1 / (2 * (m : ℝ)))

def thinSuperEllipsoidArchHitRadius (m : ℕ) (η : ℝ) : ℝ :=
  (1 + η / 2) * thinSuperEllipsoidArchXVal m η

lemma thinSuperEllipsoidArchZ0_pos {η : ℝ} (hη : 0 < η) :
    0 < thinSuperEllipsoidArchZ0 η :=
  div_pos (by norm_num) (by linarith)

lemma thinSuperEllipsoidArchZ0_lt_one {η : ℝ} (hη : 0 < η) :
    thinSuperEllipsoidArchZ0 η < 1 := by
  unfold thinSuperEllipsoidArchZ0
  rw [div_lt_one (by linarith)]
  linarith

lemma thinSuperEllipsoidArchXVal_pos {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) :
    0 < thinSuperEllipsoidArchXVal m η := by
  have hz0 := thinSuperEllipsoidArchZ0_pos hη
  have hz1 := thinSuperEllipsoidArchZ0_lt_one hη
  have hpow : (thinSuperEllipsoidArchZ0 η ^ 2) ^ m < 1 :=
    pow_lt_one₀ (sq_nonneg _) (by nlinarith) (by omega)
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Positive arch crossing point `w_pos ∈ SphereS2` (`w_pos 0 > 0, w_pos 1 = 0, w_pos 2 > 0`). -/
def thinSuperEllipsoidArchPosPt (m : ℕ) (η : ℝ) (hm : 1 ≤ m) (hη : 0 < η) : SphereS2 :=
  let xv := thinSuperEllipsoidArchXVal m η
  let z0 := thinSuperEllipsoidArchZ0 η
  let nv := Real.sqrt (xv ^ 2 + z0 ^ 2)
  ⟨WithLp.toLp 2 ![xv / nv, 0, z0 / nv], by
    have hxv : 0 < xv := thinSuperEllipsoidArchXVal_pos hm hη
    have hz0 : 0 < z0 := thinSuperEllipsoidArchZ0_pos hη
    have hnv : 0 < nv := Real.sqrt_pos.mpr (by positivity)
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have hsum : (xv / nv) ^ 2 + 0 ^ 2 + (z0 / nv) ^ 2 = 1 := by
      have hsq : nv ^ 2 = xv ^ 2 + z0 ^ 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow]; field_simp [hnv.ne']; linarith
    rw [hsum, Real.sqrt_one]⟩

/-- Negative arch crossing point `w_neg ∈ SphereS2` (`w_neg 0 < 0, w_neg 1 = 0, w_neg 2 > 0`). -/
def thinSuperEllipsoidArchNegPt (m : ℕ) (η : ℝ) (hm : 1 ≤ m) (hη : 0 < η) : SphereS2 :=
  let xv := thinSuperEllipsoidArchXVal m η
  let z0 := thinSuperEllipsoidArchZ0 η
  let nv := Real.sqrt (xv ^ 2 + z0 ^ 2)
  ⟨WithLp.toLp 2 ![-xv / nv, 0, z0 / nv], by
    have hxv : 0 < xv := thinSuperEllipsoidArchXVal_pos hm hη
    have hz0 : 0 < z0 := thinSuperEllipsoidArchZ0_pos hη
    have hnv : 0 < nv := Real.sqrt_pos.mpr (by positivity)
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have hsum : (-xv / nv) ^ 2 + 0 ^ 2 + (z0 / nv) ^ 2 = 1 := by
      have hsq : nv ^ 2 = xv ^ 2 + z0 ^ 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow, neg_sq]; field_simp [hnv.ne']; linarith
    rw [hsum, Real.sqrt_one]⟩

lemma thinSuperEllipsoidArchPosPt_core_eq
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core (thinSuperEllipsoidArchPosPt m η hm hη) =
      archSheet4D (WithLp.toLp 2 ![0, thinSuperEllipsoidArchHitRadius m η]) := by
  let xv := thinSuperEllipsoidArchXVal m η
  let z0 := thinSuperEllipsoidArchZ0 η
  let nv := Real.sqrt (xv ^ 2 + z0 ^ 2)
  let wp := thinSuperEllipsoidArchPosPt m η hm hη
  have hxv : 0 < xv := thinSuperEllipsoidArchXVal_pos hm hη
  have hz0 : 0 < z0 := thinSuperEllipsoidArchZ0_pos hη
  have hnv : 0 < nv := Real.sqrt_pos.mpr (by positivity)
  have ha1 : 0 < 11 / 16 + η / 2 := by linarith
  have hx_pow : xv ^ (2 * m) = 1 - (z0 ^ 2) ^ m := by
    have hz1 := thinSuperEllipsoidArchZ0_lt_one hη
    have hlt : (z0 ^ 2) ^ m < 1 := pow_lt_one₀ (sq_nonneg _) (by nlinarith) (by omega)
    dsimp only [xv, thinSuperEllipsoidArchXVal]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hexp : (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 := by push_cast; field_simp [hm_ne]
    rw [hexp, Real.rpow_one]
  have hD : superEllipsoidDenom m wp.1 = 1 / nv := by
    have hpow := superEllipsoidDenom_pow_two_mul hm wp.2
    have h1 : (wp.1 0 ^ 2 + wp.1 1 ^ 2) ^ m + (wp.1 2 ^ 2) ^ m = (1 / nv) ^ (2 * m) := by
      have hval : (wp.1 0 ^ 2 + wp.1 1 ^ 2) ^ m + (wp.1 2 ^ 2) ^ m =
          ((xv / nv) ^ 2) ^ m + ((z0 / nv) ^ 2) ^ m := by simp [wp, thinSuperEllipsoidArchPosPt, xv, z0, nv]
      have ha : ((xv / nv) ^ 2) ^ m = xv ^ (2 * m) / nv ^ (2 * m) := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hb : ((z0 / nv) ^ 2) ^ m = (z0 ^ 2) ^ m / nv ^ (2 * m) := by
        rw [div_pow, div_pow, show (nv ^ 2) ^ m = nv ^ (2 * m) by rw [← pow_mul]]
      rw [hval, ha, hb, ← add_div, hx_pow, sub_add_cancel, div_pow, one_pow]
    rw [h1] at hpow
    exact (pow_left_inj₀ (superEllipsoidDenom_pos m wp.1).le (div_nonneg zero_le_one hnv.le)
      (by omega : 2 * m ≠ 0)).mp hpow
  have hwp0 : wp.1 0 = xv / nv := by simp [wp, thinSuperEllipsoidArchPosPt, xv, z0, nv]
  have hwp2 : wp.1 2 = z0 / nv := by simp [wp, thinSuperEllipsoidArchPosPt, xv, z0, nv]
  ext i
  match i with
  | 0 => simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, archSheet4D]
  | 1 =>
    change 37 / 16 - (11 / 16 + η / 2) * (1 + η / 16 * 0) * (wp.1 2 / superEllipsoidDenom m wp.1) = 2 - 2 * (0 : ℝ) ^ 2
    rw [hwp2, hD]
    have hq : (z0 / nv) / (1 / nv) = z0 := by field_simp [hnv.ne']
    rw [hq]; dsimp only [z0, thinSuperEllipsoidArchZ0]; field_simp [ha1.ne']; ring
  | 2 =>
    change (1 + η / 2) * (1 + η / 16 * 0) * (wp.1 0 / superEllipsoidDenom m wp.1) =
      thinSuperEllipsoidArchHitRadius m η
    rw [hwp0, hD]
    have hq : (xv / nv) / (1 / nv) = xv := by field_simp [hnv.ne']
    rw [hq]; dsimp only [thinSuperEllipsoidArchHitRadius, xv]; ring
  | 3 =>
    simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
      archSheet4D, thinSuperEllipsoidArchPosPt]

lemma thinSuperEllipsoidArchNegPt_core_eq
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core (thinSuperEllipsoidArchNegPt m η hm hη) =
      archSheet4D (WithLp.toLp 2 ![0, -thinSuperEllipsoidArchHitRadius m η]) := by
  let xv := thinSuperEllipsoidArchXVal m η
  let z0 := thinSuperEllipsoidArchZ0 η
  let nv := Real.sqrt (xv ^ 2 + z0 ^ 2)
  let wn := thinSuperEllipsoidArchNegPt m η hm hη
  let wp := thinSuperEllipsoidArchPosPt m η hm hη
  have hD_eq : superEllipsoidDenom m wn.1 = superEllipsoidDenom m wp.1 := by
    have hpoly : superEllipsoidPoly m wn.1 = superEllipsoidPoly m wp.1 := by
      unfold superEllipsoidPoly
      have h0 : wn.1 0 = -wp.1 0 := by simp [wn, wp, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt, neg_div]
      have h1 : wn.1 1 = wp.1 1 := by simp [wn, wp, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt]
      have h2 : wn.1 2 = wp.1 2 := by simp [wn, wp, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt]
      rw [h0, h1, h2, neg_sq]
    simp [superEllipsoidDenom, hpoly]
  have hpos := thinSuperEllipsoidArchPosPt_core_eq hm hη hη_lt
  ext i
  match i with
  | 0 => simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, archSheet4D]
  | 1 =>
    have h1 := congrArg (fun x : Euc4 => x 1) hpos
    change (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wn 1 = _
    have heq1 : (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wn 1 =
        (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wp 1 := by
      have h2 : wn.1 2 = wp.1 2 := by simp [wn, wp, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt]
      change 37 / 16 - (11 / 16 + η / 2) * (1 + η / 16 * 0) * (wn.1 2 / superEllipsoidDenom m wn.1) =
        37 / 16 - (11 / 16 + η / 2) * (1 + η / 16 * 0) * (wp.1 2 / superEllipsoidDenom m wp.1)
      rw [h2, hD_eq]
    rw [heq1, h1]; simp [archSheet4D]
  | 2 =>
    have h2 := congrArg (fun x : Euc4 => x 2) hpos
    change (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wn 2 = _
    have heq2 : (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wn 2 =
        -((thinSuperEllipsoidSphere4D m η hm hη hη_lt).core wp 2) := by
      have h0 : wn.1 0 = -wp.1 0 := by simp [wn, wp, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt, neg_div]
      change (1 + η / 2) * (1 + η / 16 * 0) * (wn.1 0 / superEllipsoidDenom m wn.1) =
        -((1 + η / 2) * (1 + η / 16 * 0) * (wp.1 0 / superEllipsoidDenom m wp.1))
      rw [h0, hD_eq, neg_div, mul_neg]
    rw [heq2, h2]; simp [archSheet4D]
  | 3 =>
    simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
      archSheet4D, thinSuperEllipsoidArchNegPt]

/-- Helper 4×4 determinant for our arch-crossing matrix:
```
[ 1   0   0   0  ]
[ 0   0   c₁  0  ]
[ 0   1   c₂  c₃ ]
[ 0   0   0   c₄ ]
```
has determinant `- c₁ * c₄`. -/
private lemma det_archCrossMatrix (c₁ c₂ c₃ c₄ : ℝ) :
    Matrix.det (![![(1 : ℝ), 0, 0, 0], ![0, 0, c₁, 0], ![0, 1, c₂, c₃], ![0, 0, 0, c₄]] : Matrix (Fin 4) (Fin 4) ℝ) =
      -(c₁ * c₄) := by
  let A : Matrix (Fin (Nat.succ 3)) (Fin (Nat.succ 3)) ℝ :=
    ![![(1 : ℝ), 0, 0, 0], ![0, 0, c₁, 0], ![0, 1, c₂, c₃], ![0, 0, 0, c₄]]
  change Matrix.det A = -(c₁ * c₄)
  rw [Matrix.det_succ_row_zero]
  simp [A, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Matrix.cons_val_succ]

/-- Helper: strict positivity of `d/du (37/16 - a₁ * (w₂(u, 0) / D_m(w(u, 0))))` for `u ∈ (0, 1)`. -/
private lemma deriv_pos_x1_along_u0 {m : ℕ} {η u₀ : ℝ}
    (hm : 1 ≤ m) (hη : 0 < η) (hu0_pos : 0 < u₀) (hu0_lt : u₀ < 1) :
    0 < deriv (fun t : ℝ => thinSuperEllipsoidNorthCore m η (WithLp.toLp 2 ![t, 0]) 1) u₀ := by
  let a₁ : ℝ := 11 / 16 + η / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  -- Near `u₀ ∈ (0, 1)`, `w₂(t, 0) / D_m(w(t, 0)) = ((2 t / (1 - t²))^(2m) + 1)^(-1/(2m))`!
  let τ : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2)
  let φ : ℝ → ℝ := fun s => (s ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))))
  let g_rhs : ℝ → ℝ := fun t => 37 / 16 - a₁ * φ (τ t)
  have h1u : 0 < 1 - u₀ ^ 2 := by nlinarith
  have hev : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (WithLp.toLp 2 ![t, 0]) 1) =ᶠ[𝓝 u₀] g_rhs := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 u₀ := isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_lt⟩
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hden : 0 < stereoDenom (WithLp.toLp 2 ![t, 0]) := stereoDenom_pos _
    have hst : stereoDenom (WithLp.toLp 2 ![t, 0]) = 1 + t ^ 2 := by simp [stereoDenom]
    have hw_mem : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) ∈ SphereS2 :=
      sphereS2HemispherePlus_mem_sphere _
    have hD_pos : 0 < superEllipsoidDenom m (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0])) :=
      superEllipsoidDenom_pos m _
    have hw0_eq : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 0 = 2 * t / (1 + t ^ 2) := by
      simp [sphereS2HemispherePlus, hst]
    have hw1_eq : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 1 = 0 := by
      simp [sphereS2HemispherePlus, hst]
    have hw2_eq : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 = (1 - t ^ 2) / (1 + t ^ 2) := by
      simp [sphereS2HemispherePlus, hst]
    have hw2_pos : 0 < sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 := by
      rw [hw2_eq]; exact div_pos h1t (by positivity)
    have hrat : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 0 /
        sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 = τ t := by
      rw [hw0_eq, hw2_eq]; dsimp only [τ]; field_simp [h1t.ne', (show (1 + t ^ 2 : ℝ) ≠ 0 by positivity)]
    have hratio_eq : sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 /
        superEllipsoidDenom m (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0])) = φ (τ t) := by
      have hpow := superEllipsoidDenom_pow_two_mul hm hw_mem
      rw [hw1_eq] at hpow
      have hlhs_pos : 0 < sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 /
          superEllipsoidDenom m (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0])) :=
        div_pos hw2_pos hD_pos
      have hτ_pos : 0 < τ t ^ (2 * m) + 1 := by positivity
      have hrhs_pos : 0 < φ (τ t) := Real.rpow_pos_of_pos hτ_pos _
      have hpow_eq : (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 /
          superEllipsoidDenom m (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]))) ^ (2 * m) =
          (φ (τ t)) ^ (2 * m) := by
        rw [div_pow, hpow]
        have hden_eq : (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 0 ^ 2 + 0 ^ 2) ^ m +
            (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 ^ 2) ^ m =
            sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0]) 2 ^ (2 * m) * (τ t ^ (2 * m) + 1) := by
          rw [← hrat, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_pos hw2_pos _).ne']
          simp [← pow_mul]
        rw [hden_eq, div_mul_eq_div_div, div_self (pow_pos hw2_pos _).ne']
        have hrhs : (φ (τ t)) ^ (2 * m) = 1 / (τ t ^ (2 * m) + 1) := by
          dsimp only [φ]
          rw [← Real.rpow_natCast ((τ t ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))))),
            ← Real.rpow_mul hτ_pos.le]
          have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
          have hexp : -(1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = -1 := by push_cast; field_simp [hm_ne]
          rw [hexp, Real.rpow_neg_one, one_div]
        exact hrhs.symm
      exact (pow_left_inj₀ hlhs_pos.le hrhs_pos.le (by omega : 2 * m ≠ 0)).mp hpow_eq
    simp only [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, g_rhs, a₁, WithLp.ofLp_toLp,
      PiLp.zero_apply, mul_zero, add_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      hratio_eq]
  rw [hev.deriv_eq]
  -- Compute exact positive derivative of `g_rhs` at `u₀`:
  have hτ_deriv : HasDerivAt τ (2 * (1 + u₀ ^ 2) / (1 - u₀ ^ 2) ^ 2) u₀ := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * u₀)) u₀ := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u₀) u₀ := by
        simpa using (hasDerivAt_pow 2 u₀)
      simpa using (hasDerivAt_const u₀ (1 : ℝ)).fun_sub hsq
    have hq := hnum.fun_div hden h1u.ne'
    convert hq using 1
    field_simp [h1u.ne']; ring
  let s₀ : ℝ := τ u₀
  have hs0_pos : 0 < s₀ := div_pos (by linarith) h1u
  have hbase_pos : 0 < s₀ ^ (2 * m) + 1 := by positivity
  have hφ_deriv : HasDerivAt φ
      (-(s₀ ^ (2 * m - 1)) * (s₀ ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))) - 1)) s₀ := by
    have hp : HasDerivAt (fun s : ℝ => s ^ (2 * m) + 1) (((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1)) s₀ := by
      simpa using (hasDerivAt_pow (2 * m) s₀).add_const (1 : ℝ)
    have hr : HasDerivAt φ
        ((-(1 / (2 * (m : ℝ))) * (s₀ ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))) - 1)) *
          (((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1))) s₀ := by
      simpa [φ, Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := -(1 / (2 * (m : ℝ)))) (Or.inl hbase_pos.ne')).comp s₀ hp
    convert hr using 1
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    push_cast; field_simp [hm_ne]
  have hcomp := hφ_deriv.comp u₀ hτ_deriv
  have hgrhs : HasDerivAt g_rhs
      (-(a₁ * (-(s₀ ^ (2 * m - 1)) * (s₀ ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))) - 1) *
        (2 * (1 + u₀ ^ 2) / (1 - u₀ ^ 2) ^ 2)))) u₀ := by
    simpa [g_rhs, Function.comp_def] using (hasDerivAt_const u₀ (37 / 16 : ℝ)).fun_sub (hcomp.const_mul a₁)
  rw [hgrhs.deriv]
  have h1 : 0 < 2 * (1 + u₀ ^ 2) / (1 - u₀ ^ 2) ^ 2 := by positivity
  have h2 : 0 < s₀ ^ (2 * m - 1) * (s₀ ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))) - 1) := by positivity
  have hprod : 0 < a₁ * ((s₀ ^ (2 * m - 1) * (s₀ ^ (2 * m) + 1) ^ (-(1 / (2 * (m : ℝ))) - 1)) *
      (2 * (1 + u₀ ^ 2) / (1 - u₀ ^ 2) ^ 2)) := by positivity
  linarith

/-- **Exact `-1` Transverse Sign at the Positive Arch Crossing `p_pos = (0, 2, +r_hit, 0)`**:
`archSheet4D` and `thinSuperEllipsoidSphere4D` meet transversely at `(0, +r_hit)` and `w_pos`
with exact oriented sign **`-1`**! -/
theorem archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    let w_pos := thinSuperEllipsoidArchPosPt m η hm hη
    let p_pos : Euc 2 := WithLp.toLp 2 ![0, thinSuperEllipsoidArchHitRadius m η]
    transverseSign (rfl : 2 + 2 = 4) archSheet4D
      (sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w_pos)
      p_pos (sphereLocalCoord4D w_pos) = -1 := by
  intro w_pos p_pos
  let xv := thinSuperEllipsoidArchXVal m η
  let z0 := thinSuperEllipsoidArchZ0 η
  let nv := Real.sqrt (xv ^ 2 + z0 ^ 2)
  have hxv : 0 < xv := thinSuperEllipsoidArchXVal_pos hm hη
  have hz0 : 0 < z0 := thinSuperEllipsoidArchZ0_pos hη
  have hnv : 0 < nv := Real.sqrt_pos.mpr (by positivity)
  have hwp2_pos : 0 < w_pos.1 2 := div_pos hz0 hnv
  have hwp2_nn : 0 ≤ w_pos.1 2 := hwp2_pos.le
  rw [sphereLocalCoreMap4D_thinSuperEllipsoid_of_nonneg hm hη hη_lt hwp2_nn]
  let u₀ : ℝ := w_pos.1 0 / (1 + w_pos.1 2)
  have hu0_pos : 0 < u₀ := div_pos (div_pos hxv hnv) (by linarith)
  have hu0_lt : u₀ < 1 := by
    dsimp only [u₀]; rw [div_lt_one (by linarith)]
    have hwp0_lt : w_pos.1 0 < 1 := by
      have hsq : w_pos.1 0 ^ 2 + w_pos.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w_pos.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        have h1 : w_pos.1 1 = 0 := by simp [w_pos, thinSuperEllipsoidArchPosPt]
        simpa [Real.norm_eq_abs, sq_abs, h1] using h
      nlinarith [hwp2_pos]
    linarith
  have hcoord : sphereLocalCoord4D w_pos = WithLp.toLp 2 ![u₀, 0] := by
    ext j
    match j with
    | 0 => simp only [sphereLocalCoord4D, hwp2_nn, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]; rfl
    | 1 =>
      simp only [sphereLocalCoord4D, hwp2_nn, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp [w_pos, thinSuperEllipsoidArchPosPt]
  rw [hcoord]
  let u_pos : Euc 2 := WithLp.toLp 2 ![u₀, 0]
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix B4 B4
      (transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
        (thinSuperEllipsoidNorthCore m η) p_pos u_pos).toLinearMap
  have hf1_diff : DifferentiableAt ℝ archSheet4D p_pos :=
    contDiff_archSheet4D.differentiable (by simp) p_pos
  have hf2_diff : DifferentiableAt ℝ (thinSuperEllipsoidNorthCore m η) u_pos :=
    (contDiff_thinSuperEllipsoidNorthCore m η).differentiable (by simp) u_pos
  let c₁ : ℝ := fderiv ℝ (thinSuperEllipsoidNorthCore m η) u_pos (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1
  let c₂ : ℝ := fderiv ℝ (thinSuperEllipsoidNorthCore m η) u_pos (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2
  let c₃ : ℝ := fderiv ℝ (thinSuperEllipsoidNorthCore m η) u_pos (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2
  let c₄ : ℝ := fderiv ℝ (thinSuperEllipsoidNorthCore m η) u_pos (EuclideanSpace.basisFun (Fin 2) ℝ 1) 3
  -- Prove `c₁ > 0` via `deriv_pos_x1_along_u0`!
  have hc1_pos : 0 < c₁ := by
    dsimp only [c₁]
    rw [fderiv_apply_basis_coord hf2_diff 0 1]
    have hshift : deriv (fun t : ℝ => thinSuperEllipsoidNorthCore m η
        (u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1) 0 =
        deriv (fun t : ℝ => thinSuperEllipsoidNorthCore m η (WithLp.toLp 2 ![t, 0]) 1) u₀ := by
      let φ : ℝ → ℝ := fun s => thinSuperEllipsoidNorthCore m η (WithLp.toLp 2 ![s, 0]) 1
      have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η
          (u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1) = fun t : ℝ => φ (u₀ + t) := by
        funext t
        have heq : u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0 = WithLp.toLp 2 ![u₀ + t, 0] := by
          ext j; fin_cases j <;> simp [u_pos, EuclideanSpace.basisFun_apply]
        dsimp only [φ]; rw [heq]
      rw [hfun, deriv_comp_const_add φ u₀ 0, add_zero]
    rw [hshift]
    exact deriv_pos_x1_along_u0 hm hη hu0_pos hu0_lt
  -- Prove `c₄ > 0` via `hasDerivAt_id_mul_zero`!
  have hc4_pos : 0 < c₄ := by
    dsimp only [c₄]
    rw [fderiv_apply_basis_coord hf2_diff 1 3]
    let g1 : ℝ → Euc 2 := fun t => u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1
    have hg1_1 : ∀ t : ℝ, g1 t 1 = t := fun t => by simp [g1, u_pos, EuclideanSpace.basisFun_apply]
    let q : ℝ → ℝ := fun t =>
      (1 + η / 2) * (2 / (stereoDenom (g1 t) * superEllipsoidDenom m (sphereS2HemispherePlus (g1 t))))
    have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 3) = fun t => t * q t := by
      funext t
      dsimp only [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, q]
      simp only [Matrix.cons_val, PiLp.zero_apply, mul_zero, add_zero, mul_one]
      have hw1 : sphereS2HemispherePlus (g1 t) 1 = 2 * t / stereoDenom (g1 t) := by
        simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hg1_1]
      rw [hw1]; ring
    have hq_cont : ContinuousAt q 0 := by
      have hg1_cont : Continuous g1 := continuous_const.add (continuous_id.smul continuous_const)
      have hden_cont : Continuous (fun t => stereoDenom (g1 t) *
          superEllipsoidDenom m (sphereS2HemispherePlus (g1 t))) :=
        (((continuous_const.add (((PiLp.continuous_apply 2 _ 0).comp hg1_cont).pow 2)).add
          (((PiLp.continuous_apply 2 _ 1).comp hg1_cont).pow 2)).mul
          ((contDiff_superEllipsoidDenom m).continuous.comp
            (contDiff_sphereS2HemispherePlus.continuous.comp hg1_cont)))
      have hne0 : stereoDenom (g1 0) * superEllipsoidDenom m (sphereS2HemispherePlus (g1 0)) ≠ 0 :=
        mul_ne_zero (stereoDenom_ne_zero _) (superEllipsoidDenom_pos m _).ne'
      exact continuousAt_const.mul (continuousAt_const.div hden_cont.continuousAt hne0)
    change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 3) 0 > 0
    rw [hfun, (hasDerivAt_id_mul_zero hq_cont).deriv]
    have hR2 : 0 < 1 + η / 2 := by linarith
    have hst : 0 < stereoDenom (g1 0) := stereoDenom_pos _
    have hD : 0 < superEllipsoidDenom m (sphereS2HemispherePlus (g1 0)) := superEllipsoidDenom_pos m _
    dsimp only [q]; positivity
  -- Identify `M` with `archCrossMatrix c₁ c₂ c₃ c₄`!
  have hM_eq : M = ![![(1 : ℝ), 0, 0, 0], ![0, 0, c₁, 0], ![0, 1, c₂, c₃], ![0, 0, 0, c₄]] := by
    ext i k
    have hentry := toMatrix_transverseDiffMap_4d archSheet4D
      (thinSuperEllipsoidNorthCore m η) p_pos u_pos i k
    change M i k = _
    rw [show M i k = _ from hentry]
    match k with
    | 0 =>
      dsimp only; rw [fderiv_apply_basis_coord hf1_diff 0 i]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0) = id := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 1 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1) =
            fun t => 2 - 2 * t ^ 2 := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]
        simp
      | 2 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 2) =
            fun _ => thinSuperEllipsoidArchHitRadius m η := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 3 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 3) =
            fun _ => 0 := by
          funext t; simp [archSheet4D]
        rw [hfun]; simp
    | 1 =>
      dsimp only; rw [fderiv_apply_basis_coord hf1_diff 1 i]
      match i with
      | 0 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) = fun _ => 0 := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 1 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1) = fun _ => 2 := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 2 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 2) =
            fun t => thinSuperEllipsoidArchHitRadius m η + t := by
          funext t; simp [archSheet4D, p_pos, EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
      | 3 =>
        have hfun : (fun t : ℝ => archSheet4D (p_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 3) = fun _ => 0 := by
          funext t; simp [archSheet4D]
        rw [hfun]; simp
    | 2 =>
      dsimp only
      match i with
      | 0 =>
        rw [fderiv_apply_basis_coord hf2_diff 0 0]
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η
            (u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0) = fun _ => 0 := by
          funext t; simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt]
        rw [hfun]; simp
      | 1 => rfl
      | 2 => rfl
      | 3 =>
        rw [fderiv_apply_basis_coord hf2_diff 0 3]
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η
            (u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 3) = fun _ => 0 := by
          funext t
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, sphereS2HemispherePlus, u_pos,
            EuclideanSpace.basisFun_apply]
        rw [hfun]; simp
    | 3 =>
      dsimp only
      match i with
      | 0 =>
        rw [fderiv_apply_basis_coord hf2_diff 1 0]
        have hfun : (fun t : ℝ => thinSuperEllipsoidNorthCore m η
            (u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) = fun _ => 0 := by
          funext t; simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt]
        rw [hfun]; simp
      | 1 =>
        rw [fderiv_apply_basis_coord hf2_diff 1 1]
        let g1 : ℝ → Euc 2 := fun t => u_pos + t • EuclideanSpace.basisFun (Fin 2) ℝ 1
        have hg1_0 : ∀ t : ℝ, g1 t 0 = u₀ := fun t => by simp [g1, u_pos, EuclideanSpace.basisFun_apply]
        have hg1_1 : ∀ t : ℝ, g1 t 1 = t := fun t => by simp [g1, u_pos, EuclideanSpace.basisFun_apply]
        have hdiff_1 : DifferentiableAt ℝ (fun t : ℝ => thinSuperEllipsoidNorthCore m η (g1 t) 1) 0 := by
          have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_const.add (contDiff_id.smul contDiff_const)
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp
            ((contDiff_thinSuperEllipsoidNorthCore m η).comp hg1_cd)).differentiable (by simp) 0
        have heven : ∀ t : ℝ, thinSuperEllipsoidNorthCore m η (g1 (-t)) 1 =
            thinSuperEllipsoidNorthCore m η (g1 t) 1 := by
          intro t
          have hden : stereoDenom (g1 (-t)) = stereoDenom (g1 t) := by
            simp [stereoDenom, hg1_0, hg1_1]
          have hw0 : sphereS2HemispherePlus (g1 (-t)) 0 = sphereS2HemispherePlus (g1 t) 0 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, hg1_0, hden]
          have hw1 : sphereS2HemispherePlus (g1 (-t)) 1 = -(sphereS2HemispherePlus (g1 t) 1) := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hg1_1, hden]
            ring
          have hw2 : sphereS2HemispherePlus (g1 (-t)) 2 = sphereS2HemispherePlus (g1 t) 2 := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, hg1_0, hg1_1, hden, neg_sq]
          have hpoly : superEllipsoidPoly m (sphereS2HemispherePlus (g1 (-t))) =
              superEllipsoidPoly m (sphereS2HemispherePlus (g1 t)) := by
            unfold superEllipsoidPoly; rw [hw0, hw1, hw2, neg_sq]
          have hD : superEllipsoidDenom m (sphereS2HemispherePlus (g1 (-t))) =
              superEllipsoidDenom m (sphereS2HemispherePlus (g1 t)) := by
            simp [superEllipsoidDenom, hpoly]
          simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, hD, hw2]
        change deriv (fun t => thinSuperEllipsoidNorthCore m η (g1 t) 1) 0 = _
        rw [hasDerivAt_zero_of_even hdiff_1.hasDerivAt heven]; rfl
      | 2 => rfl
      | 3 => rfl
  have hdet_neg : LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
        (thinSuperEllipsoidNorthCore m η) p_pos u_pos).toLinearMap < 0 := by
    rw [← LinearMap.det_toMatrix B4]
    change M.det < 0
    rw [hM_eq, det_archCrossMatrix]
    nlinarith [hc1_pos, hc4_pos]
  change transverseSign (rfl : 2 + 2 = 4) archSheet4D (thinSuperEllipsoidNorthCore m η) p_pos u_pos = -1
  unfold transverseSign
  have hnot : ¬ (0 < LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
        (thinSuperEllipsoidNorthCore m η) p_pos u_pos).toLinearMap) := not_lt.mpr hdet_neg.le
  simp [hnot, hdet_neg]

/-- Linear reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` on `Euc4` (`det = -1`). -/
private def reflectX2Euc4CLE : Euc4 ≃L[ℝ] Euc4 :=
  let f : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, -x 2, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  (LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun x => by ext i; fin_cases i <;> simp [f])
    (LinearMap.ext fun x => by ext i; fin_cases i <;> simp [f])).toContinuousLinearEquiv

private lemma det_reflectX2Euc4CLE :
    LinearMap.det (reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).toLinearMap = -1 := by
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B4]
  have hM : LinearMap.toMatrix B4 B4 (reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).toLinearMap =
      Matrix.diagonal ![(1 : ℝ), 1, -1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (reflectX2Euc4CLE (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
    fin_cases i <;> fin_cases j <;> simp [reflectX2Euc4CLE, EuclideanSpace.basisFun_apply]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Linear reflection `(u₀, u₁) ↦ (-u₀, u₁)` on `Euc 2` (`det = -1`). -/
private def reflectX0Euc2CLE : Euc 2 ≃L[ℝ] Euc 2 :=
  let f : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun u => WithLp.toLp 2 ![-u 0, u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  (LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [f])
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [f])).toContinuousLinearEquiv

/-- Linear reflection `(u₀, u₁) ↦ (u₀, -u₁)` on `Euc 2` (`det = -1`). -/
private def reflectX1Euc2CLE : Euc 2 ≃L[ℝ] Euc 2 :=
  let f : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  (LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [f])
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [f])).toContinuousLinearEquiv

/-- Block reflection `(z₀, z₁, z₂, z₃) ↦ (z₀, -z₁, -z₂, z₃)` on `Euc4` (`det = +1`). -/
private def blockReflectArchSphCLE : Euc4 ≃L[ℝ] Euc4 :=
  let f : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, -z 1, -z 2, z 3]
      map_add' := fun z w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }
  (LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun z => by ext i; fin_cases i <;> simp [f])
    (LinearMap.ext fun z => by ext i; fin_cases i <;> simp [f])).toContinuousLinearEquiv

private lemma det_blockReflectArchSphCLE :
    LinearMap.det (blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4).toLinearMap = 1 := by
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B4]
  have hM : LinearMap.toMatrix B4 B4 (blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4).toLinearMap =
      Matrix.diagonal ![(1 : ℝ), -1, -1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (blockReflectArchSphCLE (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
    fin_cases i <;> fin_cases j <;> simp [blockReflectArchSphCLE, EuclideanSpace.basisFun_apply]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- **Exact `+1` Transverse Sign at the Negative Arch Crossing `p_neg = (0, 2, -r_hit, 0)`**:
By 3-reflection symmetry `det_neg = det(R_{x₂}) * det_pos * det(ρ_arch ⊕ ρ_sph) = (-1) * det_pos * (+1) = -det_pos > 0`,
giving exact **`transverseSign = +1`** (exact opposite of `p_pos`!) -/
theorem archSheet_thinSuperEllipsoid_neg_transverseSign_eq_one
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    let w_neg := thinSuperEllipsoidArchNegPt m η hm hη
    let p_neg : Euc 2 := WithLp.toLp 2 ![0, -thinSuperEllipsoidArchHitRadius m η]
    transverseSign (rfl : 2 + 2 = 4) archSheet4D
      (sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w_neg)
      p_neg (sphereLocalCoord4D w_neg) = 1 := by
  intro w_neg p_neg
  let w_pos := thinSuperEllipsoidArchPosPt m η hm hη
  let p_pos : Euc 2 := WithLp.toLp 2 ![0, thinSuperEllipsoidArchHitRadius m η]
  have hpos_sign : transverseSign (rfl : 2 + 2 = 4) archSheet4D
      (sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w_pos)
      p_pos (sphereLocalCoord4D w_pos) = -1 :=
    archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one hm hη hη_lt
  have hwp2_nn : 0 ≤ w_pos.1 2 :=
    div_nonneg (thinSuperEllipsoidArchZ0_pos hη).le (Real.sqrt_nonneg _)
  have hwn2_nn : 0 ≤ w_neg.1 2 :=
    div_nonneg (thinSuperEllipsoidArchZ0_pos hη).le (Real.sqrt_nonneg _)
  rw [sphereLocalCoreMap4D_thinSuperEllipsoid_of_nonneg hm hη hη_lt hwp2_nn] at hpos_sign
  rw [sphereLocalCoreMap4D_thinSuperEllipsoid_of_nonneg hm hη hη_lt hwn2_nn]
  have hdet_pos_neg : LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
      (thinSuperEllipsoidNorthCore m η) p_pos (sphereLocalCoord4D w_pos)).toLinearMap < 0 := by
    dsimp only [transverseSign] at hpos_sign
    split_ifs at hpos_sign with h1 h2
    exact h2
  -- Symmetry equations:
  have harch_sym : archSheet4D = fun p => reflectX2Euc4CLE (archSheet4D (reflectX1Euc2CLE p)) := by
    funext p; ext i; fin_cases i <;> simp [archSheet4D, reflectX2Euc4CLE, reflectX1Euc2CLE]
  have hsph_sym : thinSuperEllipsoidNorthCore m η =
      fun u => reflectX2Euc4CLE (thinSuperEllipsoidNorthCore m η (reflectX0Euc2CLE u)) := by
    funext u
    have hden : stereoDenom (reflectX0Euc2CLE u) = stereoDenom u := by
      simp [stereoDenom, reflectX0Euc2CLE]
    have hrx0 : (reflectX0Euc2CLE u) 0 = -u 0 := by simp [reflectX0Euc2CLE]
    have hrx1 : (reflectX0Euc2CLE u) 1 = u 1 := by simp [reflectX0Euc2CLE]
    have hw0 : sphereS2HemispherePlus (reflectX0Euc2CLE u) 0 = -(sphereS2HemispherePlus u 0) := by
      simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero, hrx0, hden]; ring
    have hw1 : sphereS2HemispherePlus (reflectX0Euc2CLE u) 1 = sphereS2HemispherePlus u 1 := by
      simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, hrx1, hden]
    have hw2 : sphereS2HemispherePlus (reflectX0Euc2CLE u) 2 = sphereS2HemispherePlus u 2 := by
      simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hrx0, hrx1, hden, neg_sq]
    have hpoly : superEllipsoidPoly m (sphereS2HemispherePlus (reflectX0Euc2CLE u)) =
        superEllipsoidPoly m (sphereS2HemispherePlus u) := by
      unfold superEllipsoidPoly; rw [hw0, hw1, hw2, neg_sq]
    have hD : superEllipsoidDenom m (sphereS2HemispherePlus (reflectX0Euc2CLE u)) =
        superEllipsoidDenom m (sphereS2HemispherePlus u) := by
      simp [superEllipsoidDenom, hpoly]
    ext i; fin_cases i <;>
      simp [thinSuperEllipsoidNorthCore, thinSuperEllipsoidExt, reflectX2Euc4CLE, hD, hw0, hw1, hw2, neg_div]
  have hp_map : reflectX1Euc2CLE p_neg = p_pos := by
    ext j; fin_cases j <;> simp [reflectX1Euc2CLE, p_neg, p_pos]
  have hu_map : reflectX0Euc2CLE (sphereLocalCoord4D w_neg) = sphereLocalCoord4D w_pos := by
    have hc_neg : sphereLocalCoord4D w_neg = WithLp.toLp 2 ![w_neg.1 0 / (1 + w_neg.1 2), w_neg.1 1 / (1 + w_neg.1 2)] := by
      simp [sphereLocalCoord4D, hwn2_nn]
    have hc_pos : sphereLocalCoord4D w_pos = WithLp.toLp 2 ![w_pos.1 0 / (1 + w_pos.1 2), w_pos.1 1 / (1 + w_pos.1 2)] := by
      simp [sphereLocalCoord4D, hwp2_nn]
    rw [hc_neg, hc_pos]
    ext j; fin_cases j <;>
      simp [reflectX0Euc2CLE, w_neg, w_pos, thinSuperEllipsoidArchNegPt, thinSuperEllipsoidArchPosPt, neg_div]
  have hf1_eq : fderiv ℝ archSheet4D p_neg =
      (reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).comp
        ((fderiv ℝ archSheet4D p_pos).comp (reflectX1Euc2CLE : Euc 2 →L[ℝ] Euc 2)) := by
    have h1 := HasFDerivAt.comp (g := (reflectX2Euc4CLE : Euc4 → Euc4))
      (f := fun p => archSheet4D (reflectX1Euc2CLE p)) p_neg
      reflectX2Euc4CLE.hasFDerivAt
      (HasFDerivAt.comp (g := archSheet4D) (f := (reflectX1Euc2CLE : Euc 2 → Euc 2)) p_neg
        (by rw [hp_map]; exact (contDiff_archSheet4D.differentiable (by simp) p_pos).hasFDerivAt)
        reflectX1Euc2CLE.hasFDerivAt)
    have hEq_fun : (reflectX2Euc4CLE : Euc4 → Euc4) ∘ (fun p => archSheet4D (reflectX1Euc2CLE p)) =
        archSheet4D := harch_sym.symm
    rw [hEq_fun] at h1
    exact h1.fderiv
  have hf2_eq : fderiv ℝ (thinSuperEllipsoidNorthCore m η) (sphereLocalCoord4D w_neg) =
      (reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).comp
        ((fderiv ℝ (thinSuperEllipsoidNorthCore m η) (sphereLocalCoord4D w_pos)).comp
          (reflectX0Euc2CLE : Euc 2 →L[ℝ] Euc 2)) := by
    have h1 := HasFDerivAt.comp (g := (reflectX2Euc4CLE : Euc4 → Euc4))
      (f := fun u => thinSuperEllipsoidNorthCore m η (reflectX0Euc2CLE u)) (sphereLocalCoord4D w_neg)
      reflectX2Euc4CLE.hasFDerivAt
      (HasFDerivAt.comp (g := thinSuperEllipsoidNorthCore m η) (f := (reflectX0Euc2CLE : Euc 2 → Euc 2))
        (sphereLocalCoord4D w_neg)
        (by rw [hu_map]; exact ((contDiff_thinSuperEllipsoidNorthCore m η).differentiable (by simp) _).hasFDerivAt)
        reflectX0Euc2CLE.hasFDerivAt)
    have hEq_fun : (reflectX2Euc4CLE : Euc4 → Euc4) ∘
        (fun u => thinSuperEllipsoidNorthCore m η (reflectX0Euc2CLE u)) =
        thinSuperEllipsoidNorthCore m η := hsph_sym.symm
    rw [hEq_fun] at h1
    exact h1.fderiv
  have htd_eq : transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
        (thinSuperEllipsoidNorthCore m η) p_neg (sphereLocalCoord4D w_neg) =
      (reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).comp
        ((transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
          (thinSuperEllipsoidNorthCore m η) p_pos (sphereLocalCoord4D w_pos)).comp
          (blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4)) := by
    ext z i
    simp only [transverseDiffMap, hf1_eq, hf2_eq, add_apply, ContinuousLinearMap.comp_apply, map_add]
    have hL : (reflectX1Euc2CLE : Euc 2 →L[ℝ] Euc 2) (projLeft (rfl : 2 + 2 = 4) z) =
        projLeft (rfl : 2 + 2 = 4) ((blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4) z) := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, reflectX1Euc2CLE, blockReflectArchSphCLE]
    have hR : (reflectX0Euc2CLE : Euc 2 →L[ℝ] Euc 2) (projRight (rfl : 2 + 2 = 4) z) =
        projRight (rfl : 2 + 2 = 4) ((blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4) z) := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, reflectX0Euc2CLE, blockReflectArchSphCLE]
    rw [hL, hR]
  have hdet_pos : 0 < LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
      (thinSuperEllipsoidNorthCore m η) p_neg (sphereLocalCoord4D w_neg)).toLinearMap := by
    rw [htd_eq]
    change 0 < LinearMap.det (((reflectX2Euc4CLE : Euc4 →L[ℝ] Euc4).toLinearMap).comp
      (((transverseDiffMap (rfl : 2 + 2 = 4) archSheet4D
        (thinSuperEllipsoidNorthCore m η) p_pos (sphereLocalCoord4D w_pos)).toLinearMap).comp
        (blockReflectArchSphCLE : Euc4 →L[ℝ] Euc4).toLinearMap))
    rw [LinearMap.det_comp, LinearMap.det_comp, det_reflectX2Euc4CLE, det_blockReflectArchSphCLE]
    linarith
  unfold transverseSign
  simp [hdet_pos]

/-- **Helper: Stereographic hemisphere map `sphereLocalParam4D y` is an immersion everywhere**:
at EVERY `u ∈ Euc 2`, `fderiv ℝ (sphereLocalParam4D y) u` is injective! -/
lemma injective_fderiv_sphereLocalParam4D (y : SphereS2) (u : Euc 2) :
    Function.Injective (fderiv ℝ (sphereLocalParam4D y) u) := by
  -- Use inverse stereographic projection: `u ↦ (2 u₀/D, 2 u₁/D, ±(1 - r²)/D)` has smooth left inverse
  -- `w ↦ (w₀ / (1 ± w₂), ± w₁ / (1 ± w₂))` near `sphereLocalParam4D y u`!
  by_cases hy : 0 ≤ y.1 2
  · have hmap : sphereLocalParam4D y = sphereS2HemispherePlus := by
      funext v; simp [sphereLocalParam4D, hy]
    rw [hmap]
    let invP : Euc 3 → Euc 2 := fun w => WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
    have hden_pos : 0 < 1 + sphereS2HemispherePlus u 2 := by
      have hst : 0 < stereoDenom u := stereoDenom_pos u
      have hval : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        field_simp [hst.ne']; ring
      rw [hval]; positivity
    have hinv_diff : DifferentiableAt ℝ invP (sphereS2HemispherePlus u) := by
      have hw : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun w : Euc 3 => w j) (sphereS2HemispherePlus u) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      have hden : ContDiffAt ℝ ∞ (fun w : Euc 3 => (1 : ℝ) + w 2) (sphereS2HemispherePlus u) :=
        contDiffAt_const.add (hw 2)
      have h0 : DifferentiableAt ℝ (fun w : Euc 3 => (w 0 : ℝ) / ((1 : ℝ) + w 2)) (sphereS2HemispherePlus u) :=
        ((hw 0).div hden hden_pos.ne').differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun w : Euc 3 => (w 1 : ℝ) / ((1 : ℝ) + w 2)) (sphereS2HemispherePlus u) :=
        ((hw 1).div hden hden_pos.ne').differentiableAt (by simp)
      have hpi : DifferentiableAt ℝ (fun w : Euc 3 => ![w 0 / (1 + w 2), w 1 / (1 + w 2)])
          (sphereS2HemispherePlus u) :=
        differentiableAt_pi.mpr fun j => match j with | 0 => h0 | 1 => h1
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiableAt.comp _ hpi
    have hcomp_id : invP ∘ sphereS2HemispherePlus = id := by
      funext v
      have hst : 0 < stereoDenom v := stereoDenom_pos v
      have h1w2 : 1 + sphereS2HemispherePlus v 2 = 2 / stereoDenom v := by
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        field_simp [hst.ne']; ring
      ext j
      match j with
      | 0 =>
        change sphereS2HemispherePlus v 0 / (1 + sphereS2HemispherePlus v 2) = v 0
        rw [h1w2]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hst.ne']
      | 1 =>
        change sphereS2HemispherePlus v 1 / (1 + sphereS2HemispherePlus v 2) = v 1
        rw [h1w2]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hst.ne']
    have hcomp_fderiv : (fderiv ℝ invP (sphereS2HemispherePlus u)).comp
        (fderiv ℝ sphereS2HemispherePlus u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp u hinv_diff (contDiff_sphereS2HemispherePlus.differentiable (by simp) u),
        hcomp_id, fderiv_id]
    intro v₁ v₂ hEq
    have h1 := congrArg (fderiv ℝ invP (sphereS2HemispherePlus u)) hEq
    have h2 : ((fderiv ℝ invP (sphereS2HemispherePlus u)).comp (fderiv ℝ sphereS2HemispherePlus u)) v₁ =
        ((fderiv ℝ invP (sphereS2HemispherePlus u)).comp (fderiv ℝ sphereS2HemispherePlus u)) v₂ := h1
    rw [hcomp_fderiv] at h2
    exact h2
  · have hmap : sphereLocalParam4D y = sphereS2HemisphereMinusOriented := by
      funext v; simp [sphereLocalParam4D, hy]
    rw [hmap]
    let invM : Euc 3 → Euc 2 := fun w => WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]
    have hden_pos : 0 < 1 - sphereS2HemisphereMinusOriented u 2 := by
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
      have hval : 1 - sphereS2HemisphereMinusOriented u 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
          WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hst.ne']; ring
      rw [hval]; positivity
    have hinv_diff : DifferentiableAt ℝ invM (sphereS2HemisphereMinusOriented u) := by
      have hw : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun w : Euc 3 => w j) (sphereS2HemisphereMinusOriented u) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
      have hden : ContDiffAt ℝ ∞ (fun w : Euc 3 => (1 : ℝ) - w 2) (sphereS2HemisphereMinusOriented u) :=
        contDiffAt_const.sub (hw 2)
      have h0 : DifferentiableAt ℝ (fun w : Euc 3 => (w 0 : ℝ) / ((1 : ℝ) - w 2)) (sphereS2HemisphereMinusOriented u) :=
        ((hw 0).div hden hden_pos.ne').differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun w : Euc 3 => -((w 1 : ℝ) / ((1 : ℝ) - w 2))) (sphereS2HemisphereMinusOriented u) :=
        (((hw 1).div hden hden_pos.ne').neg).differentiableAt (by simp)
      have hpi : DifferentiableAt ℝ (fun w : Euc 3 => ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))])
          (sphereS2HemisphereMinusOriented u) :=
        differentiableAt_pi.mpr fun j => match j with | 0 => h0 | 1 => h1
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiableAt.comp _ hpi
    have hcomp_id : invM ∘ sphereS2HemisphereMinusOriented = id := by
      funext v
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![v 0, -v 1]) := stereoDenom_pos _
      have h1w2 : 1 - sphereS2HemisphereMinusOriented v 2 = 2 / stereoDenom (WithLp.toLp 2 ![v 0, -v 1]) := by
        simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
          WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hst.ne']; ring
      ext j
      match j with
      | 0 =>
        change sphereS2HemisphereMinusOriented v 0 / (1 - sphereS2HemisphereMinusOriented v 2) = v 0
        rw [h1w2]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hst.ne']
      | 1 =>
        change -(sphereS2HemisphereMinusOriented v 1 / (1 - sphereS2HemisphereMinusOriented v 2)) = v 1
        rw [h1w2]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hst.ne']
    have hsm_cd : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented :=
      contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff
    have hcomp_fderiv : (fderiv ℝ invM (sphereS2HemisphereMinusOriented u)).comp
        (fderiv ℝ sphereS2HemisphereMinusOriented u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp u hinv_diff (hsm_cd.differentiable (by simp) u), hcomp_id, fderiv_id]
    intro v₁ v₂ hEq
    have h1 := congrArg (fderiv ℝ invM (sphereS2HemisphereMinusOriented u)) hEq
    have h2 : ((fderiv ℝ invM (sphereS2HemisphereMinusOriented u)).comp
        (fderiv ℝ sphereS2HemisphereMinusOriented u)) v₁ =
        ((fderiv ℝ invM (sphereS2HemisphereMinusOriented u)).comp
        (fderiv ℝ sphereS2HemisphereMinusOriented u)) v₂ := h1
    rw [hcomp_fderiv] at h2
    exact h2

/-- **Full 4×4 Framing Jacobian Bijectivity of `thinSuperEllipsoidSphere4D` Everywhere**:
At EVERY `(w, v) ∈ SphereS2 × ClosedD2`, the 4D framing differential of `thinSuperEllipsoidSphere4D`
is bijective (directly discharging `BKKPR20Step34GeomData.dual_bijective_fderiv`!). -/
theorem bijective_fderiv_thinSuperEllipsoid_framing
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16)
    (w : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (sphereLocalFramedMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  let F := sphereLocalFramedMap4D (thinSuperEllipsoidSphere4D m η hm hη hη_lt) w
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  suffices hinj : Function.Injective (fderiv ℝ F z₀) by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro dz hdz
  -- Decompose `dz` into `(du, dv) : Euc 2 × Euc 2` via `euc4ToEuc2Prod`:
  let u₀ : Euc 2 := sphereLocalCoord4D w
  let du : Euc 2 := (euc4ToEuc2Prod dz).1
  let dv : Euc 2 := (euc4ToEuc2Prod dz).2
  let a₁ : ℝ := 11 / 16 + η / 2
  let R₂ : ℝ := 1 + η / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
  let s₀ : ℝ := 1 + (η / 16) * v.1 1
  have hv1 : |v.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  have hs0_pos : 0 < s₀ := by have := (abs_le.mp hv1).1; dsimp only [s₀]; nlinarith
  have hF_cd : ContDiff ℝ ∞ F := by
    have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D w) := by
      unfold sphereLocalParam4D
      split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff
    have hsplit : ContDiff ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
      (hp_cd.comp ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).contDiff.comp
        ((LinearEquiv.toContinuousLinearEquiv
          { toFun := euc4ToEuc2Prod
            invFun := euc2ProdToEuc4
            map_add' := fun a b => by ext j <;> fin_cases j <;> rfl
            map_smul' := fun c a => by ext j <;> fin_cases j <;> rfl
            left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
            right_inv := euc4ToEuc2Prod_euc2ProdToEuc4 }).contDiff))).prodMk
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).contDiff.comp
          ((LinearEquiv.toContinuousLinearEquiv
            { toFun := euc4ToEuc2Prod
              invFun := euc2ProdToEuc4
              map_add' := fun a b => by ext j <;> fin_cases j <;> rfl
              map_smul' := fun c a => by ext j <;> fin_cases j <;> rfl
              left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
              right_inv := euc4ToEuc2Prod_euc2ProdToEuc4 }).contDiff))
    exact (contDiff_thinSuperEllipsoidExt m η).comp hsplit
  have hline : HasDerivAt (fun t : ℝ => F (z₀ + t • dz)) 0 0 := by
    have h0 : HasDerivAt (fun t : ℝ => z₀ + t • dz) dz 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const dz)
    have hF' : HasFDerivAt F (fderiv ℝ F z₀) (z₀ + (0 : ℝ) • dz) := by
      simpa using (hF_cd.differentiable (by simp) z₀).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => F (z₀ + t • dz)) (fderiv ℝ F z₀ dz) 0 := by
      simpa [Function.comp_def] using hF'.comp_hasDerivAt (0 : ℝ) h0
    rw [hdz] at h1
    exact h1
  -- Step 1: `dv 0 = 0` from coordinate `0` (`x₀ = (η / 8) * v₀`)!
  have hdv0 : dv 0 = 0 := by
    have h0_raw := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have h0 : HasDerivAt (fun t : ℝ => F (z₀ + t • dz) 0) 0 0 := by
      simpa [Function.comp_def] using h0_raw
    have hfun : (fun t : ℝ => F (z₀ + t • dz) 0) = fun t => (η / 8) * (v.1 0 + t * dv 0) := by
      funext t
      simp only [F, sphereLocalFramedMap4D, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        z₀, dv, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, Core.mkEuc4, WithLp.ofLp_toLp,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    rw [hfun] at h0
    have h0' : HasDerivAt (fun t : ℝ => (η / 8) * (v.1 0 + t * dv 0)) ((η / 8) * dv 0) 0 := by
      have hi : HasDerivAt (fun t : ℝ => v.1 0 + t * dv 0) (dv 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (v.1 0)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dv 0))
      simpa using hi.const_mul (η / 8)
    have heq := h0'.unique h0
    have : (η / 8) * dv 0 = 0 := by simpa using heq
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  -- Step 2: `dv 1 = 0` by differentiating the gauge identity
  -- `((F(z) 2 / R₂)² + (F(z) 3 / R₂)²)ᵐ + (((37/16 - F(z) 1) / a₁)²)ᵐ = (1 + (η/16) v₁)^(2m)`!
  have hdv1 : dv 1 = 0 := by
    let G : Euc4 → ℝ := fun x =>
      ((x 2 / R₂) ^ 2 + (x 3 / R₂) ^ 2) ^ m + (((37 / 16 - x 1) / a₁) ^ 2) ^ m
    have hG_diff : DifferentiableAt ℝ G (F z₀) := by
      have hx : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : Euc4 => (x i : ℝ)) (F z₀) :=
        fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
      have h2d : DifferentiableAt ℝ (fun x : Euc4 => (x 2 : ℝ) / R₂) (F z₀) :=
        ((hx 2).div contDiffAt_const hR₂.ne').differentiableAt (by simp)
      have h3d : DifferentiableAt ℝ (fun x : Euc4 => (x 3 : ℝ) / R₂) (F z₀) :=
        ((hx 3).div contDiffAt_const hR₂.ne').differentiableAt (by simp)
      have h1d : DifferentiableAt ℝ (fun x : Euc4 => ((37 / 16 : ℝ) - x 1) / a₁) (F z₀) :=
        ((contDiffAt_const.sub (hx 1)).div contDiffAt_const ha₁.ne').differentiableAt (by simp)
      have hterm1 : DifferentiableAt ℝ (fun x : Euc4 => ((x 2 / R₂) ^ 2 + (x 3 / R₂) ^ 2) ^ m) (F z₀) :=
        ((h2d.pow 2).fun_add (h3d.pow 2)).pow m
      have hterm2 : DifferentiableAt ℝ (fun x : Euc4 => (((37 / 16 - x 1) / a₁) ^ 2) ^ m) (F z₀) :=
        (h1d.pow 2).pow m
      exact hterm1.fun_add hterm2
    have hG_deriv : HasDerivAt (fun t : ℝ => G (F (z₀ + t • dz))) 0 0 := by
      have hG' : HasFDerivAt G (fderiv ℝ G (F z₀)) (F (z₀ + (0 : ℝ) • dz)) := by
        simpa using hG_diff.hasFDerivAt
      simpa [Function.comp_def] using hG'.comp_hasDerivAt (0 : ℝ) hline
    have hG_eq : (fun t : ℝ => G (F (z₀ + t • dz))) =
        fun t => (s₀ + (η / 16) * dv 1 * t) ^ (2 * m) := by
      funext t
      let ut : Euc 2 := u₀ + t • du
      let wt : Euc 3 := sphereLocalParam4D w ut
      have hwt_mem : wt ∈ SphereS2 := by
        dsimp only [wt, sphereLocalParam4D]
        split_ifs
        · exact sphereS2HemispherePlus_mem_sphere ut
        · exact sphereS2HemisphereMinus_mem_sphere _
      have hid := superEllipsoid_unit_identity hm hwt_mem
      have hst_eq : 1 + (η / 16) * (v.1 1 + t * dv 1) = s₀ + (η / 16) * dv 1 * t := by
        dsimp only [s₀]; ring
      have hu_eq : (euc4ToEuc2Prod (z₀ + t • dz)).1 = ut := by
        ext j; fin_cases j <;> simp [ut, z₀, u₀, du, euc4ToEuc2Prod, euc2ProdToEuc4]
      have hv1_eq : (euc4ToEuc2Prod (z₀ + t • dz)).2 1 = v.1 1 + t * dv 1 := by
        simp [z₀, dv, euc4ToEuc2Prod, euc2ProdToEuc4]
      dsimp only [G, F, sphereLocalFramedMap4D, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt]
      rw [hu_eq, hv1_eq, hst_eq]
      simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      set st := s₀ + (η / 16) * dv 1 * t
      set Dt := superEllipsoidDenom m wt
      have h2 : (R₂ * st * (wt 0 / Dt) / R₂) ^ 2 + (R₂ * st * (wt 1 / Dt) / R₂) ^ 2 =
          st ^ 2 * ((wt 0 / Dt) ^ 2 + (wt 1 / Dt) ^ 2) := by
        field_simp [hR₂.ne']
      have h1 : ((37 / 16 - (37 / 16 - a₁ * st * (wt 2 / Dt))) / a₁) ^ 2 =
          st ^ 2 * (wt 2 / Dt) ^ 2 := by
        field_simp [ha₁.ne']; ring
      change ((R₂ * st * (wt 0 / Dt) / R₂) ^ 2 + (R₂ * st * (wt 1 / Dt) / R₂) ^ 2) ^ m +
          (((37 / 16 - (37 / 16 - a₁ * st * (wt 2 / Dt))) / a₁) ^ 2) ^ m = st ^ (2 * m)
      rw [h2, h1, mul_pow, mul_pow, ← mul_add, hid, mul_one, ← pow_mul]
    rw [hG_eq] at hG_deriv
    have hpow_deriv : HasDerivAt (fun t : ℝ => (s₀ + (η / 16) * dv 1 * t) ^ (2 * m))
        (((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1) * ((η / 16) * dv 1)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => s₀ + (η / 16) * dv 1 * t) ((η / 16) * dv 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) s₀).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul ((η / 16) * dv 1))
      have hp0 : HasDerivAt (fun x : ℝ => x ^ (2 * m))
          (((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1)) (s₀ + (η / 16) * dv 1 * (0 : ℝ)) := by
        simpa using hasDerivAt_pow (2 * m) s₀
      simpa [Function.comp_def] using hp0.comp (0 : ℝ) hl
    have heq := hpow_deriv.unique hG_deriv
    have hcoeff : ((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1) * (η / 16) ≠ 0 := by
      have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
      positivity
    have hprod : (((2 * m : ℕ) : ℝ) * s₀ ^ (2 * m - 1) * (η / 16)) * dv 1 = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hcoeff
  -- Step 3: Now `dv = 0`, so `q(t) := w(u₀ + t du) / D_m(w(u₀ + t du))` has derivative `0` at `t = 0`!
  have hdv_zero : dv = 0 := by ext j; match j with | 0 => exact hdv0 | 1 => exact hdv1
  have hdu_zero : du = 0 := by
    let γw : ℝ → Euc 3 := fun t => sphereLocalParam4D w (u₀ + t • du)
    let γD : ℝ → ℝ := fun t => superEllipsoidDenom m (γw t)
    have hγw_cd : ContDiff ℝ ∞ γw := by
      have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D w) := by
        unfold sphereLocalParam4D
        split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff
      exact hp_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hγD_cd : ContDiff ℝ ∞ γD := (contDiff_superEllipsoidDenom m).comp hγw_cd
    let w' : Euc 3 := deriv γw 0
    let D' : ℝ := deriv γD 0
    have hw'_d : HasDerivAt γw w' 0 := (hγw_cd.differentiable (by simp) 0).hasDerivAt
    have hD'_d : HasDerivAt γD D' 0 := (hγD_cd.differentiable (by simp) 0).hasDerivAt
    have hD0_pos : 0 < γD 0 := superEllipsoidDenom_pos m (γw 0)
    -- Differentiate `γw t / γD t` coordinatewise — all 3 coordinates vanish because `d/dt F(z₀ + t dz) = 0`!
    have hq_zero : ∀ j : Fin 3, HasDerivAt (fun t => γw t j / γD t) 0 0 := by
      intro j
      have hu_eq : ∀ t : ℝ, (euc4ToEuc2Prod (z₀ + t • dz)).1 = u₀ + t • du := fun t => by
        ext a; fin_cases a <;> simp [z₀, u₀, du, euc4ToEuc2Prod, euc2ProdToEuc4]
      have hv_eq : ∀ t : ℝ, (euc4ToEuc2Prod (z₀ + t • dz)).2 1 = v.1 1 := fun t => by
        have h : dv 1 = 0 := hdv1
        simp [z₀, dv, euc4ToEuc2Prod, euc2ProdToEuc4] at h ⊢
        exact Or.inr h
      match j with
      | 0 =>
        have hc : HasDerivAt (fun t : ℝ => F (z₀ + t • dz) 2) 0 0 := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        have hfun : (fun t : ℝ => F (z₀ + t • dz) 2) = fun t => (R₂ * s₀) * (γw t 0 / γD t) := by
          funext t
          dsimp only [F, sphereLocalFramedMap4D, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, γw, γD]
          rw [hu_eq t, hv_eq t]
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rfl
        rw [hfun] at hc
        have hc' := hc.const_mul (1 / (R₂ * s₀))
        have hfun2 : (fun t : ℝ => (1 / (R₂ * s₀)) * ((R₂ * s₀) * (γw t 0 / γD t))) =
            fun t => γw t 0 / γD t := by
          funext t; field_simp [hR₂.ne', hs0_pos.ne']
        rw [hfun2] at hc'; simpa using hc'
      | 1 =>
        have hc : HasDerivAt (fun t : ℝ => F (z₀ + t • dz) 3) 0 0 := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        have hfun : (fun t : ℝ => F (z₀ + t • dz) 3) = fun t => (R₂ * s₀) * (γw t 1 / γD t) := by
          funext t
          dsimp only [F, sphereLocalFramedMap4D, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, γw, γD]
          rw [hu_eq t, hv_eq t]
          simp only [Matrix.cons_val]; rfl
        rw [hfun] at hc
        have hc' := hc.const_mul (1 / (R₂ * s₀))
        have hfun2 : (fun t : ℝ => (1 / (R₂ * s₀)) * ((R₂ * s₀) * (γw t 1 / γD t))) =
            fun t => γw t 1 / γD t := by
          funext t; field_simp [hR₂.ne', hs0_pos.ne']
        rw [hfun2] at hc'; simpa using hc'
      | 2 =>
        have hc : HasDerivAt (fun t : ℝ => F (z₀ + t • dz) 1) 0 0 := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        have hfun : (fun t : ℝ => F (z₀ + t • dz) 1) = fun t => 37 / 16 - (a₁ * s₀) * (γw t 2 / γD t) := by
          funext t
          dsimp only [F, sphereLocalFramedMap4D, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, γw, γD]
          rw [hu_eq t, hv_eq t]
          simp only [Matrix.cons_val_one]; rfl
        rw [hfun] at hc
        have hc' := ((hasDerivAt_const (0 : ℝ) (37 / 16 : ℝ)).fun_sub hc).const_mul (1 / (a₁ * s₀))
        have hfun2 : (fun t : ℝ => (1 / (a₁ * s₀)) * (37 / 16 - (37 / 16 - (a₁ * s₀) * (γw t 2 / γD t)))) =
            fun t => γw t 2 / γD t := by
          funext t; field_simp [ha₁.ne', hs0_pos.ne']; ring
        rw [hfun2] at hc'; simpa using hc'
    -- Therefore `w' j * γD 0 = γw 0 j * D'` for all `j : Fin 3`:
    have hw'_prop : ∀ j : Fin 3, w' j * γD 0 = γw 0 j * D' := fun j => by
      have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw'_d).div
        hD'_d hD0_pos.ne'
      have heq := hj.unique (hq_zero j)
      have hnum : w' j * γD 0 - γw 0 j * D' = 0 :=
        (div_eq_zero_iff.mp (by simpa using heq)).resolve_right (pow_ne_zero 2 hD0_pos.ne')
      linarith
    -- Differentiate `‖γw t‖² = 1` at `t = 0`: `∑ j, γw 0 j * w' j = 0`!
    have hnorm_eq : (fun t : ℝ => γw t 0 ^ 2 + γw t 1 ^ 2 + γw t 2 ^ 2) = fun _ => 1 := by
      funext t
      have hmem : γw t ∈ SphereS2 := by
        dsimp only [γw, sphereLocalParam4D]; split_ifs
        · exact sphereS2HemispherePlus_mem_sphere _
        · exact sphereS2HemisphereMinus_mem_sphere _
      have h := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp hmem)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hdot0 : γw 0 0 * w' 0 + γw 0 1 * w' 1 + γw 0 2 * w' 2 = 0 := by
      have hc : ∀ j : Fin 3, HasDerivAt (fun t => γw t j ^ 2) (2 * γw 0 j * w' j) 0 := fun j => by
        have h1 : HasDerivAt (fun t => γw t j) (w' j) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw'_d
        convert h1.pow 2 using 1; ring
      have hsum := ((hc 0).fun_add (hc 1)).fun_add (hc 2)
      rw [hnorm_eq] at hsum
      have heq := hsum.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      linarith
    -- Multiply `hdot0` by `γD 0`: `(γw 0 0² + γw 0 1² + γw 0 2²) * D' = 0`, so `D' = 0`!
    have hD'_zero : D' = 0 := by
      have hunit : γw 0 0 ^ 2 + γw 0 1 ^ 2 + γw 0 2 ^ 2 = 1 := congrFun hnorm_eq 0
      have hcalc2 : D' = γw 0 0 * (γw 0 0 * D') + γw 0 1 * (γw 0 1 * D') + γw 0 2 * (γw 0 2 * D') :=
        calc D' = (γw 0 0 ^ 2 + γw 0 1 ^ 2 + γw 0 2 ^ 2) * D' := by rw [hunit, one_mul]
          _ = γw 0 0 * (γw 0 0 * D') + γw 0 1 * (γw 0 1 * D') + γw 0 2 * (γw 0 2 * D') := by ring
      rw [← hw'_prop 0, ← hw'_prop 1, ← hw'_prop 2] at hcalc2
      have hcalc3 : D' = (γw 0 0 * w' 0 + γw 0 1 * w' 1 + γw 0 2 * w' 2) * γD 0 := by
        rw [hcalc2]; ring
      rw [hdot0, zero_mul] at hcalc3
      exact hcalc3
    have hw'_zero : w' = 0 := by
      ext j
      have hj := hw'_prop j
      rw [hD'_zero, mul_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_right hD0_pos.ne'
    -- Identify `w' = fderiv ℝ (sphereLocalParam4D w) u₀ du` and invoke `injective_fderiv_sphereLocalParam4D`!
    have hchain : HasDerivAt γw (fderiv ℝ (sphereLocalParam4D w) u₀ du) 0 := by
      have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D w) := by
        unfold sphereLocalParam4D; split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff
      have hl : HasDerivAt (fun t : ℝ => u₀ + t • du) du 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) u₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const du)
      have hp' : HasFDerivAt (sphereLocalParam4D w) (fderiv ℝ (sphereLocalParam4D w) u₀) (u₀ + (0 : ℝ) • du) := by
        simpa using (hp_cd.differentiable (by simp) u₀).hasFDerivAt
      exact hp'.comp_hasDerivAt (0 : ℝ) hl
    have hfd_zero : fderiv ℝ (sphereLocalParam4D w) u₀ du = 0 :=
      (hchain.unique hw'_d).trans hw'_zero
    exact injective_fderiv_sphereLocalParam4D w u₀ (hfd_zero.trans (map_zero _).symm)
  -- Reconstruct `dz = 0` from `du = 0` and `dv = 0`:
  have hpair : euc4ToEuc2Prod dz = (0, 0) := Prod.ext hdu_zero hdv_zero
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz, hpair]
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

end Part1SuperEllipsoidSignsAndJacobian

/-! ## Part 2 — Bounding 3-Ball `B³_m(η)` of `thinSuperEllipsoidSphere4D` & Explicit Nullhomotopy -/

section Part2SuperEllipsoidBall3D

/-- **Explicit Star-Convex Bounding 3-Ball `B³_m(η)` of `thinSuperEllipsoidSphere4D m η`** in `{x₀ = 0}`:
`B³_m(η) = {x : Euc4 | x 0 = 0 ∧ ((x 1 - 37/16) / a₁)^(2m) + ((x 2² + x 3²) / R₂²)ᵐ ≤ 1}`. -/
def thinSuperEllipsoidBall3D (m : ℕ) (η : ℝ) : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧
    ((x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) +
      ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) ^ m ≤ 1}

/-- The center `(0, 37/16, 0, 0)` lies in `thinSuperEllipsoidBall3D m η` for every `m ≥ 1`. -/
def thinSuperEllipsoidCenter : Euc4 :=
  WithLp.toLp 2 ![0, 37 / 16, 0, 0]

lemma thinSuperEllipsoidCenter_mem_ball3D {m : ℕ} {η : ℝ} (hm : 1 ≤ m) :
    thinSuperEllipsoidCenter ∈ thinSuperEllipsoidBall3D m η := by
  refine ⟨by simp [thinSuperEllipsoidCenter], ?_⟩
  simp [thinSuperEllipsoidCenter, zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0)]

/-- Exact boundary characterization: `Set.range (thinSuperEllipsoidSphere4D m η).core` equals the
superellipsoid level set `{x | x 0 = 0 ∧ gauge(x) = 1}` (hence lies in `thinSuperEllipsoidBall3D m η`). -/
theorem thinSuperEllipsoidSphere4D_core_eq_levelSet
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core =
      {x : Euc4 | x 0 = 0 ∧
        ((x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) +
          ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) ^ m = 1} := by
  let a₁ : ℝ := 11 / 16 + η / 2
  let R₂ : ℝ := 1 + η / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
  ext x; constructor
  · rintro ⟨w, rfl⟩
    have hid := superEllipsoid_unit_identity hm w.2
    refine ⟨by simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt], ?_⟩
    simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
      ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    set D := superEllipsoidDenom m w.1
    have h1 : ((37 / 16 - a₁ * (w.1 2 / D) - 37 / 16) / a₁) ^ (2 * m) = ((w.1 2 / D) ^ 2) ^ m := by
      have : (37 / 16 - a₁ * (w.1 2 / D) - 37 / 16) / a₁ = -(w.1 2 / D) := by field_simp [ha₁.ne']; ring
      rw [this, pow_mul, neg_sq]
    have h2 : ((R₂ * (w.1 0 / D)) ^ 2 + (R₂ * (w.1 1 / D)) ^ 2) / R₂ ^ 2 =
        (w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2 := by
      field_simp [hR₂.ne']
    change ((37 / 16 - a₁ * (w.1 2 / D) - 37 / 16) / a₁) ^ (2 * m) +
        (((R₂ * (w.1 0 / D)) ^ 2 + (R₂ * (w.1 1 / D)) ^ 2) / R₂ ^ 2) ^ m = 1
    rw [h1, h2, add_comm]; exact hid
  · rintro ⟨hx0, hEq⟩
    let y0 : ℝ := x 2 / R₂
    let y1 : ℝ := x 3 / R₂
    let y2 : ℝ := -(x 1 - 37 / 16) / a₁
    have hnorm_pos : 0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
      by_contra hle
      push Not at hle
      have hy0 : y0 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2]
      have hy1 : y1 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2]
      have hy2 : y2 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2]
      have hx2 : x 2 = 0 := (div_eq_zero_iff.mp hy0).resolve_right hR₂.ne'
      have hx3 : x 3 = 0 := (div_eq_zero_iff.mp hy1).resolve_right hR₂.ne'
      have hx1 : x 1 - 37 / 16 = 0 := by
        have := (div_eq_zero_iff.mp hy2).resolve_right ha₁.ne'; linarith
      rw [hx1, hx2, hx3] at hEq
      simp [zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0)] at hEq
    let ρ : ℝ := Real.sqrt (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hnorm_pos
    let w : SphereS2 := ⟨WithLp.toLp 2 ![y0 / ρ, y1 / ρ, y2 / ρ], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      have hsq : ρ ^ 2 = y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := Real.sq_sqrt hnorm_pos.le
      have hsum : (y0 / ρ) ^ 2 + (y1 / ρ) ^ 2 + (y2 / ρ) ^ 2 = 1 := by
        calc (y0 / ρ) ^ 2 + (y1 / ρ) ^ 2 + (y2 / ρ) ^ 2
            = (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) / ρ ^ 2 := by ring
          _ = ρ ^ 2 / ρ ^ 2 := by rw [hsq]
          _ = 1 := div_self (sq_pos_of_pos hρ_pos).ne'
      rw [hsum, Real.sqrt_one]⟩
    have hD : superEllipsoidDenom m w.1 = 1 / ρ := by
      have hpow := superEllipsoidDenom_pow_two_mul hm w.2
      have h1 : (w.1 0 ^ 2 + w.1 1 ^ 2) ^ m + (w.1 2 ^ 2) ^ m = (1 / ρ) ^ (2 * m) := by
        have hval : (w.1 0 ^ 2 + w.1 1 ^ 2) ^ m + (w.1 2 ^ 2) ^ m =
            ((y0 ^ 2 + y1 ^ 2) ^ m + (y2 ^ 2) ^ m) / ρ ^ (2 * m) := by
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          have hA : ((y0 / ρ) ^ 2 + (y1 / ρ) ^ 2) ^ m = (y0 ^ 2 + y1 ^ 2) ^ m / ρ ^ (2 * m) := by
            rw [show (y0 / ρ) ^ 2 + (y1 / ρ) ^ 2 = (y0 ^ 2 + y1 ^ 2) / ρ ^ 2 by ring, div_pow, ← pow_mul]
          have hB : ((y2 / ρ) ^ 2) ^ m = (y2 ^ 2) ^ m / ρ ^ (2 * m) := by
            rw [div_pow, div_pow, ← pow_mul ρ 2 m]
          rw [hA, hB, ← add_div]
        have hsum1 : (y0 ^ 2 + y1 ^ 2) ^ m + (y2 ^ 2) ^ m = 1 := by
          have ha : y0 ^ 2 + y1 ^ 2 = (x 2 ^ 2 + x 3 ^ 2) / R₂ ^ 2 := by
            dsimp only [y0, y1]; field_simp [hR₂.ne']
          have hb : (y2 ^ 2) ^ m = ((x 1 - 37 / 16) / a₁) ^ (2 * m) := by
            have : y2 ^ 2 = ((x 1 - 37 / 16) / a₁) ^ 2 := by dsimp only [y2]; ring
            rw [this, ← pow_mul]
          rw [ha, hb, add_comm]; exact hEq
        rw [hval, hsum1, div_pow, one_pow]
      rw [h1] at hpow
      exact (pow_left_inj₀ (superEllipsoidDenom_pos m w.1).le (div_nonneg zero_le_one hρ_pos.le)
        (by omega : 2 * m ≠ 0)).mp hpow
    refine ⟨w, ?_⟩
    ext i
    match i with
    | 0 => simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, hx0]
    | 1 =>
      simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one, hD]
      change 37 / 16 - a₁ * ((y2 / ρ) / (1 / ρ)) = x 1
      have hq : (y2 / ρ) / (1 / ρ) = y2 := by field_simp [hρ_pos.ne']
      rw [hq]; dsimp only [y2]; field_simp [ha₁.ne']; ring
    | 2 =>
      simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one, hD]
      change R₂ * ((y0 / ρ) / (1 / ρ)) = x 2
      have hq : (y0 / ρ) / (1 / ρ) = y0 := by field_simp [hρ_pos.ne']
      rw [hq]; dsimp only [y0]; field_simp [hR₂.ne']
    | 3 =>
      simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one, hD]
      change R₂ * ((y1 / ρ) / (1 / ρ)) = x 3
      have hq : (y1 / ρ) / (1 / ρ) = y1 := by field_simp [hρ_pos.ne']
      rw [hq]; dsimp only [y1]; field_simp [hR₂.ne']

/-- The ENTIRE bounding 3-ball `B³_m(η)` stays inside the arbitrarily thin box `thinBox η`! -/
theorem thinSuperEllipsoidBall3D_subset_thinBox
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) :
    thinSuperEllipsoidBall3D m η ⊆
      {x : Euc4 | |x 0| < η ∧ 13 / 8 - η < x 1 ∧ x 1 < 3 + η ∧ x 2 ^ 2 + x 3 ^ 2 < (1 + η) ^ 2} := by
  intro x ⟨hx0, hle⟩
  let a₁ : ℝ := 11 / 16 + η / 2
  let R₂ : ℝ := 1 + η / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
  have h1_le : ((x 1 - 37 / 16) / a₁) ^ (2 * m) ≤ 1 := by
    have hnn : 0 ≤ ((x 2 ^ 2 + x 3 ^ 2) / R₂ ^ 2) ^ m := pow_nonneg (by positivity) m
    linarith
  have h2_le : ((x 2 ^ 2 + x 3 ^ 2) / R₂ ^ 2) ^ m ≤ 1 := by
    have hnn : 0 ≤ ((x 1 - 37 / 16) / a₁) ^ (2 * m) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    linarith
  have hx1_sq : ((x 1 - 37 / 16) / a₁) ^ 2 ≤ 1 := by
    by_contra hgt; push Not at hgt
    rw [pow_mul] at h1_le
    have := one_lt_pow₀ hgt (by omega : m ≠ 0)
    linarith
  have hx1_abs : |x 1 - 37 / 16| ≤ a₁ := by
    have h1 : (x 1 - 37 / 16) ^ 2 ≤ a₁ ^ 2 := by
      rw [div_pow, div_le_one (sq_pos_of_pos ha₁)] at hx1_sq; exact hx1_sq
    rw [abs_le]; constructor <;> nlinarith
  have hx23_le : x 2 ^ 2 + x 3 ^ 2 ≤ R₂ ^ 2 := by
    have hq : (x 2 ^ 2 + x 3 ^ 2) / R₂ ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      have := one_lt_pow₀ hgt (by omega : m ≠ 0)
      linarith
    exact (div_le_one (sq_pos_of_pos hR₂)).mp hq
  refine ⟨by rw [hx0, abs_zero]; exact hη, ?_, ?_, ?_⟩
  · have := (abs_le.mp hx1_abs).1; dsimp only [a₁] at this; linarith
  · have := (abs_le.mp hx1_abs).2; dsimp only [a₁] at this; linarith
  · dsimp only [R₂] at hx23_le; nlinarith

/-- Star-convexity of `thinSuperEllipsoidBall3D m η` around `thinSuperEllipsoidCenter`:
scaling toward `(0, 37/16, 0, 0)` stays inside `thinSuperEllipsoidBall3D m η`! -/
theorem thinSuperEllipsoidBall3D_starConvex {m : ℕ} {η : ℝ} :
    StarConvex ℝ thinSuperEllipsoidCenter (thinSuperEllipsoidBall3D m η) := by
  intro x ⟨hx0, hle⟩ a b ha hb hab
  have hb_le1 : b ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · simp [thinSuperEllipsoidCenter, hx0]
  · have h1 : (a * (37 / 16 : ℝ) + b * x 1 - 37 / 16) / (11 / 16 + η / 2) =
        b * ((x 1 - 37 / 16) / (11 / 16 + η / 2)) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    have h2 : ((a * (0 : ℝ) + b * x 2) ^ 2 + (a * (0 : ℝ) + b * x 3) ^ 2) / (1 + η / 2) ^ 2 =
        b ^ 2 * ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) := by ring
    change ((a * (37 / 16 : ℝ) + b * x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) +
        (((a * (0 : ℝ) + b * x 2) ^ 2 + (a * (0 : ℝ) + b * x 3) ^ 2) / (1 + η / 2) ^ 2) ^ m ≤ 1
    rw [h1, h2, mul_pow, mul_pow, ← pow_mul, ← mul_add]
    have hbp : b ^ (2 * m) ≤ 1 := pow_le_one₀ hb hb_le1
    have hnn : 0 ≤ ((x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) +
        ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) ^ m := by
      have hA : 0 ≤ ((x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      have hB : 0 ≤ ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) ^ m := pow_nonneg (by positivity) m
      linarith
    calc b ^ (2 * m) * (((x 1 - 37 / 16) / (11 / 16 + η / 2)) ^ (2 * m) +
            ((x 2 ^ 2 + x 3 ^ 2) / (1 + η / 2) ^ 2) ^ m)
        ≤ 1 * 1 := mul_le_mul hbp hle hnn zero_le_one
      _ = 1 := one_mul 1

/-- **Explicit Nullhomotopy of `thinSuperEllipsoidSphere4D.core` Inside `thinSuperEllipsoidBall3D m η ⊆ thinBox η`**:
Straight-line contraction `(t, w) ↦ (1 - t) • core(w) + t • (0, 37/16, 0, 0)`. -/
theorem thinSuperEllipsoidSphere4D_nullhomotopic_in_thinBox
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    ∃ H : C(unitInterval × SphereS2, Euc4),
      (∀ w, H (0, w) = (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core w) ∧
      (∀ w, H (1, w) = thinSuperEllipsoidCenter) ∧
      (∀ p, H p ∈ thinSuperEllipsoidBall3D m η) ∧
      (∀ p, H p ∈ {x : Euc4 | |x 0| < η ∧ 13 / 8 - η < x 1 ∧ x 1 < 3 + η ∧ x 2 ^ 2 + x 3 ^ 2 < (1 + η) ^ 2}) := by
  let H : C(unitInterval × SphereS2, Euc4) :=
    ⟨fun p => (p.1 : ℝ) • thinSuperEllipsoidCenter + (1 - (p.1 : ℝ)) •
        (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core p.2,
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((thinSuperEllipsoidSphere4D m η hm hη hη_lt).core.continuous.comp continuous_snd))⟩
  have hmem : ∀ p, H p ∈ thinSuperEllipsoidBall3D m η := fun ⟨t, w⟩ => by
    have hw_ball : (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core w ∈ thinSuperEllipsoidBall3D m η := by
      have hlv := (thinSuperEllipsoidSphere4D_core_eq_levelSet hm hη hη_lt).subset ⟨w, rfl⟩
      exact ⟨hlv.1, hlv.2.le⟩
    exact thinSuperEllipsoidBall3D_starConvex hw_ball t.2.1 (sub_nonneg.mpr t.2.2) (by ring)
  refine ⟨H, fun w => by simp [H], fun w => by simp [H], hmem,
    fun p => thinSuperEllipsoidBall3D_subset_thinBox hm hη (hmem p)⟩

/-- **Exact Piercing Segment of `B³_m(η)` Through the Inner Whitney Disc**:
`whitneyInnerCoreEuc4 u.1 ∈ B³_m(η)` iff `u = (0, t)` with `1 - 4 η ≤ t ≤ 1` (entering through
`∂B³_m(η)` at the unique interior point `t = 1 - 4 η` and exiting through `∂D_inner` at `t = 1`)! -/
theorem thinSuperEllipsoidBall3D_inter_innerDisc_iff
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) (u : ClosedD2) :
    whitneyInnerCoreEuc4 u.1 ∈ thinSuperEllipsoidBall3D m η ↔
      u.1 0 = 0 ∧ 1 - 4 * η ≤ u.1 1 := by
  have hu1_le : u.1 1 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp u.2))).2
  let a₁ : ℝ := 11 / 16 + η / 2
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  constructor
  · rintro ⟨h0, hle⟩
    have hu0 : u.1 0 = 0 := by
      simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0; linarith
    refine ⟨hu0, ?_⟩
    simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, zero_div, zero_pow (by omega : m ≠ 0)] at hle
    have hsq : ((3 / 2 + 1 / 8 * u.1 1 - 37 / 16) / a₁) ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [pow_mul] at hle
      have := one_lt_pow₀ hgt (by omega : m ≠ 0); linarith
    have habs : |3 / 2 + 1 / 8 * u.1 1 - 37 / 16| ≤ a₁ := by
      rw [div_pow, div_le_one (sq_pos_of_pos ha₁)] at hsq
      rw [abs_le]; constructor <;> nlinarith
    have hlo := (abs_le.mp habs).1
    dsimp only [a₁] at hlo; linarith
  · rintro ⟨hu0, hu1_ge⟩
    refine ⟨by simp [whitneyInnerCoreEuc4, hu0], ?_⟩
    simp only [whitneyInnerCoreEuc4, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, zero_div, zero_pow (by omega : m ≠ 0)]
    have habs : |3 / 2 + 1 / 8 * u.1 1 - 37 / 16| ≤ a₁ := by
      rw [abs_le]; dsimp only [a₁]; constructor <;> linarith
    have hsq : ((3 / 2 + 1 / 8 * u.1 1 - 37 / 16) / a₁) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos ha₁)]
      have h := abs_le.mp habs; nlinarith [h.1, h.2, ha₁]
    rw [pow_mul]
    exact pow_le_one₀ (sq_nonneg _) hsq

end Part2SuperEllipsoidBall3D

/-! ## Part 3 — `CInfFramedSphere` Combinators, Hemisphere Chart Invariance of
`manifoldTransverseSign4D`, & Unconditional Opposite-Sign Parallel Pushoff Pairs -/

section Part3ParallelPushoffCancellation

/-- Conversion from `Core.SmoothOrientation4D M` to `Outer.SmoothOrientation 4 M`. -/
def _root_.Poincare4DModern.Core.SmoothOrientation4D.toSmoothOrientation
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) : SmoothOrientation 4 M where
  chartSign := orient.chartSign
  chartSign_eq_pm_one := orient.chartSign_eq_pm_one
  chartSign_compat := orient.chartSign_compat
  chartSign_locallyConstant := orient.chartSign_locallyConstant

/-- Linear reflection `(w₀, w₁, w₂) ↦ (-w₀, w₁, w₂)` on `Euc 3` (orientation-reversing on `S²`!). -/
def reflectX0Euc3CLE : Euc 3 ≃L[ℝ] Euc 3 :=
  let f : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun w => WithLp.toLp 2 ![-w 0, w 1, w 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  (LinearEquiv.ofLinearMap f f
    (LinearMap.ext fun w => by ext i; fin_cases i <;> simp [f])
    (LinearMap.ext fun w => by ext i; fin_cases i <;> simp [f])).toContinuousLinearEquiv

private lemma reflectX0Euc3CLE_mem_sphere (w : SphereS2) : reflectX0Euc3CLE w.1 ∈ SphereS2 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h := mem_sphere_zero_iff_norm.mp w.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h
  simpa [reflectX0Euc3CLE, Real.norm_eq_abs, sq_abs] using h

/-- Induced orientation-reversing involution on `SphereS2`: `(w₀, w₁, w₂) ↦ (-w₀, w₁, w₂)`. -/
def reflectX0SphereS2 : SphereS2 ≃ₜ SphereS2 where
  toFun w := ⟨reflectX0Euc3CLE w.1, reflectX0Euc3CLE_mem_sphere w⟩
  invFun w := ⟨reflectX0Euc3CLE w.1, reflectX0Euc3CLE_mem_sphere w⟩
  left_inv w := Subtype.ext (by ext i; fin_cases i <;> simp [reflectX0Euc3CLE])
  right_inv w := Subtype.ext (by ext i; fin_cases i <;> simp [reflectX0Euc3CLE])
  continuous_toFun := (reflectX0Euc3CLE.continuous.comp continuous_subtype_val).subtype_mk reflectX0Euc3CLE_mem_sphere
  continuous_invFun := (reflectX0Euc3CLE.continuous.comp continuous_subtype_val).subtype_mk reflectX0Euc3CLE_mem_sphere

/-- **Orientation-Reversed `CInfFramedSphere`**: composes the `S²` factor with `reflectX0SphereS2`. -/
def _root_.Poincare4DModern.Core.CInfFramedSphere.reverseOrient
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) : CInfFramedSphere M K where
  framing := ⟨fun p => g.framing (reflectX0SphereS2 p.1, p.2),
    g.framing.continuous.comp ((reflectX0SphereS2.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectX0SphereS2 w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (reflectX0SphereS2 p.1, p.2)
    let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (reflectX0SphereS2 q.1, q.2)
    have hf_cont : Continuous f := (reflectX0SphereS2.continuous.comp continuous_fst).prodMk continuous_snd
    refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
    have h1 := hU_inj ha hb hEq
    have h1_fst : reflectX0SphereS2 a.1 = reflectX0SphereS2 b.1 := congrArg Prod.fst h1
    have h1_snd := congrArg Prod.snd h1
    exact Prod.ext (reflectX0SphereS2.injective h1_fst) h1_snd
  extMap := fun p => g.extMap (reflectX0Euc3CLE p.1, p.2)
  contMDiff_extMap := g.contMDiff_extMap.comp
    ((reflectX0Euc3CLE.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  extMap_eq := fun w v => g.extMap_eq (reflectX0SphereS2 w) v

@[simp] lemma _root_.Poincare4DModern.Core.CInfFramedSphere.reverseOrient_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (w : SphereS2) :
    g.reverseOrient.core w = g.core (reflectX0SphereS2 w) := rfl

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.reverseOrient_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) :
    Set.range g.reverseOrient.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectX0SphereS2 w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩; refine ⟨(reflectX0SphereS2 w, v), ?_⟩
    change g.framing (reflectX0SphereS2 (reflectX0SphereS2 w), v) = g.framing (w, v)
    rw [show reflectX0SphereS2 (reflectX0SphereS2 w) = w from reflectX0SphereS2.left_inv w]

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.reverseOrient_framing_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {g : CInfFramedSphere M K} (hg : Function.Injective g.framing) :
    Function.Injective g.reverseOrient.framing := fun a b hEq => by
  have h1 := hg hEq
  have h1_fst : reflectX0SphereS2 a.1 = reflectX0SphereS2 b.1 := congrArg Prod.fst h1
  have h1_snd : a.2 = b.2 := by simpa using congrArg Prod.snd h1
  exact Prod.ext (reflectX0SphereS2.injective h1_fst) h1_snd

/-- Block linear map `(z₀, z₁, z₂, z₃) ↦ (z₀, z₁, -z₂, z₃)` on `Euc4` (`det = -1`). -/
private def reflectRightX0Euc4CLE : Euc4 ≃L[ℝ] Euc4 := reflectX2Euc4CLE

/-- **Exact Sign Flip for `CInfFramedSphere.reverseOrient`**:
Reversing the orientation of `g` negates `manifoldTransverseSign4D` on the right! -/
theorem manifoldTransverseSign4D_reverseOrient_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (g : CInfFramedSphere M K) (α : Euc 2 → M) (x : Euc 2) (y : SphereS2) :
    manifoldTransverseSign4D orient α (sphereLocalCoreMap4D g.reverseOrient y)
      x (sphereLocalCoord4D y) =
    -manifoldTransverseSign4D orient α (sphereLocalCoreMap4D g (reflectX0SphereS2 y))
      x (sphereLocalCoord4D (reflectX0SphereS2 y)) := by
  have hy2 : (reflectX0SphereS2 y).1 2 = y.1 2 := by simp [reflectX0SphereS2, reflectX0Euc3CLE]
  have hcoord : reflectX0Euc2CLE (sphereLocalCoord4D y) = sphereLocalCoord4D (reflectX0SphereS2 y) := by
    by_cases hy : 0 ≤ y.1 2
    · ext j; match j with
      | 0 => simp [reflectX0Euc2CLE, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy, neg_div]
      | 1 => simp [reflectX0Euc2CLE, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy]
    · ext j; match j with
      | 0 => simp [reflectX0Euc2CLE, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy, neg_div]
      | 1 => simp [reflectX0Euc2CLE, sphereLocalCoord4D, reflectX0SphereS2, reflectX0Euc3CLE, hy]
  have hmap : sphereLocalCoreMap4D g.reverseOrient y =
      sphereLocalCoreMap4D g (reflectX0SphereS2 y) ∘ reflectX0Euc2CLE := by
    funext u
    change g.extMap (reflectX0Euc3CLE (sphereLocalParam4D y u), 0) =
      g.extMap (sphereLocalParam4D (reflectX0SphereS2 y) (reflectX0Euc2CLE u), 0)
    congr 2
    have hrx0 : (reflectX0Euc2CLE u) 0 = -u 0 := by simp [reflectX0Euc2CLE]
    have hrx1 : (reflectX0Euc2CLE u) 1 = u 1 := by simp [reflectX0Euc2CLE]
    by_cases hy : 0 ≤ y.1 2
    · have hden : stereoDenom (reflectX0Euc2CLE u) = stereoDenom u := by
        simp [stereoDenom, reflectX0Euc2CLE]
      ext i; match i with
      | 0 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx0, neg_div]
      | 1 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx1]
      | 2 => simp [sphereLocalParam4D, hy, hy2, sphereS2HemispherePlus, reflectX0Euc3CLE, hden, hrx0, hrx1]
    · have hden : stereoDenom (WithLp.toLp 2 ![(reflectX0Euc2CLE u) 0, -(reflectX0Euc2CLE u) 1]) =
          stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        simp [stereoDenom, reflectX0Euc2CLE]
      have hrx3 : ∀ w : Euc 3, reflectX0Euc3CLE w = WithLp.toLp 2 ![-w 0, w 1, w 2] := fun _ => rfl
      ext i; match i with
      | 0 =>
        rw [hrx3]
        simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [hden, hrx0]; ring
      | 1 =>
        rw [hrx3]
        simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hden, hrx1]
      | 2 =>
        rw [hrx3]
        simp only [sphereLocalParam4D, hy, hy2, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hden, hrx0, hrx1]; ring
  dsimp only [manifoldTransverseSign4D]
  rw [← mul_neg]
  congr 1
  let e := chartAt Euc4 (α x)
  have hcomp_eq : e ∘ sphereLocalCoreMap4D g.reverseOrient y =
      (e ∘ sphereLocalCoreMap4D g (reflectX0SphereS2 y)) ∘ reflectX0Euc2CLE := by
    rw [hmap]; rfl
  have hfd_eq : fderiv ℝ (e ∘ sphereLocalCoreMap4D g.reverseOrient y) (sphereLocalCoord4D y) =
      (fderiv ℝ (e ∘ sphereLocalCoreMap4D g (reflectX0SphereS2 y))
        (sphereLocalCoord4D (reflectX0SphereS2 y))).comp (reflectX0Euc2CLE : Euc 2 →L[ℝ] Euc 2) := by
    rw [hcomp_eq, reflectX0Euc2CLE.comp_right_fderiv, hcoord]
  have htd_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ sphereLocalCoreMap4D g.reverseOrient y) x (sphereLocalCoord4D y) =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ sphereLocalCoreMap4D g (reflectX0SphereS2 y)) x
        (sphereLocalCoord4D (reflectX0SphereS2 y))).comp
        (reflectRightX0Euc4CLE : Euc4 →L[ℝ] Euc4) := by
    ext z i
    simp only [transverseDiffMap, hfd_eq, add_apply, ContinuousLinearMap.comp_apply]
    have hL : projLeft (show 2 + 2 = 4 by norm_num) ((reflectRightX0Euc4CLE : Euc4 →L[ℝ] Euc4) z) =
        projLeft (show 2 + 2 = 4 by norm_num) z := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, reflectRightX0Euc4CLE, reflectX2Euc4CLE]
    have hR : projRight (show 2 + 2 = 4 by norm_num) ((reflectRightX0Euc4CLE : Euc4 →L[ℝ] Euc4) z) =
        (reflectX0Euc2CLE : Euc 2 →L[ℝ] Euc 2) (projRight (show 2 + 2 = 4 by norm_num) z) := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, reflectRightX0Euc4CLE, reflectX2Euc4CLE,
        reflectX0Euc2CLE]
    rw [hL, hR]
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ sphereLocalCoreMap4D g.reverseOrient y) x (sphereLocalCoord4D y)).toLinearMap =
      -LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
        (e ∘ sphereLocalCoreMap4D g (reflectX0SphereS2 y)) x
        (sphereLocalCoord4D (reflectX0SphereS2 y))).toLinearMap := by
    rw [htd_eq]
    change LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp
      (reflectRightX0Euc4CLE : Euc4 →L[ℝ] Euc4).toLinearMap) = _
    rw [LinearMap.det_comp, show reflectRightX0Euc4CLE = reflectX2Euc4CLE from rfl, det_reflectX2Euc4CLE]
    ring
  unfold transverseSign
  rw [hdet_eq]
  set d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α)
    (e ∘ sphereLocalCoreMap4D g (reflectX0SphereS2 y)) x
    (sphereLocalCoord4D (reflectX0SphereS2 y))).toLinearMap
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · have h1 : 0 < -d := neg_pos.mpr hlt
    have h2 : ¬ (0 < d) := not_lt.mpr hlt.le
    simp [h1, h2, hlt]
  · simp [heq]
  · have h1 : ¬ (0 < -d) := not_lt.mpr (neg_nonpos.mpr hgt.le)
    have h2 : -d < 0 := neg_lt_zero.mpr hgt
    simp [h1, h2, hgt]

/-- **Shifted-Frame Parallel Pushoff `CInfFramedSphere`**:
Turns any normal offset `v₀ ∈ Euc 2` with radius `r₀ > 0` (`‖v₀‖ + r₀ ≤ 1`) into a genuine
`CInfFramedSphere M K` whose `core` is `g.parallelPushoff ⟨v₀, ...⟩` and whose full framed tube
lies inside `Set.range g.framing`! -/
def _root_.Poincare4DModern.Core.CInfFramedSphere.shiftFrame
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    CInfFramedSphere M K :=
  let hmem : ∀ v : ClosedD2, v₀ + r₀ • v.1 ∈ ClosedD2 := fun v => by
    change v₀ + r₀ • v.1 ∈ Metric.closedBall (0 : Euc 2) 1
    rw [mem_closedBall_zero_iff]
    calc ‖v₀ + r₀ • v.1‖ ≤ ‖v₀‖ + ‖r₀ • v.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r₀ * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v₀‖ + r₀ * 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, hr₀]
      _ ≤ 1 := by linarith
  let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨v₀ + r₀ • q.2.1, hmem q.2⟩)
  have hf_cont : Continuous f := continuous_fst.prodMk
    ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul r₀)).subtype_mk
      (fun q => hmem q.2))
  { framing := ⟨fun p => g.framing (f p), g.framing.continuous.comp hf_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨f p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU_nhds, hU_inj⟩ := g.locally_injective (f p)
      refine ⟨f ⁻¹' U, hf_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha b hb hEq => ?_⟩
      have h1 : f a = f b := hU_inj ha hb hEq
      have h2 : a.1 = b.1 := by simpa [f] using congrArg Prod.fst h1
      have h3 : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
      have h4 : r₀ • a.2.1 = r₀ • b.2.1 := add_left_cancel h3
      exact Prod.ext h2 (Subtype.ext (smul_right_injective (Euc 2) hr₀.ne' h4))
    extMap := fun p => g.extMap (p.1, v₀ + r₀ • p.2)
    contMDiff_extMap := g.contMDiff_extMap.comp
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r₀)) :
        ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (p.1, v₀ + r₀ • p.2))).contMDiff
    extMap_eq := fun w v => g.extMap_eq w ⟨v₀ + r₀ • v.1, hmem v⟩ }

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.shiftFrame_core_eq_parallelPushoff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    (g.shiftFrame v₀ r₀ hr₀ hball).core =
      g.parallelPushoff ⟨v₀, mem_closedBall_zero_iff.mpr (by linarith)⟩ := by
  apply ContinuousMap.ext; intro w
  change g.framing (w, ⟨v₀ + r₀ • 0, _⟩) = g.framing (w, ⟨v₀, _⟩)
  congr 2; apply Subtype.ext; simp

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.shiftFrame_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Set.range (g.shiftFrame v₀ r₀ hr₀ hball).framing ⊆ Set.range g.framing := by
  rintro _ ⟨⟨w, v⟩, rfl⟩
  dsimp only [CInfFramedSphere.shiftFrame]
  exact ⟨_, rfl⟩

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.shiftFrame_framing_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {g : CInfFramedSphere M K} (hg : Function.Injective g.framing)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Function.Injective (g.shiftFrame v₀ r₀ hr₀ hball).framing := fun a b hEq => by
  dsimp only [CInfFramedSphere.shiftFrame, ContinuousMap.coe_mk] at hEq
  have h1 := hg hEq
  have h2 : a.1 = b.1 := by simpa using congrArg Prod.fst h1
  have h3 : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  exact Prod.ext h2 (Subtype.ext (smul_right_injective (Euc 2) hr₀.ne' (add_left_cancel h3)))

lemma _root_.Poincare4DModern.Core.CInfFramedSphere.shiftFrame_disjoint_of_sep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {g : CInfFramedSphere M K} (hg : Function.Injective g.framing)
    {v₁ v₂ : Euc 2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁ : ‖v₁‖ + r₁ ≤ 1) (hb₂ : ‖v₂‖ + r₂ ≤ 1) (hsep : r₁ + r₂ < ‖v₁ - v₂‖) :
    Disjoint (Set.range (g.shiftFrame v₁ r₁ hr₁ hb₁).framing)
             (Set.range (g.shiftFrame v₂ r₂ hr₂ hb₂).framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w₁, u₁⟩, rfl⟩ ⟨⟨w₂, u₂⟩, hEq⟩
  dsimp only [CInfFramedSphere.shiftFrame, ContinuousMap.coe_mk] at hEq
  have h1 := hg hEq.symm
  have h2 : v₁ + r₁ • u₁.1 = v₂ + r₂ • u₂.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  have hdiff : v₁ - v₂ = r₂ • u₂.1 - r₁ • u₁.1 := by
    have := congrArg (fun x : Euc 2 => x - v₂ - r₁ • u₁.1) h2
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have hle : ‖v₁ - v₂‖ ≤ r₁ + r₂ := by
    rw [hdiff]
    calc ‖r₂ • u₂.1 - r₁ • u₁.1‖ ≤ ‖r₂ • u₂.1‖ + ‖r₁ • u₁.1‖ := norm_sub_le _ _
      _ = r₂ * ‖u₂.1‖ + r₁ * ‖u₁.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂]
      _ ≤ r₂ * 1 + r₁ * 1 := by
          nlinarith [mem_closedBall_zero_iff.mp u₁.2, mem_closedBall_zero_iff.mp u₂.2, hr₁, hr₂]
      _ = r₁ + r₂ := by ring
  linarith

/-- **Holomorphic Inversion Determinant (`z ↦ 1/z` on `ℝ² \ {0}`)**:
The transition map `invStereo2 (u₀, u₁) = (u₀ / (u₀² + u₁²), -u₁ / (u₀² + u₁²))` between
`sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented` has strictly positive Jacobian
determinant `1 / (u₀² + u₁²)² > 0` EVERYWHERE on `Euc 2 \ {0}`! -/
private def invStereo2 (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / (u 0 ^ 2 + u 1 ^ 2), -u 1 / (u 0 ^ 2 + u 1 ^ 2)]

private lemma invStereo2_det_pos {u : Euc 2} (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    0 < LinearMap.det (fderiv ℝ invStereo2 u).toLinearMap := by
  let r2 : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hr2_pos : 0 < r2 := lt_of_le_of_ne (by positivity) hu.symm
  let A : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![
        ((u 1 ^ 2 - u 0 ^ 2) * v 0 - (2 * u 0 * u 1) * v 1) / r2 ^ 2,
        ((2 * u 0 * u 1) * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / r2 ^ 2]
      map_add' := fun v w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by ext j; fin_cases j <;> simp <;> ring }
  have hfd : HasFDerivAt invStereo2 A u := by
    have hp0 : HasFDerivAt (fun x : Euc 2 => (x 0 : ℝ)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun x : Euc 2 => (x 1 : ℝ)) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hsq0 : HasFDerivAt (fun x : Euc 2 => (x 0 : ℝ) ^ 2)
        ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) u := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hp0 hp0
      have hfn : (fun x : Euc 2 => (x 0 : ℝ) ^ 2) =
          (fun x : Euc 2 => (x 0 : ℝ)) * (fun x : Euc 2 => (x 0 : ℝ)) := by
        funext x; exact sq (x 0)
      rw [hfn]
      convert h using 1
      ext v; simp; ring
    have hsq1 : HasFDerivAt (fun x : Euc 2 => (x 1 : ℝ) ^ 2)
        ((2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hp1 hp1
      have hfn : (fun x : Euc 2 => (x 1 : ℝ) ^ 2) =
          (fun x : Euc 2 => (x 1 : ℝ)) * (fun x : Euc 2 => (x 1 : ℝ)) := by
        funext x; exact sq (x 1)
      rw [hfn]
      convert h using 1
      ext v; simp; ring
    have hr2_d := hsq0.fun_add hsq1
    have hinv : HasFDerivAt (fun x : Euc 2 => ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)⁻¹)
        ((-(r2 ^ 2)⁻¹) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) u := by
      have h1 : HasFDerivAt (fun t : ℝ => t⁻¹) ((-(r2 ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) r2 := by
        have h := (hasDerivAt_inv (x := r2) hu).hasFDerivAt
        have hEq : ContinuousLinearMap.toSpanSingleton ℝ (-(r2 ^ 2)⁻¹) =
            (-(r2 ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
          ext; simp
        rwa [hEq] at h
      have h2 := HasFDerivAt.comp (𝕜 := ℝ) u h1 hr2_d
      have hEq2 : ((-(r2 ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ).comp
          ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) =
          (-(r2 ^ 2)⁻¹) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by
        ext v; simp; ring
      rwa [hEq2] at h2
    have hq0 : HasFDerivAt (fun x : Euc 2 => (x 0 : ℝ) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).comp A) u := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hp0 hinv
      have hfn : (fun x : Euc 2 => (x 0 : ℝ) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)) =
          (fun x : Euc 2 => (x 0 : ℝ)) * (fun x : Euc 2 => ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)⁻¹) := by
        funext x; exact div_eq_mul_inv _ _
      rw [hfn]
      have hEq : (u 0 : ℝ) • ((-(r2 ^ 2)⁻¹) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) +
          ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).comp A := by
        ext v; simp [A, r2]; field_simp [hu]; ring
      rwa [hEq] at h
    have hq1 : HasFDerivAt (fun x : Euc 2 => -(x 1 : ℝ) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2))
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).comp A) u := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hp1.fun_neg hinv
      have hfn : (fun x : Euc 2 => -(x 1 : ℝ) / ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)) =
          (fun x : Euc 2 => -(x 1 : ℝ)) * (fun x : Euc 2 => ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)⁻¹) := by
        funext x; exact div_eq_mul_inv _ _
      rw [hfn]
      have hEq : (-(u 1 : ℝ)) • ((-(r2 ^ 2)⁻¹) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (2 * u 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) +
          ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2)⁻¹ • -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).comp A := by
        ext v; simp [A, r2]; field_simp [hu]; ring
      rwa [hEq] at h
    have hpi : HasFDerivAt (fun x : Euc 2 => ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -x 1 / (x 0 ^ 2 + x 1 ^ 2)])
        (ContinuousLinearMap.pi fun j : Fin 2 =>
          (EuclideanSpace.proj (𝕜 := ℝ) j).comp A) u := by
      rw [hasFDerivAt_pi]
      intro j
      match j with
      | 0 => exact hq0
      | 1 => exact hq1
    have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp u hpi
    have hfun_eq : invStereo2 =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ∘
          fun x : Euc 2 => ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -x 1 / (x 0 ^ 2 + x 1 ^ 2)] := by
      funext v; ext j; fin_cases j <;> simp [invStereo2]
    have hA_eq : A =
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).comp
          (ContinuousLinearMap.pi fun j : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) j).comp A) := by
      ext v j; fin_cases j <;> simp
    rw [hfun_eq, hA_eq]
    exact hcomp
  rw [hfd.fderiv]
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B2]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix B2 B2 A.toLinearMap 0 0 = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 := by
    rw [LinearMap.toMatrix_apply]; change A (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = _
    simp [A, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix B2 B2 A.toLinearMap 0 1 = -(2 * u 0 * u 1) / r2 ^ 2 := by
    rw [LinearMap.toMatrix_apply]; change A (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = _
    simp [A, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix B2 B2 A.toLinearMap 1 0 = (2 * u 0 * u 1) / r2 ^ 2 := by
    rw [LinearMap.toMatrix_apply]; change A (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = _
    simp [A, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix B2 B2 A.toLinearMap 1 1 = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 := by
    rw [LinearMap.toMatrix_apply]; change A (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = _
    simp [A, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h10, h11]
  have hval : ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) -
      (-(2 * u 0 * u 1) / r2 ^ 2) * ((2 * u 0 * u 1) / r2 ^ 2) = 1 / r2 ^ 2 := by
    dsimp only [r2]; field_simp [hu]; ring
  rw [hval]; positivity

private lemma sphereS2HemisphereMinusOriented_invStereo2 {u : Euc 2} (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    sphereS2HemisphereMinusOriented (invStereo2 u) = sphereS2HemispherePlus u := by
  let r2 : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hst : stereoDenom (WithLp.toLp 2 ![(invStereo2 u) 0, -(invStereo2 u) 1]) = stereoDenom u / r2 := by
    simp only [stereoDenom, invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [r2]; field_simp [hu]; ring
  ext i
  match i with
  | 0 =>
    change 2 * (invStereo2 u) 0 / stereoDenom (WithLp.toLp 2 ![(invStereo2 u) 0, -(invStereo2 u) 1]) =
      2 * u 0 / stereoDenom u
    rw [hst]; simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    dsimp only [r2]; field_simp [hu, (stereoDenom_pos u).ne']
  | 1 =>
    change 2 * (-(invStereo2 u) 1) / stereoDenom (WithLp.toLp 2 ![(invStereo2 u) 0, -(invStereo2 u) 1]) =
      2 * u 1 / stereoDenom u
    rw [hst]; simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    dsimp only [r2]; field_simp [hu, (stereoDenom_pos u).ne']
  | 2 =>
    change ((invStereo2 u) 0 ^ 2 + (-(invStereo2 u) 1) ^ 2 - 1) /
        stereoDenom (WithLp.toLp 2 ![(invStereo2 u) 0, -(invStereo2 u) 1]) =
      (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u
    rw [hst]; simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [r2]; field_simp [hu, (stereoDenom_pos u).ne']; ring

private lemma invStereo2_invStereo2 {u : Euc 2} (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) :
    invStereo2 (invStereo2 u) = u := by
  have hr : (invStereo2 u) 0 ^ 2 + (invStereo2 u) 1 ^ 2 = 1 / (u 0 ^ 2 + u 1 ^ 2) := by
    simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hu]
  ext j
  match j with
  | 0 =>
    change (invStereo2 u) 0 / ((invStereo2 u) 0 ^ 2 + (invStereo2 u) 1 ^ 2) = u 0
    rw [hr]; simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hu]
  | 1 =>
    change -(invStereo2 u) 1 / ((invStereo2 u) 0 ^ 2 + (invStereo2 u) 1 ^ 2) = u 1
    rw [hr]; simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hu]

private lemma det_block2x2_id2 (a b c d : ℝ) :
    Matrix.det (![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℝ) =
      a * d - b * c := by
  let A : Matrix (Fin (Nat.succ 3)) (Fin (Nat.succ 3)) ℝ :=
    ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  change Matrix.det A = a * d - b * c
  rw [Matrix.det_succ_row_zero]
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  simp [A, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Matrix.cons_val_succ, hs12]; ring

/-- Helper: multiplying the left or right factor of `transverseSign` by a diffeomorphism `τ : Euc 2 → Euc 2`
with `det (fderiv ℝ τ x) > 0` leaves `transverseSign` unchanged! -/
private lemma transverseSign_comp_posDet_left
    {f₁ f₂ : Euc 2 → Euc4} {τ : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₁ : DifferentiableAt ℝ f₁ (τ x₁)) (hτ : DifferentiableAt ℝ τ x₁)
    (hdet_pos : 0 < LinearMap.det (fderiv ℝ τ x₁).toLinearMap) :
    transverseSign (rfl : 2 + 2 = 4) (f₁ ∘ τ) f₂ x₁ x₂ =
      transverseSign (rfl : 2 + 2 = 4) f₁ f₂ (τ x₁) x₂ := by
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let T4 : Euc4 →L[ℝ] Euc4 :=
    (inlEuc (rfl : 2 + 2 = 4)).comp ((fderiv ℝ τ x₁).comp (projLeft (rfl : 2 + 2 = 4))) +
    (inrEuc (rfl : 2 + 2 = 4)).comp (projRight (rfl : 2 + 2 = 4))
  have htd : transverseDiffMap (rfl : 2 + 2 = 4) (f₁ ∘ τ) f₂ x₁ x₂ =
      (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ (τ x₁) x₂).comp T4 := by
    ext z i
    simp only [transverseDiffMap, fderiv_comp x₁ hf₁ hτ, T4, add_apply,
      ContinuousLinearMap.comp_apply, map_add, projLeft_inlEuc, projRight_inlEuc,
      projLeft_inrEuc, projRight_inrEuc, map_zero, add_zero, zero_add]
  have hT4_det : LinearMap.det T4.toLinearMap = LinearMap.det (fderiv ℝ τ x₁).toLinearMap := by
    rw [← LinearMap.det_toMatrix B4, ← LinearMap.det_toMatrix B2]
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix B2 B2 (fderiv ℝ τ x₁).toLinearMap
    have hinl_coord : ∀ (v : Euc 2) (i : Fin 4),
        (inlEuc (rfl : 2 + 2 = 4) v) i = match i with | 0 => v 0 | 1 => v 1 | 2 => 0 | 3 => 0 := by
      intro v i
      match i with
      | 0 => exact (congrFun (congrArg WithLp.ofLp (projLeft_inlEuc (rfl : 2 + 2 = 4) v)) 0)
      | 1 => exact (congrFun (congrArg WithLp.ofLp (projLeft_inlEuc (rfl : 2 + 2 = 4) v)) 1)
      | 2 => exact (congrFun (congrArg WithLp.ofLp (projRight_inlEuc (rfl : 2 + 2 = 4) v)) 0)
      | 3 => exact (congrFun (congrArg WithLp.ofLp (projRight_inlEuc (rfl : 2 + 2 = 4) v)) 1)
    have hinr_coord : ∀ (v : Euc 2) (i : Fin 4),
        (inrEuc (rfl : 2 + 2 = 4) v) i = match i with | 0 => 0 | 1 => 0 | 2 => v 0 | 3 => v 1 := by
      intro v i
      match i with
      | 0 => exact (congrFun (congrArg WithLp.ofLp (projLeft_inrEuc (rfl : 2 + 2 = 4) v)) 0)
      | 1 => exact (congrFun (congrArg WithLp.ofLp (projLeft_inrEuc (rfl : 2 + 2 = 4) v)) 1)
      | 2 => exact (congrFun (congrArg WithLp.ofLp (projRight_inrEuc (rfl : 2 + 2 = 4) v)) 0)
      | 3 => exact (congrFun (congrArg WithLp.ofLp (projRight_inrEuc (rfl : 2 + 2 = 4) v)) 1)
    have hM4 : LinearMap.toMatrix B4 B4 T4.toLinearMap =
        ![![M2 0 0, M2 0 1, 0, 0], ![M2 1 0, M2 1 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change (inlEuc (rfl : 2 + 2 = 4) (fderiv ℝ τ x₁ (projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ j))) +
        inrEuc (rfl : 2 + 2 = 4) (projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ j))) i = _
      match j with
      | 0 =>
        have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
            EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
          ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
        have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 0) = 0 := by
          ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
        rw [hL, hR, (inrEuc (rfl : 2 + 2 = 4)).map_zero, add_zero, hinl_coord]
        match i with
        | 0 => simp [M2, LinearMap.toMatrix_apply, B2]
        | 1 => simp [M2, LinearMap.toMatrix_apply, B2]
        | 2 => simp
        | 3 => simp
      | 1 =>
        have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 1) =
            EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
          ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
        have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 1) = 0 := by
          ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
        rw [hL, hR, (inrEuc (rfl : 2 + 2 = 4)).map_zero, add_zero, hinl_coord]
        match i with
        | 0 => simp [M2, LinearMap.toMatrix_apply, B2]
        | 1 => simp [M2, LinearMap.toMatrix_apply, B2]
        | 2 => simp
        | 3 => simp
      | 2 =>
        have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
          ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
        have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
            EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
          ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
        rw [hL, hR, (fderiv ℝ τ x₁).map_zero, (inlEuc (rfl : 2 + 2 = 4)).map_zero, zero_add, hinr_coord]
        match i with
        | 0 => simp
        | 1 => simp
        | 2 => simp [EuclideanSpace.basisFun_apply]
        | 3 => simp [EuclideanSpace.basisFun_apply]
      | 3 =>
        have hL : projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 3) = 0 := by
          ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, EuclideanSpace.basisFun_apply]
        have hR : projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ 3) =
            EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
          ext a; fin_cases a <;> simp [projRight, prodEucEquiv, EuclideanSpace.basisFun_apply]
        rw [hL, hR, (fderiv ℝ τ x₁).map_zero, (inlEuc (rfl : 2 + 2 = 4)).map_zero, zero_add, hinr_coord]
        match i with
        | 0 => simp
        | 1 => simp
        | 2 => simp [EuclideanSpace.basisFun_apply]
        | 3 => simp [EuclideanSpace.basisFun_apply]
    rw [hM4, det_block2x2_id2]
    exact (Matrix.det_fin_two M2).symm
  unfold transverseSign
  rw [htd]
  change (if 0 < LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp T4.toLinearMap) then 1
    else if LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp T4.toLinearMap) < 0 then -1 else 0) = _
  rw [LinearMap.det_comp, hT4_det]
  set d := LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ (τ x₁) x₂).toLinearMap
  set t := LinearMap.det (fderiv ℝ τ x₁).toLinearMap
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · have h1 : d * t < 0 := mul_neg_of_neg_of_pos hlt hdet_pos
    simp [not_lt.mpr h1.le, h1, not_lt.mpr hlt.le, hlt]
  · simp [heq]
  · have h1 : 0 < d * t := mul_pos hgt hdet_pos
    simp [h1, hgt]

/-- **Hemisphere Chart Invariance of `manifoldTransverseSign4D`**:
If `y, y₀ : SphereS2` and `u : Euc 2` satisfy `sphereLocalParam4D y₀ u = y.1`, then the
4D transverse sign using the chart centered at `y₀` (evaluated at `u`) equals the canonical
`sphereLocalCoreMap4D` sign centered at `y` (evaluated at `sphereLocalCoord4D y`)! -/
theorem manifoldTransverseSign4D_sphereLocalParam4D_invariant_left
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : CInfFramedSphere M K)
    {y₀ y : SphereS2} {u : Euc 2} (hy : sphereLocalParam4D y₀ u = y.1)
    (β : Euc 2 → M) (w : Euc 2) :
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y₀) β u w =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D g y) β (sphereLocalCoord4D y) w := by
  have hpt : sphereLocalCoreMap4D g y₀ u = sphereLocalCoreMap4D g y (sphereLocalCoord4D y) := by
    rw [sphereLocalCoreMap4D_apply_coord g y]
    change g.extMap (sphereLocalParam4D y₀ u, 0) = g.core y
    rw [hy]; exact g.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
  dsimp only [manifoldTransverseSign4D]
  rw [hpt]
  congr 1
  let e := chartAt Euc4 (sphereLocalCoreMap4D g y (sphereLocalCoord4D y))
  have hsame : ∀ (h_same : (0 ≤ y₀.1 2 ↔ 0 ≤ y.1 2)),
      transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ sphereLocalCoreMap4D g y₀) (e ∘ β) u w =
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ sphereLocalCoreMap4D g y) (e ∘ β)
          (sphereLocalCoord4D y) w := fun h_same => by
    have hmap : sphereLocalCoreMap4D g y₀ = sphereLocalCoreMap4D g y := by
      funext v; simp [sphereLocalCoreMap4D, sphereLocalParam4D, h_same]
    have hu_eq : u = sphereLocalCoord4D y := by
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hy1 : 0 ≤ y.1 2 := h_same.mp hy0
        have hhy : sphereS2HemispherePlus u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom u := stereoDenom_pos u
        have h1y2 : 1 + y.1 2 = 2 / stereoDenom u := by
          rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
        ext j
        match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hst.ne']
      · have hy1 : ¬ (0 ≤ y.1 2) := fun h => hy0 (h_same.mpr h)
        have hhy : sphereS2HemisphereMinusOriented u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
        have h1y2 : 1 - y.1 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
          rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
        ext j
        match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
    rw [hmap, hu_eq]
  by_cases hy0 : 0 ≤ y₀.1 2 <;> by_cases hy1 : 0 ≤ y.1 2
  · exact hsame ⟨fun _ => hy1, fun _ => hy0⟩
  · -- `y₀` northern, `y` southern: `u ≠ 0`, transition is `invStereo2` with `det > 0`!
    have hhy : sphereS2HemispherePlus u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
    have hu_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hy2 : y.1 2 = 1 := by
        rw [← hhy]; simp [sphereS2HemispherePlus, stereoDenom, hu0, hu1]
      linarith
    have hinv_eq : invStereo2 u = sphereLocalCoord4D y := by
      have hst : 0 < stereoDenom u := stereoDenom_pos u
      have h1y2 : 1 - y.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom u := by
        rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
      ext j
      match j with
      | 0 =>
        simp only [invStereo2, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hu_ne, hst.ne']
      | 1 =>
        simp only [invStereo2, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hu_ne, hst.ne']
    have hev : (e ∘ sphereLocalCoreMap4D g y₀) =ᶠ[𝓝 u]
        ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) := by
      have hopen : IsOpen {v : Euc 2 | v 0 ^ 2 + v 1 ^ 2 ≠ 0} :=
        isOpen_ne.preimage ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)))
      filter_upwards [hopen.mem_nhds hu_ne] with v hv
      change e (g.extMap (sphereLocalParam4D y₀ v, 0)) = e (g.extMap (sphereLocalParam4D y (invStereo2 v), 0))
      simp only [sphereLocalParam4D, hy0, hy1, ↓reduceIte, sphereS2HemisphereMinusOriented_invStereo2 hv]
    have hf_diff : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D g y) (invStereo2 u) := by
      rw [hinv_eq]
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g y) (sphereLocalCoord4D y) := by
        have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
          have hEq : sphereLocalParam4D y = sphereS2HemisphereMinus ∘ reflectX1Euc2CLE := by
            funext v; simp [sphereLocalParam4D, hy1, sphereS2HemisphereMinusOriented, reflectX1Euc2CLE]
          rw [hEq]
          exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff
        exact (g.contMDiff_extMap.comp (hp_cd.prodMk contDiff_const).contMDiff).contMDiffAt
      have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (sphereLocalCoreMap4D g y (sphereLocalCoord4D y)) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc4))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ invStereo2 u := by
      have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
      have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
      have hr : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) u := (hp0.pow 2).add (hp1.pow 2)
      have h0 : DifferentiableAt ℝ (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2)) u :=
        (hp0.div hr hu_ne).differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun x : Euc 2 => -x 1 / (x 0 ^ 2 + x 1 ^ 2)) u :=
        (hp1.neg.div hr hu_ne).differentiableAt (by simp)
      have hpi : DifferentiableAt ℝ (fun x : Euc 2 => ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -x 1 / (x 0 ^ 2 + x 1 ^ 2)]) u :=
        differentiableAt_pi.mpr fun j => match j with | 0 => h0 | 1 => h1
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiableAt.comp u hpi
    have hfd_eq : fderiv ℝ (e ∘ sphereLocalCoreMap4D g y₀) u =
        fderiv ℝ ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) u := hev.fderiv_eq
    have hsign_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ sphereLocalCoreMap4D g y₀) (e ∘ β) u w =
        transverseSign (rfl : 2 + 2 = 4) ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) (e ∘ β) u w := by
      unfold transverseSign transverseDiffMap; rw [hfd_eq]
    rw [hsign_eq, transverseSign_comp_posDet_left hf_diff hinv_diff (invStereo2_det_pos hu_ne), hinv_eq]
  · -- `y₀` southern, `y` northern: symmetric via `invStereo2`!
    have hhy : sphereS2HemisphereMinusOriented u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
    have hu_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hy2 : y.1 2 = -1 := by
        rw [← hhy]; simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, hu0, hu1]
      linarith
    have hinv_eq : invStereo2 u = sphereLocalCoord4D y := by
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
      have h1y2 : 1 + y.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
          WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
      ext j
      match j with
      | 0 =>
        simp only [invStereo2, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
      | 1 =>
        simp only [invStereo2, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
    have hev : (e ∘ sphereLocalCoreMap4D g y₀) =ᶠ[𝓝 u]
        ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) := by
      have hopen : IsOpen {v : Euc 2 | v 0 ^ 2 + v 1 ^ 2 ≠ 0} :=
        isOpen_ne.preimage ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)))
      filter_upwards [hopen.mem_nhds hu_ne] with v hv
      change e (g.extMap (sphereLocalParam4D y₀ v, 0)) = e (g.extMap (sphereLocalParam4D y (invStereo2 v), 0))
      have hv' : (invStereo2 v) 0 ^ 2 + (invStereo2 v) 1 ^ 2 ≠ 0 := by
        have hr : (invStereo2 v) 0 ^ 2 + (invStereo2 v) 1 ^ 2 = 1 / (v 0 ^ 2 + v 1 ^ 2) := by
          simp only [invStereo2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hv]
        rw [hr]; exact one_div_ne_zero hv
      have hsph := sphereS2HemisphereMinusOriented_invStereo2 hv'
      rw [invStereo2_invStereo2 hv] at hsph
      simp only [sphereLocalParam4D, hy0, hy1, ↓reduceIte, hsph]
    have hf_diff : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D g y) (invStereo2 u) := by
      rw [hinv_eq]
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g y) (sphereLocalCoord4D y) := by
        have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
          have hEq : sphereLocalParam4D y = sphereS2HemispherePlus := by
            funext v; simp [sphereLocalParam4D, hy1]
          rw [hEq]
          exact contDiff_sphereS2HemispherePlus
        exact (g.contMDiff_extMap.comp (hp_cd.prodMk contDiff_const).contMDiff).contMDiffAt
      have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (sphereLocalCoreMap4D g y (sphereLocalCoord4D y)) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc4))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ invStereo2 u := by
      have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
      have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
      have hr : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) u := (hp0.pow 2).add (hp1.pow 2)
      have h0 : DifferentiableAt ℝ (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2)) u :=
        (hp0.div hr hu_ne).differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun x : Euc 2 => -x 1 / (x 0 ^ 2 + x 1 ^ 2)) u :=
        (hp1.neg.div hr hu_ne).differentiableAt (by simp)
      have hpi : DifferentiableAt ℝ (fun x : Euc 2 => ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -x 1 / (x 0 ^ 2 + x 1 ^ 2)]) u :=
        differentiableAt_pi.mpr fun j => match j with | 0 => h0 | 1 => h1
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiableAt.comp u hpi
    have hfd_eq : fderiv ℝ (e ∘ sphereLocalCoreMap4D g y₀) u =
        fderiv ℝ ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) u := hev.fderiv_eq
    have hsign_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ sphereLocalCoreMap4D g y₀) (e ∘ β) u w =
        transverseSign (rfl : 2 + 2 = 4) ((e ∘ sphereLocalCoreMap4D g y) ∘ invStereo2) (e ∘ β) u w := by
      unfold transverseSign transverseDiffMap; rw [hfd_eq]
    rw [hsign_eq, transverseSign_comp_posDet_left hf_diff hinv_diff (invStereo2_det_pos hu_ne), hinv_eq]
  · exact hsame ⟨fun h => False.elim (hy0 h), fun h => False.elim (hy1 h)⟩

/-- Right-hand chart invariance of `manifoldTransverseSign4D` at a coincidence point
(3-line corollary of `manifoldTransverseSign4D_sphereLocalParam4D_invariant_left` + `transverseSign_swap_4d`)! -/
theorem manifoldTransverseSign4D_sphereLocalParam4D_invariant_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (T : CInfFramedSphere M K)
    {α : Euc 2 → M} {x : Euc 2} {y₀ y : SphereS2} {w : Euc 2}
    (hy : sphereLocalParam4D y₀ w = y.1)
    (hEq : α x = T.core y) :
    manifoldTransverseSign4D orient α (sphereLocalCoreMap4D T y₀) x w =
      manifoldTransverseSign4D orient α (sphereLocalCoreMap4D T y) x (sphereLocalCoord4D y) := by
  have hEq1 : α x = sphereLocalCoreMap4D T y₀ w := by
    rw [hEq]; change T.core y = T.extMap (sphereLocalParam4D y₀ w, 0)
    rw [hy]; exact (T.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hEq2 : α x = sphereLocalCoreMap4D T y (sphereLocalCoord4D y) := by
    rw [hEq, sphereLocalCoreMap4D_apply_coord T y]
  have hswap1 : manifoldTransverseSign4D orient α (sphereLocalCoreMap4D T y₀) x w =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D T y₀) α w x := by
    dsimp only [manifoldTransverseSign4D]; rw [hEq1, transverseSign_swap_4d]
  have hswap2 : manifoldTransverseSign4D orient α (sphereLocalCoreMap4D T y) x (sphereLocalCoord4D y) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D T y) α (sphereLocalCoord4D y) x := by
    dsimp only [manifoldTransverseSign4D]; rw [hEq2, transverseSign_swap_4d]
  rw [hswap1, hswap2]
  exact manifoldTransverseSign4D_sphereLocalParam4D_invariant_left orient T hy α x

/-- Helper: composing the left factor of `transverseSign` with `reflectX1Euc2CLE` negates `transverseSign`. -/
private lemma transverseSign_comp_reflectX1_left
    {f₁ f₂ : Euc 2 → Euc4} {x₁ x₂ : Euc 2} :
    transverseSign (rfl : 2 + 2 = 4) (f₁ ∘ reflectX1Euc2CLE) f₂ x₁ x₂ =
      -transverseSign (rfl : 2 + 2 = 4) f₁ f₂ (reflectX1Euc2CLE x₁) x₂ := by
  let Rf : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, -z 1, z 2, z 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  let R : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofLinearMap Rf Rf
      (LinearMap.ext fun z => by ext i; fin_cases i <;> simp [Rf])
      (LinearMap.ext fun z => by ext i; fin_cases i <;> simp [Rf])).toContinuousLinearEquiv
  have hdetR : LinearMap.det (R : Euc4 →L[ℝ] Euc4).toLinearMap = -1 := by
    let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B4]
    have hM : LinearMap.toMatrix B4 B4 (R : Euc4 →L[ℝ] Euc4).toLinearMap =
        Matrix.diagonal ![(1 : ℝ), -1, 1, 1] := by
      ext i j; rw [LinearMap.toMatrix_apply]
      change (R (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
      fin_cases i <;> fin_cases j <;> simp [R, Rf, EuclideanSpace.basisFun_apply]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  have htd : transverseDiffMap (rfl : 2 + 2 = 4) (f₁ ∘ reflectX1Euc2CLE) f₂ x₁ x₂ =
      (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ (reflectX1Euc2CLE x₁) x₂).comp (R : Euc4 →L[ℝ] Euc4) := by
    ext z i
    simp only [transverseDiffMap, reflectX1Euc2CLE.comp_right_fderiv, add_apply,
      ContinuousLinearMap.comp_apply]
    have hL : projLeft (rfl : 2 + 2 = 4) ((R : Euc4 →L[ℝ] Euc4) z) =
        (reflectX1Euc2CLE : Euc 2 →L[ℝ] Euc 2) (projLeft (rfl : 2 + 2 = 4) z) := by
      ext a; fin_cases a <;> simp [projLeft, prodEucEquiv, R, Rf, reflectX1Euc2CLE]
    have hR : projRight (rfl : 2 + 2 = 4) ((R : Euc4 →L[ℝ] Euc4) z) = projRight (rfl : 2 + 2 = 4) z := by
      ext a; fin_cases a <;> simp [projRight, prodEucEquiv, R, Rf]
    rw [hL, hR]
  unfold transverseSign
  rw [htd]
  change (if 0 < LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp (R : Euc4 →L[ℝ] Euc4).toLinearMap) then 1
    else if LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp (R : Euc4 →L[ℝ] Euc4).toLinearMap) < 0 then -1 else 0) = _
  rw [LinearMap.det_comp, hdetR, mul_neg_one]
  set d := LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ (reflectX1Euc2CLE x₁) x₂).toLinearMap
  rcases lt_trichotomy d 0 with hlt | heq | hgt
  · simp [neg_pos.mpr hlt, not_lt.mpr hlt.le, hlt]
  · simp [heq]
  · simp [not_lt.mpr (neg_nonpos.mpr hgt.le), neg_lt_zero.mpr hgt, hgt]

/-- Exact relation between `manifoldTransverseSign4D` (with `sphereLocalCoreMap4D`) at `(q₁, q₂)` and
`manifoldTransverseSign` (with `cinfSphereLocalPushoffMap` / `cinfSphereLocalCoreMap`) at `(u, w)`
for any coincidence point `(g.shiftFrame v₀ r₀ ...).core q₁ = T.core q₂`! -/
private lemma hemisphere_cinf_vs_4D_sign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (g T : CInfFramedSphere M K) (y₁ y₂ : SphereS2) (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hball : ‖v₀‖ + r₀ ≤ 1) (u w : Euc 2) (q₁ q₂ : SphereS2)
    (hq₁ : sphereLocalHemisphereSub y₁ u = q₁) (hq₂ : sphereLocalHemisphereSub y₂ w = q₂)
    (hEq : (g.shiftFrame v₀ r₀ hr₀ hball).core q₁ = T.core q₂) :
    manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) q₁) (sphereLocalCoreMap4D T q₂)
        (sphereLocalCoord4D q₁) (sphereLocalCoord4D q₂) =
      (if 0 ≤ y₁.1 2 then (1 : ℤ) else -1) * (if 0 ≤ y₂.1 2 then (1 : ℤ) else -1) *
        manifoldTransverseSign orient.toSmoothOrientation (rfl : 2 + 2 = 4)
          (cinfSphereLocalPushoffMap g y₁ v₀) (cinfSphereLocalCoreMap T y₂) u w := by
  let u' : Euc 2 := if 0 ≤ y₁.1 2 then u else reflectX1Euc2CLE u
  let w' : Euc 2 := if 0 ≤ y₂.1 2 then w else reflectX1Euc2CLE w
  have hq₁_4D : sphereLocalParam4D y₁ u' = q₁.1 := by
    rw [← hq₁]; by_cases h1 : 0 ≤ y₁.1 2
    · simp [u', sphereLocalParam4D, sphereLocalHemisphereSub, sphereLocalHemisphere, h1]
    · simp only [u', sphereLocalParam4D, sphereLocalHemisphereSub, sphereLocalHemisphere, h1, ↓reduceIte,
        sphereS2HemisphereMinusOriented]
      congr 1; ext j; fin_cases j <;> simp [reflectX1Euc2CLE]
  have hq₂_4D : sphereLocalParam4D y₂ w' = q₂.1 := by
    rw [← hq₂]; by_cases h2 : 0 ≤ y₂.1 2
    · simp [w', sphereLocalParam4D, sphereLocalHemisphereSub, sphereLocalHemisphere, h2]
    · simp only [w', sphereLocalParam4D, sphereLocalHemisphereSub, sphereLocalHemisphere, h2, ↓reduceIte,
        sphereS2HemisphereMinusOriented]
      congr 1; ext j; fin_cases j <;> simp [reflectX1Euc2CLE]
  have hpt1 : sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) y₁ u' = T.core q₂ := by
    rw [← hEq]; change g.extMap (sphereLocalParam4D y₁ u', v₀ + r₀ • 0) =
      (g.shiftFrame v₀ r₀ hr₀ hball).core q₁
    rw [hq₁_4D]
    exact (g.shiftFrame v₀ r₀ hr₀ hball).extMap_eq q₁ ⟨0, mem_closedBall_self zero_le_one⟩
  rw [← manifoldTransverseSign4D_sphereLocalParam4D_invariant_left orient
    (g.shiftFrame v₀ r₀ hr₀ hball) hq₁_4D]
  rw [← manifoldTransverseSign4D_sphereLocalParam4D_invariant_right orient T hq₂_4D hpt1]
  have hα_val : sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) y₁ u' =
      cinfSphereLocalPushoffMap g y₁ v₀ u := by
    change g.extMap (sphereLocalParam4D y₁ u', v₀ + r₀ • 0) =
      g.extMap ((sphereLocalHemisphereSub y₁ u).1, v₀)
    rw [hq₁_4D, hq₁, smul_zero, add_zero]
  dsimp only [manifoldTransverseSign4D, manifoldTransverseSign, SmoothOrientation4D.toSmoothOrientation]
  rw [hα_val]
  let e := chartAt Euc4 (cinfSphereLocalPushoffMap g y₁ v₀ u)
  have hleft_step : ∀ (β : Euc 2 → Euc4) (b : Euc 2),
      transverseSign (rfl : 2 + 2 = 4) (e ∘ sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) y₁) β u' b =
      (if 0 ≤ y₁.1 2 then (1 : ℤ) else -1) *
        transverseSign (rfl : 2 + 2 = 4) (e ∘ cinfSphereLocalPushoffMap g y₁ v₀) β u b := by
    intro β b
    by_cases h1 : 0 ≤ y₁.1 2
    · have hmap : e ∘ sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) y₁ =
          e ∘ cinfSphereLocalPushoffMap g y₁ v₀ := by
        funext z; simp [sphereLocalCoreMap4D, CInfFramedSphere.shiftFrame,
          sphereLocalParam4D, cinfSphereLocalPushoffMap, sphereLocalHemisphere, h1]
      simp [h1, u', hmap]
    · have hmap : e ∘ sphereLocalCoreMap4D (g.shiftFrame v₀ r₀ hr₀ hball) y₁ =
          (e ∘ cinfSphereLocalPushoffMap g y₁ v₀) ∘ reflectX1Euc2CLE := by
        funext z
        change e (g.extMap (sphereLocalParam4D y₁ z, v₀ + r₀ • 0)) =
          e (g.extMap (sphereLocalHemisphere y₁ (reflectX1Euc2CLE z), v₀))
        simp only [sphereLocalParam4D, sphereLocalHemisphere, h1, ↓reduceIte,
          sphereS2HemisphereMinusOriented, smul_zero, add_zero]
        rfl
      have href : reflectX1Euc2CLE u' = u := by
        simp only [u', h1, ↓reduceIte]; ext j; fin_cases j <;> simp [reflectX1Euc2CLE]
      simp only [h1, ↓reduceIte, neg_one_mul]
      rw [hmap, transverseSign_comp_reflectX1_left, href]
  have hright_step : ∀ (α : Euc 2 → Euc4) (a : Euc 2),
      transverseSign (rfl : 2 + 2 = 4) α (e ∘ sphereLocalCoreMap4D T y₂) a w' =
      (if 0 ≤ y₂.1 2 then (1 : ℤ) else -1) *
        transverseSign (rfl : 2 + 2 = 4) α (e ∘ cinfSphereLocalCoreMap T y₂) a w := by
    intro α a
    rw [transverseSign_swap_4d (f₁ := e ∘ sphereLocalCoreMap4D T y₂),
      transverseSign_swap_4d (f₁ := e ∘ cinfSphereLocalCoreMap T y₂)]
    by_cases h2 : 0 ≤ y₂.1 2
    · have hmap : e ∘ sphereLocalCoreMap4D T y₂ = e ∘ cinfSphereLocalCoreMap T y₂ := by
        funext z; simp [sphereLocalCoreMap4D, sphereLocalParam4D, cinfSphereLocalCoreMap, h2]
      simp [h2, w', hmap]
    · have hmap : e ∘ sphereLocalCoreMap4D T y₂ = (e ∘ cinfSphereLocalCoreMap T y₂) ∘ reflectX1Euc2CLE := by
        funext z
        simp [sphereLocalCoreMap4D, sphereLocalParam4D, cinfSphereLocalCoreMap, h2,
          sphereS2HemisphereMinusOriented, reflectX1Euc2CLE]
      have href : reflectX1Euc2CLE w' = w := by
        simp only [w', h2, ↓reduceIte]; ext j; fin_cases j <;> simp [reflectX1Euc2CLE]
      simp only [h2, ↓reduceIte, neg_one_mul]
      rw [hmap, transverseSign_comp_reflectX1_left, href]
  rw [hleft_step, hright_step]
  ring

/-- **Unconditional Opposite-Sign Parallel Pushoff Pair Theorem (`exists_oppositeSign_parallelPushoff_cinfPair_4d`)**:
Given ANY smooth oriented 4-manifold `M` (`orient : SmoothOrientation4D M`), ANY embedded framed
2-sphere `g : CInfFramedSphere M K` (`Function.Injective g.framing`), finitely many closed other
sets `S_other : Fin k → Set M` disjoint from `Set.range g.core`, and finitely many smooth target
2-spheres `T : Fin m → CInfFramedSphere M K` meeting `g.core` transversely (finite intersections):
UNCONDITIONALLY constructs TWO genuine embedded `CInfFramedSphere M K`s `(gPos, gNeg)` such that:
1. Both framed tubes lie inside `Set.range g.framing` (inheriting control diameter `< δ` automatically!),
2. Both `gPos.framing` and `gNeg.framing` are globally injective and **disjoint from each other**,
   **disjoint from `Set.range g.core`**, and **disjoint from EVERY `S_other r`**!
3. For EVERY target sphere `T b`:
   - Both coincidence sets `{p | gPos.core p.1 = (T b).core p.2}` and `{p | gNeg.core p.1 = (T b).core p.2}`
     are finite and in exact bijection with `{p | g.core p.1 = (T b).core p.2}`,
   - Every coincidence point has non-vanishing `manifoldTransverseSign4D`, AND
   - **THE COMBINED SIGNED ALGEBRAIC INTERSECTION SUM IS IDENTICALLY ZERO**:
     `(∑ p : InterPos b, sign4D gPos (T b) p) + (∑ q : InterNeg b, sign4D gNeg (T b) q) = 0`!! -/
theorem exists_oppositeSign_parallelPushoff_cinfPair_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_inj : Function.Injective g.framing)
    {k : ℕ} (S_other : Fin k → Set M)
    (hS_closed : ∀ r, IsClosed (S_other r))
    (hS_disj : ∀ r, Disjoint (Set.range g.core) (S_other r))
    {m : ℕ} (T : Fin m → CInfFramedSphere M K)
    (hfin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | g.core p.1 = (T b).core p.2}.Finite)
    (htr : ∀ (b : Fin m) (x y : SphereS2), g.core x = (T b).core y →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D g x) (sphereLocalCoreMap4D (T b) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) :
    ∃ (gPos gNeg : CInfFramedSphere M K),
      Set.range gPos.framing ⊆ Set.range g.framing ∧
      Set.range gNeg.framing ⊆ Set.range g.framing ∧
      Function.Injective gPos.framing ∧
      Function.Injective gNeg.framing ∧
      Disjoint (Set.range gPos.framing) (Set.range gNeg.framing) ∧
      Disjoint (Set.range gPos.framing) (Set.range g.core) ∧
      Disjoint (Set.range gNeg.framing) (Set.range g.core) ∧
      (∀ r : Fin k, Disjoint (Set.range gPos.core) (S_other r)) ∧
      (∀ r : Fin k, Disjoint (Set.range gNeg.core) (S_other r)) ∧
      ∀ b : Fin m,
        ∃ (hfinP : {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2}.Finite)
          (hfinN : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2}.Finite),
          (∀ p : SphereS2 × SphereS2, gPos.core p.1 = (T b).core p.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos p.1) (sphereLocalCoreMap4D (T b) p.2)
              (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : SphereS2 × SphereS2, gNeg.core p.1 = (T b).core p.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg p.1) (sphereLocalCoreMap4D (T b) p.2)
              (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} := hfinP.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} := hfinN.fintype
           (∑ p : {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos p.1.1) (sphereLocalCoreMap4D (T b) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg q.1.1) (sphereLocalCoreMap4D (T b) q.1.2)
                (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  classical
  have htr_cinf : ∀ (b : Fin m) (x y : SphereS2), g.core x = (T b).core y →
      IsManifoldTransverseAt 4 (cinfSphereLocalCoreMap g x) (cinfSphereLocalCoreMap (T b) y)
        (sphereLocalCoord x) (sphereLocalCoord y) := fun b x y hEq =>
    isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero orient g (T b) hEq (htr b x y hEq)
  obtain ⟨ρ, hρ_pos, hpers⟩ := exists_parallel_pushoff_transverse_persistence_4d
    orient.toSmoothOrientation orient.chartSign_locallyConstant g hg_inj S_other hS_closed hS_disj T htr_cinf
  let ρ₁ : ℝ := min ρ 1
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos one_pos
  have hρ₁_le_ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁_le_1 : ρ₁ ≤ 1 := min_le_right _ _
  let v₁ : Euc 2 := WithLp.toLp 2 ![ρ₁ / 4, 0]
  let v₂ : Euc 2 := WithLp.toLp 2 ![3 * ρ₁ / 4, 0]
  let r₀ : ℝ := ρ₁ / 8
  have hr₀_pos : 0 < r₀ := by positivity
  have hv₁_norm : ‖v₁‖ = ρ₁ / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq (by positivity)
  have hv₂_norm : ‖v₂‖ = 3 * ρ₁ / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq (by positivity)
  have hb₁ : ‖v₁‖ + r₀ ≤ 1 := by rw [hv₁_norm]; dsimp only [r₀]; linarith
  have hb₂ : ‖v₂‖ + r₀ ≤ 1 := by rw [hv₂_norm]; dsimp only [r₀]; linarith
  have hsep : r₀ + r₀ < ‖v₁ - v₂‖ := by
    have hdiff : ‖v₁ - v₂‖ = ρ₁ / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [v₁, v₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have h1 : (ρ₁ / 4 - 3 * ρ₁ / 4) ^ 2 = (ρ₁ / 2) ^ 2 := by ring
      rw [h1]; exact Real.sqrt_sq (by positivity)
    rw [hdiff]; dsimp only [r₀]; linarith
  let gPos : CInfFramedSphere M K := g.shiftFrame v₁ r₀ hr₀_pos hb₁
  let gNeg0 : CInfFramedSphere M K := g.shiftFrame v₂ r₀ hr₀_pos hb₂
  let gNeg : CInfFramedSphere M K := gNeg0.reverseOrient
  have hdisj_core1 : Disjoint (Set.range gPos.framing) (Set.range g.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨w₁, u₁⟩, rfl⟩ ⟨w₂, hEq⟩
    dsimp only [gPos, CInfFramedSphere.shiftFrame, FramedImmersedSphere.core, ContinuousMap.coe_mk] at hEq
    have h1 := hg_inj hEq.symm
    have h2 : v₁ + r₀ • u₁.1 = 0 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
    have h3 : ‖v₁‖ = ‖-(r₀ • u₁.1)‖ := by congr 1; exact eq_neg_of_add_eq_zero_left h2
    rw [hv₁_norm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos] at h3
    have hu : ‖u₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u₁.2
    dsimp only [r₀] at h3; nlinarith
  have hdisj_core2 : Disjoint (Set.range gNeg.framing) (Set.range g.core) := by
    rw [gNeg0.reverseOrient_range_framing, Set.disjoint_left]
    rintro _ ⟨⟨w₁, u₁⟩, rfl⟩ ⟨w₂, hEq⟩
    dsimp only [gNeg0, CInfFramedSphere.shiftFrame, FramedImmersedSphere.core, ContinuousMap.coe_mk] at hEq
    have h1 := hg_inj hEq.symm
    have h2 : v₂ + r₀ • u₁.1 = 0 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
    have h3 : ‖v₂‖ = ‖-(r₀ • u₁.1)‖ := by congr 1; exact eq_neg_of_add_eq_zero_left h2
    rw [hv₂_norm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos] at h3
    have hu : ‖u₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u₁.2
    dsimp only [r₀] at h3; nlinarith
  let v₁D : ClosedD2 := ⟨v₁, mem_closedBall_zero_iff.mpr (by rw [hv₁_norm]; linarith)⟩
  let v₂D : ClosedD2 := ⟨v₂, mem_closedBall_zero_iff.mpr (by rw [hv₂_norm]; linarith)⟩
  obtain ⟨_, hS1, hT1⟩ := hpers v₁D (by show 0 < ‖v₁‖; rw [hv₁_norm]; positivity)
    (by show ‖v₁‖ < ρ; rw [hv₁_norm]; linarith)
  obtain ⟨_, hS2, hT2⟩ := hpers v₂D (by show 0 < ‖v₂‖; rw [hv₂_norm]; positivity)
    (by show ‖v₂‖ < ρ; rw [hv₂_norm]; linarith)
  refine ⟨gPos, gNeg, g.shiftFrame_range_subset v₁ r₀ hr₀_pos hb₁,
    (gNeg0.reverseOrient_range_framing.trans_subset (g.shiftFrame_range_subset v₂ r₀ hr₀_pos hb₂)),
    g.shiftFrame_framing_inj hg_inj v₁ r₀ hr₀_pos hb₁,
    gNeg0.reverseOrient_framing_inj (g.shiftFrame_framing_inj hg_inj v₂ r₀ hr₀_pos hb₂),
    (g.shiftFrame_disjoint_of_sep hg_inj hr₀_pos hr₀_pos hb₁ hb₂ hsep).mono_right
      gNeg0.reverseOrient_range_framing.subset,
    hdisj_core1, hdisj_core2,
    fun r => by rw [g.shiftFrame_core_eq_parallelPushoff]; exact hS1 r,
    fun r => by
      have hsub : Set.range gNeg.core ⊆ Set.range (g.parallelPushoff v₂D) := by
        rintro _ ⟨w, rfl⟩
        rw [CInfFramedSphere.reverseOrient_core, g.shiftFrame_core_eq_parallelPushoff]
        exact ⟨reflectX0SphereS2 w, rfl⟩
      exact (hS2 r).mono_left hsub,
    fun b => ?_⟩
  obtain ⟨e₁, he₁⟩ := hT1 b
  obtain ⟨e₂, he₂⟩ := hT2 b
  have : Fintype {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2} := (hfin b).fintype
  let eRef : {p : SphereS2 × SphereS2 // g.parallelPushoff v₂D p.1 = (T b).core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} :=
    { toFun := fun q => ⟨(reflectX0SphereS2 q.1.1, q.1.2), by
        change gNeg0.core (reflectX0SphereS2 (reflectX0SphereS2 q.1.1)) = (T b).core q.1.2
        rw [show reflectX0SphereS2 (reflectX0SphereS2 q.1.1) = q.1.1 from reflectX0SphereS2.left_inv _,
          g.shiftFrame_core_eq_parallelPushoff]; exact q.2⟩
      invFun := fun q => ⟨(reflectX0SphereS2 q.1.1, q.1.2), by
        rw [← g.shiftFrame_core_eq_parallelPushoff v₂ r₀ hr₀_pos hb₂]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (reflectX0SphereS2.left_inv _) rfl)
      right_inv := fun q => Subtype.ext (Prod.ext (reflectX0SphereS2.left_inv _) rfl) }
  let eP : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} :=
    e₁.trans (Equiv.subtypeEquivRight fun p => by
      simp only [Set.mem_ofPred_eq, gPos, g.shiftFrame_core_eq_parallelPushoff]; rfl)
  let eN : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} :=
    e₂.trans eRef
  have hfinP : {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eP)
  have hfinN : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eN)
  have hsignP : ∀ p : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos (eP p).1.1)
        (sphereLocalCoreMap4D (T b) (eP p).1.2)
        (sphereLocalCoord4D (eP p).1.1) (sphereLocalCoord4D (eP p).1.2) =
      (if 0 ≤ p.1.1.1 2 then (1 : ℤ) else -1) * (if 0 ≤ p.1.2.1 2 then (1 : ℤ) else -1) *
        manifoldTransverseSign orient.toSmoothOrientation (rfl : 2 + 2 = 4)
          (cinfSphereLocalCoreMap g p.1.1) (cinfSphereLocalCoreMap (T b) p.1.2)
          (sphereLocalCoord p.1.1) (sphereLocalCoord p.1.2) := by
    intro p
    obtain ⟨u, w, hq₁, hq₂, _, hsign_eq⟩ := he₁ p
    have h1 := hemisphere_cinf_vs_4D_sign orient g (T b) p.1.1 p.1.2 v₁ r₀ hr₀_pos hb₁ u w
      (e₁ p).1.1 (e₁ p).1.2 hq₁ hq₂ (by rw [g.shiftFrame_core_eq_parallelPushoff]; exact (e₁ p).2)
    rw [hsign_eq] at h1
    exact h1
  have hsignN : ∀ p : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg (eN p).1.1)
        (sphereLocalCoreMap4D (T b) (eN p).1.2)
        (sphereLocalCoord4D (eN p).1.1) (sphereLocalCoord4D (eN p).1.2) =
      -(manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos (eP p).1.1)
        (sphereLocalCoreMap4D (T b) (eP p).1.2)
        (sphereLocalCoord4D (eP p).1.1) (sphereLocalCoord4D (eP p).1.2)) := by
    intro p
    obtain ⟨u, w, hq₁, hq₂, _, hsign_eq⟩ := he₂ p
    have h2 := hemisphere_cinf_vs_4D_sign orient g (T b) p.1.1 p.1.2 v₂ r₀ hr₀_pos hb₂ u w
      (e₂ p).1.1 (e₂ p).1.2 hq₁ hq₂ (by rw [g.shiftFrame_core_eq_parallelPushoff]; exact (e₂ p).2)
    rw [hsign_eq] at h2
    have hEqN : sphereLocalCoreMap4D gNeg (eN p).1.1 (sphereLocalCoord4D (eN p).1.1) =
        sphereLocalCoreMap4D (T b) (eN p).1.2 (sphereLocalCoord4D (eN p).1.2) := by
      rw [sphereLocalCoreMap4D_apply_coord, sphereLocalCoreMap4D_apply_coord]; exact (eN p).2
    have hswapA : manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg (eN p).1.1)
          (sphereLocalCoreMap4D (T b) (eN p).1.2)
          (sphereLocalCoord4D (eN p).1.1) (sphereLocalCoord4D (eN p).1.2) =
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D (T b) (eN p).1.2)
          (sphereLocalCoreMap4D gNeg (eN p).1.1)
          (sphereLocalCoord4D (eN p).1.2) (sphereLocalCoord4D (eN p).1.1) := by
      dsimp only [manifoldTransverseSign4D]; rw [hEqN, transverseSign_swap_4d]
    rw [hswapA, manifoldTransverseSign4D_reverseOrient_right orient gNeg0]
    have href_pt : reflectX0SphereS2 (eN p).1.1 = (e₂ p).1.1 := reflectX0SphereS2.left_inv _
    have hEq2 : sphereLocalCoreMap4D (T b) (e₂ p).1.2 (sphereLocalCoord4D (e₂ p).1.2) =
        sphereLocalCoreMap4D gNeg0 (e₂ p).1.1 (sphereLocalCoord4D (e₂ p).1.1) := by
      rw [sphereLocalCoreMap4D_apply_coord, sphereLocalCoreMap4D_apply_coord,
        g.shiftFrame_core_eq_parallelPushoff]
      exact (e₂ p).2.symm
    have hswapB : manifoldTransverseSign4D orient (sphereLocalCoreMap4D (T b) (e₂ p).1.2)
          (sphereLocalCoreMap4D gNeg0 (e₂ p).1.1)
          (sphereLocalCoord4D (e₂ p).1.2) (sphereLocalCoord4D (e₂ p).1.1) =
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg0 (e₂ p).1.1)
          (sphereLocalCoreMap4D (T b) (e₂ p).1.2)
          (sphereLocalCoord4D (e₂ p).1.1) (sphereLocalCoord4D (e₂ p).1.2) := by
      dsimp only [manifoldTransverseSign4D]; rw [hEq2, transverseSign_swap_4d]
    change -(manifoldTransverseSign4D orient (sphereLocalCoreMap4D (T b) (e₂ p).1.2)
        (sphereLocalCoreMap4D gNeg0 (reflectX0SphereS2 (eN p).1.1))
        (sphereLocalCoord4D (e₂ p).1.2) (sphereLocalCoord4D (reflectX0SphereS2 (eN p).1.1))) = _
    rw [href_pt, hswapB, h2, hsignP p]
  have hneP : ∀ p : SphereS2 × SphereS2, (hp : gPos.core p.1 = (T b).core p.2) →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos p.1) (sphereLocalCoreMap4D (T b) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 := by
    intro p hp
    let q := eP.symm ⟨p, hp⟩
    have hq : eP q = ⟨p, hp⟩ := eP.apply_symm_apply ⟨p, hp⟩
    have hval := hsignP q
    rw [hq] at hval
    rw [hval]
    have h1 : (if 0 ≤ q.1.1.1 2 then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> decide
    have h2 : (if 0 ≤ q.1.2.1 2 then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> decide
    have h3 : manifoldTransverseSign orient.toSmoothOrientation (rfl : 2 + 2 = 4)
        (cinfSphereLocalCoreMap g q.1.1) (cinfSphereLocalCoreMap (T b) q.1.2)
        (sphereLocalCoord q.1.1) (sphereLocalCoord q.1.2) ≠ 0 := by
      have htr_q := htr_cinf b q.1.1 q.1.2 q.2
      have hEq_q : cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1) =
          cinfSphereLocalCoreMap (T b) q.1.2 (sphereLocalCoord q.1.2) := by
        rw [cinfSphereLocalCoreMap_apply_coord, cinfSphereLocalCoreMap_apply_coord]; exact q.2
      dsimp only [manifoldTransverseSign]
      have hcs := orient.chartSign_eq_pm_one
        (chartAt Euc4 (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1)))
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        _ (mem_chart_source Euc4 _)
      have hcs_ne : orient.chartSign
          (chartAt Euc4 (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1)))
          (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1)) ≠ 0 := by
        rcases hcs with h | h <;> simp [h]
      have hts_pm := transverseSign_eq_one_or_neg_one_of_isTransverseAt (rfl : 2 + 2 = 4)
        (congrArg (chartAt Euc4 (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1))) hEq_q)
        (fun _ => htr_q hEq_q)
      have hts_ne : transverseSign (rfl : 2 + 2 = 4)
          (chartAt Euc4 (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1)) ∘ cinfSphereLocalCoreMap g q.1.1)
          (chartAt Euc4 (cinfSphereLocalCoreMap g q.1.1 (sphereLocalCoord q.1.1)) ∘ cinfSphereLocalCoreMap (T b) q.1.2)
          (sphereLocalCoord q.1.1) (sphereLocalCoord q.1.2) ≠ 0 := by
        rcases hts_pm with h | h <;> simp [h]
      exact mul_ne_zero hcs_ne hts_ne
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hneN : ∀ p : SphereS2 × SphereS2, (hp : gNeg.core p.1 = (T b).core p.2) →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg p.1) (sphereLocalCoreMap4D (T b) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 := by
    intro p hp
    let q := eN.symm ⟨p, hp⟩
    have hq : eN q = ⟨p, hp⟩ := eN.apply_symm_apply ⟨p, hp⟩
    have hval := hsignN q
    rw [hq] at hval
    rw [hval, neg_ne_zero]
    exact hneP (eP q).1 (eP q).2
  refine ⟨hfinP, hfinN, hneP, hneN, ?_⟩
  have hsumP :
      (@Finset.sum _ _ _ (@Finset.univ _ hfinP.fintype) fun p : ↥{p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos p.1.1) (sphereLocalCoreMap4D (T b) p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) =
      @Finset.sum _ _ _ (@Finset.univ _ (hfin b).fintype) fun p : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos (eP p).1.1) (sphereLocalCoreMap4D (T b) (eP p).1.2)
          (sphereLocalCoord4D (eP p).1.1) (sphereLocalCoord4D (eP p).1.2) :=
    (@Equiv.sum_comp _ _ ℤ (hfin b).fintype hfinP.fintype inferInstance eP
      (fun q : ↥{p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos q.1.1) (sphereLocalCoreMap4D (T b) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))).symm
  have hsumN :
      (@Finset.sum _ _ _ (@Finset.univ _ hfinN.fintype) fun q : ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg q.1.1) (sphereLocalCoreMap4D (T b) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
      @Finset.sum _ _ _ (@Finset.univ _ (hfin b).fintype) fun p : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg (eN p).1.1) (sphereLocalCoreMap4D (T b) (eN p).1.2)
          (sphereLocalCoord4D (eN p).1.1) (sphereLocalCoord4D (eN p).1.2) :=
    (@Equiv.sum_comp _ _ ℤ (hfin b).fintype hfinN.fintype inferInstance eN
      (fun q : ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} =>
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg q.1.1) (sphereLocalCoreMap4D (T b) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))).symm
  change (@Finset.sum _ _ _ (@Finset.univ _ hfinP.fintype) _) +
      (@Finset.sum _ _ _ (@Finset.univ _ hfinN.fintype) _) = 0
  rw [hsumP, hsumN]
  have hneg : ∀ p : {p : SphereS2 × SphereS2 // g.core p.1 = (T b).core p.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D gNeg (eN p).1.1) (sphereLocalCoreMap4D (T b) (eN p).1.2)
        (sphereLocalCoord4D (eN p).1.1) (sphereLocalCoord4D (eN p).1.2) =
      -(manifoldTransverseSign4D orient (sphereLocalCoreMap4D gPos (eP p).1.1) (sphereLocalCoreMap4D (T b) (eP p).1.2)
        (sphereLocalCoord4D (eP p).1.1) (sphereLocalCoord4D (eP p).1.2)) := hsignN
  simp_rw [hneg]
  rw [Finset.sum_neg_distrib]
  exact add_neg_cancel _

end Part3ParallelPushoffCancellation

/-! ## Part 4 — Explicit `C^∞` Framed Ambient-Neck Connected Sum (`smoothFramedConnectedSum4D`) &
Algebraic Intersection Additivity -/

section Part4SmoothFramedConnectedSum

/-- Smooth derivative of `expNegInvGlue` for `x > 0`. -/
private lemma hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y⁻¹) (x⁻¹ ^ 2) x := by
    simpa using (hasDerivAt_inv hx.ne').fun_neg
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x⁻¹)).comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr (mem_Ioi.mp hy)]

/-- Smooth derivative of `Real.smoothTransition` on `(0, 1)` (strictly positive!). -/
private lemma hasDerivAt_smoothTransition_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
        expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg := hasDerivAt_expNegInvGlue_pos hx.1
  have hh_in : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hh : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) x := by
    have hcomp := (hasDerivAt_expNegInvGlue_pos h1x).comp x hh_in
    simpa [Function.comp_def] using hcomp
  have hdiv := hg.fun_div (hg.fun_add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

private lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  by_cases h0 : x ≤ 0
  · by_cases hlt : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq]; simp
    · have hx0 : x = 0 := le_antisymm h0 (not_lt.mp hlt)
      subst hx0
      have hd := (ContDiff.differentiable (n := ∞) Real.smoothTransition.contDiff (by simp) (0 : ℝ)).hasDerivAt
      have hlt_zero : deriv Real.smoothTransition 0 = 0 := by
        have hwithin : HasDerivWithinAt Real.smoothTransition 0 (Iic (0 : ℝ)) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
            (fun y hy => Real.smoothTransition.zero_of_nonpos hy)
            (Real.smoothTransition.zero_of_nonpos le_rfl)
        have h1 := (hd.hasDerivWithinAt (s := Iic (0 : ℝ))).derivWithin (uniqueDiffOn_Iic 0 0 self_mem_Iic)
        have h2 := hwithin.derivWithin (uniqueDiffOn_Iic 0 0 self_mem_Iic)
        exact h1.symm.trans h2
      rw [hlt_zero]
  · push Not at h0
    by_cases h1 : 1 ≤ x
    · by_cases hgt : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq]; simp
      · have hx1 : x = 1 := le_antisymm (not_lt.mp hgt) h1
        subst hx1
        have hd := (ContDiff.differentiable (n := ∞) Real.smoothTransition.contDiff (by simp) (1 : ℝ)).hasDerivAt
        have hwithin : HasDerivWithinAt Real.smoothTransition 0 (Ici (1 : ℝ)) 1 :=
          (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr
            (fun y hy => Real.smoothTransition.one_of_one_le hy)
            (Real.smoothTransition.one_of_one_le le_rfl)
        have h1 := (hd.hasDerivWithinAt (s := Ici (1 : ℝ))).derivWithin (uniqueDiffOn_Ici 1 1 self_mem_Ici)
        have h2 := hwithin.derivWithin (uniqueDiffOn_Ici 1 1 self_mem_Ici)
        rw [h1.symm.trans h2]
    · push Not at h1
      rw [(hasDerivAt_smoothTransition_Ioo ⟨h0, h1⟩).deriv]
      have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos h0
      have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (sub_pos.mpr h1)
      positivity

private lemma strictMonoOn_smoothTransition_Icc :
    StrictMonoOn Real.smoothTransition (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_smoothTransition_Ioo hx).deriv]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
  have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos hx1
  positivity

/-- Smooth strictly increasing northern latitude reparametrization `neckLatNorth : ℝ → ℝ`:
- `neckLatNorth z = 2 * z - 3 / 4` on `(-∞, 3 / 8]` (so `1/8 ↦ -1/2`, `1/4 ↦ -1/4`, `3/8 ↦ 0`),
- `neckLatNorth z = z` on `[3 / 4, ∞)` (exact identity near north pole `z = 1`!),
- `deriv neckLatNorth z ≥ 1` EVERYWHERE on `ℝ`! -/
def neckLatNorth (z : ℝ) : ℝ :=
  (2 * z - 3 / 4) + Real.smoothTransition ((8 / 3 : ℝ) * (z - 3 / 8)) * (3 / 4 - z)

/-- Smooth strictly increasing southern latitude reparametrization `neckLatSouth z := -neckLatNorth (-z)`:
- `neckLatSouth z = 2 * z + 3 / 4` on `[-3 / 8, ∞)` (so `-3/8 ↦ 0`, `-1/4 ↦ 1/4`, `-1/8 ↦ 1/2`),
- `neckLatSouth z = z` on `(-∞, -3 / 4]` (exact identity near south pole `z = -1`!),
- `deriv neckLatSouth z ≥ 1` EVERYWHERE on `ℝ`! -/
def neckLatSouth (z : ℝ) : ℝ :=
  -neckLatNorth (-z)

lemma contDiff_neckLatNorth : ContDiff ℝ ∞ neckLatNorth :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).add
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (contDiff_const.sub contDiff_id))

lemma contDiff_neckLatSouth : ContDiff ℝ ∞ neckLatSouth :=
  (contDiff_neckLatNorth.comp contDiff_neg).neg

lemma neckLatNorth_of_le {z : ℝ} (hz : z ≤ 3 / 8) : neckLatNorth z = 2 * z - 3 / 4 := by
  unfold neckLatNorth
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

lemma neckLatNorth_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) : neckLatNorth z = z := by
  unfold neckLatNorth
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]; ring

lemma neckLatSouth_of_ge {z : ℝ} (hz : -3 / 8 ≤ z) : neckLatSouth z = 2 * z + 3 / 4 := by
  unfold neckLatSouth; rw [neckLatNorth_of_le (by linarith)]; ring

lemma neckLatSouth_of_le {z : ℝ} (hz : z ≤ -3 / 4) : neckLatSouth z = z := by
  unfold neckLatSouth; rw [neckLatNorth_of_ge (by linarith)]; ring

lemma deriv_neckLatNorth_ge_one (z : ℝ) : 1 ≤ deriv neckLatNorth z := by
  let φ : ℝ → ℝ := fun t => Real.smoothTransition ((8 / 3 : ℝ) * (t - 3 / 8))
  have hφ_d : HasDerivAt φ (deriv Real.smoothTransition ((8 / 3 : ℝ) * (z - 3 / 8)) * (8 / 3 : ℝ)) z := by
    have hin : HasDerivAt (fun t : ℝ => (8 / 3 : ℝ) * (t - 3 / 8)) (8 / 3 : ℝ) z := by
      simpa using ((hasDerivAt_id z).sub_const (3 / 8 : ℝ)).const_mul (8 / 3 : ℝ)
    exact (ContDiff.differentiable (n := ∞) Real.smoothTransition.contDiff (by simp) _).hasDerivAt.comp z hin
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 3 / 4) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).sub_const (3 / 4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => 3 / 4 - t) (-1) z := by
    simpa using (hasDerivAt_const z (3 / 4 : ℝ)).fun_sub (hasDerivAt_id z)
  have htot : HasDerivAt neckLatNorth
      (2 + (deriv Real.smoothTransition ((8 / 3 : ℝ) * (z - 3 / 8)) * (8 / 3 : ℝ) * (3 / 4 - z) +
        φ z * (-1))) z :=
    h1.add (hφ_d.mul h2)
  rw [htot.deriv]
  have hφ_le1 : φ z ≤ 1 := Real.smoothTransition.le_one _
  by_cases hz : z ≤ 3 / 4
  · have hd_nn : 0 ≤ deriv Real.smoothTransition ((8 / 3 : ℝ) * (z - 3 / 8)) :=
      deriv_smoothTransition_nonneg _
    have hprod_nn : 0 ≤ deriv Real.smoothTransition ((8 / 3 : ℝ) * (z - 3 / 8)) * (8 / 3 : ℝ) * (3 / 4 - z) :=
      mul_nonneg (mul_nonneg hd_nn (by norm_num)) (by linarith)
    linarith
  · push Not at hz
    have hgt : 1 < (8 / 3 : ℝ) * (z - 3 / 8) := by linarith
    have hev : Real.smoothTransition =ᶠ[𝓝 ((8 / 3 : ℝ) * (z - 3 / 8))] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [hev.deriv_eq]; simp; linarith

lemma strictMono_neckLatNorth : StrictMono neckLatNorth :=
  strictMono_of_deriv_pos (fun z => lt_of_lt_of_le zero_lt_one (deriv_neckLatNorth_ge_one z))

lemma strictMono_neckLatSouth : StrictMono neckLatSouth := fun _ _ hab =>
  neg_lt_neg (strictMono_neckLatNorth (neg_lt_neg hab))

/-- Smooth radial scaling factor `σ₁(z) = √((1 - neckLatNorth(z)²) / (1 - z²))` for `z < 3/4`
and `1` for `z ≥ 3/4`: `ContDiff ℝ ∞` on ALL of `(1/8, ∞)` and maps `S² ∩ {w 2 > 1/8}` into `S²`! -/
def neckScaleNorth (z : ℝ) : ℝ :=
  if 3 / 4 ≤ z then 1 else Real.sqrt ((1 - neckLatNorth z ^ 2) / (1 - z ^ 2))

lemma neckScaleNorth_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) : neckScaleNorth z = 1 := by
  simp [neckScaleNorth, hz]

lemma neckScaleNorth_sq {z : ℝ} (hz : 1 / 8 < z) (hz_le : z ≤ 1) :
    neckScaleNorth z ^ 2 * (1 - z ^ 2) = 1 - neckLatNorth z ^ 2 := by
  by_cases h34 : 3 / 4 ≤ z
  · rw [neckScaleNorth_of_ge h34, neckLatNorth_of_ge h34]; ring
  · push Not at h34
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    have hlat_lo : -1 / 2 < neckLatNorth z := by
      have h := strictMono_neckLatNorth hz
      rw [neckLatNorth_of_le (by norm_num)] at h; linarith
    have hlat_hi : neckLatNorth z < 3 / 4 := by
      have h := strictMono_neckLatNorth h34
      rw [neckLatNorth_of_ge le_rfl] at h; exact h
    have hnum : 0 < 1 - neckLatNorth z ^ 2 := by nlinarith
    simp only [neckScaleNorth, not_le.mpr h34, ↓reduceIte]
    rw [Real.sq_sqrt (div_nonneg hnum.le h1z.le), div_mul_cancel₀ _ h1z.ne']

lemma contDiffAt_neckScaleNorth {z : ℝ} (hz : 1 / 8 < z) :
    ContDiffAt ℝ ∞ neckScaleNorth z := by
  by_cases h34 : 3 / 4 < z
  · have hev : neckScaleNorth =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h34] with t ht
      exact neckScaleNorth_of_ge ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at h34
    have hopen : Ioo (1 / 8 : ℝ) (7 / 8) ∈ 𝓝 z := isOpen_Ioo.mem_nhds ⟨hz, by linarith⟩
    have hev : neckScaleNorth =ᶠ[𝓝 z] fun t => Real.sqrt ((1 - neckLatNorth t ^ 2) / (1 - t ^ 2)) := by
      filter_upwards [hopen] with t ⟨ht0, ht1⟩
      by_cases h34t : 3 / 4 ≤ t
      · rw [neckScaleNorth_of_ge h34t, neckLatNorth_of_ge h34t]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith
        rw [div_self h1t.ne', Real.sqrt_one]
      · simp [neckScaleNorth, h34t]
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    have hlat_lo : -1 / 2 < neckLatNorth z := by
      have h := strictMono_neckLatNorth hz
      rw [neckLatNorth_of_le (by norm_num)] at h; linarith
    have hlat_hi : neckLatNorth z ≤ 3 / 4 := by
      have h := strictMono_neckLatNorth.monotone h34
      rw [neckLatNorth_of_ge le_rfl] at h; exact h
    have hnum : 0 < 1 - neckLatNorth z ^ 2 := by nlinarith
    have hcd_q : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - neckLatNorth t ^ 2) / (1 - t ^ 2)) z :=
      (contDiffAt_const.sub (contDiff_neckLatNorth.contDiffAt.pow 2)).div
        (contDiffAt_const.sub (contDiffAt_id.pow 2)) h1z.ne'
    exact (hcd_q.sqrt (div_pos hnum h1z).ne').congr_of_eventuallyEq hev

/-- Smooth northern sphere reparametrization `reparamSphereNorth : Euc 3 → Euc 3`
(`ContDiff ℝ ∞` on `{w | 1/8 < w 2}`, exact identity for `w 2 ≥ 3/4`, maps `S² ∩ {w 2 > 1/8}`
diffeomorphically onto `S² ∩ {w 2 > -1/2}`). -/
def reparamSphereNorth (w : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![neckScaleNorth (w 2) * w 0, neckScaleNorth (w 2) * w 1, neckLatNorth (w 2)]

/-- Smooth southern sphere reparametrization `reparamSphereSouth : Euc 3 → Euc 3`
(`ContDiff ℝ ∞` on `{w | w 2 < -1/8}`, exact identity for `w 2 ≤ -3/4`, maps `S² ∩ {w 2 < -1/8}`
diffeomorphically onto `S² ∩ {w 2 < 1/2}`). -/
def reparamSphereSouth (w : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![neckScaleNorth (-w 2) * w 0, neckScaleNorth (-w 2) * w 1, neckLatSouth (w 2)]

lemma reparamSphereNorth_mem_sphere {w : SphereS2} (hw : 1 / 8 < w.1 2) :
    reparamSphereNorth w.1 ∈ SphereS2 := by
  have hw2_le : w.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w.2).le)).2
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [reparamSphereNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (neckScaleNorth (w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (w.1 2) * w.1 1) ^ 2 +
      neckLatNorth (w.1 2) ^ 2 = 1 := by
    have hfac : (neckScaleNorth (w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (w.1 2) * w.1 1) ^ 2 =
        neckScaleNorth (w.1 2) ^ 2 * (1 - w.1 2 ^ 2) := by
      have : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by linarith
      calc (neckScaleNorth (w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (w.1 2) * w.1 1) ^ 2
          = neckScaleNorth (w.1 2) ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) := by ring
        _ = neckScaleNorth (w.1 2) ^ 2 * (1 - w.1 2 ^ 2) := by rw [this]
    rw [hfac, neckScaleNorth_sq hw hw2_le]; ring
  rw [hsum, Real.sqrt_one]

lemma reparamSphereSouth_mem_sphere {w : SphereS2} (hw : w.1 2 < -1 / 8) :
    reparamSphereSouth w.1 ∈ SphereS2 := by
  have hw2_ge : -1 ≤ w.1 2 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w.2).le)).1
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [reparamSphereSouth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (neckScaleNorth (-w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (-w.1 2) * w.1 1) ^ 2 +
      neckLatSouth (w.1 2) ^ 2 = 1 := by
    have hfac : (neckScaleNorth (-w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (-w.1 2) * w.1 1) ^ 2 =
        neckScaleNorth (-w.1 2) ^ 2 * (1 - (-w.1 2) ^ 2) := by
      have : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - (-w.1 2) ^ 2 := by linarith
      calc (neckScaleNorth (-w.1 2) * w.1 0) ^ 2 + (neckScaleNorth (-w.1 2) * w.1 1) ^ 2
          = neckScaleNorth (-w.1 2) ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) := by ring
        _ = neckScaleNorth (-w.1 2) ^ 2 * (1 - (-w.1 2) ^ 2) := by rw [this]
    rw [hfac, neckScaleNorth_sq (by linarith) (by linarith)]; unfold neckLatSouth; ring
  rw [hsum, Real.sqrt_one]

lemma contDiffAt_reparamSphereNorth {w : Euc 3} (hw : 1 / 8 < w 2) :
    ContDiffAt ℝ ∞ reparamSphereNorth w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 3 => neckScaleNorth (x 2)) w :=
    ContDiffAt.comp (g := neckScaleNorth) (f := fun x : Euc 3 => x 2) w
      (contDiffAt_neckScaleNorth hw) (hc 2)
  have hlat : ContDiffAt ℝ ∞ (fun x : Euc 3 => neckLatNorth (x 2)) w :=
    ContDiffAt.comp (g := neckLatNorth) (f := fun x : Euc 3 => x 2) w
      contDiff_neckLatNorth.contDiffAt (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![neckScaleNorth (x 2) * x 0, neckScaleNorth (x 2) * x 1, neckLatNorth (x 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => hlat
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

lemma contDiffAt_reparamSphereSouth {w : Euc 3} (hw : w 2 < -1 / 8) :
    ContDiffAt ℝ ∞ reparamSphereSouth w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 3 => neckScaleNorth (-x 2)) w :=
    ContDiffAt.comp (g := neckScaleNorth) (f := fun x : Euc 3 => -x 2) w
      (contDiffAt_neckScaleNorth (by linarith)) (hc 2).neg
  have hlat : ContDiffAt ℝ ∞ (fun x : Euc 3 => neckLatSouth (x 2)) w :=
    ContDiffAt.comp (g := neckLatSouth) (f := fun x : Euc 3 => x 2) w
      contDiff_neckLatSouth.contDiffAt (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![neckScaleNorth (-x 2) * x 0, neckScaleNorth (-x 2) * x 1, neckLatSouth (x 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => hlat
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

/-- **Explicit `C^∞` Neck Profile Curve `(neckR z, neckH z)`**:
- `neckR z = 3/4 + 16 * z²` (`≥ 3/4 > 0` everywhere, `1` at `±1/8`, `3` at `±3/8`),
- `neckH z = 2 * Real.smoothTransition (4 * (1/8 - z)) - 1` (`-1` on `z ≥ 1/8`, `+1` on `z ≤ -1/8`,
  strictly decreasing on `(-1/8, 1/8)`),
- Globally injective AND immersed EVERYWHERE on `ℝ`! -/
def neckR (z : ℝ) : ℝ := 3 / 4 + 16 * z ^ 2

def neckH (z : ℝ) : ℝ := 2 * Real.smoothTransition (4 * (1 / 8 - z)) - 1

lemma contDiff_neckR : ContDiff ℝ ∞ neckR :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))

lemma contDiff_neckH : ContDiff ℝ ∞ neckH :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))).sub contDiff_const

lemma neckR_ge (z : ℝ) : 3 / 4 ≤ neckR z := by unfold neckR; nlinarith [sq_nonneg z]

lemma neckH_of_ge {z : ℝ} (hz : 1 / 8 ≤ z) : neckH z = -1 := by
  unfold neckH; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

lemma neckH_of_le {z : ℝ} (hz : z ≤ -1 / 8) : neckH z = 1 := by
  unfold neckH; rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

/-- Global injectivity of the neck profile `z ↦ (neckR z, neckH z)` on ALL of `ℝ`! -/
theorem neckProfile_injective : Function.Injective (fun z : ℝ => (neckR z, neckH z)) := by
  intro z₁ z₂ hEq
  have hR : neckR z₁ = neckR z₂ := congrArg Prod.fst hEq
  have hH : neckH z₁ = neckH z₂ := congrArg Prod.snd hEq
  have hsq : z₁ ^ 2 = z₂ ^ 2 := by unfold neckR at hR; linarith
  have hst : Real.smoothTransition (4 * (1 / 8 - z₁)) = Real.smoothTransition (4 * (1 / 8 - z₂)) := by
    unfold neckH at hH; linarith
  by_cases h1 : 1 / 8 ≤ z₁
  · have h2 : 1 / 8 ≤ z₂ := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < 4 * (1 / 8 - z₂) := by linarith
      have h0 : Real.smoothTransition (4 * (1 / 8 - z₁)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0] at hst
      by_cases hge1 : 1 ≤ 4 * (1 / 8 - z₂)
      · rw [Real.smoothTransition.one_of_one_le hge1] at hst; norm_num at hst
      · push Not at hge1
        have hlt0 : Real.smoothTransition 0 < Real.smoothTransition (4 * (1 / 8 - z₂)) :=
          strictMonoOn_smoothTransition_Icc ⟨le_rfl, zero_le_one⟩ ⟨hpos.le, hge1.le⟩ hpos
        rw [Real.smoothTransition.zero_of_nonpos le_rfl] at hlt0; linarith
    nlinarith
  · push Not at h1
    by_cases h1' : z₁ ≤ -1 / 8
    · have h2 : z₂ ≤ -1 / 8 := by
        by_contra hgt; push Not at hgt
        have hlt1 : 4 * (1 / 8 - z₂) < 1 := by linarith
        have h1val : Real.smoothTransition (4 * (1 / 8 - z₁)) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        rw [h1val] at hst
        by_cases hle0 : 4 * (1 / 8 - z₂) ≤ 0
        · rw [Real.smoothTransition.zero_of_nonpos hle0] at hst; norm_num at hst
        · push Not at hle0
          have hlt0 : Real.smoothTransition (4 * (1 / 8 - z₂)) < Real.smoothTransition 1 :=
            strictMonoOn_smoothTransition_Icc ⟨hle0.le, hlt1.le⟩ ⟨zero_le_one, le_rfl⟩ hlt1
          rw [Real.smoothTransition.one_of_one_le le_rfl] at hlt0; linarith
      nlinarith
    · push Not at h1'
      have ha₁ : 4 * (1 / 8 - z₁) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ha₂ : 4 * (1 / 8 - z₂) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · by_contra hlt; push Not at hlt
          rw [Real.smoothTransition.zero_of_nonpos hlt.le] at hst
          have := strictMonoOn_smoothTransition_Icc ⟨le_rfl, zero_le_one⟩ ⟨ha₁.1.le, ha₁.2.le⟩ ha₁.1
          rw [Real.smoothTransition.zero_of_nonpos le_rfl] at this; linarith
        · by_contra hgt; push Not at hgt
          rw [Real.smoothTransition.one_of_one_le hgt.le] at hst
          have := strictMonoOn_smoothTransition_Icc ⟨ha₁.1.le, ha₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha₁.2
          rw [Real.smoothTransition.one_of_one_le le_rfl] at this; linarith
      have harg := strictMonoOn_smoothTransition_Icc.injOn ⟨ha₁.1.le, ha₁.2.le⟩ ha₂ hst
      linarith

/-- Non-vanishing speed `(neckR' z)² + (neckH' z)² > 0` EVERYWHERE on `ℝ`! -/
theorem neckProfile_speed_pos (z : ℝ) : 0 < (32 * z) ^ 2 + (deriv neckH z) ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    have hhalf : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
      have h := hasDerivAt_smoothTransition_Ioo (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      convert h using 1
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      have hval : expNegInvGlue (1 / 2) = Real.exp (-2) := by simp [expNegInvGlue]
      rw [hsub, hval, hinv]
      have hexp : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]; ring
    have hin : HasDerivAt (fun t : ℝ => 4 * (1 / 8 - t)) (-4) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 / 8 - t) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 / 8 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
      simpa using h1.const_mul (4 : ℝ)
    have hH0 : HasDerivAt neckH (-16) 0 := by
      have harg0 : (4 : ℝ) * (1 / 8 - 0) = 1 / 2 := by norm_num
      have hc : HasDerivAt (fun t : ℝ => Real.smoothTransition (4 * (1 / 8 - t))) (-8) 0 := by
        have hcomp := (harg0.symm ▸ hhalf).comp (0 : ℝ) hin
        have h1 : (2 : ℝ) * -4 = -8 := by norm_num
        rw [h1] at hcomp
        exact hcomp
      change HasDerivAt (fun t : ℝ => 2 * Real.smoothTransition (4 * (1 / 8 - t)) - 1) (-16) 0
      convert (hc.const_mul (2 : ℝ)).sub_const (1 : ℝ) using 1; norm_num
    rw [hH0.deriv]; norm_num
  · have h1 : 0 < (32 * z) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hz)
    positivity

/-- Smooth regularized azimuthal radius `ρ_reg(w) = √(w₀² + w₁² + (1 - (w₀² + w₁² + w₂²))²)`:
strictly positive on the ENTIRE open slab `{w : Euc 3 | |w 2| < 3 / 8}`, and equals `√(w₀² + w₁²)`
identically on `SphereS2`! -/
def neckAzimuthRadius (w : Euc 3) : ℝ :=
  Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2)

lemma neckAzimuthRadius_pos_of_slab {w : Euc 3} (hw : |w 2| < 3 / 8) :
    0 < neckAzimuthRadius w := by
  apply Real.sqrt_pos.mpr
  have hw2 : w 2 ^ 2 < 9 / 64 := by
    have h := abs_lt.mp hw; nlinarith [h.1, h.2]
  by_cases h01 : w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 4
  · have h3 : (1 / 4 : ℝ) < (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  · push Not at h01
    nlinarith [sq_nonneg (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))]

lemma contDiffAt_neckAzimuthRadius {w : Euc 3} (hw : |w 2| < 3 / 8) :
    ContDiffAt ℝ ∞ neckAzimuthRadius w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have h01 : ContDiffAt ℝ ∞ (fun x : Euc 3 => x 0 ^ 2 + x 1 ^ 2) w :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have harg : ContDiffAt ℝ ∞ (fun x : Euc 3 => x 0 ^ 2 + x 1 ^ 2 + (1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ 2) w :=
    h01.add (((contDiffAt_const (c := (1 : ℝ))).sub (h01.add ((hc 2).pow 2))).pow 2)
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 + (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := by
    have h := neckAzimuthRadius_pos_of_slab hw
    unfold neckAzimuthRadius at h
    exact Real.sqrt_pos.mp h
  exact harg.sqrt hpos.ne'

/-- Explicit `C^∞` framed neck model `neckModelMap ε : Euc 3 × Euc 2 → Euc4` on `{|w 2| < 3/8} × Euc 2`
using the smooth unit normal `(-h'(z), r'(z)) / speed(z)` of `(neckR z, neckH z)`! -/
noncomputable def neckModelMap (ε : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let z := p.1 2
  let sp := Real.sqrt ((32 * z) ^ 2 + (deriv neckH z) ^ 2)
  let nr := -(deriv neckH z) / sp
  let nh := (32 * z) / sp
  let ρ := neckAzimuthRadius p.1
  let rad := neckR z + ε * p.2 1 * nr
  WithLp.toLp 2 ![rad * (p.1 0 / ρ), rad * (p.1 1 / ρ), ε * p.2 0, neckH z + ε * p.2 1 * nh]

lemma contDiffAt_neckModelMap (ε : ℝ) {p : Euc 3 × Euc 2} (hp : |p.1 2| < 3 / 8) :
    ContDiffAt ℝ ∞ (neckModelMap ε) p := by
  have hw : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_fst
  have hv : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.2 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_snd
  have hdH : ContDiff ℝ ∞ (deriv neckH) := contDiff_neckH.deriv'
  have hsp : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      Real.sqrt ((32 * q.1 2) ^ 2 + (deriv neckH (q.1 2)) ^ 2)) p := by
    have hinner : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
        (32 * q.1 2) ^ 2 + (deriv neckH (q.1 2)) ^ 2) p :=
      ((contDiffAt_const.mul (hw 2)).pow 2).add
        ((ContDiffAt.comp (g := deriv neckH) (f := fun q : Euc 3 × Euc 2 => q.1 2) p
          hdH.contDiffAt (hw 2)).pow 2)
    exact hinner.sqrt (neckProfile_speed_pos (p.1 2)).ne'
  have hsp_ne : Real.sqrt ((32 * p.1 2) ^ 2 + (deriv neckH (p.1 2)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (neckProfile_speed_pos (p.1 2))).ne'
  have hnr : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      -(deriv neckH (q.1 2)) / Real.sqrt ((32 * q.1 2) ^ 2 + (deriv neckH (q.1 2)) ^ 2)) p :=
    (ContDiffAt.comp (g := deriv neckH) (f := fun q : Euc 3 × Euc 2 => q.1 2) p
      hdH.contDiffAt (hw 2)).neg.div hsp hsp_ne
  have hnh : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      (32 * q.1 2) / Real.sqrt ((32 * q.1 2) ^ 2 + (deriv neckH (q.1 2)) ^ 2)) p :=
    (contDiffAt_const.mul (hw 2)).div hsp hsp_ne
  have hρ : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckAzimuthRadius q.1) p :=
    ContDiffAt.comp (g := neckAzimuthRadius) (f := Prod.fst) p
      (contDiffAt_neckAzimuthRadius hp) contDiffAt_fst
  have hρ_ne : neckAzimuthRadius p.1 ≠ 0 := (neckAzimuthRadius_pos_of_slab hp).ne'
  have hR : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckR (q.1 2)) p :=
    ContDiffAt.comp (g := neckR) (f := fun q : Euc 3 × Euc 2 => q.1 2) p
      contDiff_neckR.contDiffAt (hw 2)
  have hH : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckH (q.1 2)) p :=
    ContDiffAt.comp (g := neckH) (f := fun q : Euc 3 × Euc 2 => q.1 2) p
      contDiff_neckH.contDiffAt (hw 2)
  have hrad : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      neckR (q.1 2) + ε * q.2 1 * (-(deriv neckH (q.1 2)) / Real.sqrt ((32 * q.1 2) ^ 2 + (deriv neckH (q.1 2)) ^ 2))) p :=
    hR.add (((contDiffAt_const (c := ε)).mul (hv 1)).mul hnr)
  have hpi : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      fun i : Fin 4 => neckModelMap ε q i) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    match i with
    | 0 => exact hrad.mul ((hw 0).div hρ hρ_ne)
    | 1 => exact hrad.mul ((hw 1).div hρ hρ_ne)
    | 2 => exact (contDiffAt_const (c := ε)).mul (hv 0)
    | 3 => exact hH.add (((contDiffAt_const (c := ε)).mul (hv 1)).mul hnh)
  have hEq : neckModelMap ε = fun q => WithLp.toLp 2 (fun i : Fin 4 => neckModelMap ε q i) := by
    funext q; ext i; rfl
  rw [hEq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp p hpi

/-- **Smooth Framed Neck Gluing Data (`SmoothFramedNeckData`)** for gluing two `CInfFramedSphere M K`s
`S₁` and `S₂` along a smooth 4D neck chart `ψ : Euc4 → M` with thickness `ε > 0`. -/
structure SmoothFramedNeckData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (S₁ S₂ : CInfFramedSphere M K) where
  ε : ℝ
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 4
  ψ : Euc4 → M
  contMDiff_ψ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ
  neck_disj_K : ∀ p : SphereS2 × ClosedD2, |p.1.1 2| ≤ 1 / 4 → ψ (neckModelMap ε (p.1.1, p.2.1)) ∉ K
  neck_loc_inj : ∀ p : SphereS2 × ClosedD2, |p.1.1 2| ≤ 1 / 4 →
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => ψ (neckModelMap ε (q.1.1, q.2.1))) U
  agree_north : ∀ p : Euc 3 × Euc 2, 1 / 8 < p.1 2 → p.1 2 < 3 / 8 →
    S₁.extMap (reparamSphereNorth p.1, p.2) = ψ (neckModelMap ε p)
  agree_south : ∀ p : Euc 3 × Euc 2, -3 / 8 < p.1 2 → p.1 2 < -1 / 8 →
    S₂.extMap (reparamSphereSouth p.1, p.2) = ψ (neckModelMap ε p)

/-- **Explicit `C^∞` Framed Ambient-Neck Connected Sum (`SmoothFramedNeckData.toCInfFramedSphere`)**:
Glues `S₁` (on `{w 2 ≥ 1/4}` → `S₁ \ {w 2 < -1/4}`) and `S₂` (on `{w 2 ≤ -1/4}` → `S₂ \ {w 2 > 1/4}`)
along the smooth framed neck `ψ ∘ neckModelMap ε` into a single genuine `CInfFramedSphere M K`! -/
noncomputable def SmoothFramedNeckData.toCInfFramedSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {S₁ S₂ : CInfFramedSphere M K} (N : SmoothFramedNeckData S₁ S₂) :
    CInfFramedSphere M K :=
  let extM : Euc 3 × Euc 2 → M := fun p =>
    if 1 / 4 < p.1 2 then S₁.extMap (reparamSphereNorth p.1, p.2)
    else if p.1 2 < -1 / 4 then S₂.extMap (reparamSphereSouth p.1, p.2)
    else N.ψ (neckModelMap N.ε p)
  have hExt_eq_N : ∀ p : Euc 3 × Euc 2, 1 / 8 < p.1 2 → extM p = S₁.extMap (reparamSphereNorth p.1, p.2) := by
    intro p hp
    dsimp only [extM]
    split_ifs with h1 h2
    · rfl
    · linarith
    · exact (N.agree_north p hp (by linarith)).symm
  have hExt_eq_S : ∀ p : Euc 3 × Euc 2, p.1 2 < -1 / 8 → extM p = S₂.extMap (reparamSphereSouth p.1, p.2) := by
    intro p hp
    dsimp only [extM]
    split_ifs with h1 h2
    · linarith
    · rfl
    · exact (N.agree_south p (by linarith) hp).symm
  have hExt_eq_M : ∀ p : Euc 3 × Euc 2, -3 / 8 < p.1 2 → p.1 2 < 3 / 8 → extM p = N.ψ (neckModelMap N.ε p) := by
    intro p hp1 hp2
    dsimp only [extM]
    split_ifs with h1 h2
    · exact N.agree_north p (by linarith) hp2
    · exact N.agree_south p hp1 (by linarith)
    · rfl
  have hExt_md : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM := by
    intro p
    by_cases hN : 1 / 8 < p.1 2
    · have hopen : IsOpen {q : Euc 3 × Euc 2 | 1 / 8 < q.1 2} :=
        isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_fst)
      have hev : extM =ᶠ[𝓝 p] fun q => S₁.extMap (reparamSphereNorth q.1, q.2) :=
        Filter.eventually_of_mem (hopen.mem_nhds hN) fun q hq => hExt_eq_N q hq
      have hcd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q : Euc 3 × Euc 2 => S₁.extMap (reparamSphereNorth q.1, q.2)) p :=
        S₁.contMDiff_extMap.contMDiffAt.comp p
          (((contDiffAt_reparamSphereNorth hN).comp p contDiffAt_fst).prodMk contDiffAt_snd).contMDiffAt
      exact hcd.congr_of_eventuallyEq hev
    · by_cases hS : p.1 2 < -1 / 8
      · have hopen : IsOpen {q : Euc 3 × Euc 2 | q.1 2 < -1 / 8} :=
          isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_fst)
        have hev : extM =ᶠ[𝓝 p] fun q => S₂.extMap (reparamSphereSouth q.1, q.2) :=
          Filter.eventually_of_mem (hopen.mem_nhds hS) fun q hq => hExt_eq_S q hq
        have hcd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun q : Euc 3 × Euc 2 => S₂.extMap (reparamSphereSouth q.1, q.2)) p :=
          S₂.contMDiff_extMap.contMDiffAt.comp p
            (((contDiffAt_reparamSphereSouth hS).comp p contDiffAt_fst).prodMk contDiffAt_snd).contMDiffAt
        exact hcd.congr_of_eventuallyEq hev
      · push Not at hN hS
        have hopen : IsOpen {q : Euc 3 × Euc 2 | -3 / 8 < q.1 2 ∧ q.1 2 < 3 / 8} :=
          (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_fst)).inter
            (isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_fst))
        have hp_slab : -3 / 8 < p.1 2 ∧ p.1 2 < 3 / 8 := ⟨by linarith, by linarith⟩
        have hev : extM =ᶠ[𝓝 p] fun q => N.ψ (neckModelMap N.ε q) :=
          Filter.eventually_of_mem (hopen.mem_nhds hp_slab) fun q hq => hExt_eq_M q hq.1 hq.2
        have hcd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun q : Euc 3 × Euc 2 => N.ψ (neckModelMap N.ε q)) p :=
          N.contMDiff_ψ.contMDiffAt.comp p
            (contDiffAt_neckModelMap N.ε (abs_lt.mpr ⟨by linarith, by linarith⟩)).contMDiffAt
        exact hcd.congr_of_eventuallyEq hev
  { framing := ⟨fun p => extM (p.1.1, p.2.1),
      hExt_md.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨w, v⟩, rfl⟩ hmemK
      dsimp only [ContinuousMap.coe_mk, extM] at hmemK
      split_ifs at hmemK with h1 h2
      · let w' : SphereS2 := ⟨reparamSphereNorth w.1, reparamSphereNorth_mem_sphere (by linarith)⟩
        rw [S₁.extMap_eq w' v] at hmemK
        exact Set.disjoint_left.mp S₁.disjoint_K ⟨(w', v), rfl⟩ hmemK
      · let w' : SphereS2 := ⟨reparamSphereSouth w.1, reparamSphereSouth_mem_sphere (by linarith)⟩
        rw [S₂.extMap_eq w' v] at hmemK
        exact Set.disjoint_left.mp S₂.disjoint_K ⟨(w', v), rfl⟩ hmemK
      · exact N.neck_disj_K (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hmemK
    locally_injective := fun p => by
      by_cases hN : 1 / 4 < p.1.1 2
      · let w' : SphereS2 := ⟨reparamSphereNorth p.1.1, reparamSphereNorth_mem_sphere (by linarith)⟩
        obtain ⟨U₁, hU₁, hU₁_inj⟩ := S₁.locally_injective (w', p.2)
        have hopenN : IsOpen {q : SphereS2 × ClosedD2 | 1 / 4 < q.1.1 2} :=
          isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))
        let gN : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
          (if h : 1 / 8 < q.1.1 2 then ⟨reparamSphereNorth q.1.1, reparamSphereNorth_mem_sphere h⟩ else w', q.2)
        have hgN_p : gN p = (w', p.2) := by
          have h18 : 1 / 8 < p.1.1 2 := by linarith
          dsimp only [gN]; rw [dite_eq_left h18]
        have hgN_cont : ContinuousAt gN p := by
          have hfst_val : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gN q).1.1) p := by
            have hev : (fun q : SphereS2 × ClosedD2 => (gN q).1.1) =ᶠ[𝓝 p]
                fun q => reparamSphereNorth q.1.1 := by
              filter_upwards [hopenN.mem_nhds hN] with q hq
              have hq' : 1 / 4 < q.1.1 2 := hq
              have h18 : 1 / 8 < q.1.1 2 := by linarith
              dsimp only [gN]; rw [dite_eq_left h18]
            have h18p : 1 / 8 < p.1.1 2 := by linarith
            exact (ContinuousAt.comp (g := reparamSphereNorth)
              (f := fun q : SphereS2 × ClosedD2 => q.1.1)
              (contDiffAt_reparamSphereNorth h18p).continuousAt
              (continuous_subtype_val.comp continuous_fst).continuousAt).congr hev.symm
          have hfst : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gN q).1) p :=
            Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr hfst_val
          exact hfst.prodMk continuous_snd.continuousAt
        refine ⟨gN ⁻¹' U₁ ∩ {q | 1 / 4 < q.1.1 2},
          Filter.inter_mem (hgN_cont.preimage_mem_nhds (hgN_p ▸ hU₁)) (hopenN.mem_nhds hN),
          fun a ha b hb hEq => ?_⟩
        have ha2 : 1 / 4 < a.1.1 2 := ha.2
        have hb2 : 1 / 4 < b.1.1 2 := hb.2
        have ha18 : 1 / 8 < a.1.1 2 := by linarith
        have hb18 : 1 / 8 < b.1.1 2 := by linarith
        have hEq' : S₁.framing (gN a) = S₁.framing (gN b) := by
          have ha' : extM (a.1.1, a.2.1) = S₁.framing (gN a) := by
            rw [hExt_eq_N (a.1.1, a.2.1) ha18]
            dsimp only [gN]; rw [dite_eq_left ha18]
            exact S₁.extMap_eq ⟨reparamSphereNorth a.1.1, reparamSphereNorth_mem_sphere ha18⟩ a.2
          have hb' : extM (b.1.1, b.2.1) = S₁.framing (gN b) := by
            rw [hExt_eq_N (b.1.1, b.2.1) hb18]
            dsimp only [gN]; rw [dite_eq_left hb18]
            exact S₁.extMap_eq ⟨reparamSphereNorth b.1.1, reparamSphereNorth_mem_sphere hb18⟩ b.2
          exact ha'.symm.trans (hEq.trans hb')
        have h1 := hU₁_inj ha.1 hb.1 hEq'
        have hv : a.2 = b.2 := by simpa [gN] using congrArg Prod.snd h1
        have hw : reparamSphereNorth a.1.1 = reparamSphereNorth b.1.1 := by
          have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
          dsimp only [gN] at h; rw [dite_eq_left ha18, dite_eq_left hb18] at h; exact h
        have hz_eq : a.1.1 2 = b.1.1 2 :=
          strictMono_neckLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hw)
        have hsc_pos : 0 < neckScaleNorth (a.1.1 2) := by
          by_cases h34 : 3 / 4 ≤ a.1.1 2
          · rw [neckScaleNorth_of_ge h34]; exact one_pos
          · push Not at h34
            have hlat_lo : -1 / 2 < neckLatNorth (a.1.1 2) := by
              have h := strictMono_neckLatNorth ha18
              rw [neckLatNorth_of_le (by norm_num)] at h; linarith
            have hlat_hi : neckLatNorth (a.1.1 2) < 3 / 4 := by
              have h := strictMono_neckLatNorth h34
              rw [neckLatNorth_of_ge le_rfl] at h; exact h
            simp only [neckScaleNorth, not_le.mpr h34, ↓reduceIte]
            exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))
        have hw0 : a.1.1 0 = b.1.1 0 := by
          have h := congrArg (fun x : Euc 3 => x 0) hw
          simp only [reparamSphereNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        have hw1 : a.1.1 1 = b.1.1 1 := by
          have h := congrArg (fun x : Euc 3 => x 1) hw
          simp only [reparamSphereNorth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        exact Prod.ext (Subtype.ext (by ext i; match i with | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hz_eq)) hv
      · by_cases hS : p.1.1 2 < -1 / 4
        · let w' : SphereS2 := ⟨reparamSphereSouth p.1.1, reparamSphereSouth_mem_sphere (by linarith)⟩
          obtain ⟨U₂, hU₂, hU₂_inj⟩ := S₂.locally_injective (w', p.2)
          have hopenS : IsOpen {q : SphereS2 × ClosedD2 | q.1.1 2 < -1 / 4} :=
            isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))
          let gS : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
            (if h : q.1.1 2 < -1 / 8 then ⟨reparamSphereSouth q.1.1, reparamSphereSouth_mem_sphere h⟩ else w', q.2)
          have hgS_p : gS p = (w', p.2) := by
            have h18 : p.1.1 2 < -1 / 8 := by linarith
            dsimp only [gS]; rw [dite_eq_left h18]
          have hgS_cont : ContinuousAt gS p := by
            have hfst_val : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gS q).1.1) p := by
              have hev : (fun q : SphereS2 × ClosedD2 => (gS q).1.1) =ᶠ[𝓝 p]
                  fun q => reparamSphereSouth q.1.1 := by
                filter_upwards [hopenS.mem_nhds hS] with q hq
                have hq' : q.1.1 2 < -1 / 4 := hq
                have h18 : q.1.1 2 < -1 / 8 := by linarith
                dsimp only [gS]; rw [dite_eq_left h18]
              have h18p : p.1.1 2 < -1 / 8 := by linarith
              exact (ContinuousAt.comp (g := reparamSphereSouth)
                (f := fun q : SphereS2 × ClosedD2 => q.1.1)
                (contDiffAt_reparamSphereSouth h18p).continuousAt
                (continuous_subtype_val.comp continuous_fst).continuousAt).congr hev.symm
            have hfst : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gS q).1) p :=
              Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr hfst_val
            exact hfst.prodMk continuous_snd.continuousAt
          refine ⟨gS ⁻¹' U₂ ∩ {q | q.1.1 2 < -1 / 4},
            Filter.inter_mem (hgS_cont.preimage_mem_nhds (hgS_p ▸ hU₂)) (hopenS.mem_nhds hS),
            fun a ha b hb hEq => ?_⟩
          have ha2 : a.1.1 2 < -1 / 4 := ha.2
          have hb2 : b.1.1 2 < -1 / 4 := hb.2
          have ha18 : a.1.1 2 < -1 / 8 := by linarith
          have hb18 : b.1.1 2 < -1 / 8 := by linarith
          have hEq' : S₂.framing (gS a) = S₂.framing (gS b) := by
            have ha' : extM (a.1.1, a.2.1) = S₂.framing (gS a) := by
              rw [hExt_eq_S (a.1.1, a.2.1) ha18]
              dsimp only [gS]; rw [dite_eq_left ha18]
              exact S₂.extMap_eq ⟨reparamSphereSouth a.1.1, reparamSphereSouth_mem_sphere ha18⟩ a.2
            have hb' : extM (b.1.1, b.2.1) = S₂.framing (gS b) := by
              rw [hExt_eq_S (b.1.1, b.2.1) hb18]
              dsimp only [gS]; rw [dite_eq_left hb18]
              exact S₂.extMap_eq ⟨reparamSphereSouth b.1.1, reparamSphereSouth_mem_sphere hb18⟩ b.2
            exact ha'.symm.trans (hEq.trans hb')
          have h1 := hU₂_inj ha.1 hb.1 hEq'
          have hv : a.2 = b.2 := by simpa [gS] using congrArg Prod.snd h1
          have hw : reparamSphereSouth a.1.1 = reparamSphereSouth b.1.1 := by
            have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
            dsimp only [gS] at h; rw [dite_eq_left ha18, dite_eq_left hb18] at h; exact h
          have hz_eq : a.1.1 2 = b.1.1 2 :=
            strictMono_neckLatSouth.injective (congrArg (fun x : Euc 3 => x 2) hw)
          have hsc_pos : 0 < neckScaleNorth (-a.1.1 2) := by
            by_cases h34 : 3 / 4 ≤ -a.1.1 2
            · rw [neckScaleNorth_of_ge h34]; exact one_pos
            · push Not at h34
              have hlat_lo : -1 / 2 < neckLatNorth (-a.1.1 2) := by
                have h := strictMono_neckLatNorth (by linarith : (1 / 8 : ℝ) < -a.1.1 2)
                rw [neckLatNorth_of_le (by norm_num)] at h; linarith
              have hlat_hi : neckLatNorth (-a.1.1 2) < 3 / 4 := by
                have h := strictMono_neckLatNorth h34
                rw [neckLatNorth_of_ge le_rfl] at h; exact h
              simp only [neckScaleNorth, not_le.mpr h34, ↓reduceIte]
              exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))
          have hw0 : a.1.1 0 = b.1.1 0 := by
            have h := congrArg (fun x : Euc 3 => x 0) hw
            simp only [reparamSphereSouth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          have hw1 : a.1.1 1 = b.1.1 1 := by
            have h := congrArg (fun x : Euc 3 => x 1) hw
            simp only [reparamSphereSouth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          exact Prod.ext (Subtype.ext (by ext i; match i with | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hz_eq)) hv
        · push Not at hN hS
          obtain ⟨U, hU, hU_inj⟩ := N.neck_loc_inj p (abs_le.mpr ⟨by linarith, hN⟩)
          have hopenM : IsOpen {q : SphereS2 × ClosedD2 | -3 / 8 < q.1.1 2 ∧ q.1.1 2 < 3 / 8} :=
            (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst))).inter
              (isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst)))
          refine ⟨U ∩ {q | -3 / 8 < q.1.1 2 ∧ q.1.1 2 < 3 / 8},
            Filter.inter_mem hU (hopenM.mem_nhds ⟨by linarith, by linarith⟩),
            fun a ha b hb hEq => hU_inj ha.1 hb.1 ?_⟩
          have ha' := hExt_eq_M (a.1.1, a.2.1) ha.2.1 ha.2.2
          have hb' := hExt_eq_M (b.1.1, b.2.1) hb.2.1 hb.2.2
          exact ha'.symm.trans (hEq.trans hb')
    extMap := extM
    contMDiff_extMap := hExt_md
    extMap_eq := fun _ _ => rfl }

/-- **Exact Core Decomposition of `SmoothFramedNeckData.toCInfFramedSphere`**:
Every point on `(N.toCInfFramedSphere).core` lies in `S₁.core '' {w | -1/4 ≤ w 2}`,
`S₂.core '' {w | w 2 ≤ 1/4}`, or the waist `N.ψ '' (neckModelMap N.ε '' ({|w 2| ≤ 1/4} × {0}))`! -/
theorem SmoothFramedNeckData.range_core_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {S₁ S₂ : CInfFramedSphere M K} (N : SmoothFramedNeckData S₁ S₂) :
    Set.range N.toCInfFramedSphere.core ⊆
      (S₁.core '' {w : SphereS2 | -1 / 4 ≤ w.1 2}) ∪
      (S₂.core '' {w : SphereS2 | w.1 2 ≤ 1 / 4}) ∪
      (N.ψ '' {x : Euc4 | ∃ w : SphereS2, |w.1 2| ≤ 1 / 4 ∧ x = neckModelMap N.ε (w.1, 0)}) := by
  rintro _ ⟨w, rfl⟩
  change (if 1 / 4 < w.1 2 then S₁.extMap (reparamSphereNorth w.1, 0)
    else if w.1 2 < -1 / 4 then S₂.extMap (reparamSphereSouth w.1, 0)
    else N.ψ (neckModelMap N.ε (w.1, 0))) ∈ _
  split_ifs with h1 h2
  · left; left
    let w' : SphereS2 := ⟨reparamSphereNorth w.1, reparamSphereNorth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, (S₁.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hmono := strictMono_neckLatNorth h1
    rw [neckLatNorth_of_le (by norm_num)] at hmono
    change -1 / 4 ≤ neckLatNorth (w.1 2); linarith
  · left; right
    let w' : SphereS2 := ⟨reparamSphereSouth w.1, reparamSphereSouth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, (S₂.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hmono := strictMono_neckLatSouth h2
    rw [neckLatSouth_of_ge (z := -1 / 4) (by norm_num)] at hmono
    change neckLatSouth (w.1 2) ≤ 1 / 4; linarith
  · right
    exact ⟨neckModelMap N.ε (w.1, 0), ⟨w, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩

/-- **Exact Sign-Preserving Bijection & Algebraic Intersection Sum Additivity for
`SmoothFramedNeckData.toCInfFramedSphere` (`sum(F ∩ (S₁ #_N S₂)) = sum(F ∩ S₁) + sum(F ∩ S₂)`)**:
For ANY smooth parametrized surface `(α, X)` avoiding the neck zone `{|w 2| ≤ 3/4}` (where
`reparamSphereNorth = id` on `w 2 > 3/4` and `reparamSphereSouth = id` on `w 2 < -3/4`), the
coincidence set of `(α, X)` with `(N.toCInfFramedSphere).core` is in **EXACT SIGN-PRESERVING
BIJECTION** with `(α ∩ S₁) ⊕ (α ∩ S₂)` — so **`sum(α ∩ (S₁ #_N S₂)) = sum(α ∩ S₁) + sum(α ∩ S₂)`**! -/
theorem SmoothFramedNeckData.intersection_sum_add
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {S₁ S₂ : CInfFramedSphere M K} (N : SmoothFramedNeckData S₁ S₂)
    {X : Type*} (α : X → M) (α_loc : X → Euc 2 → M) (x_coord : X → Euc 2)
    (hAvoidNeck : ∀ (a : X) (w : SphereS2), |w.1 2| ≤ 3 / 4 →
      α a ≠ N.toCInfFramedSphere.core w)
    (hS1_polar : ∀ (a : X) (w : SphereS2), α a = S₁.core w → 3 / 4 < w.1 2)
    (hS2_polar : ∀ (a : X) (w : SphereS2), α a = S₂.core w → w.1 2 < -3 / 4)
    (hfin1 : {p : X × SphereS2 | α p.1 = S₁.core p.2}.Finite)
    (hfin2 : {p : X × SphereS2 | α p.1 = S₂.core p.2}.Finite) :
    let G := N.toCInfFramedSphere
    ∃ (hfinG : {p : X × SphereS2 | α p.1 = G.core p.2}.Finite),
      letI : Fintype {p : X × SphereS2 | α p.1 = G.core p.2} := hfinG.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = S₁.core p.2} := hfin1.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = S₂.core p.2} := hfin2.fintype
      (∑ p : {p : X × SphereS2 | α p.1 = G.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D G p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
      (∑ p : {p : X × SphereS2 | α p.1 = S₁.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D S₁ p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
      (∑ p : {p : X × SphereS2 | α p.1 = S₂.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D S₂ p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) := by
  classical
  let G := N.toCInfFramedSphere
  have hG_eq_S1_nhds : ∀ {w : SphereS2}, 3 / 4 < w.1 2 →
      sphereLocalCoreMap4D G w =ᶠ[𝓝 (sphereLocalCoord4D w)] sphereLocalCoreMap4D S₁ w := by
    intro w hw
    have hcont : Continuous (fun u : Euc 2 => (sphereLocalParam4D w u) 2) := by
      unfold sphereLocalParam4D; split_ifs
      · exact (PiLp.continuous_apply 2 _ 2).comp contDiff_sphereS2HemispherePlus.continuous
      · exact (PiLp.continuous_apply 2 _ 2).comp
          (contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff).continuous
    have hopen : IsOpen {u : Euc 2 | 3 / 4 < (sphereLocalParam4D w u) 2} :=
      isOpen_Ioi.preimage hcont
    have h0 : 3 / 4 < (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 := by
      have hmem : sphereLocalParam4D w (sphereLocalCoord4D w) = w.1 := by
        have hpos : 0 ≤ w.1 2 := by linarith
        have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hd : 0 < 1 + w.1 2 := by linarith
        have hst : stereoDenom (sphereLocalCoord4D w) = 2 / (1 + w.1 2) := by
          simp only [stereoDenom, sphereLocalCoord4D, hpos, ↓reduceIte, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd.ne']; nlinarith
        ext i; match i with
        | 0 =>
          simp only [sphereLocalParam4D, hpos, ↓reduceIte, sphereS2HemispherePlus]
          rw [hst]
          simp only [sphereLocalCoord4D, hpos, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hd.ne']
        | 1 =>
          simp only [sphereLocalParam4D, hpos, ↓reduceIte, sphereS2HemispherePlus]
          rw [hst]
          simp only [sphereLocalCoord4D, hpos, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hd.ne']
        | 2 =>
          simp only [sphereLocalParam4D, hpos, ↓reduceIte, sphereS2HemispherePlus]
          rw [hst]
          simp only [sphereLocalCoord4D, hpos, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hd.ne']; nlinarith
      rw [hmem]; exact hw
    filter_upwards [hopen.mem_nhds h0] with u hu
    change (if 1 / 4 < (sphereLocalParam4D w u) 2 then S₁.extMap (reparamSphereNorth (sphereLocalParam4D w u), 0)
      else if (sphereLocalParam4D w u) 2 < -1 / 4 then S₂.extMap (reparamSphereSouth (sphereLocalParam4D w u), 0)
      else N.ψ (neckModelMap N.ε (sphereLocalParam4D w u, 0))) = S₁.extMap (sphereLocalParam4D w u, 0)
    have hu' : 3 / 4 < (sphereLocalParam4D w u) 2 := hu
    have hgt : 1 / 4 < (sphereLocalParam4D w u) 2 := by linarith
    simp only [hgt, ↓reduceIte]
    congr 2
    ext i; match i with
    | 0 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
    | 1 => simp [reparamSphereNorth, neckScaleNorth_of_ge hu'.le]
    | 2 => simp [reparamSphereNorth, neckLatNorth_of_ge hu'.le]
  have hG_eq_S2_nhds : ∀ {w : SphereS2}, w.1 2 < -3 / 4 →
      sphereLocalCoreMap4D G w =ᶠ[𝓝 (sphereLocalCoord4D w)] sphereLocalCoreMap4D S₂ w := by
    intro w hw
    have hcont : Continuous (fun u : Euc 2 => (sphereLocalParam4D w u) 2) := by
      unfold sphereLocalParam4D; split_ifs
      · exact (PiLp.continuous_apply 2 _ 2).comp contDiff_sphereS2HemispherePlus.continuous
      · exact (PiLp.continuous_apply 2 _ 2).comp
          (contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2CLE.contDiff).continuous
    have hopen : IsOpen {u : Euc 2 | (sphereLocalParam4D w u) 2 < -3 / 4} :=
      isOpen_Iio.preimage hcont
    have h0 : (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 < -3 / 4 := by
      have hmem : sphereLocalParam4D w (sphereLocalCoord4D w) = w.1 := by
        have hneg : ¬ (0 ≤ w.1 2) := by linarith
        have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hd : 0 < 1 - w.1 2 := by linarith
        have hst : stereoDenom (WithLp.toLp 2 ![(sphereLocalCoord4D w) 0, -(sphereLocalCoord4D w) 1]) =
            2 / (1 - w.1 2) := by
          simp only [stereoDenom, sphereLocalCoord4D, hneg, ↓reduceIte, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
          field_simp [hd.ne']; nlinarith
        ext i; match i with
        | 0 =>
          simp only [sphereLocalParam4D, hneg, ↓reduceIte, sphereS2HemisphereMinusOriented,
            sphereS2HemisphereMinus]
          rw [hst]
          simp only [sphereLocalCoord4D, hneg, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hd.ne']
        | 1 =>
          simp only [sphereLocalParam4D, hneg, ↓reduceIte, sphereS2HemisphereMinusOriented,
            sphereS2HemisphereMinus]
          rw [hst]
          simp only [sphereLocalCoord4D, hneg, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one,
            Matrix.cons_val_zero, neg_neg]
          field_simp [hd.ne']
        | 2 =>
          simp only [sphereLocalParam4D, hneg, ↓reduceIte, sphereS2HemisphereMinusOriented,
            sphereS2HemisphereMinus]
          rw [hst]
          simp only [sphereLocalCoord4D, hneg, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
          field_simp [hd.ne']; nlinarith
      rw [hmem]; exact hw
    filter_upwards [hopen.mem_nhds h0] with u hu
    change (if 1 / 4 < (sphereLocalParam4D w u) 2 then S₁.extMap (reparamSphereNorth (sphereLocalParam4D w u), 0)
      else if (sphereLocalParam4D w u) 2 < -1 / 4 then S₂.extMap (reparamSphereSouth (sphereLocalParam4D w u), 0)
      else N.ψ (neckModelMap N.ε (sphereLocalParam4D w u, 0))) = S₂.extMap (sphereLocalParam4D w u, 0)
    have hu' : (sphereLocalParam4D w u) 2 < -3 / 4 := hu
    have hng : ¬ (1 / 4 < (sphereLocalParam4D w u) 2) := by linarith
    have hlt : (sphereLocalParam4D w u) 2 < -1 / 4 := by linarith
    simp only [hng, hlt, ↓reduceIte]
    congr 2
    ext i; match i with
    | 0 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -(sphereLocalParam4D w u) 2)]
    | 1 => simp [reparamSphereSouth, neckScaleNorth_of_ge (by linarith : 3 / 4 ≤ -(sphereLocalParam4D w u) 2)]
    | 2 => simp [reparamSphereSouth, neckLatSouth_of_le hu'.le]
  have hG_core_S1 : ∀ {w : SphereS2}, 3 / 4 < w.1 2 → G.core w = S₁.core w := fun hw => by
    have h := (hG_eq_S1_nhds hw).self_of_nhds
    rwa [sphereLocalCoreMap4D_apply_coord G, sphereLocalCoreMap4D_apply_coord S₁] at h
  have hG_core_S2 : ∀ {w : SphereS2}, w.1 2 < -3 / 4 → G.core w = S₂.core w := fun hw => by
    have h := (hG_eq_S2_nhds hw).self_of_nhds
    rwa [sphereLocalCoreMap4D_apply_coord G, sphereLocalCoreMap4D_apply_coord S₂] at h
  let eSum : ↥{p : X × SphereS2 | α p.1 = S₁.core p.2} ⊕ ↥{p : X × SphereS2 | α p.1 = S₂.core p.2} ≃
      ↥{p : X × SphereS2 | α p.1 = G.core p.2} :=
    { toFun := Sum.elim
        (fun p => ⟨p.1, p.2.trans (hG_core_S1 (hS1_polar p.1.1 p.1.2 p.2)).symm⟩)
        (fun p => ⟨p.1, p.2.trans (hG_core_S2 (hS2_polar p.1.1 p.1.2 p.2)).symm⟩)
      invFun := fun p =>
        if h1 : 3 / 4 < p.1.2.1 2 then Sum.inl ⟨p.1, p.2.trans (hG_core_S1 h1)⟩
        else Sum.inr ⟨p.1, p.2.trans (hG_core_S2 (by
          by_contra hge; push Not at h1 hge
          exact hAvoidNeck p.1.1 p.1.2 (abs_le.mpr ⟨by linarith, h1⟩) p.2))⟩
      left_inv := fun s => by
        cases s with
        | inl p =>
          have h1 := hS1_polar p.1.1 p.1.2 p.2
          simp [h1]
        | inr p =>
          have h2 := hS2_polar p.1.1 p.1.2 p.2
          have h1 : ¬ (3 / 4 < p.1.2.1 2) := by linarith
          simp [h1]
      right_inv := fun p => by
        by_cases h1 : 3 / 4 < p.1.2.1 2
        · simp [h1]
        · simp [h1] }
  have := hfin1.to_subtype
  have := hfin2.to_subtype
  have hfinG : {p : X × SphereS2 | α p.1 = G.core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eSum)
  refine ⟨hfinG, ?_⟩
  have hcomp := @Equiv.sum_comp _ _ ℤ (@instFintypeSum _ _ hfin1.fintype hfin2.fintype) hfinG.fintype
    inferInstance eSum
    (fun p : ↥{p : X × SphereS2 | α p.1 = G.core p.2} =>
      manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2))
  change (@Finset.sum _ _ _ (@Finset.univ _ hfinG.fintype) fun p : ↥{p : X × SphereS2 | α p.1 = G.core p.2} =>
      manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
    (@Finset.sum _ _ _ (@Finset.univ _ hfin1.fintype) _) +
    (@Finset.sum _ _ _ (@Finset.univ _ hfin2.fintype) _)
  rw [← hcomp, @Fintype.sum_sum_type _ _ _ hfin1.fintype hfin2.fintype]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    have hfd : fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.2) =
        fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D S₁ p.1.2)
          (sphereLocalCoord4D p.1.2) :=
      ((hG_eq_S1_nhds (hS1_polar p.1.1 p.1.2 p.2)).fun_comp
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)))).fderiv_eq
    change manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D S₁ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2)
    unfold manifoldTransverseSign4D transverseSign
    dsimp only
    have htd : transverseDiffMap (rfl : 2 + 2 = 4)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ α_loc p.1.1)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      transverseDiffMap (rfl : 2 + 2 = 4)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ α_loc p.1.1)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D S₁ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) := by
      unfold transverseDiffMap; rw [hfd]
    rw [htd]
  · apply Finset.sum_congr rfl; intro p _
    have hfd : fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.2) =
        fderiv ℝ (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D S₂ p.1.2)
          (sphereLocalCoord4D p.1.2) :=
      ((hG_eq_S2_nhds (hS2_polar p.1.1 p.1.2 p.2)).fun_comp
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)))).fderiv_eq
    change manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D S₂ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2)
    unfold manifoldTransverseSign4D transverseSign
    dsimp only
    have htd : transverseDiffMap (rfl : 2 + 2 = 4)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ α_loc p.1.1)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D G p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) =
      transverseDiffMap (rfl : 2 + 2 = 4)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ α_loc p.1.1)
        (chartAt Euc4 (α_loc p.1.1 (x_coord p.1.1)) ∘ sphereLocalCoreMap4D S₂ p.1.2)
        (x_coord p.1.1) (sphereLocalCoord4D p.1.2) := by
      unfold transverseDiffMap; rw [hfd]
    rw [htd]

/-- **Double-Neck Step 3 Dual Algebraic Duality Theorem (`doubleTube_algebraic_duality_4d`)**:
Applying `SmoothFramedNeckData.intersection_sum_add` TWICE — tubing a local linking sphere `L`
into an opposite-sign parallel pushoff pair `(gPos, gNeg)` via two smooth framed necks `N₁, N₂`
to produce `dual := N₂.toCInfFramedSphere` (`L #_{N₁} gPos #_{N₂} gNeg`) — proves:
for EVERY smooth surface `(α, X)` avoiding the necks (with `∑(α ∩ gPos) + ∑(α ∩ gNeg) = 0`),
**`∑(α ∩ dual) = ∑(α ∩ L)`**!! -/
theorem doubleTube_algebraic_duality_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {L gPos gNeg : CInfFramedSphere M K}
    (N₁ : SmoothFramedNeckData L gPos)
    (N₂ : SmoothFramedNeckData N₁.toCInfFramedSphere gNeg)
    {X : Type*} (α : X → M) (α_loc : X → Euc 2 → M) (x_coord : X → Euc 2)
    (hAvoidN1 : ∀ (a : X) (w : SphereS2), |w.1 2| ≤ 3 / 4 → α a ≠ N₁.toCInfFramedSphere.core w)
    (hAvoidN2 : ∀ (a : X) (w : SphereS2), |w.1 2| ≤ 3 / 4 → α a ≠ N₂.toCInfFramedSphere.core w)
    (hL_pol : ∀ (a : X) (w : SphereS2), α a = L.core w → 3 / 4 < w.1 2)
    (hPos_pol : ∀ (a : X) (w : SphereS2), α a = gPos.core w → w.1 2 < -3 / 4)
    (hN1_pol : ∀ (a : X) (w : SphereS2), α a = N₁.toCInfFramedSphere.core w → 3 / 4 < w.1 2)
    (hNeg_pol : ∀ (a : X) (w : SphereS2), α a = gNeg.core w → w.1 2 < -3 / 4)
    (hfinL : {p : X × SphereS2 | α p.1 = L.core p.2}.Finite)
    (hfinP : {p : X × SphereS2 | α p.1 = gPos.core p.2}.Finite)
    (hfinN : {p : X × SphereS2 | α p.1 = gNeg.core p.2}.Finite)
    (hCancel :
      letI : Fintype {p : X × SphereS2 | α p.1 = gPos.core p.2} := hfinP.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = gNeg.core p.2} := hfinN.fintype
      (∑ p : {p : X × SphereS2 | α p.1 = gPos.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D gPos p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
      (∑ p : {p : X × SphereS2 | α p.1 = gNeg.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D gNeg p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) = 0) :
    let dual := N₂.toCInfFramedSphere
    ∃ (hfinD : {p : X × SphereS2 | α p.1 = dual.core p.2}.Finite),
      letI : Fintype {p : X × SphereS2 | α p.1 = dual.core p.2} := hfinD.fintype
      letI : Fintype {p : X × SphereS2 | α p.1 = L.core p.2} := hfinL.fintype
      (∑ p : {p : X × SphereS2 | α p.1 = dual.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D dual p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
      (∑ p : {p : X × SphereS2 | α p.1 = L.core p.2},
        manifoldTransverseSign4D orient (α_loc p.1.1) (sphereLocalCoreMap4D L p.1.2)
          (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) := by
  classical
  obtain ⟨hfin1, hsum1⟩ := N₁.intersection_sum_add orient α α_loc x_coord hAvoidN1 hL_pol hPos_pol hfinL hfinP
  obtain ⟨hfin2, hsum2⟩ := N₂.intersection_sum_add orient α α_loc x_coord hAvoidN2 hN1_pol hNeg_pol hfin1 hfinN
  refine ⟨hfin2, ?_⟩
  linarith [hsum1, hsum2, hCancel]

end Part4SmoothFramedConnectedSum

/-! ## Part 5 — Concrete Non-Vacuity Witnesses & `#print axioms` -/

section Part5NonVacuity

/-- Concrete non-vacuity witness at `η = 1/32` proving simultaneously:
1. Exact `+1` inward-collar transverse sign at `(0, 13/8 - η/2, 0, 0)`,
2. Exact `-1` and `+1` opposite-sign arch crossings at `(0, 2, ±r_hit, 0)`,
3. Full 4×4 framing Jacobian bijectivity at `(northPoleS2, 0)`,
4. Explicit nullhomotopy inside `thinSuperEllipsoidBall3D 2 (1/32) ⊆ thinBox (1/32)`. -/
theorem nonvacuity_thinSuperEllipsoid_signs_jacobian_and_ball3D :
    let η : ℝ := 1 / 32
    let hη : 0 < η := by norm_num
    let hη_lt : η < 1 / 16 := by norm_num
    let S := thinSuperEllipsoidSphere4D 2 η (by omega) hη hη_lt
    let u_in : Euc 2 := WithLp.toLp 2 ![0, 1 - 4 * η]
    let w_pos := thinSuperEllipsoidArchPosPt 2 η (by omega) hη
    let w_neg := thinSuperEllipsoidArchNegPt 2 η (by omega) hη
    let p_pos : Euc 2 := WithLp.toLp 2 ![0, thinSuperEllipsoidArchHitRadius 2 η]
    let p_neg : Euc 2 := WithLp.toLp 2 ![0, -thinSuperEllipsoidArchHitRadius 2 η]
    transverseSign (rfl : 2 + 2 = 4) whitneyInnerCoreEuc4
        (sphereLocalCoreMap4D S northPoleS2) u_in (sphereLocalCoord4D northPoleS2) = 1 ∧
    transverseSign (rfl : 2 + 2 = 4) archSheet4D
        (sphereLocalCoreMap4D S w_pos) p_pos (sphereLocalCoord4D w_pos) = -1 ∧
    transverseSign (rfl : 2 + 2 = 4) archSheet4D
        (sphereLocalCoreMap4D S w_neg) p_neg (sphereLocalCoord4D w_neg) = 1 ∧
    Function.Bijective (fderiv ℝ (sphereLocalFramedMap4D S northPoleS2)
        (euc2ProdToEuc4 (sphereLocalCoord4D northPoleS2, (0 : Euc 2)))) ∧
    (∃ H : C(unitInterval × SphereS2, Euc4),
      (∀ w, H (0, w) = S.core w) ∧ (∀ w, H (1, w) = thinSuperEllipsoidCenter) ∧
      (∀ p, H p ∈ thinSuperEllipsoidBall3D 2 η)) := by
  refine ⟨whitneyInner_thinSuperEllipsoid_transverseSign_eq_one (by omega) (by norm_num) (by norm_num),
    archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one (by omega) (by norm_num) (by norm_num),
    archSheet_thinSuperEllipsoid_neg_transverseSign_eq_one (by omega) (by norm_num) (by norm_num),
    bijective_fderiv_thinSuperEllipsoid_framing (by omega) (by norm_num) (by norm_num)
      northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
  obtain ⟨H, h0, h1, hball, _⟩ :=
    thinSuperEllipsoidSphere4D_nullhomotopic_in_thinBox (m := 2) (η := 1 / 32)
      (by omega) (by norm_num) (by norm_num)
  exact ⟨H, h0, h1, hball⟩

/-- Concrete Euclidean non-vacuity witness for `exists_oppositeSign_parallelPushoff_cinfPair_4d`
applied to `thinSuperEllipsoidSphere4D 2 (1/32)` in `Euc4`! -/
theorem nonvacuity_oppositeSign_parallelPushoff_cinfPair_euc4 :
    let g := thinSuperEllipsoidSphere4D 2 (1 / 32) (by omega) (by norm_num) (by norm_num)
    ∃ (gPos gNeg : CInfFramedSphere Euc4 ∅),
      Set.range gPos.framing ⊆ Set.range g.framing ∧
      Set.range gNeg.framing ⊆ Set.range g.framing ∧
      Disjoint (Set.range gPos.framing) (Set.range gNeg.framing) ∧
      Disjoint (Set.range gPos.framing) (Set.range g.core) ∧
      Disjoint (Set.range gNeg.framing) (Set.range g.core) := by
  let g := thinSuperEllipsoidSphere4D 2 (1 / 32) (by omega) (by norm_num) (by norm_num)
  let orientEuc : SmoothOrientation4D Euc4 :=
    { chartSign := (SmoothOrientation.euclidean 4).chartSign
      chartSign_eq_pm_one := (SmoothOrientation.euclidean 4).chartSign_eq_pm_one
      chartSign_compat := (SmoothOrientation.euclidean 4).chartSign_compat
      chartSign_locallyConstant := (SmoothOrientation.euclidean 4).chartSign_locallyConstant }
  obtain ⟨gPos, gNeg, hsub1, hsub2, _, _, hdisjPN, hdisjP, hdisjN, _, _, _⟩ :=
    exists_oppositeSign_parallelPushoff_cinfPair_4d orientEuc g
      (thinSuperEllipsoidSphere4D_framing_inj (by omega) (by norm_num) (by norm_num))
      (k := 0) Fin.elim0 (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
      (m := 0) Fin.elim0 (fun b => Fin.elim0 b) (fun b => Fin.elim0 b)
  exact ⟨gPos, gNeg, hsub1, hsub2, hdisjPN, hdisjP, hdisjN⟩

end Part5NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.whitneyInner_thinSuperEllipsoid_transverseSign_eq_one
#print axioms Poincare4DModern.Outer.archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one
#print axioms Poincare4DModern.Outer.archSheet_thinSuperEllipsoid_neg_transverseSign_eq_one
#print axioms Poincare4DModern.Outer.bijective_fderiv_thinSuperEllipsoid_framing
#print axioms Poincare4DModern.Outer.thinSuperEllipsoidSphere4D_core_eq_levelSet
#print axioms Poincare4DModern.Outer.thinSuperEllipsoidSphere4D_nullhomotopic_in_thinBox
#print axioms Poincare4DModern.Outer.thinSuperEllipsoidBall3D_inter_innerDisc_iff
#print axioms Poincare4DModern.Outer.manifoldTransverseSign4D_reverseOrient_right
#print axioms Poincare4DModern.Outer.manifoldTransverseSign4D_sphereLocalParam4D_invariant_left
#print axioms Poincare4DModern.Outer.exists_oppositeSign_parallelPushoff_cinfPair_4d
#print axioms Poincare4DModern.Outer.neckProfile_injective
#print axioms Poincare4DModern.Outer.neckProfile_speed_pos
#print axioms Poincare4DModern.Outer.SmoothFramedNeckData.toCInfFramedSphere
#print axioms Poincare4DModern.Outer.SmoothFramedNeckData.intersection_sum_add
#print axioms Poincare4DModern.Outer.doubleTube_algebraic_duality_4d
#print axioms Poincare4DModern.Outer.nonvacuity_thinSuperEllipsoid_signs_jacobian_and_ball3D
#print axioms Poincare4DModern.Outer.nonvacuity_oppositeSign_parallelPushoff_cinfPair_euc4
