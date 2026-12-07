import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D

/-!
# AGY #63 — Frontier #3 `v5_canon` Obstruction 8 — Module 03C1: Explicit Global Diffeomorphism Charts & Linking Map
(`BKKPR15_16Stage4_SwarmTorusV5Close_03C1_Obstruction8Maps4D`)

Constructs the explicit 3-chart global `C^∞` diffeomorphism realization `(φ₁, φ₂, φ₃)` in `Euc4`
and the polynomial-paraboloid linking map `v5cObs8LinkMap : Euc4 → ℂ` for Obstruction 8:

1. **`v5cObs8Chart1, v5cObs8Chart2, v5cObs8Chart3 : SmoothChart4D Euc4 ∅`**:
   - `φ₁, φ₂` are explicit global polynomial quadratic-shear `C^∞` diffeomorphisms `Euc4 ≃ Euc4`
     bending `Slab₁, Slab₂` into opposing paraboloid domes `y 0 = ±(L - κ (y 1 ^ 2 + y 2 ^ 2))`
     at `y 3 = 0` (`L = 2 / 25`, `κ = 10`, `c₂ = 7 / 10`, `r_* = 63 / 64`, `θ_* = 11 / 160`)
     while pushing `Body₁ ∪ Punc₁ ∪ CapA₁` into `{y 0 < -1 / 2}` and `Body₂ ∪ Punc₂ ∪ CapA₂`
     into `{y 0 > +1 / 2}`.
   - `φ₃` is an explicit affine similarity centered at the north pole `(L, 0, 0, 0)` of scale
     `s₃ = 7 / 200`, placing `Body₃ ∪ Punc₃` cleanly around `Slab₁` while linking the enclosed
     2-sphere `S²_link ⊆ Slab₁ ∪ Slab₂`.
2. **`v5c_obs8_zero_set_subset_slabs`**:
   The zero set `{y : Euc4 | v5cObs8LinkMap y = 0}` is completely covered by
   `v5cObs8Chart1.scaledEmbed '' Slab ∪ v5cObs8Chart2.scaledEmbed '' Slab`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Obstruction8Charts

/-! ## Section 1: Explicit Parameters & Global Polynomial Diffeomorphisms -/

def v5cObs8L : ℝ := 2 / 25
def v5cObs8Kappa : ℝ := 10
def v5cObs8C2 : ℝ := 7 / 10
def v5cObs8RStar : ℝ := 63 / 64
def v5cObs8ThetaStar : ℝ := 11 / 160
def v5cObs8S3 : ℝ := 7 / 200

/-- Base rigid motion `A(z) = ((R_* z) 0 - r_* + L, z 2 - c₂, z 3, (R_* z) 1)` rotating
`(z 0, z 1)` by `-θ_*` and translating `(r_* cos θ_*, r_* sin θ_*, c₂, 0)` to `(L, 0, 0, 0)`. -/
def v5cObs8Rigid (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1 - v5cObs8RStar + v5cObs8L,
    z 2 - v5cObs8C2,
    z 3,
    -Real.sin v5cObs8ThetaStar * z 0 + Real.cos v5cObs8ThetaStar * z 1]

/-- Exact inverse of `v5cObs8Rigid`. -/
def v5cObs8RigidInv (a : Euc4) : Euc4 :=
  let u0 := a 0 + v5cObs8RStar - v5cObs8L
  WithLp.toLp 2 ![
    Real.cos v5cObs8ThetaStar * u0 - Real.sin v5cObs8ThetaStar * a 3,
    Real.sin v5cObs8ThetaStar * u0 + Real.cos v5cObs8ThetaStar * a 3,
    a 1 + v5cObs8C2,
    a 2]

/-- Global `C^∞` quadratic-shear diffeomorphism for Chart 1 (`Slab₁` forms upper dome). -/
def v5cObs8Map1 (z : Euc4) : Euc4 :=
  let a := v5cObs8Rigid z
  WithLp.toLp 2 ![a 0 - v5cObs8Kappa * (a 1 ^ 2 + a 2 ^ 2), a 1, a 2, a 3]

/-- Exact global `C^∞` inverse of `v5cObs8Map1`. -/
def v5cObs8Inv1 (y : Euc4) : Euc4 :=
  v5cObs8RigidInv (WithLp.toLp 2 ![y 0 + v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2), y 1, y 2, y 3])

/-- Global `C^∞` reflected quadratic-shear diffeomorphism for Chart 2 (`Slab₂` forms lower dome). -/
def v5cObs8Map2 (z : Euc4) : Euc4 :=
  let a := v5cObs8Rigid z
  WithLp.toLp 2 ![-a 0 + v5cObs8Kappa * (a 1 ^ 2 + a 2 ^ 2), a 1, a 2, -a 3]

/-- Exact global `C^∞` inverse of `v5cObs8Map2`. -/
def v5cObs8Inv2 (y : Euc4) : Euc4 :=
  v5cObs8RigidInv (WithLp.toLp 2 ![-y 0 + v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2), y 1, y 2, -y 3])

/-- Global affine similarity for Chart 3 centered at the north pole `(L, 0, 0, 0)`. -/
def v5cObs8Map3 (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![v5cObs8L + v5cObs8S3 * z 0, v5cObs8S3 * z 2, v5cObs8S3 * z 3, v5cObs8S3 * z 1]

/-- Exact inverse of `v5cObs8Map3`. -/
def v5cObs8Inv3 (y : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(y 0 - v5cObs8L) / v5cObs8S3, y 3 / v5cObs8S3, y 1 / v5cObs8S3, y 2 / v5cObs8S3]

lemma v5cObs8RigidInv_left (z : Euc4) : v5cObs8RigidInv (v5cObs8Rigid z) = z := by
  ext i
  have hcs : Real.cos v5cObs8ThetaStar ^ 2 + Real.sin v5cObs8ThetaStar ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  fin_cases i
  · change Real.cos v5cObs8ThetaStar *
        ((Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1 - v5cObs8RStar + v5cObs8L) +
          v5cObs8RStar - v5cObs8L) -
      Real.sin v5cObs8ThetaStar *
        (-Real.sin v5cObs8ThetaStar * z 0 + Real.cos v5cObs8ThetaStar * z 1) = z 0
    linear_combination z 0 * hcs
  · change Real.sin v5cObs8ThetaStar *
        ((Real.cos v5cObs8ThetaStar * z 0 + Real.sin v5cObs8ThetaStar * z 1 - v5cObs8RStar + v5cObs8L) +
          v5cObs8RStar - v5cObs8L) +
      Real.cos v5cObs8ThetaStar *
        (-Real.sin v5cObs8ThetaStar * z 0 + Real.cos v5cObs8ThetaStar * z 1) = z 1
    linear_combination z 1 * hcs
  · change (z 2 - v5cObs8C2) + v5cObs8C2 = z 2; ring
  · rfl

lemma v5cObs8RigidInv_right (a : Euc4) : v5cObs8Rigid (v5cObs8RigidInv a) = a := by
  ext i
  have hcs : Real.cos v5cObs8ThetaStar ^ 2 + Real.sin v5cObs8ThetaStar ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  fin_cases i
  · change Real.cos v5cObs8ThetaStar *
        (Real.cos v5cObs8ThetaStar * (a 0 + v5cObs8RStar - v5cObs8L) - Real.sin v5cObs8ThetaStar * a 3) +
      Real.sin v5cObs8ThetaStar *
        (Real.sin v5cObs8ThetaStar * (a 0 + v5cObs8RStar - v5cObs8L) + Real.cos v5cObs8ThetaStar * a 3) -
      v5cObs8RStar + v5cObs8L = a 0
    linear_combination (a 0 + v5cObs8RStar - v5cObs8L) * hcs
  · change (a 1 + v5cObs8C2) - v5cObs8C2 = a 1; ring
  · rfl
  · change -Real.sin v5cObs8ThetaStar *
        (Real.cos v5cObs8ThetaStar * (a 0 + v5cObs8RStar - v5cObs8L) - Real.sin v5cObs8ThetaStar * a 3) +
      Real.cos v5cObs8ThetaStar *
        (Real.sin v5cObs8ThetaStar * (a 0 + v5cObs8RStar - v5cObs8L) + Real.cos v5cObs8ThetaStar * a 3) = a 3
    linear_combination a 3 * hcs

lemma v5cObs8Inv1_left (z : Euc4) : v5cObs8Inv1 (v5cObs8Map1 z) = z := by
  unfold v5cObs8Inv1 v5cObs8Map1
  have hmid : (WithLp.toLp 2 ![
      (v5cObs8Rigid z 0 - v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2)) +
        v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2),
      v5cObs8Rigid z 1, v5cObs8Rigid z 2, v5cObs8Rigid z 3] : Euc4) = v5cObs8Rigid z := by
    ext i; fin_cases i <;> simp
  exact (congrArg v5cObs8RigidInv hmid).trans (v5cObs8RigidInv_left z)

lemma v5cObs8Inv1_right (y : Euc4) : v5cObs8Map1 (v5cObs8Inv1 y) = y := by
  unfold v5cObs8Map1 v5cObs8Inv1
  rw [v5cObs8RigidInv_right]
  ext i; fin_cases i <;> simp

lemma v5cObs8Inv2_left (z : Euc4) : v5cObs8Inv2 (v5cObs8Map2 z) = z := by
  unfold v5cObs8Inv2 v5cObs8Map2
  have hmid : (WithLp.toLp 2 ![
      -(-v5cObs8Rigid z 0 + v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2)) +
        v5cObs8Kappa * (v5cObs8Rigid z 1 ^ 2 + v5cObs8Rigid z 2 ^ 2),
      v5cObs8Rigid z 1, v5cObs8Rigid z 2, - -v5cObs8Rigid z 3] : Euc4) = v5cObs8Rigid z := by
    ext i; fin_cases i <;> simp
  exact (congrArg v5cObs8RigidInv hmid).trans (v5cObs8RigidInv_left z)

lemma v5cObs8Inv2_right (y : Euc4) : v5cObs8Map2 (v5cObs8Inv2 y) = y := by
  unfold v5cObs8Map2 v5cObs8Inv2
  rw [v5cObs8RigidInv_right]
  ext i; fin_cases i <;> simp

lemma v5cObs8Inv3_left (z : Euc4) : v5cObs8Inv3 (v5cObs8Map3 z) = z := by
  have hs : v5cObs8S3 ≠ 0 := by norm_num [v5cObs8S3]
  ext i; fin_cases i
  · change (v5cObs8L + v5cObs8S3 * z 0 - v5cObs8L) / v5cObs8S3 = z 0; field_simp [hs]; ring
  · change (v5cObs8S3 * z 1) / v5cObs8S3 = z 1; field_simp [hs]
  · change (v5cObs8S3 * z 2) / v5cObs8S3 = z 2; field_simp [hs]
  · change (v5cObs8S3 * z 3) / v5cObs8S3 = z 3; field_simp [hs]

lemma v5cObs8Inv3_right (y : Euc4) : v5cObs8Map3 (v5cObs8Inv3 y) = y := by
  have hs : v5cObs8S3 ≠ 0 := by norm_num [v5cObs8S3]
  ext i; fin_cases i
  · change v5cObs8L + v5cObs8S3 * ((y 0 - v5cObs8L) / v5cObs8S3) = y 0; field_simp [hs]; ring
  · change v5cObs8S3 * (y 1 / v5cObs8S3) = y 1; field_simp [hs]
  · change v5cObs8S3 * (y 2 / v5cObs8S3) = y 2; field_simp [hs]
  · change v5cObs8S3 * (y 3 / v5cObs8S3) = y 3; field_simp [hs]

private lemma v5c_contDiff_euc4_of_coords {f : Euc4 → Euc4}
    (h0 : ContDiff ℝ ∞ fun z : Euc4 => f z 0)
    (h1 : ContDiff ℝ ∞ fun z : Euc4 => f z 1)
    (h2 : ContDiff ℝ ∞ fun z : Euc4 => f z 2)
    (h3 : ContDiff ℝ ∞ fun z : Euc4 => f z 3) :
    ContDiff ℝ ∞ f := by
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 => f z i) :=
    contDiff_pi.mpr fun i => by fin_cases i; exact h0; exact h1; exact h2; exact h3
  have hEq : f = fun z => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => f z i) := by
    funext z; ext i; rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma v5c_contDiff_euc4_coord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_v5cObs8Rigid : ContDiff ℝ ∞ v5cObs8Rigid := by
  refine v5c_contDiff_euc4_of_coords ?_ ?_ ?_ ?_
  · exact (((contDiff_const.mul (v5c_contDiff_euc4_coord 0)).add
      (contDiff_const.mul (v5c_contDiff_euc4_coord 1))).sub contDiff_const).add contDiff_const
  · exact (v5c_contDiff_euc4_coord 2).sub contDiff_const
  · exact v5c_contDiff_euc4_coord 3
  · exact (contDiff_const.mul (v5c_contDiff_euc4_coord 0)).add
      (contDiff_const.mul (v5c_contDiff_euc4_coord 1))

lemma contDiff_v5cObs8RigidInv : ContDiff ℝ ∞ v5cObs8RigidInv := by
  have hu0 : ContDiff ℝ ∞ (fun a : Euc4 => a 0 + v5cObs8RStar - v5cObs8L) :=
    ((v5c_contDiff_euc4_coord 0).add contDiff_const).sub contDiff_const
  refine v5c_contDiff_euc4_of_coords ?_ ?_ ?_ ?_
  · exact (contDiff_const.mul hu0).sub (contDiff_const.mul (v5c_contDiff_euc4_coord 3))
  · exact (contDiff_const.mul hu0).add (contDiff_const.mul (v5c_contDiff_euc4_coord 3))
  · exact (v5c_contDiff_euc4_coord 1).add contDiff_const
  · exact v5c_contDiff_euc4_coord 2

lemma contDiff_v5cObs8Map1 : ContDiff ℝ ∞ v5cObs8Map1 := by
  have ha (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => v5cObs8Rigid z i) :=
    (v5c_contDiff_euc4_coord i).comp contDiff_v5cObs8Rigid
  refine v5c_contDiff_euc4_of_coords ?_ (ha 1) (ha 2) (ha 3)
  exact (ha 0).sub (contDiff_const.mul (((ha 1).pow 2).add ((ha 2).pow 2)))

lemma contDiff_v5cObs8Inv1 : ContDiff ℝ ∞ v5cObs8Inv1 := by
  have hmid : ContDiff ℝ ∞ (fun y : Euc4 =>
      (WithLp.toLp 2 ![y 0 + v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2), y 1, y 2, y 3] : Euc4)) := by
    refine v5c_contDiff_euc4_of_coords ?_ (v5c_contDiff_euc4_coord 1)
      (v5c_contDiff_euc4_coord 2) (v5c_contDiff_euc4_coord 3)
    exact (v5c_contDiff_euc4_coord 0).add
      (contDiff_const.mul (((v5c_contDiff_euc4_coord 1).pow 2).add ((v5c_contDiff_euc4_coord 2).pow 2)))
  exact contDiff_v5cObs8RigidInv.comp hmid

lemma contDiff_v5cObs8Map2 : ContDiff ℝ ∞ v5cObs8Map2 := by
  have ha (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => v5cObs8Rigid z i) :=
    (v5c_contDiff_euc4_coord i).comp contDiff_v5cObs8Rigid
  refine v5c_contDiff_euc4_of_coords ?_ (ha 1) (ha 2) (ha 3).neg
  exact (ha 0).neg.add (contDiff_const.mul (((ha 1).pow 2).add ((ha 2).pow 2)))

lemma contDiff_v5cObs8Inv2 : ContDiff ℝ ∞ v5cObs8Inv2 := by
  have hmid : ContDiff ℝ ∞ (fun y : Euc4 =>
      (WithLp.toLp 2 ![-y 0 + v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2), y 1, y 2, -y 3] : Euc4)) := by
    refine v5c_contDiff_euc4_of_coords ?_ (v5c_contDiff_euc4_coord 1)
      (v5c_contDiff_euc4_coord 2) (v5c_contDiff_euc4_coord 3).neg
    exact (v5c_contDiff_euc4_coord 0).neg.add
      (contDiff_const.mul (((v5c_contDiff_euc4_coord 1).pow 2).add ((v5c_contDiff_euc4_coord 2).pow 2)))
  exact contDiff_v5cObs8RigidInv.comp hmid

lemma contDiff_v5cObs8Map3 : ContDiff ℝ ∞ v5cObs8Map3 := by
  refine v5c_contDiff_euc4_of_coords ?_ ?_ ?_ ?_
  · exact contDiff_const.add (contDiff_const.mul (v5c_contDiff_euc4_coord 0))
  · exact contDiff_const.mul (v5c_contDiff_euc4_coord 2)
  · exact contDiff_const.mul (v5c_contDiff_euc4_coord 3)
  · exact contDiff_const.mul (v5c_contDiff_euc4_coord 1)

lemma contDiff_v5cObs8Inv3 : ContDiff ℝ ∞ v5cObs8Inv3 := by
  refine v5c_contDiff_euc4_of_coords ?_ ?_ ?_ ?_
  · exact ((v5c_contDiff_euc4_coord 0).sub contDiff_const).div_const v5cObs8S3
  · exact (v5c_contDiff_euc4_coord 3).div_const v5cObs8S3
  · exact (v5c_contDiff_euc4_coord 1).div_const v5cObs8S3
  · exact (v5c_contDiff_euc4_coord 2).div_const v5cObs8S3

/-- Package any global `C^∞` diffeomorphism `φ : Euc4 ≃ Euc4` (with inverse `ψ`) as a genuine
`SmoothChart4D Euc4 ∅` with `scaledEmbed = φ` and `4 * scale < radius`. -/
def v5cChartOfGlobalDiffeo (φ ψ : Euc4 → Euc4)
    (hL : ∀ z, ψ (φ z) = z) (hR : ∀ y, φ (ψ y) = y)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) : SmoothChart4D Euc4 ∅ where
  e := (⟨⟨ψ, φ, hR, hL⟩, hψ.continuous, hφ.continuous⟩ : Euc4 ≃ₜ Euc4).toOpenPartialHomeomorph
  e_mem_atlas := by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e' he'
    have he'_eq : e' = OpenPartialHomeomorph.refl Euc4 := by simpa using he'
    subst he'_eq
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change ContDiffOn ℝ ∞ (fun x => φ x) _; exact hφ.contDiffOn
      · change ContDiffOn ℝ ∞ (fun x => ψ x) _; exact hψ.contDiffOn
    · refine ⟨?_, ?_⟩
      · change ContDiffOn ℝ ∞ (fun x => ψ x) _; exact hψ.contDiffOn
      · change ContDiffOn ℝ ∞ (fun x => φ x) _; exact hφ.contDiffOn
  center := 0
  radius := 5
  radius_pos := by norm_num
  scale := 1
  scale_pos := by norm_num
  closedBall_subset_target := by simp
  disjoint_K := disjoint_empty _

lemma v5cChartOfGlobalDiffeo_scaledEmbed (φ ψ : Euc4 → Euc4)
    (hL : ∀ z, ψ (φ z) = z) (hR : ∀ y, φ (ψ y) = y)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (z : Euc4) :
    (v5cChartOfGlobalDiffeo φ ψ hL hR hφ hψ).scaledEmbed z = φ z := by
  change φ (0 + (1 : ℝ) • z) = φ z
  simp

def v5cObs8Chart1 : SmoothChart4D Euc4 ∅ :=
  v5cChartOfGlobalDiffeo v5cObs8Map1 v5cObs8Inv1 v5cObs8Inv1_left v5cObs8Inv1_right
    contDiff_v5cObs8Map1 contDiff_v5cObs8Inv1

def v5cObs8Chart2 : SmoothChart4D Euc4 ∅ :=
  v5cChartOfGlobalDiffeo v5cObs8Map2 v5cObs8Inv2 v5cObs8Inv2_left v5cObs8Inv2_right
    contDiff_v5cObs8Map2 contDiff_v5cObs8Inv2

def v5cObs8Chart3 : SmoothChart4D Euc4 ∅ :=
  v5cChartOfGlobalDiffeo v5cObs8Map3 v5cObs8Inv3 v5cObs8Inv3_left v5cObs8Inv3_right
    contDiff_v5cObs8Map3 contDiff_v5cObs8Inv3

lemma v5cObs8Chart1_scaledEmbed (z : Euc4) : v5cObs8Chart1.scaledEmbed z = v5cObs8Map1 z :=
  v5cChartOfGlobalDiffeo_scaledEmbed _ _ _ _ _ _ z

lemma v5cObs8Chart2_scaledEmbed (z : Euc4) : v5cObs8Chart2.scaledEmbed z = v5cObs8Map2 z :=
  v5cChartOfGlobalDiffeo_scaledEmbed _ _ _ _ _ _ z

lemma v5cObs8Chart3_scaledEmbed (z : Euc4) : v5cObs8Chart3.scaledEmbed z = v5cObs8Map3 z :=
  v5cChartOfGlobalDiffeo_scaledEmbed _ _ _ _ _ _ z

/-! ## Section 2: Explicit Linking Map `v5cObs8LinkMap` & Zero-Set Slab Coverage -/

/-- Upper paraboloid dome `f₊(y₁, y₂) = L - κ (y₁² + y₂²)`. -/
def v5cObs8FPlus (y1 y2 : ℝ) : ℝ :=
  v5cObs8L - v5cObs8Kappa * (y1 ^ 2 + y2 ^ 2)

/-- Lower paraboloid dome `f₋(y₁, y₂) = -L + κ (y₁² + y₂²)`. -/
def v5cObs8FMinus (y1 y2 : ℝ) : ℝ :=
  -v5cObs8L + v5cObs8Kappa * (y1 ^ 2 + y2 ^ 2)

/-- Explicit continuous linking map `Euc4 → ℂ` vanishing strictly on the paraboloid 2-sphere
`S²_link = {y 3 = 0, max (y 0 - f₊) (f₋ - y 0) = 0} ⊆ Slab₁ ∪ Slab₂`. -/
def v5cObs8LinkMap (y : Euc4) : ℂ :=
  ⟨max (y 0 - v5cObs8FPlus (y 1) (y 2)) (v5cObs8FMinus (y 1) (y 2) - y 0), y 3⟩

lemma continuous_v5cObs8LinkMap : Continuous v5cObs8LinkMap := by
  have hc (i : Fin 4) : Continuous (fun y : Euc4 => y i) := (v5c_contDiff_euc4_coord i).continuous
  have hfp : Continuous (fun y : Euc4 => v5cObs8FPlus (y 1) (y 2)) :=
    continuous_const.sub (continuous_const.mul (((hc 1).pow 2).add ((hc 2).pow 2)))
  have hfm : Continuous (fun y : Euc4 => v5cObs8FMinus (y 1) (y 2)) :=
    continuous_const.add (continuous_const.mul (((hc 1).pow 2).add ((hc 2).pow 2)))
  have hre : Continuous (fun y : Euc4 =>
      max (y 0 - v5cObs8FPlus (y 1) (y 2)) (v5cObs8FMinus (y 1) (y 2) - y 0)) :=
    ((hc 0).sub hfp).max (hfm.sub (hc 0))
  exact ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp (hc 3)).mul (continuous_const : Continuous fun _ : Euc4 => Complex.I))).congr
      fun y => by apply Complex.ext <;> simp [v5cObs8LinkMap]

/-- Model B-cap outer `w 1 = 0` slab `Slab := swarmModelMeridianB.framing '' {1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0}`. -/
def v5cModelSlabB : Set Euc4 :=
  swarmModelMeridianB.framing ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}

lemma v5c_exists_w0_thetaStar :
    ∃ w0 : ℝ, |w0| ≤ 1 ∧ swarmShiftAngle (w0 / 8) = v5cObs8ThetaStar := by
  have hsin_gt : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
    Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 8)
  have hsin_lt : Real.sin (1 / 8) < 1 / 8 := Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 8)
  have hlo : swarmShiftAngle (-(1 / 8 : ℝ)) ≤ v5cObs8ThetaStar := by
    unfold swarmShiftAngle v5cObs8ThetaStar
    rw [Real.sin_neg]; linarith
  have hhi : v5cObs8ThetaStar ≤ swarmShiftAngle (1 / 8 : ℝ) := by
    unfold swarmShiftAngle v5cObs8ThetaStar
    linarith
  have hcont : Continuous (fun t : ℝ => swarmShiftAngle (t / 8)) :=
    contDiff_swarmShiftAngle.continuous.comp (continuous_id.div_const 8)
  obtain ⟨w0, hw0_mem, hw0_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn
    ⟨by simpa [neg_div] using hlo, hhi⟩
  exact ⟨w0, abs_le.mpr hw0_mem, hw0_eq⟩

/-- **Zero-Set Slab Coverage (`v5c_obs8_zero_set_subset_slabs`)**:
Every zero `y : Euc4` of `v5cObs8LinkMap` lies in `(v5cObs8Chart1.scaledEmbed '' v5cModelSlabB) ∪
(v5cObs8Chart2.scaledEmbed '' v5cModelSlabB)`. -/
theorem v5c_obs8_zero_set_subset_slabs (y : Euc4) (hy : v5cObs8LinkMap y = 0) :
    y ∈ v5cObs8Chart1.scaledEmbed '' v5cModelSlabB ∨
    y ∈ v5cObs8Chart2.scaledEmbed '' v5cModelSlabB := by
  have hy_re : max (y 0 - v5cObs8FPlus (y 1) (y 2)) (v5cObs8FMinus (y 1) (y 2) - y 0) = 0 := by
    simpa [v5cObs8LinkMap] using congrArg Complex.re hy
  have hy3 : y 3 = 0 := by
    simpa [v5cObs8LinkMap] using congrArg Complex.im hy
  have hle1 : y 0 - v5cObs8FPlus (y 1) (y 2) ≤ 0 := by
    rw [← hy_re]; exact le_max_left _ _
  have hle2 : v5cObs8FMinus (y 1) (y 2) - y 0 ≤ 0 := by
    rw [← hy_re]; exact le_max_right _ _
  have hsq_le : y 1 ^ 2 + y 2 ^ 2 ≤ 1 / 125 := by
    unfold v5cObs8FPlus v5cObs8L v5cObs8Kappa at hle1
    unfold v5cObs8FMinus v5cObs8L v5cObs8Kappa at hle2
    linarith
  let v : Euc 2 := WithLp.toLp 2 ![y 1 + v5cObs8C2, y 2]
  have hv_sq : ‖v‖ ^ 2 = (y 1 + v5cObs8C2) ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [v, Real.norm_eq_abs, sq_abs]
  have hy1_abs : |y 1| ≤ 9 / 100 := by
    have : y 1 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg (y 2)]
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (y 1)]
  have hv_lo : v5cObs8RStar / 2 ≤ ‖v‖ := by
    have hlo_sq : (v5cObs8RStar / 2) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hv_sq]; unfold v5cObs8RStar v5cObs8C2
      have h1 := (abs_le.mp hy1_abs).1
      nlinarith [sq_nonneg (y 2)]
    nlinarith [norm_nonneg v, show (0 : ℝ) ≤ v5cObs8RStar / 2 by norm_num [v5cObs8RStar]]
  have hv_hi : ‖v‖ ≤ v5cObs8RStar := by
    have hhi_sq : ‖v‖ ^ 2 ≤ v5cObs8RStar ^ 2 := by
      rw [hv_sq]; unfold v5cObs8RStar v5cObs8C2
      have h2 := (abs_le.mp hy1_abs).2
      nlinarith [sq_nonneg (y 2)]
    nlinarith [norm_nonneg v, show (0 : ℝ) ≤ v5cObs8RStar by norm_num [v5cObs8RStar]]
  have hr_pos : 0 < v5cObs8RStar := by norm_num [v5cObs8RStar]
  obtain ⟨u_raw, hu_raw⟩ := swarmDiskShift2D_bijective.2 (v5cObs8RStar⁻¹ • v)
  have hu_norm : ‖-u_raw‖ = ‖v‖ / v5cObs8RStar := by
    rw [norm_neg, ← norm_swarmDiskShift2D u_raw, hu_raw, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_eq_div]
  have hu_le1 : ‖-u_raw‖ ≤ 1 := by
    rw [hu_norm, div_le_one hr_pos]; exact hv_hi
  have hu_ge_half : (1 / 2 : ℝ) ≤ ‖-u_raw‖ := by
    rw [hu_norm, le_div_iff₀ hr_pos]; linarith
  obtain ⟨w0, hw0_abs, hw0_eq⟩ := v5c_exists_w0_thetaStar
  let p : StandardHandle :=
    (⟨-u_raw, mem_closedBall_zero_iff.mpr hu_le1⟩,
     ⟨WithLp.toLp 2 ![w0, 0], mem_closedBall_zero_iff.mpr (by
       have hsq : ‖(WithLp.toLp 2 ![w0, 0] : Euc 2)‖ ^ 2 ≤ 1 := by
         rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
         nlinarith [abs_le.mp hw0_abs]
       nlinarith [norm_nonneg (WithLp.toLp 2 ![w0, 0] : Euc 2)])⟩)
  have hp_mem : swarmModelMeridianB.framing p ∈ v5cModelSlabB :=
    ⟨p, ⟨hu_ge_half, by simp [p]⟩, rfl⟩
  have hfp_eq : swarmModelMeridianB.framing p =
      euc2ProdToEuc4 (v5cObs8RStar • rotAngle2D v5cObs8ThetaStar torusBaseE0, v) := by
    change swarmMeridianBExt (handleToEuc4 p) = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, Real.cos_zero, Real.sin_zero, add_zero, sub_zero,
      neg_neg, hw0_eq, hu_raw]
    have hcoeff : (1 - (1 : ℝ) / 64) = v5cObs8RStar := by norm_num [v5cObs8RStar]
    rw [hcoeff, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hrig : v5cObs8Rigid (swarmModelMeridianB.framing p) =
      WithLp.toLp 2 ![v5cObs8L, y 1, y 2, 0] := by
    rw [hfp_eq]
    have hcs : Real.cos v5cObs8ThetaStar ^ 2 + Real.sin v5cObs8ThetaStar ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hc0 : (euc2ProdToEuc4 (v5cObs8RStar • rotAngle2D v5cObs8ThetaStar torusBaseE0, v)) 0 =
        v5cObs8RStar * Real.cos v5cObs8ThetaStar := by
      simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    have hc1 : (euc2ProdToEuc4 (v5cObs8RStar • rotAngle2D v5cObs8ThetaStar torusBaseE0, v)) 1 =
        v5cObs8RStar * Real.sin v5cObs8ThetaStar := by
      simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    ext i; fin_cases i
    · change Real.cos v5cObs8ThetaStar * (euc2ProdToEuc4 _ 0) +
          Real.sin v5cObs8ThetaStar * (euc2ProdToEuc4 _ 1) - v5cObs8RStar + v5cObs8L = v5cObs8L
      rw [hc0, hc1]; linear_combination v5cObs8RStar * hcs
    · change (y 1 + v5cObs8C2) - v5cObs8C2 = y 1; ring
    · rfl
    · change -Real.sin v5cObs8ThetaStar * (euc2ProdToEuc4 _ 0) +
          Real.cos v5cObs8ThetaStar * (euc2ProdToEuc4 _ 1) = 0
      rw [hc0, hc1]; ring
  have hcases : y 0 = v5cObs8FPlus (y 1) (y 2) ∨ y 0 = v5cObs8FMinus (y 1) (y 2) := by
    rcases max_choice (y 0 - v5cObs8FPlus (y 1) (y 2)) (v5cObs8FMinus (y 1) (y 2) - y 0) with hm | hm
    · left; rw [hm] at hy_re; linarith
    · right; rw [hm] at hy_re; linarith
  rcases hcases with hplus | hminus
  · left
    refine ⟨swarmModelMeridianB.framing p, hp_mem, ?_⟩
    rw [v5cObs8Chart1_scaledEmbed]
    unfold v5cObs8Map1; rw [hrig]
    ext i; fin_cases i
    · change v5cObs8L - v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2) = y 0
      exact hplus.symm
    · rfl
    · rfl
    · exact hy3.symm
  · right
    refine ⟨swarmModelMeridianB.framing p, hp_mem, ?_⟩
    rw [v5cObs8Chart2_scaledEmbed]
    unfold v5cObs8Map2; rw [hrig]
    ext i; fin_cases i
    · change -v5cObs8L + v5cObs8Kappa * (y 1 ^ 2 + y 2 ^ 2) = y 0
      exact hminus.symm
    · rfl
    · rfl
    · simp [hy3]

end Obstruction8Charts

#print axioms v5cObs8Chart1
#print axioms v5cObs8Chart2
#print axioms v5cObs8Chart3
#print axioms v5c_obs8_zero_set_subset_slabs

end SwarmV5Close

end Poincare4DModern.Core
