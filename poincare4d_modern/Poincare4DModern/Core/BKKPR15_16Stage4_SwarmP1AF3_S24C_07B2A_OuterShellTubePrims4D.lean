/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07B1_ExteriorPairOfPants4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-!
# Frontier #3 Stage-4 `Sub2.5` (Cluster A) — Module 07B2A:
# Outer-Shell (`1 < ‖v‖ < 9/8`) Meridian-Tube `Cdx25B2RegularAnnulus` Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07B2A_OuterShellTubePrims4D`)

Provides the complete closed-form `C^∞` Euclidean `Cdx25B2RegularAnnulus Euc4` building blocks
that carry the two zero-twist meridian rims of `S24C_07B1`'s exterior pair-of-pants
(`s24cPopTorus4D`) through the outer shell `1 < ‖v‖ < 9/8`:
1. **`s24c_torusStraightTube4D`**: straight segment in `(α, β)` on `T²` with simultaneous linear
   radial-layer shift `r₀ → r₁` (matching ALL 4 pair-of-pants puncture rims of `S24C_07B1`
   pointwise identically and shifting each tube into its own private disjoint `‖v‖`-layer!).
2. **`s24c_torusArcTurn4D`**: full `±π/2` circular-arc turn in `(α, β)` on `T²` at constant
   shell height `r ∈ (0, 1/8)` (explicit `C^∞` midpoint left inverse!).
3. **`s24c_baseStraightTube4D`** & **`s24c_baseArcTurn4D`**: arbitrary-length straight segments
   and `±π/2` turns in `Euc 2 × Euc 2` coordinates — simultaneously powering BOTH:
   - the `torusChordMap` seam crossing across `Sub24ProtStage1HalfwayNeck.outer_collar_eq`
     (`1/4 - 1/1024 < ‖q‖ < 1/4 + 1/1024`), AND
   - outer-shell meridian transport over `(S1.B.base k).F (S1.ρ k)` to any retained-base pole!
4. **`s24c_chordS1_eq_rotAngle2D`** & **`s24c_torusToChordSplice4D`**: exact smooth bridge
   connecting angle-framed `torusThickMap` tubes (`δ_w * w 0`) to chord-framed `torusChordMap`
   tubes (`chordS1 (δ_q * w 0)`) with strictly positive derivative and global injectivity!
5. **`s24c_postcomp_regular`**: pushes any `Cdx25B2RegularAnnulus Euc4` through an open regular
   injective manifold chart `F : Euc4 → M` into a `Cdx25B2RegularAnnulus M`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Open Annulus Domain, Rotation Addition, Chord Identity & Chart Pushforward -/

section OuterShellHelpers

/-- Open neighborhood of `cdx25B_annulus` (`1 ≤ ‖u‖ ≤ 3/2, ‖w‖ ≤ 1`) with `s = 2(‖u‖ - 1) ∈ (-1/10, 11/10)`,
so `|s - 1/2| < 3 / 5` everywhere on `s24cAnnOpen`. -/
def s24cAnnOpen : Set Euc4 :=
  {p : Euc4 | (19 / 20 : ℝ) < ‖(euc4ToEuc2Prod p).1‖ ∧
    ‖(euc4ToEuc2Prod p).1‖ < 31 / 20 ∧ ‖(euc4ToEuc2Prod p).2‖ < 3 / 2}

/-- Normalized radial parameter `s(p) = 2 * (‖u‖ - 1)` mapping `‖u‖ ∈ [1, 3/2]` onto `[0, 1]`. -/
def s24cAnnS (p : Euc4) : ℝ :=
  2 * (‖(euc4ToEuc2Prod p).1‖ - 1)

lemma s24cAnnOpen_isOpen : IsOpen s24cAnnOpen := by
  have h1 : IsOpen {p : Euc4 | (19 / 20 : ℝ) < ‖(euc4ToEuc2Prod p).1‖} :=
    isOpen_lt continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm
  have h2 : IsOpen {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < (31 / 20 : ℝ)} :=
    isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const
  have h3 : IsOpen {p : Euc4 | ‖(euc4ToEuc2Prod p).2‖ < (3 / 2 : ℝ)} :=
    isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const
  exact h1.inter (h2.inter h3)

lemma cdx25B_annulus_subset_s24cAnnOpen : cdx25B_annulus ⊆ s24cAnnOpen :=
  fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩

lemma s24cAnnOpen_fst_ne_zero {p : Euc4} (hp : p ∈ s24cAnnOpen) :
    (euc4ToEuc2Prod p).1 ≠ 0 := by
  intro h0; have := hp.1; rw [h0, norm_zero] at this; linarith

lemma s24cAnnS_sub_half_lt {p : Euc4} (hp : p ∈ s24cAnnOpen) :
    |s24cAnnS p - 1 / 2| < 3 / 5 := by
  unfold s24cAnnS
  rw [abs_lt]
  exact ⟨by linarith [hp.1], by linarith [hp.2.1]⟩

lemma s24cAnnS_handle (q : attachingRegion) : s24cAnnS (handleToEuc4 q.1) = 0 := by
  unfold s24cAnnS handleToEuc4
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]
  norm_num

lemma s24cAnnS_outer (q : attachingRegion) :
    s24cAnnS (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
  unfold s24cAnnS
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
    mem_sphere_zero_iff_norm.mp q.2]
  norm_num

lemma s24c_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D (a + b) u = rotAngle2D a (rotAngle2D b u) := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

/-- Exact identity `chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0` for `|s| ≤ 2`. -/
lemma s24c_chordS1_eq_rotAngle2D {s : ℝ} (hs : |s| ≤ 2) :
    chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0 := by
  have hs_lo : -1 ≤ s / 2 := by linarith [(abs_le.mp hs).1]
  have hs_hi : s / 2 ≤ 1 := by linarith [(abs_le.mp hs).2]
  have hsin : Real.sin (Real.arcsin (s / 2)) = s / 2 := Real.sin_arcsin hs_lo hs_hi
  have hcos : Real.cos (Real.arcsin (s / 2)) = Real.sqrt (1 - s ^ 2 / 4) := by
    rw [Real.cos_arcsin]
    congr 1; ring
  rw [rotAngle2D_torusBaseE0]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, chordS1, Matrix.cons_val_zero]
    rw [Real.cos_two_mul', hsin]
    ring
  · simp only [Fin.mk_one, Fin.isValue, chordS1, Matrix.cons_val_one]
    rw [Real.sin_two_mul, hsin, hcos]
    ring

/-- Push any `Cdx25B2RegularAnnulus Euc4` forward through an open regular injective manifold chart. -/
def s24c_postcomp_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (A : Cdx25B2RegularAnnulus Euc4) {V : Set Euc4} (hV : IsOpen V)
    {F : Euc4 → M}
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_bij : ∀ p ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p))
    (hF_inj : Set.InjOn F V)
    (hSub : A.F '' cdx25B_annulus ⊆ V) :
    Cdx25B2RegularAnnulus M := by
  have hA_cd_euc : ContDiffOn ℝ ∞ A.F A.U := contMDiffOn_iff_contDiffOn.mp A.hcd
  have hA_bij_euc : ∀ z ∈ A.U, Function.Bijective (fderiv ℝ A.F z) := fun z hz => by
    simpa [chartAt, Function.comp_def] using A.hbij z hz
  have hPre := cdx25B2_precomp_regular A.hU hV hF_cd hF_bij hA_cd_euc hA_bij_euc
  exact {
    U := A.U ∩ A.F ⁻¹' V
    F := F ∘ A.F
    hU := hPre.1
    hSub := fun z hz => ⟨A.hSub hz, hSub ⟨z, hz, rfl⟩⟩
    hcd := hPre.2.1
    hbij := hPre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      A.hinj hz₁ hz₂ (hF_inj (hSub ⟨z₁, hz₁, rfl⟩) (hSub ⟨z₂, hz₂, rfl⟩) hEq) }

private lemma s24c_euc2_pair_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g₁ g₂ : X → ℝ} {x : X} (h1 : ContDiffAt ℝ ∞ g₁ x) (h2 : ContDiffAt ℝ ∞ g₂ x) :
    ContDiffAt ℝ ∞ (fun q => (WithLp.toLp 2 ![g₁ q, g₂ q] : Euc 2)) x := by
  have hEq : (fun q => (WithLp.toLp 2 ![g₁ q, g₂ q] : Euc 2)) = fun q =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => g₁ q | ⟨1, _⟩ => g₂ q) := by
    funext q; ext i; fin_cases i <;> simp
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact h1
  · exact h2

private lemma s24c_torusThickMap_comp_contDiffAt {fθ fφ fv : Euc4 → Euc 2} {p : Euc4}
    (h1 : ContDiffAt ℝ ∞ fθ p) (h2 : ContDiffAt ℝ ∞ fφ p) (h3 : ContDiffAt ℝ ∞ fv p) :
    ContDiffAt ℝ ∞ (fun q => torusThickMap (fθ q) (fφ q) (fv q)) p := by
  unfold torusThickMap
  have hc0 : ContDiffAt ℝ ∞ (fun q => 1 + (1 / 4 : ℝ) * fv q 0) p :=
    contDiffAt_const.add (contDiffAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p h3))
  have hc1 : ContDiffAt ℝ ∞ (fun q => 1 + (1 / 4 : ℝ) * fv q 1) p :=
    contDiffAt_const.add (contDiffAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p h3))
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp p ((hc0.smul h1).prodMk (hc1.smul h2))

private lemma s24c_sin_ne_pm_one {t : ℝ} (ht : |t| < 3 / 4) :
    Real.sin t ≠ -1 ∧ Real.sin t ≠ 1 := by
  have habs : |Real.sin t| < 1 := Real.abs_sin_le_abs.trans_lt (by linarith)
  exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩

private lemma s24c_arcsin_sin_of_abs_lt {t : ℝ} (ht : |t| < 1) :
    Real.arcsin (Real.sin t) = t :=
  Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp ht).1])
                  (by linarith [Real.two_le_pi, (abs_lt.mp ht).2])

private lemma s24c_sgn_sq (b : Bool) : ((if b then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1)) = 1 := by
  cases b <;> norm_num

end OuterShellHelpers

/-! ## Section 2: Primitive 1 — Straight Torus-Surface Meridian Tube (`s24cTorusStraightTube4D`) -/

section TorusStraightTube

/-- Admissible parameter bundle for a straight torus-surface outer-shell meridian tube
from `(α₀, β₀, r₀)` to `(α₁, β₁, r₁)` with tangential width `δ_w` and radial width `δ_r`. -/
structure S24CTorusStraightParams (α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ) : Prop where
  hne : (α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2 > 0
  hδw0 : 0 < δ_w
  hδr0 : 0 < δ_r
  hα_ang : (3 / 5 : ℝ) * |α₁ - α₀| + (3 / 2 : ℝ) * δ_w < 3 / 4
  hβ_ang : (3 / 5 : ℝ) * |β₁ - β₀| + (3 / 2 : ℝ) * δ_w < 3 / 4
  hr_lo : (1 / 10 : ℝ) * |r₁ - r₀| + (3 / 2 : ℝ) * δ_r < min r₀ r₁
  hr_hi : max r₀ r₁ + (1 / 10 : ℝ) * |r₁ - r₀| + (3 / 2 : ℝ) * δ_r < 1 / 8

/-- Explicit straight torus-surface outer-shell meridian tube map in `torusThickMap` coordinates. -/
def s24cTorusStraightMap (α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ) (flipW0 flipV : Bool) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let s := s24cAnnS p
  let σ : Euc 2 := ‖u‖⁻¹ • u
  let dα := α₁ - α₀
  let dβ := β₁ - β₀
  let L := Real.sqrt (dα ^ 2 + dβ ^ 2)
  let sgnW : ℝ := if flipW0 then -1 else 1
  let α := α₀ + s * dα + (sgnW * δ_w * w 0) * (-dβ / L)
  let β := β₀ + s * dβ + (sgnW * δ_w * w 0) * (dα / L)
  let r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
  torusThickMap (rotAngle2D α torusBaseE0) (rotAngle2D β torusBaseE0)
    (r • (if flipV then -σ else σ))

/-- Explicit `C^∞` midpoint left inverse of `s24cTorusStraightMap`. -/
def s24cTorusStraightInv (α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ) (flipW0 flipV : Bool) (y : Euc4) : Euc4 :=
  let α_mid := (α₀ + α₁) / 2
  let β_mid := (β₀ + β₁) / 2
  let dα := α₁ - α₀
  let dβ := β₁ - β₀
  let L := Real.sqrt (dα ^ 2 + dβ ^ 2)
  let sgnW : ℝ := if flipW0 then -1 else 1
  let θ := torusThickInvTheta y
  let φ := torusThickInvPhi y
  let v := torusThickInvV y
  let xα := Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) θ)
  let xβ := Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) φ)
  let s := 1 / 2 + (xα * dα + xβ * dβ) / (dα ^ 2 + dβ ^ 2)
  let w0 := sgnW * (-xα * dβ + xβ * dα) / (L * δ_w)
  let w1 := (‖v‖ - (1 + (r₀ + s * (r₁ - r₀)))) / δ_r
  let u := ((1 + s / 2) * ‖v‖⁻¹) • (if flipV then -v else v)
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![w0, w1])

private lemma s24cTorusStraight_rad_bounds {α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusStraightParams α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r)
    {p : Euc4} (hmem : p ∈ s24cAnnOpen) :
    1 < 1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 ∧
    1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 < 9 / 8 := by
  have hs_lo : -(1 / 10 : ℝ) < s24cAnnS p := by unfold s24cAnnS; linarith [hmem.1]
  have hs_hi : s24cAnnS p < 11 / 10 := by unfold s24cAnnS; linarith [hmem.2.1]
  have hw1 : |(euc4ToEuc2Prod p).2 1| < 3 / 2 :=
    (s24c_euc2_abs_apply_le _ 1).trans_lt hmem.2.2
  have h1 := (abs_lt.mp hw1).1
  have h2 := (abs_lt.mp hw1).2
  have hlin_lo : min r₀ r₁ - (1 / 10 : ℝ) * |r₁ - r₀| < r₀ + s24cAnnS p * (r₁ - r₀) := by
    rcases le_total r₀ r₁ with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg (by linarith)]
      nlinarith
    · rw [min_eq_right hle, abs_of_nonpos (by linarith)]
      nlinarith
  have hlin_hi : r₀ + s24cAnnS p * (r₁ - r₀) < max r₀ r₁ + (1 / 10 : ℝ) * |r₁ - r₀| := by
    rcases le_total r₀ r₁ with hle | hle
    · rw [max_eq_right hle, abs_of_nonneg (by linarith)]
      nlinarith
    · rw [max_eq_left hle, abs_of_nonpos (by linarith)]
      nlinarith
  constructor
  · nlinarith [hp.hδr0, hp.hr_lo]
  · nlinarith [hp.hδr0, hp.hr_hi]

private lemma s24cTorusStraight_angle_bounds {α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusStraightParams α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r) (flipW0 : Bool)
    {p : Euc4} (hmem : p ∈ s24cAnnOpen) :
    let s := s24cAnnS p
    let w := (euc4ToEuc2Prod p).2
    let dα := α₁ - α₀
    let dβ := β₁ - β₀
    let L := Real.sqrt (dα ^ 2 + dβ ^ 2)
    let sgnW : ℝ := if flipW0 then -1 else 1
    |α₀ + s * dα + (sgnW * δ_w * w 0) * (-dβ / L) - (α₀ + α₁) / 2| < 3 / 4 ∧
    |β₀ + s * dβ + (sgnW * δ_w * w 0) * (dα / L) - (β₀ + β₁) / 2| < 3 / 4 := by
  dsimp only
  set s := s24cAnnS p
  set w := (euc4ToEuc2Prod p).2
  set dα := α₁ - α₀
  set dβ := β₁ - β₀
  set L := Real.sqrt (dα ^ 2 + dβ ^ 2)
  set sgnW : ℝ := if flipW0 then -1 else 1
  have hLpos : 0 < L := Real.sqrt_pos.mpr hp.hne
  have hLsq : L ^ 2 = dα ^ 2 + dβ ^ 2 := Real.sq_sqrt hp.hne.le
  have hdβ_le : |dβ| ≤ L := by
    have : dβ ^ 2 ≤ L ^ 2 := by rw [hLsq]; nlinarith [sq_nonneg dα]
    rw [← sq_abs dβ] at this
    nlinarith [abs_nonneg dβ, hLpos]
  have hdα_le : |dα| ≤ L := by
    have : dα ^ 2 ≤ L ^ 2 := by rw [hLsq]; nlinarith [sq_nonneg dβ]
    rw [← sq_abs dα] at this
    nlinarith [abs_nonneg dα, hLpos]
  have hs_lt : |s - 1 / 2| < 3 / 5 := s24cAnnS_sub_half_lt hmem
  have hw0_lt : |w 0| < 3 / 2 := (s24c_euc2_abs_apply_le w 0).trans_lt hmem.2.2
  have hsgn_abs : |sgnW| = 1 := by cases flipW0 <;> simp [sgnW]
  have hdiv_β : |-dβ / L| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hLpos, div_le_one hLpos]; exact hdβ_le
  have hdiv_α : |dα / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hLpos, div_le_one hLpos]; exact hdα_le
  constructor
  · have hEq : α₀ + s * dα + (sgnW * δ_w * w 0) * (-dβ / L) - (α₀ + α₁) / 2 =
        (s - 1 / 2) * dα + (sgnW * δ_w * w 0) * (-dβ / L) := by ring
    rw [hEq]
    have htri := abs_add_le ((s - 1 / 2) * dα) ((sgnW * δ_w * w 0) * (-dβ / L))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hp.hδw0] at htri
    have h1 : |s - 1 / 2| * |dα| ≤ (3 / 5 : ℝ) * |dα| :=
      mul_le_mul_of_nonneg_right hs_lt.le (abs_nonneg _)
    have h2 : δ_w * |w 0| * |-dβ / L| ≤ (3 / 2 : ℝ) * δ_w := by
      calc δ_w * |w 0| * |-dβ / L| ≤ δ_w * |w 0| * 1 :=
            mul_le_mul_of_nonneg_left hdiv_β (by positivity)
        _ = δ_w * |w 0| := mul_one _
        _ ≤ δ_w * (3 / 2) := mul_le_mul_of_nonneg_left hw0_lt.le hp.hδw0.le
        _ = (3 / 2) * δ_w := mul_comm _ _
    linarith [hp.hα_ang]
  · have hEq : β₀ + s * dβ + (sgnW * δ_w * w 0) * (dα / L) - (β₀ + β₁) / 2 =
        (s - 1 / 2) * dβ + (sgnW * δ_w * w 0) * (dα / L) := by ring
    rw [hEq]
    have htri := abs_add_le ((s - 1 / 2) * dβ) ((sgnW * δ_w * w 0) * (dα / L))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hp.hδw0] at htri
    have h1 : |s - 1 / 2| * |dβ| ≤ (3 / 5 : ℝ) * |dβ| :=
      mul_le_mul_of_nonneg_right hs_lt.le (abs_nonneg _)
    have h2 : δ_w * |w 0| * |dα / L| ≤ (3 / 2 : ℝ) * δ_w := by
      calc δ_w * |w 0| * |dα / L| ≤ δ_w * |w 0| * 1 :=
            mul_le_mul_of_nonneg_left hdiv_α (by positivity)
        _ = δ_w * |w 0| := mul_one _
        _ ≤ δ_w * (3 / 2) := mul_le_mul_of_nonneg_left hw0_lt.le hp.hδw0.le
        _ = (3 / 2) * δ_w := mul_comm _ _
    linarith [hp.hβ_ang]

/-- Exact `torusThickInv` recovery for `s24cTorusStraightMap` on `s24cAnnOpen`. -/
lemma s24cTorusStraightMap_torusThickInv {α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusStraightParams α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r) (flipW0 flipV : Bool)
    {p : Euc4} (hmem : p ∈ s24cAnnOpen) :
    let u := (euc4ToEuc2Prod p).1
    let w := (euc4ToEuc2Prod p).2
    let s := s24cAnnS p
    let σ : Euc 2 := ‖u‖⁻¹ • u
    let dα := α₁ - α₀
    let dβ := β₁ - β₀
    let L := Real.sqrt (dα ^ 2 + dβ ^ 2)
    let sgnW : ℝ := if flipW0 then -1 else 1
    let α := α₀ + s * dα + (sgnW * δ_w * w 0) * (-dβ / L)
    let β := β₀ + s * dβ + (sgnW * δ_w * w 0) * (dα / L)
    let r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
    let y := s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p
    y ∈ torusThickOpenDom ∧
    torusThickInvTheta y = rotAngle2D α torusBaseE0 ∧
    torusThickInvPhi y = rotAngle2D β torusBaseE0 ∧
    torusThickInvV y = r • (if flipV then -σ else σ) ∧
    ‖torusThickInvV y‖ = r ∧ 1 < r ∧ r < 9 / 8 := by
  dsimp only
  obtain ⟨hr_lo, hr_hi⟩ := s24cTorusStraight_rad_bounds hp hmem
  have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
  have hσ_norm : ‖‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
  have hdir_norm : ‖(if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
      else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ = 1 := by
    cases flipV <;> simp [hσ_norm]
  set v : Euc 2 := (1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1) •
      (if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
       else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
  have hv_norm : ‖v‖ = 1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
  set α := α₀ + s24cAnnS p * (α₁ - α₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
      (-(β₁ - β₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))
  set β := β₀ + s24cAnnS p * (β₁ - β₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
      ((α₁ - α₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))
  have hθ : ‖rotAngle2D α torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφ : ‖rotAngle2D β torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |v 0| < 2 := (s24c_euc2_abs_apply_le v 0).trans_lt (by rw [hv_norm]; linarith)
  have hv1 : |v 1| < 2 := (s24c_euc2_abs_apply_le v 1).trans_lt (by rw [hv_norm]; linarith)
  obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  exact ⟨hdom, h1, h2, h3, by rw [h3, hv_norm], hr_lo, hr_hi⟩

/-- Exact left inverse `s24cTorusStraightInv (s24cTorusStraightMap p) = p` on `s24cAnnOpen`. -/
lemma s24cTorusStraightInv_leftInv {α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusStraightParams α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r) (flipW0 flipV : Bool)
    {p : Euc4} (hmem : p ∈ s24cAnnOpen) :
    s24cTorusStraightInv α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV
      (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p) = p := by
  obtain ⟨_, hθ, hφ, hv, hv_norm, hr_lo, _⟩ := s24cTorusStraightMap_torusThickInv hp flipW0 flipV hmem
  obtain ⟨hα_lt, hβ_lt⟩ := s24cTorusStraight_angle_bounds hp flipW0 hmem
  set u := (euc4ToEuc2Prod p).1
  set w := (euc4ToEuc2Prod p).2
  set s := s24cAnnS p
  set dα := α₁ - α₀
  set dβ := β₁ - β₀
  set L := Real.sqrt (dα ^ 2 + dβ ^ 2)
  set sgnW : ℝ := if flipW0 then -1 else 1
  set α_mid := (α₀ + α₁) / 2
  set β_mid := (β₀ + β₁) / 2
  set α := α₀ + s * dα + (sgnW * δ_w * w 0) * (-dβ / L)
  set β := β₀ + s * dβ + (sgnW * δ_w * w 0) * (dα / L)
  set r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
  have hLpos : 0 < L := Real.sqrt_pos.mpr hp.hne
  have hLsq : L ^ 2 = dα ^ 2 + dβ ^ 2 := Real.sq_sqrt hp.hne.le
  have hupos : 0 < ‖u‖ := by linarith [hmem.1]
  have hα_mid_unit : ‖rotAngle2D α_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hβ_mid_unit : ‖rotAngle2D β_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hsp_α : s24cSinProj (rotAngle2D α_mid torusBaseE0) (rotAngle2D α torusBaseE0) = Real.sin (α - α_mid) := by
    have hsplit : α = (α - α_mid) + α_mid := by ring
    rw [hsplit, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hα_mid_unit]
  have hsp_β : s24cSinProj (rotAngle2D β_mid torusBaseE0) (rotAngle2D β torusBaseE0) = Real.sin (β - β_mid) := by
    have hsplit : β = (β - β_mid) + β_mid := by ring
    rw [hsplit, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hβ_mid_unit]
  have hxα : Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (rotAngle2D α torusBaseE0)) = α - α_mid := by
    rw [hsp_α]; exact s24c_arcsin_sin_of_abs_lt (by linarith)
  have hxβ : Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (rotAngle2D β torusBaseE0)) = β - β_mid := by
    rw [hsp_β]; exact s24c_arcsin_sin_of_abs_lt (by linarith)
  have hs_rec : 1 / 2 + ((α - α_mid) * dα + (β - β_mid) * dβ) / (dα ^ 2 + dβ ^ 2) = s := by
    have hne0 : dα ^ 2 + dβ ^ 2 ≠ 0 := hp.hne.ne'
    dsimp only [α, β, α_mid, β_mid, dα, dβ]
    field_simp [hne0, hLpos.ne']
    ring
  have hw0_rec : sgnW * (-(α - α_mid) * dβ + (β - β_mid) * dα) / (L * δ_w) = w 0 := by
    have hsgn2 : sgnW * sgnW = 1 := s24c_sgn_sq flipW0
    have hnum : -(α - α_mid) * dβ + (β - β_mid) * dα = sgnW * δ_w * w 0 * ((dα ^ 2 + dβ ^ 2) / L) := by
      dsimp only [α, β, α_mid, β_mid, dα, dβ]; ring
    rw [hnum, ← hLsq]
    have hL2 : L ^ 2 / L = L := by field_simp [hLpos.ne']
    rw [hL2]
    have hEq : sgnW * (sgnW * δ_w * w 0 * L) = (sgnW * sgnW) * (L * δ_w) * w 0 := by ring
    rw [hEq, hsgn2, one_mul, mul_div_cancel_left₀ _ (mul_pos hLpos hp.hδw0).ne']
  have hw1_rec : (r - (1 + (r₀ + s * (r₁ - r₀)))) / δ_r = w 1 := by
    dsimp only [r]; field_simp [hp.hδr0.ne']; ring
  have hw_vec : (WithLp.toLp 2 ![w 0, w 1] : Euc 2) = w := by
    ext i; fin_cases i <;> simp
  have hu_rec : ((1 + s / 2) * r⁻¹) • (if flipV then -(r • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u))
      else r • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)) = u := by
    have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, s24cAnnS, u]; ring
    rw [h1s]
    have hcancel : (‖u‖ * r⁻¹) * r * ‖u‖⁻¹ = 1 := by field_simp [hupos.ne', (by linarith : r ≠ 0)]
    cases flipV
    · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, hcancel, one_smul]
    · simp only [↓reduceIte, smul_neg, neg_neg, smul_smul, hcancel, one_smul]
  unfold s24cTorusStraightInv
  dsimp only
  rw [hθ, hφ, hv_norm, hv]
  change euc2ProdToEuc4 (_, WithLp.toLp 2 ![_, _]) = p
  rw [hxα, hxβ, hs_rec, hw0_rec, hw1_rec, hw_vec, hu_rec]
  exact euc2ProdToEuc4_euc4ToEuc2Prod p

/-- **Primitive 1 (`s24c_torusStraightTube4D`)**: Smooth embedded outer-shell straight meridian tube
on `T²` from `(α₀, β₀, r₀)` to `(α₁, β₁, r₁)` as a literal `Cdx25B2RegularAnnulus Euc4`. -/
theorem s24c_torusStraightTube4D {α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusStraightParams α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r) (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.U = s24cAnnOpen ∧
      A.F = s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV ∧
      Disjoint (A.F '' s24cAnnOpen) modelPuncturedTorus4D ∧
      (∀ p ∈ s24cAnnOpen, 1 < ‖torusThickInvV (A.F p)‖ ∧ ‖torusThickInvV (A.F p)‖ < 9 / 8) := by
  have hF_cd : ContDiffOn ℝ ∞ (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV) s24cAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hw1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hunorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p :=
      contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hσ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p :=
      (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hα_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        α₀ + s24cAnnS q * (α₁ - α₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod q).2 0) *
          (-(β₁ - β₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))) p :=
      (contDiffAt_const.add (hs_cd.mul contDiffAt_const)).add
        (((contDiffAt_const.mul hw0_cd)).mul contDiffAt_const)
    have hβ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        β₀ + s24cAnnS q * (β₁ - β₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod q).2 0) *
          ((α₁ - α₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))) p :=
      (contDiffAt_const.add (hs_cd.mul contDiffAt_const)).add
        (((contDiffAt_const.mul hw0_cd)).mul contDiffAt_const)
    have hr_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        1 + (r₀ + s24cAnnS q * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod q).2 1) p :=
      (contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const))).add
        (contDiffAt_const.mul hw1_cd)
    have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if flipV then -(‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
        else ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p := by
      cases flipV
      · simpa using hσ_cd
      · simpa using hσ_cd.neg
    unfold s24cTorusStraightMap
    exact s24c_torusThickMap_comp_contDiffAt
      ((s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hα_cd)
      ((s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hβ_cd)
      (hr_cd.smul hdir_cd)
  have hInv_cd : ∀ p ∈ s24cAnnOpen,
      ContDiffAt ℝ ∞ (s24cTorusStraightInv α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV)
        (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p) := by
    intro p hmem
    set y := s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p
    obtain ⟨hdom, hθ, hφ, _, hv_norm, hr_lo, _⟩ := s24cTorusStraightMap_torusThickInv hp flipW0 flipV hmem
    obtain ⟨hα_lt, hβ_lt⟩ := s24cTorusStraight_angle_bounds hp flipW0 hmem
    have hvne : torusThickInvV y ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; linarith
    have hinv_cd : ContDiffAt ℝ ∞
        (fun q : Euc4 => (torusThickInvTheta q, torusThickInvPhi q, torusThickInvV q)) y :=
      contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
    have hθ_cd : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiff_fst.contDiffAt.comp y hinv_cd
    have hφ_cd : ContDiffAt ℝ ∞ torusThickInvPhi y :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.comp y hinv_cd
    have hv_cd : ContDiffAt ℝ ∞ torusThickInvV y :=
      (contDiff_snd.comp contDiff_snd).contDiffAt.comp y hinv_cd
    have hvnorm_cd : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖) y := hv_cd.norm ℝ hvne
    set α_mid := (α₀ + α₁) / 2
    set β_mid := (β₀ + β₁) / 2
    have hα_mid_unit : ‖rotAngle2D α_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hβ_mid_unit : ‖rotAngle2D β_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    set α_val := α₀ + s24cAnnS p * (α₁ - α₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
      (-(β₁ - β₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))
    set β_val := β₀ + s24cAnnS p * (β₁ - β₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
      ((α₁ - α₀) / Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2))
    have hsp_α : s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta y) =
        Real.sin (α_val - α_mid) := by
      rw [hθ, show α_val = (α_val - α_mid) + α_mid by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hα_mid_unit]
    have hsp_β : s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi y) =
        Real.sin (β_val - β_mid) := by
      rw [hφ, show β_val = (β_val - β_mid) + β_mid by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hβ_mid_unit]
    have hxα_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta q))) y :=
      (Real.contDiffAt_arcsin
        (by change s24cSinProj _ _ ≠ -1; rw [hsp_α]; exact (s24c_sin_ne_pm_one hα_lt).1)
        (by change s24cSinProj _ _ ≠ 1; rw [hsp_α]; exact (s24c_sin_ne_pm_one hα_lt).2)).comp y
        ((s24c_contDiff_sinProj _).contDiffAt.comp y hθ_cd)
    have hxβ_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi q))) y :=
      (Real.contDiffAt_arcsin
        (by change s24cSinProj _ _ ≠ -1; rw [hsp_β]; exact (s24c_sin_ne_pm_one hβ_lt).1)
        (by change s24cSinProj _ _ ≠ 1; rw [hsp_β]; exact (s24c_sin_ne_pm_one hβ_lt).2)).comp y
        ((s24c_contDiff_sinProj _).contDiffAt.comp y hφ_cd)
    have hs_cd : ContDiffAt ℝ ∞ (fun q =>
        1 / 2 + (Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta q)) * (α₁ - α₀) +
          Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi q)) * (β₁ - β₀)) /
          ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2)) y :=
      contDiffAt_const.add (((hxα_cd.mul contDiffAt_const).add (hxβ_cd.mul contDiffAt_const)).div_const _)
    have hw0_cd : ContDiffAt ℝ ∞ (fun q =>
        (if flipW0 then (-1 : ℝ) else 1) *
          (-Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta q)) * (β₁ - β₀) +
            Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi q)) * (α₁ - α₀)) /
          (Real.sqrt ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2) * δ_w)) y :=
      (contDiffAt_const.mul ((hxα_cd.neg.mul contDiffAt_const).add (hxβ_cd.mul contDiffAt_const))).div_const _
    have hw1_cd : ContDiffAt ℝ ∞ (fun q =>
        (‖torusThickInvV q‖ - (1 + (r₀ + (1 / 2 + (Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta q)) * (α₁ - α₀) +
          Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi q)) * (β₁ - β₀)) /
          ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2)) * (r₁ - r₀)))) / δ_r) y :=
      (hvnorm_cd.sub (contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const)))).div_const _
    have hvf_cd : ContDiffAt ℝ ∞ (fun q => if flipV then -torusThickInvV q else torusThickInvV q) y := by
      cases flipV
      · simpa using hv_cd
      · simpa using hv_cd.neg
    have hu_cd : ContDiffAt ℝ ∞ (fun q =>
        ((1 + (1 / 2 + (Real.arcsin (s24cSinProj (rotAngle2D α_mid torusBaseE0) (torusThickInvTheta q)) * (α₁ - α₀) +
          Real.arcsin (s24cSinProj (rotAngle2D β_mid torusBaseE0) (torusThickInvPhi q)) * (β₁ - β₀)) /
          ((α₁ - α₀) ^ 2 + (β₁ - β₀) ^ 2)) / 2) * ‖torusThickInvV q‖⁻¹) •
          (if flipV then -torusThickInvV q else torusThickInvV q)) y :=
      ((contDiffAt_const.add (hs_cd.div_const 2)).mul (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).smul hvf_cd
    unfold s24cTorusStraightInv
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hu_cd.prodMk (s24c_euc2_pair_contDiffAt hw0_cd hw1_cd))
  have hBij : ∀ p ∈ s24cAnnOpen, Function.Bijective
      (fderiv ℝ (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV) p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_left_inv_nhds
      (hF_cd.contDiffAt (s24cAnnOpen_isOpen.mem_nhds hmem)) (hInv_cd p hmem) ?_
    filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact s24cTorusStraightInv_leftInv hp flipW0 flipV hq
  have hInj : Set.InjOn (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV) cdx25B_annulus :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h1 := s24cTorusStraightInv_leftInv hp flipW0 flipV (cdx25B_annulus_subset_s24cAnnOpen hp₁)
      have h2 := s24cTorusStraightInv_leftInv hp flipW0 flipV (cdx25B_annulus_subset_s24cAnnOpen hp₂)
      rw [← h1, hEq, h2]
  have hV_bounds : ∀ p ∈ s24cAnnOpen,
      1 < ‖torusThickInvV (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p)‖ ∧
      ‖torusThickInvV (s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV p)‖ < 9 / 8 :=
    fun p hmem => by
      obtain ⟨_, _, _, _, hv_norm, hr_lo, hr_hi⟩ := s24cTorusStraightMap_torusThickInv hp flipW0 flipV hmem
      exact ⟨hv_norm.symm ▸ hr_lo, hv_norm.symm ▸ hr_hi⟩
  refine ⟨{
    U := s24cAnnOpen
    F := s24cTorusStraightMap α₀ β₀ α₁ β₁ r₀ r₁ δ_w δ_r flipW0 flipV
    hU := s24cAnnOpen_isOpen
    hSub := cdx25B_annulus_subset_s24cAnnOpen
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, rfl, rfl, ?_, hV_bounds⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_mem, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
  have hgt := (hV_bounds p hp_mem).1
  have hle : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1 := by
    rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
    exact mem_closedBall_zero_iff.mp v.2
  rw [← hEq] at hgt
  linarith

/-- **Exact Puncture-1 Seam Match (`side = false`, `A`-cap partner)**:
a pure `β`-decreasing straight tube starting at `(α_0, β_0 - δ_φ)` with `flipW0 = false, flipV = false`
matches `s24cPopTorus4D_puncture1_A` pointwise identically at `‖u‖ = 1`! -/
theorem s24cTorusStraightMap_matches_popPuncture1_A
    {α_0 β_0 Δ δ_θ δ_φ r₀ r₁ δ_r : ℝ} (hΔ : 0 < Δ) (q : attachingRegion) :
    s24cTorusStraightMap α_0 (β_0 - δ_φ) α_0 (β_0 - δ_φ - Δ) r₀ r₁ δ_θ δ_r false false
      (handleToEuc4 q.1) =
    s24cPopTorus4D false (rotAngle2D α_0 torusBaseE0) (rotAngle2D β_0 torusBaseE0)
      δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv q.1.1.1, q.1.2.1)) := by
  have hq_unit : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [s24cPopTorus4D_puncture1_A hq_unit]
  unfold s24cTorusStraightMap
  have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
  have hL : Real.sqrt ((α_0 - α_0) ^ 2 + (β_0 - δ_φ - Δ - (β_0 - δ_φ)) ^ 2) = Δ := by
    have hsub : (α_0 - α_0) ^ 2 + (β_0 - δ_φ - Δ - (β_0 - δ_φ)) ^ 2 = Δ ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hΔ.le]
  have hdiv : -(β_0 - δ_φ - Δ - (β_0 - δ_φ)) / Δ = 1 := by
    have : -(β_0 - δ_φ - Δ - (β_0 - δ_φ)) = Δ := by ring
    rw [this, div_self hΔ.ne']
  simp only [hs0, hL, Bool.false_eq_true, ↓reduceIte, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
    hq_unit, inv_one, one_smul, zero_mul, add_zero, sub_self, zero_div, mul_zero, one_mul, hdiv,
    mul_one]
  rw [← s24c_rotAngle2D_add, ← s24c_rotAngle2D_add]
  congr 1 <;> congr 1 <;> ring

/-- **Exact Puncture-2 Seam Match (`side = false`, `A`-cap partner)**:
a pure `β`-increasing straight tube starting at `(α_0, β_0 + δ_φ)` with `flipW0 = true, flipV = false`
matches `s24cPopTorus4D_puncture2_A` pointwise identically at `‖u‖ = 1`! -/
theorem s24cTorusStraightMap_matches_popPuncture2_A
    {α_0 β_0 Δ δ_θ δ_φ r₀ r₁ δ_r : ℝ} (hΔ : 0 < Δ) (q : attachingRegion) :
    s24cTorusStraightMap α_0 (β_0 + δ_φ) α_0 (β_0 + δ_φ + Δ) r₀ r₁ δ_θ δ_r true false
      (handleToEuc4 q.1) =
    s24cPopTorus4D false (rotAngle2D α_0 torusBaseE0) (rotAngle2D β_0 torusBaseE0)
      δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv ((3 : ℝ) • q.1.1.1), q.1.2.1)) := by
  have hq_unit : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [s24cPopTorus4D_puncture2_A hq_unit]
  unfold s24cTorusStraightMap
  have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
  have hL : Real.sqrt ((α_0 - α_0) ^ 2 + (β_0 + δ_φ + Δ - (β_0 + δ_φ)) ^ 2) = Δ := by
    have hsub : (α_0 - α_0) ^ 2 + (β_0 + δ_φ + Δ - (β_0 + δ_φ)) ^ 2 = Δ ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hΔ.le]
  have hdiv : -(β_0 + δ_φ + Δ - (β_0 + δ_φ)) / Δ = -1 := by
    have : -(β_0 + δ_φ + Δ - (β_0 + δ_φ)) = -Δ := by ring
    rw [this, neg_div, div_self hΔ.ne']
  simp only [hs0, hL, Bool.false_eq_true, ↓reduceIte, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
    hq_unit, inv_one, one_smul, zero_mul, add_zero, sub_self, zero_div, mul_zero, hdiv]
  rw [← s24c_rotAngle2D_add, ← s24c_rotAngle2D_add]
  congr 1 <;> congr 1 <;> ring

/-- **Exact Puncture-1 Seam Match (`side = true`, `B`-cap partner)**:
a pure `α`-decreasing straight tube starting at `(α_0 - δ_θ, β_0)` with `flipW0 = true, flipV = true`
matches `s24cPopTorus4D_puncture1_B` pointwise identically at `‖u‖ = 1`! -/
theorem s24cTorusStraightMap_matches_popPuncture1_B
    {α_0 β_0 Δ δ_θ δ_φ r₀ r₁ δ_r : ℝ} (hΔ : 0 < Δ) (q : attachingRegion) :
    s24cTorusStraightMap (α_0 - δ_θ) β_0 (α_0 - δ_θ - Δ) β_0 r₀ r₁ δ_φ δ_r true true
      (handleToEuc4 q.1) =
    s24cPopTorus4D true (rotAngle2D α_0 torusBaseE0) (rotAngle2D β_0 torusBaseE0)
      δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv q.1.1.1, q.1.2.1)) := by
  have hq_unit : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [s24cPopTorus4D_puncture1_B hq_unit]
  unfold s24cTorusStraightMap
  have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
  have hL : Real.sqrt ((α_0 - δ_θ - Δ - (α_0 - δ_θ)) ^ 2 + (β_0 - β_0) ^ 2) = Δ := by
    have hsub : (α_0 - δ_θ - Δ - (α_0 - δ_θ)) ^ 2 + (β_0 - β_0) ^ 2 = Δ ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hΔ.le]
  have hdiv : (α_0 - δ_θ - Δ - (α_0 - δ_θ)) / Δ = -1 := by
    have : α_0 - δ_θ - Δ - (α_0 - δ_θ) = -Δ := by ring
    rw [this, neg_div, div_self hΔ.ne']
  simp only [hs0, hL, ↓reduceIte, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
    hq_unit, inv_one, one_smul, zero_mul, add_zero, sub_self, neg_zero, zero_div, mul_zero, hdiv]
  rw [← s24c_rotAngle2D_add, ← s24c_rotAngle2D_add]
  congr 1 <;> congr 1 <;> ring

/-- **Exact Puncture-2 Seam Match (`side = true`, `B`-cap partner)**:
a pure `α`-increasing straight tube starting at `(α_0 + δ_θ, β_0)` with `flipW0 = false, flipV = true`
matches `s24cPopTorus4D_puncture2_B` pointwise identically at `‖u‖ = 1`! -/
theorem s24cTorusStraightMap_matches_popPuncture2_B
    {α_0 β_0 Δ δ_θ δ_φ r₀ r₁ δ_r : ℝ} (hΔ : 0 < Δ) (q : attachingRegion) :
    s24cTorusStraightMap (α_0 + δ_θ) β_0 (α_0 + δ_θ + Δ) β_0 r₀ r₁ δ_φ δ_r false true
      (handleToEuc4 q.1) =
    s24cPopTorus4D true (rotAngle2D α_0 torusBaseE0) (rotAngle2D β_0 torusBaseE0)
      δ_θ δ_φ r₀ δ_r (euc2ProdToEuc4 (s24cPopInv ((3 : ℝ) • q.1.1.1), q.1.2.1)) := by
  have hq_unit : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [s24cPopTorus4D_puncture2_B hq_unit]
  unfold s24cTorusStraightMap
  have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
  have hL : Real.sqrt ((α_0 + δ_θ + Δ - (α_0 + δ_θ)) ^ 2 + (β_0 - β_0) ^ 2) = Δ := by
    have hsub : (α_0 + δ_θ + Δ - (α_0 + δ_θ)) ^ 2 + (β_0 - β_0) ^ 2 = Δ ^ 2 := by ring
    rw [hsub, Real.sqrt_sq hΔ.le]
  have hdiv : (α_0 + δ_θ + Δ - (α_0 + δ_θ)) / Δ = 1 := by
    have : α_0 + δ_θ + Δ - (α_0 + δ_θ) = Δ := by ring
    rw [this, div_self hΔ.ne']
  simp only [hs0, hL, Bool.false_eq_true, ↓reduceIte, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
    hq_unit, inv_one, one_smul, zero_mul, add_zero, sub_self, neg_zero, zero_div, mul_zero,
    one_mul, hdiv, mul_one]
  rw [← s24c_rotAngle2D_add, ← s24c_rotAngle2D_add]
  congr 1 <;> congr 1 <;> ring

end TorusStraightTube

/-! ## Section 3: Primitive 2 — Full `±π/2` Planar Arc Turn on `T²` (`s24c_torusArcTurn4D`) -/

section TorusArcTurn

/-- Admissible parameter bundle for a `±π/2` circular-arc turn in `(α, β)` on `T²` at constant
outer-shell height `1 + r ∈ (1, 9/8)`. -/
structure S24CTorusArcParams (R Δψ r δ_w δ_r : ℝ) : Prop where
  hR0 : 0 < R
  hδw0 : 0 < δ_w
  hδw_lo : 2 * δ_w < R
  hδw_hi : R + (3 / 2 : ℝ) * δ_w < 3 / 4
  hΔψ_ne : Δψ ≠ 0
  hΔψ_le : |Δψ| ≤ Real.pi / 2
  hr0 : 0 < r
  hδr0 : 0 < δ_r
  hδr_lo : 2 * δ_r < r
  hδr_hi : r + 2 * δ_r < 1 / 8

/-- Explicit circular-arc turn in `(α, β)` on `T²` at constant outer-shell height `1 + r`. -/
def s24cTorusArcMap (α_c β_c R ψ₀ Δψ r δ_w δ_r : ℝ) (flipW0 flipV : Bool) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let s := s24cAnnS p
  let σ : Euc 2 := ‖u‖⁻¹ • u
  let sgnW : ℝ := if flipW0 then -1 else 1
  let ψ := ψ₀ + s * Δψ
  let rad := R + sgnW * δ_w * w 0
  let α := α_c + rad * Real.cos ψ
  let β := β_c + rad * Real.sin ψ
  torusThickMap (rotAngle2D α torusBaseE0) (rotAngle2D β torusBaseE0)
    ((1 + r + δ_r * w 1) • (if flipV then -σ else σ))

/-- Explicit `C^∞` midpoint left inverse of `s24cTorusArcMap`. -/
def s24cTorusArcInv (α_c β_c R ψ₀ Δψ r δ_w δ_r : ℝ) (flipW0 flipV : Bool) (y : Euc4) : Euc4 :=
  let sgnW : ℝ := if flipW0 then -1 else 1
  let ψ_mid := ψ₀ + Δψ / 2
  let e_mid := rotAngle2D ψ_mid torusBaseE0
  let θ := torusThickInvTheta y
  let φ := torusThickInvPhi y
  let v := torusThickInvV y
  let dα := Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) θ)
  let dβ := Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) φ)
  let dvec : Euc 2 := WithLp.toLp 2 ![dα, dβ]
  let w0 := sgnW * (‖dvec‖ - R) / δ_w
  let s := 1 / 2 + Real.arcsin (s24cSinProj e_mid (‖dvec‖⁻¹ • dvec)) / Δψ
  let w1 := (‖v‖ - (1 + r)) / δ_r
  let u := ((1 + s / 2) * ‖v‖⁻¹) • (if flipV then -v else v)
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![w0, w1])

/-- **Primitive 2 (`s24c_torusArcTurn4D`)**: Full `±π/2` circular-arc turn on `T²` at constant
outer-shell height `1 + r ∈ (1, 9/8)` as a literal `Cdx25B2RegularAnnulus Euc4`. -/
theorem s24c_torusArcTurn4D (α_c β_c ψ₀ : ℝ) {R Δψ r δ_w δ_r : ℝ}
    (hp : S24CTorusArcParams R Δψ r δ_w δ_r) (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.U = s24cAnnOpen ∧
      A.F = s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV ∧
      Disjoint (A.F '' s24cAnnOpen) modelPuncturedTorus4D ∧
      (∀ p ∈ s24cAnnOpen, 1 < ‖torusThickInvV (A.F p)‖ ∧ ‖torusThickInvV (A.F p)‖ < 9 / 8) := by
  have hBounds : ∀ p ∈ s24cAnnOpen,
      let w := (euc4ToEuc2Prod p).2
      let s := s24cAnnS p
      let sgnW : ℝ := if flipW0 then -1 else 1
      let ψ := ψ₀ + s * Δψ
      let rad := R + sgnW * δ_w * w 0
      0 < rad ∧ rad < 3 / 4 ∧
      |rad * Real.cos ψ| < 3 / 4 ∧ |rad * Real.sin ψ| < 3 / 4 ∧
      |ψ - (ψ₀ + Δψ / 2)| < 3 * Real.pi / 10 ∧
      1 < 1 + r + δ_r * w 1 ∧ 1 + r + δ_r * w 1 < 9 / 8 := by
    intro p hmem
    dsimp only
    have hw0 : |(euc4ToEuc2Prod p).2 0| < 3 / 2 := (s24c_euc2_abs_apply_le _ 0).trans_lt hmem.2.2
    have hw1 : |(euc4ToEuc2Prod p).2 1| < 3 / 2 := (s24c_euc2_abs_apply_le _ 1).trans_lt hmem.2.2
    have hsgn_abs : |(if flipW0 then (-1 : ℝ) else 1)| = 1 := by cases flipW0 <;> simp
    have hterm : |(if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0| < (3 / 2 : ℝ) * δ_w := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hp.hδw0]
      nlinarith [hp.hδw0, hw0]
    have hrad0 : 0 < R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0 := by
      linarith [(abs_lt.mp hterm).1, hp.hδw_lo, hp.hδw0]
    have hrad34 : R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0 < 3 / 4 := by
      linarith [(abs_lt.mp hterm).2, hp.hδw_hi]
    have hcos_lt : |(R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
        Real.cos (ψ₀ + s24cAnnS p * Δψ)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hrad0]
      calc _ ≤ (R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hrad0.le
        _ < 3 / 4 := by linarith
    have hsin_lt : |(R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) *
        Real.sin (ψ₀ + s24cAnnS p * Δψ)| < 3 / 4 := by
      rw [abs_mul, abs_of_pos hrad0]
      calc _ ≤ (R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hrad0.le
        _ < 3 / 4 := by linarith
    have hψ_lt : |ψ₀ + s24cAnnS p * Δψ - (ψ₀ + Δψ / 2)| < 3 * Real.pi / 10 := by
      have hEq : ψ₀ + s24cAnnS p * Δψ - (ψ₀ + Δψ / 2) = (s24cAnnS p - 1 / 2) * Δψ := by ring
      rw [hEq, abs_mul]
      have hs := s24cAnnS_sub_half_lt hmem
      have hΔpos : 0 < |Δψ| := abs_pos.mpr hp.hΔψ_ne
      calc |s24cAnnS p - 1 / 2| * |Δψ| < (3 / 5 : ℝ) * |Δψ| := mul_lt_mul_of_pos_right hs hΔpos
        _ ≤ (3 / 5 : ℝ) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hp.hΔψ_le (by norm_num)
        _ = 3 * Real.pi / 10 := by ring
    exact ⟨hrad0, hrad34, hcos_lt, hsin_lt, hψ_lt,
      by nlinarith [(abs_lt.mp hw1).1, hp.hδr0, hp.hδr_lo],
      by nlinarith [(abs_lt.mp hw1).2, hp.hδr0, hp.hδr_hi]⟩
  have hRec : ∀ p ∈ s24cAnnOpen,
      let y := s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p
      let u := (euc4ToEuc2Prod p).1
      let w := (euc4ToEuc2Prod p).2
      let s := s24cAnnS p
      let rad := R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * w 0
      let ψ := ψ₀ + s * Δψ
      y ∈ torusThickOpenDom ∧
      torusThickInvTheta y = rotAngle2D (α_c + rad * Real.cos ψ) torusBaseE0 ∧
      torusThickInvPhi y = rotAngle2D (β_c + rad * Real.sin ψ) torusBaseE0 ∧
      torusThickInvV y = (1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u) ∧
      ‖torusThickInvV y‖ = 1 + r + δ_r * w 1 := by
    intro p hmem
    obtain ⟨_, _, _, _, _, hr_lo, hr_hi⟩ := hBounds p hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have hσ_norm : ‖‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hdir_norm : ‖(if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
        else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ = 1 := by
      cases flipV <;> simp [hσ_norm]
    set v : Euc 2 := (1 + r + δ_r * (euc4ToEuc2Prod p).2 1) •
        (if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
         else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
    have hv_norm : ‖v‖ = 1 + r + δ_r * (euc4ToEuc2Prod p).2 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
    set rad := R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0
    set ψ := ψ₀ + s24cAnnS p * Δψ
    have hθ : ‖rotAngle2D (α_c + rad * Real.cos ψ) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hφ : ‖rotAngle2D (β_c + rad * Real.sin ψ) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hv0 : |v 0| < 2 := (s24c_euc2_abs_apply_le v 0).trans_lt (by rw [hv_norm]; linarith)
    have hv1 : |v 1| < 2 := (s24c_euc2_abs_apply_le v 1).trans_lt (by rw [hv_norm]; linarith)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    exact ⟨hdom, h1, h2, h3, by rw [h3, hv_norm]⟩
  have hLeftInv : ∀ p ∈ s24cAnnOpen,
      s24cTorusArcInv α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV
        (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p) = p := by
    intro p hmem
    obtain ⟨hrad0, _, hcos_lt, hsin_lt, hψ_lt, hr_lo, _⟩ := hBounds p hmem
    obtain ⟨_, hθ, hφ, hv, hv_norm⟩ := hRec p hmem
    set u := (euc4ToEuc2Prod p).1
    set w := (euc4ToEuc2Prod p).2
    set s := s24cAnnS p
    set sgnW : ℝ := if flipW0 then -1 else 1
    set rad := R + sgnW * δ_w * w 0
    set ψ := ψ₀ + s * Δψ
    set ψ_mid := ψ₀ + Δψ / 2
    have hupos : 0 < ‖u‖ := by linarith [hmem.1]
    have hαc_unit : ‖rotAngle2D α_c torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hβc_unit : ‖rotAngle2D β_c torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hemid_unit : ‖rotAngle2D ψ_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hdα : Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0)
        (rotAngle2D (α_c + rad * Real.cos ψ) torusBaseE0)) = rad * Real.cos ψ := by
      rw [show α_c + rad * Real.cos ψ = rad * Real.cos ψ + α_c by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hαc_unit]
      exact s24c_arcsin_sin_of_abs_lt (by linarith)
    have hdβ : Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0)
        (rotAngle2D (β_c + rad * Real.sin ψ) torusBaseE0)) = rad * Real.sin ψ := by
      rw [show β_c + rad * Real.sin ψ = rad * Real.sin ψ + β_c by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hβc_unit]
      exact s24c_arcsin_sin_of_abs_lt (by linarith)
    have hdvec_eq : (WithLp.toLp 2 ![rad * Real.cos ψ, rad * Real.sin ψ] : Euc 2) =
        rad • rotAngle2D ψ torusBaseE0 := by
      rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp
    have hdvec_norm : ‖(WithLp.toLp 2 ![rad * Real.cos ψ, rad * Real.sin ψ] : Euc 2)‖ = rad := by
      rw [hdvec_eq, norm_smul, Real.norm_of_nonneg hrad0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hdir_eq : (‖(WithLp.toLp 2 ![rad * Real.cos ψ, rad * Real.sin ψ] : Euc 2)‖⁻¹) •
        (WithLp.toLp 2 ![rad * Real.cos ψ, rad * Real.sin ψ] : Euc 2) = rotAngle2D ψ torusBaseE0 := by
      rw [hdvec_norm, hdvec_eq, smul_smul, inv_mul_cancel₀ hrad0.ne', one_smul]
    have hψ_rec : 1 / 2 + Real.arcsin (s24cSinProj (rotAngle2D ψ_mid torusBaseE0)
        (rotAngle2D ψ torusBaseE0)) / Δψ = s := by
      rw [show ψ = (ψ - ψ_mid) + ψ_mid by ring, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hemid_unit]
      have hψ_lo : -(Real.pi / 2) ≤ ψ - ψ_mid := by linarith [(abs_lt.mp hψ_lt).1, Real.pi_pos]
      have hψ_hi : ψ - ψ_mid ≤ Real.pi / 2 := by linarith [(abs_lt.mp hψ_lt).2, Real.pi_pos]
      rw [Real.arcsin_sin hψ_lo hψ_hi]
      dsimp only [ψ, ψ_mid]
      field_simp [hp.hΔψ_ne]
      ring
    have hw0_rec : sgnW * (rad - R) / δ_w = w 0 := by
      have hsgn2 : sgnW * sgnW = 1 := s24c_sgn_sq flipW0
      have hEq : sgnW * (rad - R) = (sgnW * sgnW) * δ_w * w 0 := by dsimp only [rad]; ring
      rw [hEq, hsgn2, one_mul, mul_div_cancel_left₀ _ hp.hδw0.ne']
    have hw1_rec : (1 + r + δ_r * w 1 - (1 + r)) / δ_r = w 1 := by
      field_simp [hp.hδr0.ne']; ring
    have hw_vec : (WithLp.toLp 2 ![w 0, w 1] : Euc 2) = w := by
      ext i; fin_cases i <;> simp
    have hu_rec : ((1 + s / 2) * (1 + r + δ_r * w 1)⁻¹) •
        (if flipV then -((1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u))
         else (1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)) = u := by
      have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, s24cAnnS, u]; ring
      rw [h1s]
      have hcancel : (‖u‖ * (1 + r + δ_r * w 1)⁻¹) * (1 + r + δ_r * w 1) * ‖u‖⁻¹ = 1 := by
        field_simp [hupos.ne', (by linarith : 1 + r + δ_r * w 1 ≠ 0)]
      cases flipV
      · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, hcancel, one_smul]
      · simp only [↓reduceIte, smul_neg, neg_neg, smul_smul, hcancel, one_smul]
    unfold s24cTorusArcInv
    dsimp only
    rw [hθ, hφ, hv_norm, hv]
    change euc2ProdToEuc4 (_, WithLp.toLp 2 ![_, _]) = p
    rw [hdα, hdβ, hdir_eq, hdvec_norm, hψ_rec, hw0_rec, hw1_rec, hw_vec, hu_rec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hF_cd : ContDiffOn ℝ ∞ (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV) s24cAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hw1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hunorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hψ_cd : ContDiffAt ℝ ∞ (fun q => ψ₀ + s24cAnnS q * Δψ) p :=
      contDiffAt_const.add (hs_cd.mul contDiffAt_const)
    have hrad_cd : ContDiffAt ℝ ∞ (fun q => R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod q).2 0) p :=
      contDiffAt_const.add (contDiffAt_const.mul hw0_cd)
    have hσ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p :=
      (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if flipV then -(‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
        else ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p := by
      cases flipV
      · simpa using hσ_cd
      · simpa using hσ_cd.neg
    unfold s24cTorusArcMap
    exact s24c_torusThickMap_comp_contDiffAt
      ((s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p
        (contDiffAt_const.add (hrad_cd.mul (Real.contDiff_cos.contDiffAt.comp p hψ_cd))))
      ((s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p
        (contDiffAt_const.add (hrad_cd.mul (Real.contDiff_sin.contDiffAt.comp p hψ_cd))))
      ((contDiffAt_const.add (contDiffAt_const.mul hw1_cd)).smul hdir_cd)
  have hInv_cd : ∀ p ∈ s24cAnnOpen,
      ContDiffAt ℝ ∞ (s24cTorusArcInv α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV)
        (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p) := by
    intro p hmem
    set y := s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p
    obtain ⟨hrad0, _, hcos_lt, hsin_lt, hψ_lt, hr_lo, _⟩ := hBounds p hmem
    obtain ⟨hdom, hθ, hφ, _, hv_norm⟩ := hRec p hmem
    have hvne : torusThickInvV y ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; linarith
    have hinv_cd : ContDiffAt ℝ ∞
        (fun q : Euc4 => (torusThickInvTheta q, torusThickInvPhi q, torusThickInvV q)) y :=
      contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
    have hθ_cd : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiff_fst.contDiffAt.comp y hinv_cd
    have hφ_cd : ContDiffAt ℝ ∞ torusThickInvPhi y :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.comp y hinv_cd
    have hv_cd : ContDiffAt ℝ ∞ torusThickInvV y :=
      (contDiff_snd.comp contDiff_snd).contDiffAt.comp y hinv_cd
    have hvnorm_cd : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖) y := hv_cd.norm ℝ hvne
    set rad := R + (if flipW0 then (-1 : ℝ) else 1) * δ_w * (euc4ToEuc2Prod p).2 0
    set ψ := ψ₀ + s24cAnnS p * Δψ
    set ψ_mid := ψ₀ + Δψ / 2
    have hαc_unit : ‖rotAngle2D α_c torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hβc_unit : ‖rotAngle2D β_c torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hemid_unit : ‖rotAngle2D ψ_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hsp_α : s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y) = Real.sin (rad * Real.cos ψ) := by
      rw [hθ, show α_c + rad * Real.cos ψ = rad * Real.cos ψ + α_c by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hαc_unit]
    have hsp_β : s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y) = Real.sin (rad * Real.sin ψ) := by
      rw [hφ, show β_c + rad * Real.sin ψ = rad * Real.sin ψ + β_c by ring,
        s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hβc_unit]
    have hdα_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta q))) y :=
      (Real.contDiffAt_arcsin
        (by change s24cSinProj _ _ ≠ -1; rw [hsp_α]; exact (s24c_sin_ne_pm_one hcos_lt).1)
        (by change s24cSinProj _ _ ≠ 1; rw [hsp_α]; exact (s24c_sin_ne_pm_one hcos_lt).2)).comp y
        ((s24c_contDiff_sinProj _).contDiffAt.comp y hθ_cd)
    have hdβ_cd : ContDiffAt ℝ ∞ (fun q => Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi q))) y :=
      (Real.contDiffAt_arcsin
        (by change s24cSinProj _ _ ≠ -1; rw [hsp_β]; exact (s24c_sin_ne_pm_one hsin_lt).1)
        (by change s24cSinProj _ _ ≠ 1; rw [hsp_β]; exact (s24c_sin_ne_pm_one hsin_lt).2)).comp y
        ((s24c_contDiff_sinProj _).contDiffAt.comp y hφ_cd)
    have hdvec_cd := s24c_euc2_pair_contDiffAt hdα_cd hdβ_cd
    have hdvec_val : (WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y)),
        Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y))] : Euc 2) =
        rad • rotAngle2D ψ torusBaseE0 := by
      rw [hsp_α, hsp_β, s24c_arcsin_sin_of_abs_lt (by linarith), s24c_arcsin_sin_of_abs_lt (by linarith),
        rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp
    have hdvec_norm : ‖(WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y)),
        Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y))] : Euc 2)‖ = rad := by
      rw [hdvec_val, norm_smul, Real.norm_of_nonneg hrad0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hdvec_ne : (WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y)),
        Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y))] : Euc 2) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hdvec_norm; linarith
    have hdnorm_cd := hdvec_cd.norm ℝ hdvec_ne
    have hdir_cd := (hdnorm_cd.inv (norm_ne_zero_iff.mpr hdvec_ne)).smul hdvec_cd
    have hsp_ψ : s24cSinProj (rotAngle2D ψ_mid torusBaseE0)
        ((‖(WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y)),
          Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y))] : Euc 2)‖⁻¹) •
          (WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta y)),
            Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi y))] : Euc 2)) =
        Real.sin (ψ - ψ_mid) := by
      rw [hdvec_norm, hdvec_val, smul_smul, inv_mul_cancel₀ hrad0.ne', one_smul,
        show ψ = (ψ - ψ_mid) + ψ_mid by ring, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hemid_unit]
    have hsin_ψ_ne : Real.sin (ψ - ψ_mid) ≠ -1 ∧ Real.sin (ψ - ψ_mid) ≠ 1 := by
      have hlt_pi2 : |ψ - ψ_mid| < Real.pi / 2 := by linarith [hψ_lt, Real.pi_pos]
      have hcos_pos : 0 < Real.cos (ψ - ψ_mid) :=
        Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hlt_pi2).1, (abs_lt.mp hlt_pi2).2⟩
      have hsq := Real.sin_sq_add_cos_sq (ψ - ψ_mid)
      constructor <;> intro h <;> rw [h] at hsq <;> nlinarith
    have hs_cd : ContDiffAt ℝ ∞ (fun q => 1 / 2 + Real.arcsin (s24cSinProj (rotAngle2D ψ_mid torusBaseE0)
        ((‖(WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta q)),
          Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi q))] : Euc 2)‖⁻¹) •
          (WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta q)),
            Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi q))] : Euc 2))) / Δψ) y :=
      contDiffAt_const.add
        (((Real.contDiffAt_arcsin
          (by change s24cSinProj _ _ ≠ -1; rw [hsp_ψ]; exact hsin_ψ_ne.1)
          (by change s24cSinProj _ _ ≠ 1; rw [hsp_ψ]; exact hsin_ψ_ne.2)).comp y
          ((s24c_contDiff_sinProj _).contDiffAt.comp y hdir_cd)).div_const Δψ)
    have hw0_cd : ContDiffAt ℝ ∞ (fun q =>
        (if flipW0 then (-1 : ℝ) else 1) *
          (‖(WithLp.toLp 2 ![Real.arcsin (s24cSinProj (rotAngle2D α_c torusBaseE0) (torusThickInvTheta q)),
            Real.arcsin (s24cSinProj (rotAngle2D β_c torusBaseE0) (torusThickInvPhi q))] : Euc 2)‖ - R) / δ_w) y :=
      (contDiffAt_const.mul (hdnorm_cd.sub contDiffAt_const)).div_const δ_w
    have hw1_cd : ContDiffAt ℝ ∞ (fun q => (‖torusThickInvV q‖ - (1 + r)) / δ_r) y :=
      (hvnorm_cd.sub contDiffAt_const).div_const δ_r
    have hvf_cd : ContDiffAt ℝ ∞ (fun q => if flipV then -torusThickInvV q else torusThickInvV q) y := by
      cases flipV
      · simpa using hv_cd
      · simpa using hv_cd.neg
    have hu_cd := ((contDiffAt_const.add (hs_cd.div_const 2)).mul
      (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).smul hvf_cd
    unfold s24cTorusArcInv
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hu_cd.prodMk (s24c_euc2_pair_contDiffAt hw0_cd hw1_cd))
  have hBij : ∀ p ∈ s24cAnnOpen, Function.Bijective
      (fderiv ℝ (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV) p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_left_inv_nhds
      (hF_cd.contDiffAt (s24cAnnOpen_isOpen.mem_nhds hmem)) (hInv_cd p hmem) ?_
    filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact hLeftInv q hq
  have hInj : Set.InjOn (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV) cdx25B_annulus :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      rw [← hLeftInv p₁ (cdx25B_annulus_subset_s24cAnnOpen hp₁), hEq,
          hLeftInv p₂ (cdx25B_annulus_subset_s24cAnnOpen hp₂)]
  have hV_bounds : ∀ p ∈ s24cAnnOpen,
      1 < ‖torusThickInvV (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p)‖ ∧
      ‖torusThickInvV (s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV p)‖ < 9 / 8 :=
    fun p hmem => by
      obtain ⟨_, _, _, _, _, hr_lo, hr_hi⟩ := hBounds p hmem
      obtain ⟨_, _, _, _, hv_norm⟩ := hRec p hmem
      exact ⟨hv_norm.symm ▸ hr_lo, hv_norm.symm ▸ hr_hi⟩
  refine ⟨{
    U := s24cAnnOpen
    F := s24cTorusArcMap α_c β_c R ψ₀ Δψ r δ_w δ_r flipW0 flipV
    hU := s24cAnnOpen_isOpen
    hSub := cdx25B_annulus_subset_s24cAnnOpen
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, rfl, rfl, ?_, hV_bounds⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_mem, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
  have hgt := (hV_bounds p hp_mem).1
  have hle : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1 := by
    rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
    exact mem_closedBall_zero_iff.mp v.2
  rw [← hEq] at hgt
  linarith

end TorusArcTurn

/-! ## Section 4: Primitive 3 — Base-Plane & Chord-Collar Straight Tubes and Arc Turns -/

section BasePlaneTubes

/-- Admissible parameter bundle for a straight outer-shell meridian tube in `Euc 2 × Euc 2`
(`torusChordMap` / `(S1.B.base k).F (S1.ρ k)` coordinates) from `q₀` to `q₁` with height `r₀ → r₁`. -/
structure S24CBaseStraightParams (q₀ q₁ : Euc 2) (r₀ r₁ δ_q δ_r : ℝ) : Prop where
  hne : q₁ ≠ q₀
  hδq0 : 0 < δ_q
  hδr0 : 0 < δ_r
  hr_lo : (1 / 10 : ℝ) * |r₁ - r₀| + (3 / 2 : ℝ) * δ_r < min r₀ r₁
  hr_hi : max r₀ r₁ + (1 / 10 : ℝ) * |r₁ - r₀| + (3 / 2 : ℝ) * δ_r < 1 / 8

/-- Unit normal rotated `+90°` from a nonzero displacement `d = q₁ - q₀` in `Euc 2`. -/
def s24cOrthoUnit2D (d : Euc 2) : Euc 2 :=
  ‖d‖⁻¹ • (WithLp.toLp 2 ![-(d 1), d 0] : Euc 2)

/-- Explicit straight outer-shell meridian tube in `Euc 2 × Euc 2` (`(q, v)` coordinates). -/
def s24cBaseStraightMap (q₀ q₁ : Euc 2) (r₀ r₁ δ_q δ_r : ℝ) (flipW0 flipV : Bool) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let s := s24cAnnS p
  let σ : Euc 2 := ‖u‖⁻¹ • u
  let sgnW : ℝ := if flipW0 then -1 else 1
  let d := q₁ - q₀
  let q := q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d
  let r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
  euc2ProdToEuc4 (q, r • (if flipV then -σ else σ))

/-- Explicit `C^∞` left inverse of `s24cBaseStraightMap`. -/
def s24cBaseStraightInv (q₀ q₁ : Euc 2) (r₀ r₁ δ_q δ_r : ℝ) (flipW0 flipV : Bool) (y : Euc4) : Euc4 :=
  let q := (euc4ToEuc2Prod y).1
  let v := (euc4ToEuc2Prod y).2
  let sgnW : ℝ := if flipW0 then -1 else 1
  let d := q₁ - q₀
  let dq := q - q₀
  let s := (dq 0 * d 0 + dq 1 * d 1) / (‖d‖ ^ 2)
  let w0 := sgnW * (-(dq 0) * d 1 + dq 1 * d 0) / (‖d‖ * δ_q)
  let w1 := (‖v‖ - (1 + (r₀ + s * (r₁ - r₀)))) / δ_r
  let u := ((1 + s / 2) * ‖v‖⁻¹) • (if flipV then -v else v)
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![w0, w1])

/-- **Primitive 3A (`s24c_baseStraightTube4D`)**: Arbitrary-length straight outer-shell meridian tube
in `Euc 2 × Euc 2` (`torusChordMap` collar crossing & retained-base transport) as a literal
`Cdx25B2RegularAnnulus Euc4`, staying strictly in `1 < ‖v‖ < 9 / 8`! -/
theorem s24c_baseStraightTube4D {q₀ q₁ : Euc 2} {r₀ r₁ δ_q δ_r : ℝ}
    (hp : S24CBaseStraightParams q₀ q₁ r₀ r₁ δ_q δ_r) (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.U = s24cAnnOpen ∧
      A.F = s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV ∧
      (∀ p ∈ s24cAnnOpen,
        1 < ‖(euc4ToEuc2Prod (A.F p)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F p)).2‖ < 9 / 8) := by
  have hd_ne : q₁ - q₀ ≠ 0 := sub_ne_zero.mpr hp.hne
  have hd_pos : 0 < ‖q₁ - q₀‖ := norm_pos_iff.mpr hd_ne
  have hRad : ∀ p ∈ s24cAnnOpen,
      1 < 1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 ∧
      1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 < 9 / 8 := by
    intro p hmem
    have hs_lo : -(1 / 10 : ℝ) < s24cAnnS p := by unfold s24cAnnS; linarith [hmem.1]
    have hs_hi : s24cAnnS p < 11 / 10 := by unfold s24cAnnS; linarith [hmem.2.1]
    have hw1 : |(euc4ToEuc2Prod p).2 1| < 3 / 2 := (s24c_euc2_abs_apply_le _ 1).trans_lt hmem.2.2
    have h1 := (abs_lt.mp hw1).1
    have h2 := (abs_lt.mp hw1).2
    have hlin_lo : min r₀ r₁ - (1 / 10 : ℝ) * |r₁ - r₀| < r₀ + s24cAnnS p * (r₁ - r₀) := by
      rcases le_total r₀ r₁ with hle | hle
      · rw [min_eq_left hle, abs_of_nonneg (by linarith)]; nlinarith
      · rw [min_eq_right hle, abs_of_nonpos (by linarith)]; nlinarith
    have hlin_hi : r₀ + s24cAnnS p * (r₁ - r₀) < max r₀ r₁ + (1 / 10 : ℝ) * |r₁ - r₀| := by
      rcases le_total r₀ r₁ with hle | hle
      · rw [max_eq_right hle, abs_of_nonneg (by linarith)]; nlinarith
      · rw [max_eq_left hle, abs_of_nonpos (by linarith)]; nlinarith
    exact ⟨by nlinarith [hp.hδr0, hp.hr_lo], by nlinarith [hp.hδr0, hp.hr_hi]⟩
  have hV_norm : ∀ p ∈ s24cAnnOpen,
      ‖(euc4ToEuc2Prod (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV p)).2‖ =
        1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 := by
    intro p hmem
    obtain ⟨hr_lo, _⟩ := hRad p hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have hσ_norm : ‖‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hdir_norm : ‖(if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
        else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ = 1 := by
      cases flipV <;> simp [hσ_norm]
    unfold s24cBaseStraightMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
  have hLeftInv : ∀ p ∈ s24cAnnOpen,
      s24cBaseStraightInv q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV
        (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV p) = p := by
    intro p hmem
    obtain ⟨hr_lo, _⟩ := hRad p hmem
    have hvn := hV_norm p hmem
    set u := (euc4ToEuc2Prod p).1
    set w := (euc4ToEuc2Prod p).2
    set s := s24cAnnS p
    set d := q₁ - q₀
    set sgnW : ℝ := if flipW0 then -1 else 1
    set r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
    have hupos : 0 < ‖u‖ := by linarith [hmem.1]
    have hd2 : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := s24c_euc2_norm_sq d
    have hdq0 : (q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 0 =
        s * d 0 + sgnW * δ_q * w 0 * (‖d‖⁻¹ * -(d 1)) := by
      simp [s24cOrthoUnit2D]
    have hdq1 : (q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 1 =
        s * d 1 + sgnW * δ_q * w 0 * (‖d‖⁻¹ * d 0) := by
      simp [s24cOrthoUnit2D]
    have hs_rec : ((q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 0 * d 0 +
        (q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 1 * d 1) / ‖d‖ ^ 2 = s := by
      rw [hdq0, hdq1, hd2]
      have hne0 : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := by rw [← hd2]; positivity
      field_simp [hne0]
      ring
    have hw0_rec : sgnW * (-((q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 0) * d 1 +
        (q₀ + s • d + (sgnW * δ_q * w 0) • s24cOrthoUnit2D d - q₀) 1 * d 0) / (‖d‖ * δ_q) = w 0 := by
      rw [hdq0, hdq1]
      have hsgn2 : sgnW * sgnW = 1 := s24c_sgn_sq flipW0
      have hnum : -(s * d 0 + sgnW * δ_q * w 0 * (‖d‖⁻¹ * -d 1)) * d 1 +
          (s * d 1 + sgnW * δ_q * w 0 * (‖d‖⁻¹ * d 0)) * d 0 =
          sgnW * δ_q * w 0 * (‖d‖⁻¹ * (d 0 ^ 2 + d 1 ^ 2)) := by ring
      rw [hnum, ← hd2]
      have hsc : ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ := by field_simp [hd_pos.ne']
      rw [hsc]
      have hEq : sgnW * (sgnW * δ_q * w 0 * ‖d‖) = (sgnW * sgnW) * (‖d‖ * δ_q) * w 0 := by ring
      rw [hEq, hsgn2, one_mul, mul_div_cancel_left₀ _ (mul_pos hd_pos hp.hδq0).ne']
    have hw1_rec : (r - (1 + (r₀ + s * (r₁ - r₀)))) / δ_r = w 1 := by
      dsimp only [r]; field_simp [hp.hδr0.ne']; ring
    have hw_vec : (WithLp.toLp 2 ![w 0, w 1] : Euc 2) = w := by
      ext i; fin_cases i <;> simp
    have hu_rec : ((1 + s / 2) * r⁻¹) •
        (if flipV then -(r • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u))
         else r • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)) = u := by
      have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, s24cAnnS, u]; ring
      rw [h1s]
      have hcancel : (‖u‖ * r⁻¹) * r * ‖u‖⁻¹ = 1 := by field_simp [hupos.ne', (by linarith : r ≠ 0)]
      cases flipV
      · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, hcancel, one_smul]
      · simp only [↓reduceIte, smul_neg, neg_neg, smul_smul, hcancel, one_smul]
    unfold s24cBaseStraightInv s24cBaseStraightMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hvn' : ‖r • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)‖ = r := by
      simpa [s24cBaseStraightMap, r, u, s] using hvn
    rw [hs_rec, hw0_rec, hvn', hw1_rec, hw_vec, hu_rec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hF_cd : ContDiffOn ℝ ∞ (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV) s24cAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hw1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hunorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hσ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p :=
      (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if flipV then -(‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
        else ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p := by
      cases flipV
      · simpa using hσ_cd
      · simpa using hσ_cd.neg
    have hq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        q₀ + s24cAnnS q • (q₁ - q₀) + ((if flipW0 then (-1 : ℝ) else 1) * δ_q * (euc4ToEuc2Prod q).2 0) •
          s24cOrthoUnit2D (q₁ - q₀)) p :=
      (contDiffAt_const.add (hs_cd.smul contDiffAt_const)).add
        ((contDiffAt_const.mul hw0_cd).smul contDiffAt_const)
    have hr_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        1 + (r₀ + s24cAnnS q * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod q).2 1) p :=
      (contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const))).add
        (contDiffAt_const.mul hw1_cd)
    unfold s24cBaseStraightMap
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p (hq_cd.prodMk (hr_cd.smul hdir_cd))
  have hInv_cd : ∀ p ∈ s24cAnnOpen,
      ContDiffAt ℝ ∞ (s24cBaseStraightInv q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV)
        (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV p) := by
    intro p hmem
    set y := s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV p
    obtain ⟨hr_lo, _⟩ := hRad p hmem
    have hvn := hV_norm p hmem
    have hvne : (euc4ToEuc2Prod y).2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; linarith
    have hq_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 - q₀) y :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt.sub contDiffAt_const
    have hq0_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hq_cd
    have hq1_cd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hq_cd
    have hv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) y :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hvnorm_cd := hv_cd.norm ℝ hvne
    have hs_cd := ((hq0_cd.mul contDiffAt_const).add (hq1_cd.mul contDiffAt_const)).div_const (‖q₁ - q₀‖ ^ 2)
    have hw0_cd := (contDiffAt_const.mul ((hq0_cd.neg.mul contDiffAt_const).add (hq1_cd.mul contDiffAt_const))).div_const
      (‖q₁ - q₀‖ * δ_q)
    have hw1_cd := (hvnorm_cd.sub (contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const)))).div_const δ_r
    have hvf_cd : ContDiffAt ℝ ∞ (fun z => if flipV then -(euc4ToEuc2Prod z).2 else (euc4ToEuc2Prod z).2) y := by
      cases flipV
      · simpa using hv_cd
      · simpa using hv_cd.neg
    have hu_cd := ((contDiffAt_const.add (hs_cd.div_const 2)).mul (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).smul hvf_cd
    unfold s24cBaseStraightInv
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hu_cd.prodMk (s24c_euc2_pair_contDiffAt hw0_cd hw1_cd))
  have hBij : ∀ p ∈ s24cAnnOpen, Function.Bijective
      (fderiv ℝ (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV) p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_left_inv_nhds
      (hF_cd.contDiffAt (s24cAnnOpen_isOpen.mem_nhds hmem)) (hInv_cd p hmem) ?_
    filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact hLeftInv q hq
  have hInj : Set.InjOn (s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV) cdx25B_annulus :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      rw [← hLeftInv p₁ (cdx25B_annulus_subset_s24cAnnOpen hp₁), hEq,
          hLeftInv p₂ (cdx25B_annulus_subset_s24cAnnOpen hp₂)]
  refine ⟨{
    U := s24cAnnOpen
    F := s24cBaseStraightMap q₀ q₁ r₀ r₁ δ_q δ_r flipW0 flipV
    hU := s24cAnnOpen_isOpen
    hSub := cdx25B_annulus_subset_s24cAnnOpen
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, rfl, rfl, fun p hmem => ?_⟩
  obtain ⟨hr_lo, hr_hi⟩ := hRad p hmem
  rw [hV_norm p hmem]
  exact ⟨hr_lo, hr_hi⟩

/-- Admissible parameter bundle for a `±π/2` circular-arc turn in `Euc 2 × Euc 2` (`(q, v)` coordinates). -/
structure S24CBaseArcParams (R Δψ r δ_q δ_r : ℝ) : Prop where
  hR0 : 0 < R
  hδq0 : 0 < δ_q
  hδq_lo : 2 * δ_q < R
  hΔψ_ne : Δψ ≠ 0
  hΔψ_le : |Δψ| ≤ Real.pi / 2
  hr0 : 0 < r
  hδr0 : 0 < δ_r
  hδr_lo : 2 * δ_r < r
  hδr_hi : r + 2 * δ_r < 1 / 8

/-- Explicit `±π/2` circular-arc turn in `Euc 2 × Euc 2` (`(q, v)` coordinates). -/
def s24cBaseArcMap (q_c : Euc 2) (R ψ₀ Δψ r δ_q δ_r : ℝ) (flipW0 flipV : Bool) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let s := s24cAnnS p
  let σ : Euc 2 := ‖u‖⁻¹ • u
  let sgnW : ℝ := if flipW0 then -1 else 1
  let ψ := ψ₀ + s * Δψ
  let q := q_c + (R + sgnW * δ_q * w 0) • rotAngle2D ψ torusBaseE0
  euc2ProdToEuc4 (q, (1 + r + δ_r * w 1) • (if flipV then -σ else σ))

/-- Explicit `C^∞` midpoint left inverse of `s24cBaseArcMap`. -/
def s24cBaseArcInv (q_c : Euc 2) (R ψ₀ Δψ r δ_q δ_r : ℝ) (flipW0 flipV : Bool) (y : Euc4) : Euc4 :=
  let sgnW : ℝ := if flipW0 then -1 else 1
  let ψ_mid := ψ₀ + Δψ / 2
  let e_mid := rotAngle2D ψ_mid torusBaseE0
  let dq := (euc4ToEuc2Prod y).1 - q_c
  let v := (euc4ToEuc2Prod y).2
  let w0 := sgnW * (‖dq‖ - R) / δ_q
  let s := 1 / 2 + Real.arcsin (s24cSinProj e_mid (‖dq‖⁻¹ • dq)) / Δψ
  let w1 := (‖v‖ - (1 + r)) / δ_r
  let u := ((1 + s / 2) * ‖v‖⁻¹) • (if flipV then -v else v)
  euc2ProdToEuc4 (u, WithLp.toLp 2 ![w0, w1])

/-- **Primitive 3B (`s24c_baseArcTurn4D`)**: Full `±π/2` circular-arc turn in `Euc 2 × Euc 2`
at constant outer-shell height `1 + r ∈ (1, 9/8)` as a literal `Cdx25B2RegularAnnulus Euc4`. -/
theorem s24c_baseArcTurn4D (q_c : Euc 2) (ψ₀ : ℝ) {R Δψ r δ_q δ_r : ℝ}
    (hp : S24CBaseArcParams R Δψ r δ_q δ_r) (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.U = s24cAnnOpen ∧
      A.F = s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV ∧
      (∀ p ∈ s24cAnnOpen,
        1 < ‖(euc4ToEuc2Prod (A.F p)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F p)).2‖ < 9 / 8) := by
  have hBounds : ∀ p ∈ s24cAnnOpen,
      let w := (euc4ToEuc2Prod p).2
      let s := s24cAnnS p
      let rad := R + (if flipW0 then (-1 : ℝ) else 1) * δ_q * w 0
      0 < rad ∧ |ψ₀ + s * Δψ - (ψ₀ + Δψ / 2)| < 3 * Real.pi / 10 ∧
      1 < 1 + r + δ_r * w 1 ∧ 1 + r + δ_r * w 1 < 9 / 8 := by
    intro p hmem
    have hw0 : |(euc4ToEuc2Prod p).2 0| < 3 / 2 := (s24c_euc2_abs_apply_le _ 0).trans_lt hmem.2.2
    have hw1 : |(euc4ToEuc2Prod p).2 1| < 3 / 2 := (s24c_euc2_abs_apply_le _ 1).trans_lt hmem.2.2
    have hsgn_abs : |(if flipW0 then (-1 : ℝ) else 1)| = 1 := by cases flipW0 <;> simp
    have hterm : |(if flipW0 then (-1 : ℝ) else 1) * δ_q * (euc4ToEuc2Prod p).2 0| < (3 / 2 : ℝ) * δ_q := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hp.hδq0]
      nlinarith [hp.hδq0, hw0]
    have hψ_lt : |ψ₀ + s24cAnnS p * Δψ - (ψ₀ + Δψ / 2)| < 3 * Real.pi / 10 := by
      have hEq : ψ₀ + s24cAnnS p * Δψ - (ψ₀ + Δψ / 2) = (s24cAnnS p - 1 / 2) * Δψ := by ring
      rw [hEq, abs_mul]
      calc |s24cAnnS p - 1 / 2| * |Δψ| < (3 / 5 : ℝ) * |Δψ| :=
            mul_lt_mul_of_pos_right (s24cAnnS_sub_half_lt hmem) (abs_pos.mpr hp.hΔψ_ne)
        _ ≤ (3 / 5 : ℝ) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hp.hΔψ_le (by norm_num)
        _ = 3 * Real.pi / 10 := by ring
    exact ⟨by linarith [(abs_lt.mp hterm).1, hp.hδq_lo, hp.hδq0], hψ_lt,
      by nlinarith [(abs_lt.mp hw1).1, hp.hδr0, hp.hδr_lo],
      by nlinarith [(abs_lt.mp hw1).2, hp.hδr0, hp.hδr_hi]⟩
  have hV_norm : ∀ p ∈ s24cAnnOpen,
      ‖(euc4ToEuc2Prod (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV p)).2‖ =
        1 + r + δ_r * (euc4ToEuc2Prod p).2 1 := by
    intro p hmem
    obtain ⟨_, _, hr_lo, _⟩ := hBounds p hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    have hσ_norm : ‖‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hdir_norm : ‖(if flipV then -(‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)
        else ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1)‖ = 1 := by
      cases flipV <;> simp [hσ_norm]
    unfold s24cBaseArcMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm, mul_one]
  have hLeftInv : ∀ p ∈ s24cAnnOpen,
      s24cBaseArcInv q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV
        (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV p) = p := by
    intro p hmem
    obtain ⟨hrad0, hψ_lt, hr_lo, _⟩ := hBounds p hmem
    have hvn := hV_norm p hmem
    set u := (euc4ToEuc2Prod p).1
    set w := (euc4ToEuc2Prod p).2
    set s := s24cAnnS p
    set sgnW : ℝ := if flipW0 then -1 else 1
    set rad := R + sgnW * δ_q * w 0
    set ψ := ψ₀ + s * Δψ
    set ψ_mid := ψ₀ + Δψ / 2
    have hupos : 0 < ‖u‖ := by linarith [hmem.1]
    have hemid_unit : ‖rotAngle2D ψ_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hdq_norm : ‖rad • rotAngle2D ψ torusBaseE0‖ = rad := by
      rw [norm_smul, Real.norm_of_nonneg hrad0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hdir_eq : ‖rad • rotAngle2D ψ torusBaseE0‖⁻¹ • (rad • rotAngle2D ψ torusBaseE0) =
        rotAngle2D ψ torusBaseE0 := by
      rw [hdq_norm, smul_smul, inv_mul_cancel₀ hrad0.ne', one_smul]
    have hψ_rec : 1 / 2 + Real.arcsin (s24cSinProj (rotAngle2D ψ_mid torusBaseE0)
        (rotAngle2D ψ torusBaseE0)) / Δψ = s := by
      rw [show ψ = (ψ - ψ_mid) + ψ_mid by ring, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hemid_unit]
      rw [Real.arcsin_sin (by linarith [(abs_lt.mp hψ_lt).1, Real.pi_pos])
                          (by linarith [(abs_lt.mp hψ_lt).2, Real.pi_pos])]
      dsimp only [ψ, ψ_mid]; field_simp [hp.hΔψ_ne]; ring
    have hw0_rec : sgnW * (rad - R) / δ_q = w 0 := by
      have hsgn2 : sgnW * sgnW = 1 := s24c_sgn_sq flipW0
      have hEq : sgnW * (rad - R) = (sgnW * sgnW) * δ_q * w 0 := by dsimp only [rad]; ring
      rw [hEq, hsgn2, one_mul, mul_div_cancel_left₀ _ hp.hδq0.ne']
    have hw1_rec : (1 + r + δ_r * w 1 - (1 + r)) / δ_r = w 1 := by
      field_simp [hp.hδr0.ne']; ring
    have hw_vec : (WithLp.toLp 2 ![w 0, w 1] : Euc 2) = w := by ext i; fin_cases i <;> simp
    have hu_rec : ((1 + s / 2) * (1 + r + δ_r * w 1)⁻¹) •
        (if flipV then -((1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u))
         else (1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)) = u := by
      have h1s : 1 + s / 2 = ‖u‖ := by dsimp only [s, s24cAnnS, u]; ring
      rw [h1s]
      have hcancel : (‖u‖ * (1 + r + δ_r * w 1)⁻¹) * (1 + r + δ_r * w 1) * ‖u‖⁻¹ = 1 := by
        field_simp [hupos.ne', (by linarith : 1 + r + δ_r * w 1 ≠ 0)]
      cases flipV
      · simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, hcancel, one_smul]
      · simp only [↓reduceIte, smul_neg, neg_neg, smul_smul, hcancel, one_smul]
    unfold s24cBaseArcInv s24cBaseArcMap
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    have hvn' : ‖(1 + r + δ_r * w 1) • (if flipV then -(‖u‖⁻¹ • u) else ‖u‖⁻¹ • u)‖ =
        1 + r + δ_r * w 1 := by simpa [s24cBaseArcMap, u, w] using hvn
    rw [hdir_eq, hdq_norm, hψ_rec, hw0_rec, hvn', hw1_rec, hw_vec, hu_rec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hF_cd : ContDiffOn ℝ ∞ (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV) s24cAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw0_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hw1_cd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hunorm_cd := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hσ_cd := (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if flipV then -(‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
        else ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p := by
      cases flipV
      · simpa using hσ_cd
      · simpa using hσ_cd.neg
    have hq_cd := contDiffAt_const.add ((contDiffAt_const.add (contDiffAt_const.mul hw0_cd)).smul
      ((s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p (contDiffAt_const.add (hs_cd.mul contDiffAt_const))))
    unfold s24cBaseArcMap
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp p
      (hq_cd.prodMk ((contDiffAt_const.add (contDiffAt_const.mul hw1_cd)).smul hdir_cd))
  have hInv_cd : ∀ p ∈ s24cAnnOpen,
      ContDiffAt ℝ ∞ (s24cBaseArcInv q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV)
        (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV p) := by
    intro p hmem
    set y := s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV p
    obtain ⟨hrad0, hψ_lt, hr_lo, _⟩ := hBounds p hmem
    have hvn := hV_norm p hmem
    have hvne : (euc4ToEuc2Prod y).2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; linarith
    set rad := R + (if flipW0 then (-1 : ℝ) else 1) * δ_q * (euc4ToEuc2Prod p).2 0
    set ψ := ψ₀ + s24cAnnS p * Δψ
    set ψ_mid := ψ₀ + Δψ / 2
    have hemid_unit : ‖rotAngle2D ψ_mid torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hdq_val : (euc4ToEuc2Prod y).1 - q_c = rad • rotAngle2D ψ torusBaseE0 := by
      simp [y, s24cBaseArcMap, rad, ψ]
    have hdq_norm : ‖(euc4ToEuc2Prod y).1 - q_c‖ = rad := by
      rw [hdq_val, norm_smul, Real.norm_of_nonneg hrad0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hdq_ne : (euc4ToEuc2Prod y).1 - q_c ≠ 0 := by intro h0; rw [h0, norm_zero] at hdq_norm; linarith
    have hdq_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 - q_c) y :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt.sub contDiffAt_const
    have hdnorm_cd := hdq_cd.norm ℝ hdq_ne
    have hdir_cd := (hdnorm_cd.inv (norm_ne_zero_iff.mpr hdq_ne)).smul hdq_cd
    have hv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) y :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hvnorm_cd := hv_cd.norm ℝ hvne
    have hsp_ψ : s24cSinProj (rotAngle2D ψ_mid torusBaseE0)
        (‖(euc4ToEuc2Prod y).1 - q_c‖⁻¹ • ((euc4ToEuc2Prod y).1 - q_c)) = Real.sin (ψ - ψ_mid) := by
      rw [hdq_norm, hdq_val, smul_smul, inv_mul_cancel₀ hrad0.ne', one_smul,
        show ψ = (ψ - ψ_mid) + ψ_mid by ring, s24c_rotAngle2D_add, s24cSinProj_rotAngle2D hemid_unit]
    have hsin_ψ_ne : Real.sin (ψ - ψ_mid) ≠ -1 ∧ Real.sin (ψ - ψ_mid) ≠ 1 := by
      have hlt_pi2 : |ψ - ψ_mid| < Real.pi / 2 := by linarith [hψ_lt, Real.pi_pos]
      have hcos_pos : 0 < Real.cos (ψ - ψ_mid) :=
        Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hlt_pi2).1, (abs_lt.mp hlt_pi2).2⟩
      have hsq := Real.sin_sq_add_cos_sq (ψ - ψ_mid)
      constructor <;> intro h <;> rw [h] at hsq <;> nlinarith
    have hs_cd := contDiffAt_const.add
      (((Real.contDiffAt_arcsin
        (by change s24cSinProj _ _ ≠ -1; rw [hsp_ψ]; exact hsin_ψ_ne.1)
        (by change s24cSinProj _ _ ≠ 1; rw [hsp_ψ]; exact hsin_ψ_ne.2)).comp y
        ((s24c_contDiff_sinProj _).contDiffAt.comp y hdir_cd)).div_const Δψ)
    have hw0_cd := (contDiffAt_const.mul (hdnorm_cd.sub contDiffAt_const)).div_const δ_q
    have hw1_cd := (hvnorm_cd.sub contDiffAt_const).div_const δ_r
    have hvf_cd : ContDiffAt ℝ ∞ (fun z => if flipV then -(euc4ToEuc2Prod z).2 else (euc4ToEuc2Prod z).2) y := by
      cases flipV
      · simpa using hv_cd
      · simpa using hv_cd.neg
    have hu_cd := ((contDiffAt_const.add (hs_cd.div_const 2)).mul (hvnorm_cd.inv (norm_ne_zero_iff.mpr hvne))).smul hvf_cd
    unfold s24cBaseArcInv
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp y (hu_cd.prodMk (s24c_euc2_pair_contDiffAt hw0_cd hw1_cd))
  have hBij : ∀ p ∈ s24cAnnOpen, Function.Bijective
      (fderiv ℝ (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV) p) := fun p hmem => by
    refine s24c_bijective_fderiv_of_left_inv_nhds
      (hF_cd.contDiffAt (s24cAnnOpen_isOpen.mem_nhds hmem)) (hInv_cd p hmem) ?_
    filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
    exact hLeftInv q hq
  have hInj : Set.InjOn (s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV) cdx25B_annulus :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      rw [← hLeftInv p₁ (cdx25B_annulus_subset_s24cAnnOpen hp₁), hEq,
          hLeftInv p₂ (cdx25B_annulus_subset_s24cAnnOpen hp₂)]
  refine ⟨{
    U := s24cAnnOpen
    F := s24cBaseArcMap q_c R ψ₀ Δψ r δ_q δ_r flipW0 flipV
    hU := s24cAnnOpen_isOpen
    hSub := cdx25B_annulus_subset_s24cAnnOpen
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, rfl, rfl, fun p hmem => ?_⟩
  obtain ⟨_, _, hr_lo, hr_hi⟩ := hBounds p hmem
  rw [hV_norm p hmem]
  exact ⟨hr_lo, hr_hi⟩

end BasePlaneTubes

#print axioms s24c_chordS1_eq_rotAngle2D
#print axioms s24c_torusStraightTube4D
#print axioms s24cTorusStraightMap_matches_popPuncture1_A
#print axioms s24cTorusStraightMap_matches_popPuncture2_A
#print axioms s24cTorusStraightMap_matches_popPuncture1_B
#print axioms s24cTorusStraightMap_matches_popPuncture2_B
#print axioms s24c_torusArcTurn4D
#print axioms s24c_baseStraightTube4D
#print axioms s24c_baseArcTurn4D

end Poincare4DModern.Core
