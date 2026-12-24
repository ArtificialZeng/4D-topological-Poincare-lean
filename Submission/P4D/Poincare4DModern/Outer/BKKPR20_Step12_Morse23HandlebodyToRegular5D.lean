import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingAndSlides5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_AlignmentAndProduct5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_WhitneyDiscsAndCliffordDuals5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Theorem 20.1 Steps 1–2 Bridge: Automatic `LocalC1TransversePairData` from `CInfFramedSphere`s,
Smooth 5D Morse 2/3-Handle Layer → `Regular23HandleCobordism5D`, and Pillar 2A → Steps 1–5 Integration
(Behrens–Kalmár–Kim–Powell–Ray 2021, Theorem 20.1 Steps 1–2 & 5; Milnor §§5–8; FQ §§7.6–7.7)

This module closes the Step 1–2 → Step 3–5 interface of Pillar 2B unconditionally using ONLY
standard foundations (`propext`, `Classical.choice`, `Quot.sound`), with ZERO smooth structure on
any collar-twisted 5-manifold `W'` and ZERO quotient spaces:

1. **Part 1 — Smooth Gnomonic-to-Stereographic Calculus & Automatic `LocalC1TransversePairData`**:
   - Proves `contDiff_gnomonicN_val`, `contDiff_gnomonicS_val`, and their exact differentials at `0`
     (`hasFDerivAt_gnomonicN_val_zero`, `hasFDerivAt_gnomonicS_val_zero`), together with the smooth
     local inverse `sphereLocalInv4D` of `sphereLocalParam4D` on BOTH northern (`0 ≤ θ₂`) and
     southern (`θ₂ < 0`) hemispheres of `SphereS2`.
   - Constructs the smooth local diffeomorphism transitions `gnomonicToStereoN θ` and
     `gnomonicToStereoS θ` with bijective `fderiv` at `0` (via `householder3` isometry + finite-
     dimensional injectivity-implies-surjectivity on `Euc 2`).
   - Proves **`mkLocalC1TransversePairData_of_cinfSpheres`**: for ANY `R : Regular23HandleCobordism5D`
     whose `loTube i` and `hiTube j` arise from smooth framed 2-spheres `beltCInf i, attCInf j : CInfFramedSphere M_mid ∅`
     with `bijective_fderiv` and `IsManifoldTransverseAt 4` at each distinguished crossing `p i`,
     **UNCONDITIONALLY** constructs a complete **`LocalC1TransversePairData R`** via Mathlib's
     Inverse Function Theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`), automatically
     discharging `Φ`, `L`, `A₀`, `hΦ_strict`, `hA₀`, `ρ`, and `hΦ_compat`!

2. **Part 2 — Cap-Aligned Model Reparametrization & `SmoothMorse23Cobordism5D` → `Regular23HandleCobordism5D`**:
   - Constructs `modelH2DiskToCapEquiv` (`ModelH2 ≃ₜ ModelH2`) and `modelH3DiskToCapEquiv`
     (`ModelH3 ≃ₜ ModelH3`) preserving `ModelA2`, `ModelBelt2`, `ModelAttach3`, `ModelBelt3` setwise
     and converting `modelH2HomeoDisk` / `modelH3HomeoDisk` identically into `modelH2ToDiskCap` /
     `modelH3ToDiskCap`.
   - Defines `SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ` directly on `SmoothMorse2HandleLayer5D` +
     `SmoothMorse3HandleLayer5D` + regular exterior flows + embedded `CInfFramedSphere` tubes,
     and proves **`SmoothMorse23Cobordism5D.toRegular23HandleCobordism5D`** (discharging ALL 34
     fields of `Regular23HandleCobordism5D`!).
   - Proves **`Regular23HandleCobordism5D.pullback`** (functorial transport across any cobordism
     homeomorphism `W' ≃ₜ W`).

3. **Part 3 — Pillar 2A → Step 1–2 Controlled Folding / Double-Scale / Split-Collar Package &
   Unified Steps 1–5 Product Theorems**:
   - **`exists_wallTrapped_step12_folded_doubleScale_and_splitCollar_5d`**: chains Pillar 2A
     (`MilnorMorseBoundaryFormula5D.exists_unconditional_small_wallTrappedMorseSmaleData_5d`),
     `ControlledHandleElimination5D.controlled_handle_trading_to_spreadOneIso`,
     `UnconditionalCappedCylinderProduct5D.exists_unconditional_middleLevel_doubleScale_and_collar_5d`,
     and `BKKPR20_Step12_HandleTradingAndSlides5D.splitCobordismMiddleCollar` on `CappedCylinder U`.
   - **`product_of_regular23_and_cinfSpheres_and_step34Geom_and_DET_5d`** and
     **`product_of_smoothMorse23_and_step34Geom_and_DET_5d`**: chain Part 1 + Part 2 +
     `BKKPR20_Step3_WhitneyDiscsAndCliffordDuals5D.BKKPR20Step34GeomData.toBKKPR20Step34Input` +
     `BKKPR20_Step34_CliffordDualsAndDET5D.exists_geometric_transverse_isotopy_from_DET_statement` +
     `BKKPR20_Step5_AlignmentAndProduct5D.product_of_regular23_and_openFix_geomTransverse_5d`
     directly into **`∃ e : W ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (bottom m) = (m, 0)`**!

4. **Part 4 — Concrete Non-Vacuity Witnesses (Including Non-Polar Curved Southern/Northern Hemisphere
   `CInfFramedSphere`s → `LocalC1TransversePairData` AND Concrete `CappedCylinder (Set.univ : Set Euc4)`
   Step 1–2 Execution) & `#print axioms`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Matrix

/-! ## Part 1 — Smooth Gnomonic-to-Stereographic Calculus & Automatic `LocalC1TransversePairData` -/

section Part1SmoothGnomonicAndLocalC1

/-- Horizontal embedding `Euc 2 →L[ℝ] Euc 3`, `u ↦ mkEuc3 u 0`. -/
def mkEuc3InlCLM : Euc 2 →L[ℝ] Euc 3 :=
  ({ toFun := fun u => mkEuc3 u 0
     map_add' := fun a b => by ext i; fin_cases i <;> simp [mkEuc3]
     map_smul' := fun c a => by ext i; fin_cases i <;> simp [mkEuc3] } : Euc 2 →ₗ[ℝ] Euc 3).toContinuousLinearMap

lemma mkEuc3InlCLM_apply (u : Euc 2) : mkEuc3InlCLM u = mkEuc3 u 0 := rfl

lemma mkEuc3InlCLM_injective : Function.Injective mkEuc3InlCLM := by
  intro a b hEq
  ext i; fin_cases i
  · have h := congrArg (fun v : Euc 3 => v 0) hEq; simpa [mkEuc3InlCLM, mkEuc3] using h
  · have h := congrArg (fun v : Euc 3 => v 1) hEq; simpa [mkEuc3InlCLM, mkEuc3] using h

/-- Smoothness of the ambient `Euc 3`-valued map underlying `gnomonicN`. -/
lemma contDiff_gnomonicN_val : ContDiff ℝ ∞ (fun y : Euc 2 => (gnomonicN y).1) := by
  have hsq : ContDiff ℝ ∞ (fun y : Euc 2 => ‖y‖ ^ 2 + 1) := by
    have hEq : (fun y : Euc 2 => ‖y‖ ^ 2 + 1) = fun y : Euc 2 => y 0 ^ 2 + y 1 ^ 2 + 1 := by
      funext y
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    rw [hEq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).add contDiff_const)
  have hsqrt : ContDiff ℝ ∞ (fun y : Euc 2 => Real.sqrt (‖y‖ ^ 2 + 1)) :=
    hsq.sqrt (fun y => by positivity)
  have hinv : ContDiff ℝ ∞ (fun y : Euc 2 => 1 / Real.sqrt (‖y‖ ^ 2 + 1)) :=
    contDiff_const.div hsqrt (fun y => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ‖y‖ ^ 2 + 1)).ne')
  have hvec : ContDiff ℝ ∞ (fun y : Euc 2 => mkEuc3 y 1) := by
    have haff : (fun y : Euc 2 => mkEuc3 y 1) = fun y => mkEuc3InlCLM y + mkEuc3 0 1 := by
      funext y; ext i; fin_cases i <;> simp [mkEuc3InlCLM, mkEuc3]
    rw [haff]
    exact mkEuc3InlCLM.contDiff.add contDiff_const
  exact hinv.smul hvec

/-- Smoothness of the ambient `Euc 3`-valued map underlying `gnomonicS`. -/
lemma contDiff_gnomonicS_val : ContDiff ℝ ∞ (fun x : Euc 2 => (gnomonicS x).1) := by
  have hsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2 + 1) := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2 + 1) = fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2 + 1 := by
      funext x
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    rw [hEq]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).add contDiff_const)
  have hsqrt : ContDiff ℝ ∞ (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2 + 1)) :=
    hsq.sqrt (fun x => by positivity)
  have hinv : ContDiff ℝ ∞ (fun x : Euc 2 => 1 / Real.sqrt (‖x‖ ^ 2 + 1)) :=
    contDiff_const.div hsqrt (fun x => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1)).ne')
  have hvec : ContDiff ℝ ∞ (fun x : Euc 2 => mkEuc3 x (-1)) := by
    have haff : (fun x : Euc 2 => mkEuc3 x (-1)) = fun x => mkEuc3InlCLM x + mkEuc3 0 (-1) := by
      funext x; ext i; fin_cases i <;> simp [mkEuc3InlCLM, mkEuc3]
    rw [haff]
    exact mkEuc3InlCLM.contDiff.add contDiff_const
  exact hinv.smul hvec

private lemma hasFDerivAt_invSqrtNormSqAddOne_zero :
    HasFDerivAt (fun y : Euc 2 => 1 / Real.sqrt (‖y‖ ^ 2 + 1)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
  have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2 + 1) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hEq : (fun y : Euc 2 => ‖y‖ ^ 2 + 1) =
        fun y : Euc 2 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y) ^ 2 +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) ^ 2 + 1 := by
      funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    rw [hEq]
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
    have h1 := ((hp0.pow 2).fun_add (hp1.pow 2)).fun_add (hasFDerivAt_const (1 : ℝ) (0 : Euc 2))
    convert h1 using 1
    ext h; simp
  have hsqrt : HasFDerivAt (fun y : Euc 2 => Real.sqrt (‖y‖ ^ 2 + 1)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_sqrt (by norm_num : (‖(0 : Euc 2)‖ ^ 2 + 1 : ℝ) ≠ 0)).comp_hasFDerivAt 0 hsq
    rw [smul_zero] at h
    exact h
  have hinv := (hasDerivAt_inv (by norm_num : Real.sqrt (‖(0 : Euc 2)‖ ^ 2 + 1) ≠ 0)).comp_hasFDerivAt 0 hsqrt
  rw [smul_zero] at hinv
  have hfun : (fun y : Euc 2 => 1 / Real.sqrt (‖y‖ ^ 2 + 1)) =
      (fun y : Euc 2 => (Real.sqrt (‖y‖ ^ 2 + 1))⁻¹) := by
    funext y; exact one_div _
  rw [hfun]
  exact hinv

/-- Exact derivative of `gnomonicN` at `0`: `v ↦ mkEuc3 v 0`. -/
lemma hasFDerivAt_gnomonicN_val_zero :
    HasFDerivAt (fun y : Euc 2 => (gnomonicN y).1) mkEuc3InlCLM 0 := by
  have hvec : HasFDerivAt (fun y : Euc 2 => mkEuc3 y 1) mkEuc3InlCLM 0 := by
    have haff : (fun y : Euc 2 => mkEuc3 y 1) = fun y => mkEuc3InlCLM y + mkEuc3 0 1 := by
      funext y; ext i; fin_cases i <;> simp [mkEuc3InlCLM, mkEuc3]
    rw [haff]
    have h1 := mkEuc3InlCLM.hasFDerivAt.fun_add (hasFDerivAt_const (mkEuc3 (0 : Euc 2) 1) (0 : Euc 2))
    rw [add_zero] at h1
    exact h1
  have hsmul := hasFDerivAt_invSqrtNormSqAddOne_zero.smul hvec
  have hL : (1 / Real.sqrt (‖(0 : Euc 2)‖ ^ 2 + 1)) • mkEuc3InlCLM +
      (0 : Euc 2 →L[ℝ] ℝ).smulRight (mkEuc3 0 1) = mkEuc3InlCLM := by
    ext h i; simp
  rw [hL] at hsmul
  exact hsmul

/-- Exact derivative of `gnomonicS` at `0`: `v ↦ mkEuc3 v 0`. -/
lemma hasFDerivAt_gnomonicS_val_zero :
    HasFDerivAt (fun x : Euc 2 => (gnomonicS x).1) mkEuc3InlCLM 0 := by
  have hvec : HasFDerivAt (fun x : Euc 2 => mkEuc3 x (-1)) mkEuc3InlCLM 0 := by
    have haff : (fun x : Euc 2 => mkEuc3 x (-1)) = fun x => mkEuc3InlCLM x + mkEuc3 0 (-1) := by
      funext x; ext i; fin_cases i <;> simp [mkEuc3InlCLM, mkEuc3]
    rw [haff]
    have h1 := mkEuc3InlCLM.hasFDerivAt.fun_add (hasFDerivAt_const (mkEuc3 (0 : Euc 2) (-1)) (0 : Euc 2))
    rw [add_zero] at h1
    exact h1
  have hsmul := hasFDerivAt_invSqrtNormSqAddOne_zero.smul hvec
  have hL : (1 / Real.sqrt (‖(0 : Euc 2)‖ ^ 2 + 1)) • mkEuc3InlCLM +
      (0 : Euc 2 →L[ℝ] ℝ).smulRight (mkEuc3 0 (-1)) = mkEuc3InlCLM := by
    ext h i; simp
  rw [hL] at hsmul
  exact hsmul

/-- Rational stereographic projection `Euc 3 → Euc 2` adapted to the hemisphere containing `θ`. -/
def sphereLocalInv4D (θ : SphereS2) (w : Euc 3) : Euc 2 :=
  if 0 ≤ θ.1 2 then
    WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
  else
    WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]

lemma sphereLocalInv4D_self (θ : SphereS2) :
    sphereLocalInv4D θ θ.1 = sphereLocalCoord4D θ := rfl

lemma contDiff_sphereLocalParam4D (θ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D θ) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    let flip : Euc 2 →L[ℝ] Euc 2 :=
      ({ toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
         map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap
    exact contDiff_sphereS2HemisphereMinus.comp flip.contDiff

lemma contDiffAt_sphereLocalInv4D (θ : SphereS2) :
    ContDiffAt ℝ ∞ (sphereLocalInv4D θ) θ.1 := by
  unfold sphereLocalInv4D
  have hp0 : ContDiffAt ℝ ∞ (fun w : Euc 3 => w 0) θ.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun w : Euc 3 => w 1) θ.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun w : Euc 3 => w 2) θ.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  split_ifs with hθ
  · have hden_ne : 1 + θ.1 2 ≠ 0 := by linarith
    have hden : ContDiffAt ℝ ∞ (fun w : Euc 3 => 1 + w 2) θ.1 := contDiffAt_const.add hp2
    have hpi : ContDiffAt ℝ ∞ (fun w : Euc 3 => ![w 0 / (1 + w 2), w 1 / (1 + w 2)]) θ.1 := by
      rw [contDiffAt_pi]
      intro i; fin_cases i
      · exact hp0.div hden hden_ne
      · exact hp1.div hden hden_ne
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp θ.1 hpi
  · push Not at hθ
    have hden_ne : 1 - θ.1 2 ≠ 0 := by linarith
    have hden : ContDiffAt ℝ ∞ (fun w : Euc 3 => 1 - w 2) θ.1 := contDiffAt_const.sub hp2
    have hpi : ContDiffAt ℝ ∞ (fun w : Euc 3 => ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]) θ.1 := by
      rw [contDiffAt_pi]
      intro i; fin_cases i
      · exact hp0.div hden hden_ne
      · exact (hp1.div hden hden_ne).neg
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp θ.1 hpi

lemma sphereLocalParam4D_sphereLocalInv4D (θ : SphereS2) {w : Euc 3} (hw : w ∈ SphereS2)
    (hden : if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0) :
    sphereLocalParam4D θ (sphereLocalInv4D θ w) = w := by
  have hwnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hwsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hwnorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  unfold sphereLocalParam4D sphereLocalInv4D
  split_ifs with hθ
  · rw [ite_eq_left hθ] at hden
    let u : Euc 2 := WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 - w 2) / (1 + w 2) := by
      dsimp [u]; field_simp [hden]; nlinarith only [hwsq]
    have hst : stereoDenom u = 2 / (1 + w 2) := by
      unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden]; ring
    ext i; fin_cases i
    · change 2 * u 0 / stereoDenom u = w 0
      rw [hst]; change 2 * (w 0 / (1 + w 2)) / (2 / (1 + w 2)) = w 0; field_simp [hden]
    · change 2 * u 1 / stereoDenom u = w 1
      rw [hst]; change 2 * (w 1 / (1 + w 2)) / (2 / (1 + w 2)) = w 1; field_simp [hden]
    · change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = w 2
      have hnum : 1 - u 0 ^ 2 - u 1 ^ 2 = 2 * w 2 / (1 + w 2) := by
        have : 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) := by ring
        rw [this, hu_sq]; field_simp [hden]; ring
      rw [hnum, hst]; field_simp [hden]
  · rw [ite_eq_right hθ] at hden
    let u : Euc 2 := WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]
    let u' : Euc 2 := WithLp.toLp 2 ![u 0, -u 1]
    have hu'_eq : u' = WithLp.toLp 2 ![w 0 / (1 - w 2), w 1 / (1 - w 2)] := by
      ext i; fin_cases i <;> simp [u', u]
    have hu_sq : u' 0 ^ 2 + u' 1 ^ 2 = (1 + w 2) / (1 - w 2) := by
      rw [hu'_eq]; simp; field_simp [hden]; nlinarith only [hwsq]
    have hst : stereoDenom u' = 2 / (1 - w 2) := by
      unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden]; ring
    ext i; fin_cases i
    · change 2 * u' 0 / stereoDenom u' = w 0
      rw [hst, hu'_eq]; simp; field_simp [hden]
    · change 2 * u' 1 / stereoDenom u' = w 1
      rw [hst, hu'_eq]; simp; field_simp [hden]
    · change (u' 0 ^ 2 + u' 1 ^ 2 - 1) / stereoDenom u' = w 2
      have hnum : u' 0 ^ 2 + u' 1 ^ 2 - 1 = 2 * w 2 / (1 - w 2) := by
        rw [hu_sq]; field_simp [hden]; ring
      rw [hnum, hst]; field_simp [hden]

/-- Smooth northern gnomonic-to-stereographic coordinate transition around `θ ∈ SphereS2`. -/
def gnomonicToStereoN (θ : SphereS2) (y : Euc 2) : Euc 2 :=
  sphereLocalInv4D θ (householder3 northPoleU3 θ (gnomonicN y).1)

/-- Smooth southern gnomonic-to-stereographic coordinate transition around `θ ∈ SphereS2`. -/
def gnomonicToStereoS (θ : SphereS2) (x : Euc 2) : Euc 2 :=
  sphereLocalInv4D θ (householder3 southPoleU3 θ (gnomonicS x).1)

lemma gnomonicToStereoN_zero (θ : SphereS2) :
    gnomonicToStereoN θ 0 = sphereLocalCoord4D θ := by
  unfold gnomonicToStereoN
  rw [gnomonicN_zero, householder3_apply_left northPoleU3 θ, sphereLocalInv4D_self]

lemma gnomonicToStereoS_zero (θ : SphereS2) :
    gnomonicToStereoS θ 0 = sphereLocalCoord4D θ := by
  unfold gnomonicToStereoS
  rw [gnomonicS_zero, householder3_apply_left southPoleU3 θ, sphereLocalInv4D_self]

lemma contDiffAt_gnomonicToStereoN_zero (θ : SphereS2) :
    ContDiffAt ℝ ∞ (gnomonicToStereoN θ) 0 := by
  have hg : ContDiffAt ℝ ∞ (fun y : Euc 2 => householder3 northPoleU3 θ (gnomonicN y).1) 0 :=
    (householder3 northPoleU3 θ).toContinuousLinearEquiv.contDiff.contDiffAt.comp 0
      contDiff_gnomonicN_val.contDiffAt
  have hg0 : householder3 northPoleU3 θ (gnomonicN 0).1 = θ.1 := by
    rw [gnomonicN_zero]; exact householder3_apply_left northPoleU3 θ
  have hinv := contDiffAt_sphereLocalInv4D θ
  rw [← hg0] at hinv
  exact hinv.comp 0 hg

lemma contDiffAt_gnomonicToStereoS_zero (θ : SphereS2) :
    ContDiffAt ℝ ∞ (gnomonicToStereoS θ) 0 := by
  have hg : ContDiffAt ℝ ∞ (fun x : Euc 2 => householder3 southPoleU3 θ (gnomonicS x).1) 0 :=
    (householder3 southPoleU3 θ).toContinuousLinearEquiv.contDiff.contDiffAt.comp 0
      contDiff_gnomonicS_val.contDiffAt
  have hg0 : householder3 southPoleU3 θ (gnomonicS 0).1 = θ.1 := by
    rw [gnomonicS_zero]; exact householder3_apply_left southPoleU3 θ
  have hinv := contDiffAt_sphereLocalInv4D θ
  rw [← hg0] at hinv
  exact hinv.comp 0 hg

lemma eventuallyEq_sphereLocalParam4D_gnomonicToStereoN (θ : SphereS2) :
    (fun y : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoN θ y)) =ᶠ[𝓝 0]
      (fun y : Euc 2 => householder3 northPoleU3 θ (gnomonicN y).1) := by
  let g : Euc 2 → Euc 3 := fun y => householder3 northPoleU3 θ (gnomonicN y).1
  have hg_cont : Continuous g :=
    (householder3 northPoleU3 θ).continuous.comp (continuous_subtype_val.comp continuous_gnomonicN)
  have hg0 : g 0 = θ.1 := by dsimp only [g]; rw [gnomonicN_zero]; exact householder3_apply_left northPoleU3 θ
  have hden_ev : ∀ᶠ y in 𝓝 (0 : Euc 2), if 0 ≤ θ.1 2 then 1 + g y 2 ≠ 0 else 1 - g y 2 ≠ 0 := by
    split_ifs with hθ
    · have h0 : 1 + g 0 2 ≠ 0 := by rw [hg0]; linarith
      exact (continuous_const.add ((PiLp.continuous_apply 2 _ 2).comp hg_cont)).continuousAt.eventually_ne h0
    · push Not at hθ
      have h0 : 1 - g 0 2 ≠ 0 := by rw [hg0]; linarith
      exact (continuous_const.sub ((PiLp.continuous_apply 2 _ 2).comp hg_cont)).continuousAt.eventually_ne h0
  filter_upwards [hden_ev] with y hy
  have hmem : g y ∈ SphereS2 := (householder3Sphere northPoleU3 θ (gnomonicN y)).2
  exact sphereLocalParam4D_sphereLocalInv4D θ hmem hy

lemma eventuallyEq_sphereLocalParam4D_gnomonicToStereoS (θ : SphereS2) :
    (fun x : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoS θ x)) =ᶠ[𝓝 0]
      (fun x : Euc 2 => householder3 southPoleU3 θ (gnomonicS x).1) := by
  let g : Euc 2 → Euc 3 := fun x => householder3 southPoleU3 θ (gnomonicS x).1
  have hg_cont : Continuous g :=
    (householder3 southPoleU3 θ).continuous.comp (continuous_subtype_val.comp continuous_gnomonicS)
  have hg0 : g 0 = θ.1 := by dsimp only [g]; rw [gnomonicS_zero]; exact householder3_apply_left southPoleU3 θ
  have hden_ev : ∀ᶠ x in 𝓝 (0 : Euc 2), if 0 ≤ θ.1 2 then 1 + g x 2 ≠ 0 else 1 - g x 2 ≠ 0 := by
    split_ifs with hθ
    · have h0 : 1 + g 0 2 ≠ 0 := by rw [hg0]; linarith
      exact (continuous_const.add ((PiLp.continuous_apply 2 _ 2).comp hg_cont)).continuousAt.eventually_ne h0
    · push Not at hθ
      have h0 : 1 - g 0 2 ≠ 0 := by rw [hg0]; linarith
      exact (continuous_const.sub ((PiLp.continuous_apply 2 _ 2).comp hg_cont)).continuousAt.eventually_ne h0
  filter_upwards [hden_ev] with x hx
  have hmem : g x ∈ SphereS2 := (householder3Sphere southPoleU3 θ (gnomonicS x)).2
  exact sphereLocalParam4D_sphereLocalInv4D θ hmem hx

private def continuousLinearEquiv_of_injective_finDim
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).toContinuousLinearEquiv

lemma bijective_fderiv_gnomonicToStereoN_zero (θ : SphereS2) :
    Function.Bijective (fderiv ℝ (gnomonicToStereoN θ) 0) := by
  have hcomp_eq : fderiv ℝ (fun y : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoN θ y)) 0 =
      (householder3 northPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM := by
    have h1 : fderiv ℝ (fun y : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoN θ y)) 0 =
        fderiv ℝ (fun y : Euc 2 => householder3 northPoleU3 θ (gnomonicN y).1) 0 :=
      (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN θ).fderiv_eq
    have h2 : HasFDerivAt (fun y : Euc 2 => householder3 northPoleU3 θ (gnomonicN y).1)
        ((householder3 northPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM) 0 :=
      (householder3 northPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
        hasFDerivAt_gnomonicN_val_zero
    rw [h1, h2.fderiv]
  have hchain : fderiv ℝ (fun y : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoN θ y)) 0 =
      (fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoN θ 0)).comp
        (fderiv ℝ (gnomonicToStereoN θ) 0) :=
    fderiv_comp 0 ((contDiff_sphereLocalParam4D θ).differentiable (by simp) _)
      ((contDiffAt_gnomonicToStereoN_zero θ).differentiableAt (by simp))
  have hinj : Function.Injective (fderiv ℝ (gnomonicToStereoN θ) 0) := by
    intro u₁ u₂ hEq
    have h1 : ((fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoN θ 0)).comp
        (fderiv ℝ (gnomonicToStereoN θ) 0)) u₁ =
      ((fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoN θ 0)).comp
        (fderiv ℝ (gnomonicToStereoN θ) 0)) u₂ := by
      simp only [ContinuousLinearMap.comp_apply, hEq]
    rw [← hchain, hcomp_eq] at h1
    exact mkEuc3InlCLM_injective ((householder3 northPoleU3 θ).injective h1)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma bijective_fderiv_gnomonicToStereoS_zero (θ : SphereS2) :
    Function.Bijective (fderiv ℝ (gnomonicToStereoS θ) 0) := by
  have hcomp_eq : fderiv ℝ (fun x : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoS θ x)) 0 =
      (householder3 southPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM := by
    have h1 : fderiv ℝ (fun x : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoS θ x)) 0 =
        fderiv ℝ (fun x : Euc 2 => householder3 southPoleU3 θ (gnomonicS x).1) 0 :=
      (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS θ).fderiv_eq
    have h2 : HasFDerivAt (fun x : Euc 2 => householder3 southPoleU3 θ (gnomonicS x).1)
        ((householder3 southPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.comp mkEuc3InlCLM) 0 :=
      (householder3 southPoleU3 θ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
        hasFDerivAt_gnomonicS_val_zero
    rw [h1, h2.fderiv]
  have hchain : fderiv ℝ (fun x : Euc 2 => sphereLocalParam4D θ (gnomonicToStereoS θ x)) 0 =
      (fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoS θ 0)).comp
        (fderiv ℝ (gnomonicToStereoS θ) 0) :=
    fderiv_comp 0 ((contDiff_sphereLocalParam4D θ).differentiable (by simp) _)
      ((contDiffAt_gnomonicToStereoS_zero θ).differentiableAt (by simp))
  have hinj : Function.Injective (fderiv ℝ (gnomonicToStereoS θ) 0) := by
    intro u₁ u₂ hEq
    have h1 : ((fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoS θ 0)).comp
        (fderiv ℝ (gnomonicToStereoS θ) 0)) u₁ =
      ((fderiv ℝ (sphereLocalParam4D θ) (gnomonicToStereoS θ 0)).comp
        (fderiv ℝ (gnomonicToStereoS θ) 0)) u₂ := by
      simp only [ContinuousLinearMap.comp_apply, hEq]
    rw [← hchain, hcomp_eq] at h1
    exact mkEuc3InlCLM_injective ((householder3 southPoleU3 θ).injective h1)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Linear equivalence `Euc4 ≃L[ℝ] (Euc 2 × Euc 2)` splitting 4D coordinates into `(Euc 2, Euc 2)`. -/
private def euc4ProdCLELocal : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

/-- Helper: `chartAt Euc4 p ∘ sphereLocalFramedMap4D g θ` is `C^∞` at `euc2ProdToEuc4 (sphereLocalCoord4D θ, 0)`. -/
lemma contDiffAt_chart_sphereLocalFramedMap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (θ : SphereS2) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (g.core θ) ∘ sphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) := by
  have hpt : sphereLocalFramedMap4D g θ (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) = g.core θ := by
    simp only [sphereLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact sphereLocalCoreMap4D_apply_coord g θ
  have h1 : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 3 × Euc 2)) ∞
      (fun z : Euc4 => (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
    have hcd : ContDiff ℝ ∞ (fun z : Euc4 =>
        (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
      ((contDiff_sphereLocalParam4D θ).comp (euc4ProdCLELocal.contDiff.fst)).prodMk (euc4ProdCLELocal.contDiff.snd)
    exact hcd.contMDiff
  have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) :=
    (g.contMDiff_extMap.comp h1).contMDiffAt
  rw [contMDiffAt_iff] at hmd
  have hcd := hmd.2
  rw [hpt, modelWithCornersSelf_coe, Set.range_id] at hcd
  simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def] using
    hcd.contDiffAt Filter.univ_mem

/-- **Part 1 Headline Theorem (`mkLocalC1TransversePairData_of_cinfSpheres`)**:
For ANY `R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ` whose radius-2 tubes `loTube i` and
`hiTube j` come from smooth framed 2-spheres `beltCInf i, attCInf j : CInfFramedSphere M_mid ∅`
(with scaling `cS i, cT j ∈ (0, 1 / 2]` and `bijective_fderiv` at `(θ_S i, 0)` / `(θ_T i, 0)`),
and whose core 2-spheres meet transversely (`IsManifoldTransverseAt 4`) at each `p i`,
**UNCONDITIONALLY** constructs a complete **`LocalC1TransversePairData R`** (discharging `Φ`,
`L`, `A₀`, `hΦ_strict`, `hA₀`, `ρ`, and `hΦ_compat` via Mathlib's `C¹` Inverse Function Theorem)! -/
def mkLocalC1TransversePairData_of_cinfSpheres
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (beltCInf : ι → CInfFramedSphere M_mid ∅)
    (attCInf : κ → CInfFramedSphere M_mid ∅)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltCInf i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (attCInf j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, (beltCInf i).core (θ_S i) = p i)
    (hp_T : ∀ i, (attCInf (perm i)).core (θ_T i) = p i)
    (hbelt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)))))
    (hatt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)))))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (sphereLocalCoreMap4D (beltCInf i) (θ_S i))
      (sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i))) :
    LocalC1TransversePairData R := by
  classical
  have hbuild : ∀ i : ι,
      ∃ (ρ : ℝ) (Φ : (Euc 2 × Euc 2) → (Euc 2 × Euc 2))
        (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)) (A₀ : Euc 2 ≃L[ℝ] Euc 2),
        0 < ρ ∧ ∃ (hρ_le : ρ ≤ 1), Φ (0, 0) = (0, 0) ∧
        HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) ∧
        (∀ u, (L (u, 0)).1 = A₀ u) ∧
        (∀ (x y : Euc 2) (_hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ),
          ∃ h1 : ‖(Φ (x, y)).1‖ ≤ 2,
            R.loTube i (⟨(Φ (x, y)).1, mem_closedBall_zero_iff.mpr h1⟩,
              householder3Sphere northPoleU3 (θ_S i) (gnomonicN (Φ (x, y)).2)) =
            R.hiTube (perm i) (householder3Sphere southPoleU3 (θ_T i) (gnomonicS x),
              ⟨y, mem_closedBall_zero_iff.mpr (by linarith only [hy, hρ_le])⟩)) := by
    intro i
    let e := chartAt Euc4 (p i)
    let mapS : (Euc 2 × Euc 2) → M_mid := fun q =>
      (beltCInf i).extMap (householder3 northPoleU3 (θ_S i) (gnomonicN q.2).1, cS i • q.1)
    let mapT : (Euc 2 × Euc 2) → M_mid := fun q =>
      (attCInf (perm i)).extMap (householder3 southPoleU3 (θ_T i) (gnomonicS q.1).1, cT (perm i) • q.2)
    let gS : (Euc 2 × Euc 2) → Euc4 := e ∘ mapS
    let gT : (Euc 2 × Euc 2) → Euc4 := e ∘ mapT
    have hmapS0 : mapS (0, 0) = p i := by
      dsimp only [mapS]
      rw [gnomonicN_zero, householder3_apply_left northPoleU3 (θ_S i), smul_zero]
      exact ((beltCInf i).extMap_eq (θ_S i) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hp_S i)
    have hmapT0 : mapT (0, 0) = p i := by
      dsimp only [mapT]
      rw [gnomonicS_zero, householder3_apply_left southPoleU3 (θ_T i), smul_zero]
      exact ((attCInf (perm i)).extMap_eq (θ_T i) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hp_T i)
    let ψS : (Euc 2 × Euc 2) → Euc4 := fun q => euc2ProdToEuc4 (gnomonicToStereoN (θ_S i) q.2, cS i • q.1)
    let ψT : (Euc 2 × Euc 2) → Euc4 := fun q => euc2ProdToEuc4 (gnomonicToStereoS (θ_T i) q.1, cT (perm i) • q.2)
    have hψS0 : ψS (0, 0) = euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)) := by
      dsimp only [ψS]; rw [smul_zero, gnomonicToStereoN_zero (θ_S i)]
    have hψT0 : ψT (0, 0) = euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)) := by
      dsimp only [ψT]; rw [smul_zero, gnomonicToStereoS_zero (θ_T i)]
    have hψS_cd : ContDiffAt ℝ ∞ ψS (0, 0) := by
      have hsnd_cd : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => q.2) (0, 0) := contDiffAt_snd
      have h1 : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => gnomonicToStereoN (θ_S i) q.2) (0, 0) :=
        ContDiffAt.comp (g := gnomonicToStereoN (θ_S i)) (f := fun q : Euc 2 × Euc 2 => q.2) (0, 0)
          (contDiffAt_gnomonicToStereoN_zero (θ_S i)) hsnd_cd
      have h2 : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => cS i • q.1) (0, 0) :=
        ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).contDiff.contDiffAt
      exact euc4ProdCLELocal.symm.contDiff.contDiffAt.comp (0, 0) (h1.prodMk h2)
    have hψT_cd : ContDiffAt ℝ ∞ ψT (0, 0) := by
      have hfst_cd : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => q.1) (0, 0) := contDiffAt_fst
      have h1 : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => gnomonicToStereoS (θ_T i) q.1) (0, 0) :=
        ContDiffAt.comp (g := gnomonicToStereoS (θ_T i)) (f := fun q : Euc 2 × Euc 2 => q.1) (0, 0)
          (contDiffAt_gnomonicToStereoS_zero (θ_T i)) hfst_cd
      have h2 : ContDiffAt ℝ ∞ (fun q : Euc 2 × Euc 2 => cT (perm i) • q.2) (0, 0) :=
        ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).contDiff.contDiffAt
      exact euc4ProdCLELocal.symm.contDiff.contDiffAt.comp (0, 0) (h1.prodMk h2)
    have hgS_ev : gS =ᶠ[𝓝 (0, 0)] ((e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i)) ∘ ψS) := by
      have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoN (θ_S i)).comp_tendsto
        (continuous_snd.continuousAt (x := ((0 : Euc 2), (0 : Euc 2))))
      filter_upwards [hev] with q hq
      dsimp only [Function.comp_def] at hq
      simp only [Function.comp_def, gS, mapS, sphereLocalFramedMap4D, ψS, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hq]
    have hgT_ev : gT =ᶠ[𝓝 (0, 0)] ((e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)) ∘ ψT) := by
      have hev := (eventuallyEq_sphereLocalParam4D_gnomonicToStereoS (θ_T i)).comp_tendsto
        (continuous_fst.continuousAt (x := ((0 : Euc 2), (0 : Euc 2))))
      filter_upwards [hev] with q hq
      dsimp only [Function.comp_def] at hq
      simp only [Function.comp_def, gT, mapT, sphereLocalFramedMap4D, ψT, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hq]
    have hfS_cd : ContDiffAt ℝ ∞ (e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i)) (ψS (0, 0)) := by
      rw [hψS0]; simpa [e, hp_S i] using contDiffAt_chart_sphereLocalFramedMap4D (beltCInf i) (θ_S i)
    have hfT_cd : ContDiffAt ℝ ∞ (e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)) (ψT (0, 0)) := by
      rw [hψT0]; simpa [e, hp_T i] using contDiffAt_chart_sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)
    have hgS_cd : ContDiffAt ℝ ∞ gS (0, 0) :=
      (hfS_cd.comp (0, 0) hψS_cd).congr_of_eventuallyEq hgS_ev
    have hgT_cd : ContDiffAt ℝ ∞ gT (0, 0) :=
      (hfT_cd.comp (0, 0) hψT_cd).congr_of_eventuallyEq hgT_ev
    have hψS_fderiv : HasFDerivAt ψS
        (euc4ProdCLELocal.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoN (θ_S i)) 0).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).prod
            ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))) (0, 0) := by
      have hsnd : HasFDerivAt (fun q : Euc 2 × Euc 2 => q.2)
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) (0, 0) :=
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun q : Euc 2 × Euc 2 => gnomonicToStereoN (θ_S i) q.2)
          ((fderiv ℝ (gnomonicToStereoN (θ_S i)) 0).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (0, 0) :=
        HasFDerivAt.comp (g := gnomonicToStereoN (θ_S i)) (f := fun q : Euc 2 × Euc 2 => q.2) (0, 0)
          ((contDiffAt_gnomonicToStereoN_zero (θ_S i)).differentiableAt (by simp)).hasFDerivAt hsnd
      have h2 : HasFDerivAt (fun q : Euc 2 × Euc 2 => cS i • q.1)
          ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) (0, 0) :=
        ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt
      exact euc4ProdCLELocal.symm.toContinuousLinearMap.hasFDerivAt.comp (0, 0) (h1.prodMk h2)
    have hψT_fderiv : HasFDerivAt ψT
        (euc4ProdCLELocal.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoS (θ_T i)) 0).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
            ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) (0, 0) := by
      have hfst : HasFDerivAt (fun q : Euc 2 × Euc 2 => q.1)
          (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) (0, 0) :=
        (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun q : Euc 2 × Euc 2 => gnomonicToStereoS (θ_T i) q.1)
          ((fderiv ℝ (gnomonicToStereoS (θ_T i)) 0).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (0, 0) :=
        HasFDerivAt.comp (g := gnomonicToStereoS (θ_T i)) (f := fun q : Euc 2 × Euc 2 => q.1) (0, 0)
          ((contDiffAt_gnomonicToStereoS_zero (θ_T i)).differentiableAt (by simp)).hasFDerivAt hfst
      have h2 : HasFDerivAt (fun q : Euc 2 × Euc 2 => cT (perm i) • q.2)
          ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) (0, 0) :=
        ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt
      exact euc4ProdCLELocal.symm.toContinuousLinearMap.hasFDerivAt.comp (0, 0) (h1.prodMk h2)
    have hψS_bij : Function.Bijective (fderiv ℝ ψS (0, 0)) := by
      rw [hψS_fderiv.fderiv]
      have hτ := bijective_fderiv_gnomonicToStereoN_zero (θ_S i)
      have hinj : Function.Injective (euc4ProdCLELocal.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoN (θ_S i)) 0).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).prod
            ((cS i) • ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)))) := by
        intro q₁ q₂ hEq
        have hpair := euc4ProdCLELocal.symm.injective hEq
        have h1 : (fderiv ℝ (gnomonicToStereoN (θ_S i)) 0) q₁.2 =
            (fderiv ℝ (gnomonicToStereoN (θ_S i)) 0) q₂.2 := congrArg Prod.fst hpair
        have h2 : cS i • q₁.1 = cS i • q₂.1 := congrArg Prod.snd hpair
        exact Prod.ext (smul_right_injective (Euc 2) (hcS_pos i).ne' h2) (hτ.1 h1)
      have hdim : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    have hψT_bij : Function.Bijective (fderiv ℝ ψT (0, 0)) := by
      rw [hψT_fderiv.fderiv]
      have hτ := bijective_fderiv_gnomonicToStereoS_zero (θ_T i)
      have hinj : Function.Injective (euc4ProdCLELocal.symm.toContinuousLinearMap.comp
          (((fderiv ℝ (gnomonicToStereoS (θ_T i)) 0).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).prod
            ((cT (perm i)) • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) := by
        intro q₁ q₂ hEq
        have hpair := euc4ProdCLELocal.symm.injective hEq
        have h1 : (fderiv ℝ (gnomonicToStereoS (θ_T i)) 0) q₁.1 =
            (fderiv ℝ (gnomonicToStereoS (θ_T i)) 0) q₂.1 := congrArg Prod.fst hpair
        have h2 : cT (perm i) • q₁.2 = cT (perm i) • q₂.2 := congrArg Prod.snd hpair
        exact Prod.ext (hτ.1 h1) (smul_right_injective (Euc 2) (hcT_pos (perm i)).ne' h2)
      have hdim : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    -- Bijectivity of `fderiv gS (0, 0)` and `fderiv gT (0, 0)` → `ContinuousLinearEquiv`s `DS, DT`:
    have hgS_fderiv_eq : fderiv ℝ gS (0, 0) =
        (fderiv ℝ (e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i)) (ψS (0, 0))).comp (fderiv ℝ ψS (0, 0)) := by
      rw [hgS_ev.fderiv_eq]
      exact fderiv_comp (0, 0) (hfS_cd.differentiableAt (by simp)) (hψS_cd.differentiableAt (by simp))
    have hgT_fderiv_eq : fderiv ℝ gT (0, 0) =
        (fderiv ℝ (e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)) (ψT (0, 0))).comp (fderiv ℝ ψT (0, 0)) := by
      rw [hgT_ev.fderiv_eq]
      exact fderiv_comp (0, 0) (hfT_cd.differentiableAt (by simp)) (hψT_cd.differentiableAt (by simp))
    have hgS_bij : Function.Bijective (fderiv ℝ gS (0, 0)) := by
      rw [hgS_fderiv_eq]
      have hfS_bij : Function.Bijective (fderiv ℝ (e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i)) (ψS (0, 0))) := by
        rw [hψS0]; exact hbelt_bij i
      exact hfS_bij.comp hψS_bij
    have hgT_bij : Function.Bijective (fderiv ℝ gT (0, 0)) := by
      rw [hgT_fderiv_eq]
      have hfT_bij : Function.Bijective (fderiv ℝ (e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)) (ψT (0, 0))) := by
        rw [hψT0]; exact hatt_bij i
      exact hfT_bij.comp hψT_bij
    let DS : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ gS (0, 0)).toLinearMap hgS_bij).toContinuousLinearEquiv
    let DT : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ gT (0, 0)).toLinearMap hgT_bij).toContinuousLinearEquiv
    have hgS_strict : HasStrictFDerivAt gS (DS : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0) :=
      hgS_cd.hasStrictFDerivAt_fderiv (by simp)
    have hgT_strict : HasStrictFDerivAt gT (DT : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0) :=
      hgT_cd.hasStrictFDerivAt_fderiv (by simp)
    -- Apply Mathlib's `C¹` Inverse Function Theorem to `gS`:
    let locS := hgS_strict.toOpenPartialHomeomorph gS
    let Φ : (Euc 2 × Euc 2) → (Euc 2 × Euc 2) := fun q => locS.symm (gT q)
    let L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := DT.trans DS.symm
    have hgEq0 : gT (0, 0) = gS (0, 0) := by
      change e (mapT (0, 0)) = e (mapS (0, 0)); rw [hmapS0, hmapT0]
    have hΦ0 : Φ (0, 0) = (0, 0) := by
      dsimp only [Φ]
      rw [hgEq0]
      exact locS.left_inv hgS_strict.mem_toOpenPartialHomeomorph_source
    have hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
      have hinv : HasStrictFDerivAt locS.symm (DS.symm : Euc4 →L[ℝ] (Euc 2 × Euc 2)) (gT (0, 0)) := by
        rw [hgEq0]
        exact hgS_strict.to_localInverse
      exact hinv.comp (0, 0) hgT_strict
    -- Build the invertible upper-left block `A₀ : Euc 2 ≃L[ℝ] Euc 2` from `hTrans i`!
    let inl2 : Euc 2 →L[ℝ] (Euc 2 × Euc 2) := ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)
    let inr2 : Euc 2 →L[ℝ] (Euc 2 × Euc 2) := ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)
    let A0_clm : Euc 2 →L[ℝ] Euc 2 :=
      (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp ((L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)).comp inl2)
    -- Identify `range (DS ∘ inr2)` and `range (DT ∘ inl2)` with the core tangent 2-planes in `hTrans i`:
    have hrange_S : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D (beltCInf i) (θ_S i))
          (sphereLocalCoord4D (θ_S i))).toLinearMap := by
      have hsub_eq : ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2) =
          (fderiv ℝ (e ∘ sphereLocalCoreMap4D (beltCInf i) (θ_S i)) (sphereLocalCoord4D (θ_S i))).comp
            (fderiv ℝ (gnomonicToStereoN (θ_S i)) 0) := by
        have hinr : HasFDerivAt (fun v : Euc 2 => ((0 : Euc 2), v)) inr2 0 := inr2.hasFDerivAt
        have hcomp1 : HasFDerivAt (fun v : Euc 2 => gS (0, v))
            ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2) 0 :=
          hgS_strict.hasFDerivAt.comp 0 hinr
        have hcomp2 : (fun v : Euc 2 => gS (0, v)) =ᶠ[𝓝 0]
            ((e ∘ sphereLocalCoreMap4D (beltCInf i) (θ_S i)) ∘ gnomonicToStereoN (θ_S i)) := by
          have hev := hgS_ev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
          filter_upwards [hev] with v hv
          simpa [ψS, sphereLocalFramedMap4D, sphereLocalCoreMap4D] using hv
        have hcd_core : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D (beltCInf i) (θ_S i))
            (sphereLocalCoord4D (θ_S i)) := by
          have hcore_eq : e ∘ sphereLocalCoreMap4D (beltCInf i) (θ_S i) =
              (e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i)) ∘
                (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) := by
            funext u; simp only [Function.comp_def, sphereLocalCoreMap4D, sphereLocalFramedMap4D,
              euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hcore_eq]
          have h1 : DifferentiableAt ℝ (e ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i))
              (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2))) := by
            rw [← hψS0]; exact hfS_cd.differentiableAt (by simp)
          exact h1.comp (sphereLocalCoord4D (θ_S i))
            (euc4ProdCLELocal.symm.differentiableAt.comp (sphereLocalCoord4D (θ_S i))
              (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc 2))))
        rw [← hcomp1.fderiv, hcomp2.fderiv_eq,
          fderiv_comp 0 (by rw [gnomonicToStereoN_zero (θ_S i)]; exact hcd_core)
            ((contDiffAt_gnomonicToStereoN_zero (θ_S i)).differentiableAt (by simp)),
          gnomonicToStereoN_zero (θ_S i)]
      rw [hsub_eq]
      have hsurj := (bijective_fderiv_gnomonicToStereoN_zero (θ_S i)).2
      ext w; constructor
      · rintro ⟨v, rfl⟩; exact ⟨fderiv ℝ (gnomonicToStereoN (θ_S i)) 0 v, rfl⟩
      · rintro ⟨u, rfl⟩; obtain ⟨v, rfl⟩ := hsurj u; exact ⟨v, rfl⟩
    have hrange_T : LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_T i))).toLinearMap := by
      have hsub_eq : ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2) =
          (fderiv ℝ (e ∘ sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i)) (sphereLocalCoord4D (θ_T i))).comp
            (fderiv ℝ (gnomonicToStereoS (θ_T i)) 0) := by
        have hinl : HasFDerivAt (fun u : Euc 2 => (u, (0 : Euc 2))) inl2 0 := inl2.hasFDerivAt
        have hcomp1 : HasFDerivAt (fun u : Euc 2 => gT (u, 0))
            ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2) 0 :=
          HasFDerivAt.comp (g := gT) (f := fun u : Euc 2 => (u, (0 : Euc 2))) 0
            hgT_strict.hasFDerivAt hinl
        have hcomp2 : (fun u : Euc 2 => gT (u, 0)) =ᶠ[𝓝 0]
            ((e ∘ sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i)) ∘ gnomonicToStereoS (θ_T i)) := by
          have hev := hgT_ev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
          filter_upwards [hev] with u hu
          simpa [ψT, sphereLocalFramedMap4D, sphereLocalCoreMap4D] using hu
        have hcd_core : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i))
            (sphereLocalCoord4D (θ_T i)) := by
          have hcore_eq : e ∘ sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i) =
              (e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i)) ∘
                (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) := by
            funext u; simp only [Function.comp_def, sphereLocalCoreMap4D, sphereLocalFramedMap4D,
              euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hcore_eq]
          have h1 : DifferentiableAt ℝ (e ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i))
              (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2))) := by
            rw [← hψT0]; exact hfT_cd.differentiableAt (by simp)
          exact h1.comp (sphereLocalCoord4D (θ_T i))
            (euc4ProdCLELocal.symm.differentiableAt.comp (sphereLocalCoord4D (θ_T i))
              (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc 2))))
        rw [← hcomp1.fderiv, hcomp2.fderiv_eq,
          fderiv_comp 0 (by rw [gnomonicToStereoS_zero (θ_T i)]; exact hcd_core)
            ((contDiffAt_gnomonicToStereoS_zero (θ_T i)).differentiableAt (by simp)),
          gnomonicToStereoS_zero (θ_T i)]
      rw [hsub_eq]
      have hsurj := (bijective_fderiv_gnomonicToStereoS_zero (θ_T i)).2
      ext w; constructor
      · rintro ⟨u, rfl⟩; exact ⟨fderiv ℝ (gnomonicToStereoS (θ_T i)) 0 u, rfl⟩
      · rintro ⟨u', rfl⟩; obtain ⟨u, rfl⟩ := hsurj u'; exact ⟨u, rfl⟩
    have hsup_top : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊔
        LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap = ⊤ := by
      rw [hrange_S, hrange_T]
      have hEq_pt : sphereLocalCoreMap4D (beltCInf i) (θ_S i) (sphereLocalCoord4D (θ_S i)) =
          sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i) (sphereLocalCoord4D (θ_T i)) := by
        rw [sphereLocalCoreMap4D_apply_coord (beltCInf i) (θ_S i),
          sphereLocalCoreMap4D_apply_coord (attCInf (perm i)) (θ_T i), hp_S i, hp_T i]
      have ht := hTrans i hEq_pt
      rwa [sphereLocalCoreMap4D_apply_coord (beltCInf i) (θ_S i), hp_S i] at ht
    have hinf_bot : LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊓
        LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap = ⊥ := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap)
        (LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap)
      rw [hsup_top, finrank_top, finrank_euclideanSpace_fin] at hadd
      have hleS : Module.finrank ℝ (LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap) ≤ 2 :=
        (LinearMap.finrank_range_le _).trans (by rw [finrank_euclideanSpace_fin])
      have hleT : Module.finrank ℝ (LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap) ≤ 2 :=
        (LinearMap.finrank_range_le _).trans (by rw [finrank_euclideanSpace_fin])
      have hzero : Module.finrank ℝ
          (LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊓
           LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap : Submodule ℝ Euc4) = 0 := by
        omega
      exact Submodule.finrank_eq_zero.mp hzero
    have hA0_inj : Function.Injective A0_clm := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hL1 : (L (u, 0)).1 = 0 := hu
      let v : Euc 2 := (L (u, 0)).2
      have hLv : L (u, 0) = (0, v) := Prod.ext hL1 rfl
      have hDT_eq_DS : DT (u, 0) = DS (0, v) := by
        have h1 := congrArg DS hLv
        simpa [L] using h1
      have hmem : DT (u, 0) ∈ LinearMap.range ((DS : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inr2).toLinearMap ⊓
          LinearMap.range ((DT : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp inl2).toLinearMap :=
        ⟨⟨v, hDT_eq_DS.symm⟩, ⟨u, rfl⟩⟩
      rw [hinf_bot, Submodule.mem_bot] at hmem
      have hu0 : (u, (0 : Euc 2)) = (0, 0) := DT.injective (by simpa using hmem)
      exact congrArg Prod.fst hu0
    let A₀ : Euc 2 ≃L[ℝ] Euc 2 := continuousLinearEquiv_of_injective_finDim rfl A0_clm hA0_inj
    -- Choose `ρ ∈ (0, 1]` small enough for `hΦ_compat`:
    have hgT0_tgt : gT (0, 0) ∈ locS.target := by
      rw [hgEq0]
      exact locS.map_source hgS_strict.mem_toOpenPartialHomeomorph_source
    have hmapS_cont : Continuous mapS :=
      (beltCInf i).contMDiff_extMap.continuous.comp
        (((householder3 northPoleU3 (θ_S i)).continuous.comp
          (continuous_subtype_val.comp (continuous_gnomonicN.comp continuous_snd))).prodMk
          (continuous_fst.const_smul (cS i)))
    have hmapT_cont : Continuous mapT :=
      (attCInf (perm i)).contMDiff_extMap.continuous.comp
        (((householder3 southPoleU3 (θ_T i)).continuous.comp
          (continuous_subtype_val.comp (continuous_gnomonicS.comp continuous_fst))).prodMk
          (continuous_snd.const_smul (cT (perm i))))
    have hev_all : ∀ᶠ q : Euc 2 × Euc 2 in 𝓝 (0, 0),
        gT q ∈ locS.target ∧ ‖(Φ q).1‖ ≤ 2 ∧ mapS (Φ q) ∈ e.source ∧ mapT q ∈ e.source := by
      have h1 : ∀ᶠ q in 𝓝 (0, 0), gT q ∈ locS.target :=
        hgT_strict.continuousAt.eventually (locS.open_target.mem_nhds hgT0_tgt)
      have h2 : ∀ᶠ q in 𝓝 (0, 0), ‖(Φ q).1‖ < 2 := by
        have hcont : ContinuousAt (fun q : Euc 2 × Euc 2 => ‖(Φ q).1‖) (0, 0) :=
          (continuous_norm.comp continuous_fst).continuousAt.comp hΦ_strict.continuousAt
        have h0 : ‖(Φ (0, 0)).1‖ < 2 := by rw [hΦ0]; norm_num
        exact hcont.eventually (isOpen_Iio.mem_nhds h0)
      have h3 : ∀ᶠ q in 𝓝 (0, 0), mapS (Φ q) ∈ e.source := by
        have hcont : ContinuousAt (fun q => mapS (Φ q)) (0, 0) :=
          hmapS_cont.continuousAt.comp hΦ_strict.continuousAt
        have h0 : mapS (Φ (0, 0)) ∈ e.source := by
          rw [hΦ0, hmapS0]; exact mem_chart_source Euc4 (p i)
        exact hcont.eventually (e.open_source.mem_nhds h0)
      have h4 : ∀ᶠ q in 𝓝 (0, 0), mapT q ∈ e.source := by
        have h0 : mapT (0, 0) ∈ e.source := by rw [hmapT0]; exact mem_chart_source Euc4 (p i)
        exact hmapT_cont.continuousAt.eventually (e.open_source.mem_nhds h0)
      filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
      exact ⟨hq1, hq2.le, hq3, hq4⟩
    obtain ⟨δ_ev, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
    let ρ : ℝ := min 1 (δ_ev / 2)
    have hρ_pos : 0 < ρ := lt_min one_pos (by positivity)
    have hρ_le : ρ ≤ 1 := min_le_left _ _
    refine ⟨ρ, Φ, L, A₀, hρ_pos, ⟨hρ_le, hΦ0, hΦ_strict, fun _ => rfl, ?_⟩⟩
    intro x y hx hy
    have hdist : dist (x, y) (0, 0) < δ_ev := by
      rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right, Prod.norm_def]
      exact (max_le hx hy).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ_pos]))
    obtain ⟨hgt_tgt, hΦ1_le, hS_src, hT_src⟩ := hδ_ball hdist
    refine ⟨hΦ1_le, ?_⟩
    have hEq_e : e (mapS (Φ (x, y))) = e (mapT (x, y)) := locS.right_inv hgt_tgt
    have hEq_M : mapS (Φ (x, y)) = mapT (x, y) := e.injOn hS_src hT_src hEq_e
    rw [hloTube_eq i, hhiTube_eq (perm i)]
    have hS_ext : (beltCInf i).framing
        ((householder3Sphere northPoleU3 (θ_S i) (gnomonicN (Φ (x, y)).2) : SphereS2),
          ⟨cS i • (Φ (x, y)).1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
            nlinarith only [hΦ1_le, hcS_pos i, hcS_le i]⟩) = mapS (Φ (x, y)) :=
      ((beltCInf i).extMap_eq _ _).symm
    have hT_ext : (attCInf (perm i)).framing
        ((householder3Sphere southPoleU3 (θ_T i) (gnomonicS x) : SphereS2),
          ⟨cT (perm i) • y, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos (perm i))]
            have hy2 : ‖y‖ ≤ 2 := by linarith only [hy, hρ_le]
            nlinarith only [hy2, hcT_pos (perm i), hcT_le (perm i)]⟩) = mapT (x, y) :=
      ((attCInf (perm i)).extMap_eq _ _).symm
    exact hS_ext.trans (hEq_M.trans hT_ext.symm)
  choose ρ Φ L A₀ hρ_pos hrest using hbuild
  exact
    { perm := perm
      p := p
      θ_S := θ_S
      θ_T := θ_T
      hp_S := fun i => by
        rw [hloTube_eq i]
        have h0 : (⟨cS i • (0 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
            have hu : ‖(0 : Euc 2)‖ ≤ 2 := by simp
            nlinarith only [hu, hcS_pos i, hcS_le i]⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (smul_zero _)
        rw [h0]; exact hp_S i
      hp_T := fun i => by
        rw [hhiTube_eq (perm i)]
        have h0 : (⟨cT (perm i) • (0 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos (perm i))]
            have hv : ‖(0 : Euc 2)‖ ≤ 2 := by simp
            nlinarith only [hv, hcT_pos (perm i), hcT_le (perm i)]⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (smul_zero _)
        rw [h0]; exact hp_T i
      ρ := ρ
      hρ_pos := hρ_pos
      hρ_le := fun i => (hrest i).choose
      Φ := Φ
      hΦ0 := fun i => (hrest i).choose_spec.1
      L := L
      hΦ_strict := fun i => (hrest i).choose_spec.2.1
      A₀ := A₀
      hA₀ := fun i => (hrest i).choose_spec.2.2.1
      hΦ_compat := fun i x y hx hy => (hrest i).choose_spec.2.2.2 x y hx hy }

end Part1SmoothGnomonicAndLocalC1

/-! ## Part 2 — Model-Handle Cap Reparametrization & `SmoothMorse23Cobordism5D` → `Regular23HandleCobordism5D` -/

section Part2SmoothMorse23ToRegular

/-- Self-homeomorphism `ModelH2 ≃ₜ ModelH2` converting `modelH2HomeoDisk` identically into
`modelH2ToDiskCap hr₀` while preserving `ModelA2`, `ModelBelt2`, and `beltSphereH2` setwise! -/
def modelH2DiskToCapEquiv {r₀ : ℝ} (hr₀ : 0 < r₀) : ModelH2 ≃ₜ ModelH2 :=
  modelH2HomeoDisk.trans (modelH2ToDiskCap hr₀).symm

lemma modelH2DiskToCapEquiv_apply_diskCap {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    modelH2ToDiskCap hr₀ (modelH2DiskToCapEquiv hr₀ q) = modelH2HomeoDisk q :=
  (modelH2ToDiskCap hr₀).apply_symm_apply (modelH2HomeoDisk q)

lemma modelH2DiskToCapEquiv_symm_disk {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    modelH2HomeoDisk ((modelH2DiskToCapEquiv hr₀).symm q) = modelH2ToDiskCap hr₀ q :=
  modelH2HomeoDisk.apply_symm_apply (modelH2ToDiskCap hr₀ q)

lemma modelH2DiskToCapEquiv_mem_ModelA2 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    (modelH2DiskToCapEquiv hr₀ q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := by
  rw [← modelH2ToDiskCap_mem_ModelA2 hr₀, modelH2DiskToCapEquiv_apply_diskCap,
    modelH2HomeoDisk_mem_ModelA2]

lemma modelH2DiskToCapEquiv_mem_ModelBelt2 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    (modelH2DiskToCapEquiv hr₀ q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH2ToDiskCap_mem_ModelBelt2 hr₀, modelH2DiskToCapEquiv_apply_diskCap,
    modelH2HomeoDisk_mem_ModelBelt2]

/-- Self-homeomorphism `ModelH3 ≃ₜ ModelH3` converting `modelH3HomeoDisk` identically into
`modelH3ToDiskCap hr₀` while preserving `ModelAttach3`, `ModelBelt3`, and `attachingSphereH3` setwise! -/
def modelH3DiskToCapEquiv {r₀ : ℝ} (hr₀ : 0 < r₀) : ModelH3 ≃ₜ ModelH3 :=
  modelH3HomeoDisk.trans (modelH3ToDiskCap hr₀).symm

lemma modelH3DiskToCapEquiv_apply_diskCap {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH3) :
    modelH3ToDiskCap hr₀ (modelH3DiskToCapEquiv hr₀ q) = modelH3HomeoDisk q :=
  (modelH3ToDiskCap hr₀).apply_symm_apply (modelH3HomeoDisk q)

lemma modelH3DiskToCapEquiv_symm_disk {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH3) :
    modelH3HomeoDisk ((modelH3DiskToCapEquiv hr₀).symm q) = modelH3ToDiskCap hr₀ q :=
  modelH3HomeoDisk.apply_symm_apply (modelH3ToDiskCap hr₀ q)

lemma modelH3DiskToCapEquiv_mem_ModelAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH3) :
    (modelH3DiskToCapEquiv hr₀ q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 hr₀, modelH3DiskToCapEquiv_apply_diskCap,
    modelH3HomeoDisk_mem_ModelAttach3]

lemma modelH3DiskToCapEquiv_mem_ModelBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH3) :
    (modelH3DiskToCapEquiv hr₀ q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 hr₀, modelH3DiskToCapEquiv_apply_diskCap,
    modelH3HomeoDisk_mem_ModelBelt3]

/-- Cap-aligned smooth Morse 2-handle homeomorphism `handleAddedRegion 2 3 ε ≃ₜ ModelH2`
aligned directly with `modelH2ToDiskCap hr₀`! -/
def handleAddedRegion23HomeoModelH2Cap {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    handleAddedRegion 2 3 ε ≃ₜ ModelH2 :=
  (handleAddedRegion23HomeoModelH2 hε).trans (modelH2DiskToCapEquiv hr₀)

/-- Cap-aligned smooth Morse 3-handle homeomorphism `handleAddedRegion 3 2 ε ≃ₜ ModelH3`
aligned directly with `modelH3ToDiskCap hr₀`! -/
def handleAddedRegion32HomeoModelH3Cap {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    handleAddedRegion 3 2 ε ≃ₜ ModelH3 :=
  (handleAddedRegion32HomeoModelH3 hε).trans (modelH3DiskToCapEquiv hr₀)

lemma handleAddedRegion23HomeoModelH2Cap_attach {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (p : handleAddedRegion 2 3 ε) :
    (handleAddedRegion23HomeoModelH2Cap hε hr₀ p).1 ∈ ModelA2 ↔ morseModel 2 3 p.1 = -ε := by
  rw [handleAddedRegion23HomeoModelH2Cap, Homeomorph.trans_apply, modelH2DiskToCapEquiv_mem_ModelA2,
    handleAddedRegion23HomeoModelH2_attach]

lemma handleAddedRegion23HomeoModelH2Cap_belt {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (p : handleAddedRegion 2 3 ε) :
    (handleAddedRegion23HomeoModelH2Cap hε hr₀ p).1 ∈ ModelBelt2 ↔ F_μ 2 3 ε p.1 = -ε := by
  rw [handleAddedRegion23HomeoModelH2Cap, Homeomorph.trans_apply, modelH2DiskToCapEquiv_mem_ModelBelt2,
    handleAddedRegion23HomeoModelH2_belt]

lemma handleAddedRegion32HomeoModelH3Cap_attach {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (p : handleAddedRegion 3 2 ε) :
    (handleAddedRegion32HomeoModelH3Cap hε hr₀ p).1 ∈ ModelAttach3 ↔ morseModel 3 2 p.1 = -ε := by
  rw [handleAddedRegion32HomeoModelH3Cap, Homeomorph.trans_apply, modelH3DiskToCapEquiv_mem_ModelAttach3,
    handleAddedRegion32HomeoModelH3_attach]

lemma handleAddedRegion32HomeoModelH3Cap_belt {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀)
    (p : handleAddedRegion 3 2 ε) :
    (handleAddedRegion32HomeoModelH3Cap hε hr₀ p).1 ∈ ModelBelt3 ↔ F_μ 3 2 ε p.1 = -ε := by
  rw [handleAddedRegion32HomeoModelH3Cap, Homeomorph.trans_apply, modelH3DiskToCapEquiv_mem_ModelBelt3,
    handleAddedRegion32HomeoModelH3_belt]

/-- **Smooth 5D Morse 2/3-Handle Cobordism (`SmoothMorse23Cobordism5D`)**:
Directly packages a smooth 5D cobordism `W` decomposed into:
- a split regular middle collar `(C, U_bot)` around `M_mid`,
- a smooth 5D lower 2-handle layer `L2 : SmoothMorse2HandleLayer5D C.lower M₀ M_mid ι` whose
  framed belt 2-spheres `L2.beltCInf i` are globally embedded, pairwise disjoint, locally finite,
  and parametrize the belt neighborhoods `L2.toLower2HandleCobordism5D.belt2 i` at normal scale `cS i ∈ (0, 1/2]`,
- a smooth 5D upper 3-handle layer `L3 : SmoothMorse3HandleLayer5D C.upper M_mid M₁ κ` whose
  framed attaching 2-spheres `L3.attCInf j` are globally embedded, pairwise disjoint, locally finite,
  and parametrize the attaching neighborhoods `L3.toUpper3HandleCobordism5D.attach3 j` at normal scale `cT j ∈ (0, 1/2]`,
- the regular exterior gradient flows `loFlow`, `hiFlow`, and upper belt tubes `hiBelt3`. -/
structure SmoothMorse23Cobordism5D
    (W M₀ M_mid M₁ ι κ : Type)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  C : CobordismMiddleCollar W M_mid
  U_bot : UpperBottomCollar C
  L2 : SmoothMorse2HandleLayer5D C.lower M₀ M_mid ι
  L3 : SmoothMorse3HandleLayer5D C.upper M_mid M₁ κ
  lo_top_eq : ∀ m : M_mid, (L2.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1
  hi_bot_eq : ∀ m : M_mid, L3.botEmb m = (U_bot.uColHomeo.symm (m, 0)).1
  -- Framed embedded belt / attaching tubes on `M_mid` matching the Morse handle boundaries:
  beltCInf_framing_inj : ∀ i, Function.Injective (L2.beltCInf i).framing
  beltCInf_framing_disjoint : Pairwise (Disjoint on fun i => Set.range (L2.beltCInf i).framing)
  beltCInf_framing_lf : LocallyFinite (fun i => Set.range (L2.beltCInf i).framing)
  cS : ι → ℝ
  hcS_pos : ∀ i, 0 < cS i
  hcS_le : ∀ i, cS i ≤ 1 / 2
  lo_belt_eq_cinf : ∀ (i : ι) (q : ModelBelt2),
    L2.toLower2HandleCobordism5D.belt2 i q =
      (L2.beltCInf i).framing
        (⟨(modelH2HomeoDisk ⟨q.1, q.2.1⟩).2.1, (modelH2HomeoDisk_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mpr q.2⟩,
         ⟨cS i • (modelH2HomeoDisk ⟨q.1, q.2.1⟩).1.1, by
           rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
           have h1 : ‖(modelH2HomeoDisk ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
             mem_closedBall_zero_iff.mp (modelH2HomeoDisk ⟨q.1, q.2.1⟩).1.2
           nlinarith only [h1, hcS_pos i, hcS_le i]⟩)
  attCInf_framing_inj : ∀ j, Function.Injective (L3.attCInf j).framing
  attCInf_framing_disjoint : Pairwise (Disjoint on fun j => Set.range (L3.attCInf j).framing)
  attCInf_framing_lf : LocallyFinite (fun j => Set.range (L3.attCInf j).framing)
  cT : κ → ℝ
  hcT_pos : ∀ j, 0 < cT j
  hcT_le : ∀ j, cT j ≤ 1 / 2
  hi_att_eq_cinf : ∀ (j : κ) (q : ModelAttach3),
    (L3.toUpper3HandleCobordism5D.attach3 j q).1 =
      (L3.attCInf j).framing
        (⟨(modelH3HomeoDisk ⟨q.1, q.2.1⟩).1.1, (modelH3HomeoDisk_mem_ModelAttach3 ⟨q.1, q.2.1⟩).mpr q.2⟩,
         ⟨cT j • (modelH3HomeoDisk ⟨q.1, q.2.1⟩).2.1, by
           rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
           have h1 : ‖(modelH3HomeoDisk ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
             mem_closedBall_zero_iff.mp (modelH3HomeoDisk ⟨q.1, q.2.1⟩).2.2
           nlinarith only [h1, hcT_pos j, hcT_le j]⟩)
  -- Regular exterior gradient flows on `C.lower` and `C.upper`:
  loFlow :
    ((⋃ i, (fun q : ModelA2 => (L2.toLower2HandleCobordism5D.attach2 i q).1) ''
        {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, L2.toLower2HandleCobordism5D.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid)
  loFlow_collar : ∀ m,
    (L2.topEmb (loFlow m).1).1 = (L2.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  loFlow_corner : ∀ (i : ι) (q : ModelA2) (hB : q.1 ∈ ModelBelt2)
    (hm : (L2.toLower2HandleCobordism5D.attach2 i q).1 ∈
      (⋃ k, (fun r : ModelA2 => (L2.toLower2HandleCobordism5D.attach2 k r).1) ''
        {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ),
    (loFlow ⟨(L2.toLower2HandleCobordism5D.attach2 i q).1, hm⟩).1 =
      L2.toLower2HandleCobordism5D.belt2 i ⟨q.1, hB⟩
  lo_inter_collar_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (L2.collarLoHomeo.symm (m, t)).1 = ((L2.toLower2HandleCobordism5D.h2Chart i).symm q).1 →
      ∃ hA : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (L2.toLower2HandleCobordism5D.attach2 i ⟨q.1, hA⟩).1
  lo_inter_top_collar : ∀ (m₀ : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m : M_mid),
    (L2.collarLoHomeo.symm (m₀, t)).1 = L2.topEmb m →
      t.1 = 1 / 3 ∧
      ∃ hm₀ : m₀ ∈ (⋃ k, (fun r : ModelA2 => (L2.toLower2HandleCobordism5D.attach2 k r).1) ''
          {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ,
        m = (loFlow ⟨m₀, hm₀⟩).1
  lo_inter_top_H2 : ∀ (i : ι) (m : M_mid) (q : ModelH2),
    L2.topEmb m = ((L2.toLower2HandleCobordism5D.h2Chart i).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt2, m = L2.toLower2HandleCobordism5D.belt2 i ⟨q.1, hB⟩
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (L3.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((L3.toUpper3HandleCobordism5D.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (L3.toUpper3HandleCobordism5D.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁)
  hiFlow_collar : ∀ m, (L3.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = L3.botEmb m.1
  hiFlow_corner : ∀ (j : κ) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
    (hm : (L3.toUpper3HandleCobordism5D.attach3 j q).1 ∈
      (⋃ k, (fun r : ModelAttach3 => (L3.toUpper3HandleCobordism5D.attach3 k r).1) ''
        {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ),
    (hiFlow ⟨(L3.toUpper3HandleCobordism5D.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (L3.collarHiHomeo.symm (m₁, s)).1 = ((L3.toUpper3HandleCobordism5D.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : M_mid) (m₁ : M₁) (s : unitInterval),
    L3.botEmb m = (L3.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧
      ∃ hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (L3.toUpper3HandleCobordism5D.attach3 k r).1) ''
          {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ,
        m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : κ) (m : M_mid) (q : ModelH3),
    L3.botEmb m = ((L3.toUpper3HandleCobordism5D.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (L3.toUpper3HandleCobordism5D.attach3 j ⟨q.1, hA⟩).1

/-- **Part 2 Headline Builder (`SmoothMorse23Cobordism5D.toRegular23HandleCobordism5D`)**:
Unconditionally converts EVERY `SmoothMorse23Cobordism5D` into a complete
`Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ` via `modelH2DiskToCapEquiv` / `modelH3DiskToCapEquiv`
and `reparamH2` / `reparamH3`, with `loTube` and `hiTube` given directly by `(L2.beltCInf i).framing`
and `(L3.attCInf j).framing`! -/
def SmoothMorse23Cobordism5D.toRegular23HandleCobordism5D
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (D : SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ := by
  let lo0 := D.L2.toLower2HandleCobordism5D
  let hi0 := D.L3.toUpper3HandleCobordism5D
  let e2 : ι → ModelH2 ≃ₜ ModelH2 := fun _ => modelH2DiskToCapEquiv one_pos
  let e3 : κ → ModelH3 ≃ₜ ModelH3 := fun _ => modelH3DiskToCapEquiv one_pos
  have hA2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := fun _ q =>
    modelH2DiskToCapEquiv_mem_ModelA2 one_pos q
  have hB2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := fun _ q =>
    modelH2DiskToCapEquiv_mem_ModelBelt2 one_pos q
  have hA2_inv : ∀ i (q : ModelH2), ((e2 i).symm q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := fun i q => by
    have h := hA2 i ((e2 i).symm q); rw [(e2 i).apply_symm_apply] at h; exact h.symm
  have hB2_inv : ∀ i (q : ModelH2), ((e2 i).symm q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := fun i q => by
    have h := hB2 i ((e2 i).symm q); rw [(e2 i).apply_symm_apply] at h; exact h.symm
  have hA3 : ∀ j (q : ModelH3), (e3 j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun _ q =>
    modelH3DiskToCapEquiv_mem_ModelAttach3 one_pos q
  have hB3 : ∀ j (q : ModelH3), (e3 j q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := fun _ q =>
    modelH3DiskToCapEquiv_mem_ModelBelt3 one_pos q
  have hA3_inv : ∀ j (q : ModelH3), ((e3 j).symm q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun j q => by
    have h := hA3 j ((e3 j).symm q); rw [(e3 j).apply_symm_apply] at h; exact h.symm
  have hB3_inv : ∀ j (q : ModelH3), ((e3 j).symm q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := fun j q => by
    have h := hB3 j ((e3 j).symm q); rw [(e3 j).apply_symm_apply] at h; exact h.symm
  let lo' : Lower2HandleCobordism5D D.C.lower M₀ M_mid ι := lo0.reparamH2 e2 hA2 hB2
  let hi' : Upper3HandleCobordism5D D.C.upper M_mid M₁ κ := hi0.reparamH3 e3 hA3
  -- Domain/codomain set equalities for `loFlow` and `hiFlow`:
  have hLoDomEq :
      ((⋃ i, (fun q : ModelA2 => (lo'.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i, (fun q : ModelA2 => (lo0.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    congr 1; ext m; simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, q, hnotB, rfl⟩
      refine ⟨i, ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, (hA2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩, ?_, rfl⟩
      exact fun hB => hnotB ((hB2_inv i ⟨q.1, q.2.1⟩).mp hB)
    · rintro ⟨i, r, hnotB, rfl⟩
      refine ⟨i, ⟨(e2 i ⟨r.1, r.2.1⟩).1, (hA2 i ⟨r.1, r.2.1⟩).mpr r.2⟩,
        fun hB => hnotB ((hB2 i ⟨r.1, r.2.1⟩).mp hB), ?_⟩
      change (lo0.attach2 i ⟨((e2 i).symm (e2 i ⟨r.1, r.2.1⟩)).1, _⟩).1 = (lo0.attach2 i r).1
      congr 1; apply congrArg (lo0.attach2 i); apply Subtype.ext
      exact congrArg (fun x : ModelH2 => x.1) ((e2 i).symm_apply_apply ⟨r.1, r.2.1⟩)
  have hLoCodEq :
      ((⋃ i, lo'.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i, lo0.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    congr 1; ext m; simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, q, hnotA, rfl⟩
      refine ⟨i, ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, (hB2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩,
        fun hA => hnotA ((hA2_inv i ⟨q.1, q.2.1⟩).mp hA), rfl⟩
    · rintro ⟨i, r, hnotA, rfl⟩
      refine ⟨i, ⟨(e2 i ⟨r.1, r.2.1⟩).1, (hB2 i ⟨r.1, r.2.1⟩).mpr r.2⟩,
        fun hA => hnotA ((hA2 i ⟨r.1, r.2.1⟩).mp hA), ?_⟩
      change lo0.belt2 i ⟨((e2 i).symm (e2 i ⟨r.1, r.2.1⟩)).1, _⟩ = lo0.belt2 i r
      congr 1; apply Subtype.ext; exact congrArg (fun x : ModelH2 => x.1) ((e2 i).symm_apply_apply ⟨r.1, r.2.1⟩)
  let e3B : ∀ j, ModelBelt3 ≃ₜ ModelBelt3 := fun j =>
    { toFun := fun q => ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, (hB3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩
      invFun := fun r => ⟨(e3 j ⟨r.1, r.2.1⟩).1, (hB3 j ⟨r.1, r.2.1⟩).mpr r.2⟩
      left_inv := fun q => Subtype.ext (congrArg (fun x : ModelH3 => x.1) ((e3 j).apply_symm_apply ⟨q.1, q.2.1⟩))
      right_inv := fun r => Subtype.ext (congrArg (fun x : ModelH3 => x.1) ((e3 j).symm_apply_apply ⟨r.1, r.2.1⟩))
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp ((e3 j).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp ((e3 j).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _ }
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q => D.hiBelt3 j (e3B j q)
  have hHiBelt3_range : ∀ j, Set.range (hiBelt3' j) = Set.range (D.hiBelt3 j) := fun j => by
    ext m; constructor
    · rintro ⟨q, rfl⟩; exact ⟨e3B j q, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨(e3B j).symm r, by simp [hiBelt3']⟩
  have hHiDomEq :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j, (fun q : ModelAttach3 => (hi0.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    congr 1; ext m; simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, q, hnotB, rfl⟩
      refine ⟨j, ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩,
        fun hB => hnotB ((hB3_inv j ⟨q.1, q.2.1⟩).mp hB), rfl⟩
    · rintro ⟨j, r, hnotB, rfl⟩
      refine ⟨j, ⟨(e3 j ⟨r.1, r.2.1⟩).1, (hA3 j ⟨r.1, r.2.1⟩).mpr r.2⟩,
        fun hB => hnotB ((hB3 j ⟨r.1, r.2.1⟩).mp hB), ?_⟩
      change (hi0.attach3 j ⟨((e3 j).symm (e3 j ⟨r.1, r.2.1⟩)).1, _⟩).1 = (hi0.attach3 j r).1
      congr 1; apply congrArg (hi0.attach3 j); apply Subtype.ext
      exact congrArg (fun x : ModelH3 => x.1) ((e3 j).symm_apply_apply ⟨r.1, r.2.1⟩)
  have hHiCodEq :
      ((⋃ j, hiBelt3' j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j, D.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    congr 1; ext m; simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, q, hnotA, rfl⟩
      refine ⟨j, e3B j q, fun hA => hnotA ((hA3_inv j ⟨q.1, q.2.1⟩).mp hA), rfl⟩
    · rintro ⟨j, r, hnotA, rfl⟩
      refine ⟨j, (e3B j).symm r, fun hA => hnotA ((hA3 j ⟨r.1, r.2.1⟩).mp hA), by simp [hiBelt3']⟩
  -- Radius-2 tubes directly from `L2.beltCInf` and `L3.attCInf`:
  let loTube : ι → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → M_mid := fun i q =>
    (D.L2.beltCInf i).framing (q.2, ⟨D.cS i • q.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hcS_pos i)]
      have h1 : ‖q.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.1.2
      nlinarith only [h1, D.hcS_pos i, D.hcS_le i]⟩)
  let hiTube : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun j q =>
    (D.L3.attCInf j).framing (q.1, ⟨D.cT j • q.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hcT_pos j)]
      have h1 : ‖q.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.2.2
      nlinarith only [h1, D.hcT_pos j, D.hcT_le j]⟩)
  exact
    { C := D.C
      U_bot := D.U_bot
      lo := lo'
      hi := hi'
      lo_top_eq := D.lo_top_eq
      hi_bot_eq := D.hi_bot_eq
      loFlow := (Homeomorph.setCongr hLoDomEq).trans (D.loFlow.trans (Homeomorph.setCongr hLoCodEq.symm))
      loFlow_collar := fun m => D.loFlow_collar ⟨m.1, hLoDomEq ▸ m.2⟩
      loFlow_corner := fun i q hB hm =>
        D.loFlow_corner i ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, (hA2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩
          ((hB2_inv i ⟨q.1, q.2.1⟩).mpr hB) (hLoDomEq ▸ hm)
      lo_inter_collar_H2 := fun i m t q hEq => by
        obtain ⟨hA', ht, hm⟩ := D.lo_inter_collar_H2 i m t ((e2 i).symm q) hEq
        exact ⟨(hA2_inv i q).mp hA', ht, hm⟩
      lo_inter_top_collar := fun m₀ t m hEq => by
        obtain ⟨ht, hm₀, hm⟩ := D.lo_inter_top_collar m₀ t m hEq
        exact ⟨ht, hLoDomEq.symm ▸ hm₀, hm⟩
      lo_inter_top_H2 := fun i m q hEq => by
        obtain ⟨hB', hm⟩ := D.lo_inter_top_H2 i m ((e2 i).symm q) hEq
        exact ⟨(hB2_inv i q).mp hB', hm⟩
      hiBelt3 := hiBelt3'
      continuous_hiBelt3 := fun j => (D.continuous_hiBelt3 j).comp (e3B j).continuous
      injective_hiBelt3 := fun j => (D.injective_hiBelt3 j).comp (e3B j).injective
      disjoint_hiBelt3 := fun j₁ j₂ hne => by
        change Disjoint (Set.range (hiBelt3' j₁)) (Set.range (hiBelt3' j₂))
        rw [hHiBelt3_range j₁, hHiBelt3_range j₂]
        exact D.disjoint_hiBelt3 hne
      locallyFinite_hiBelt3 := by
        have hEq : (fun j => Set.range (hiBelt3' j)) = (fun j => Set.range (D.hiBelt3 j)) :=
          funext hHiBelt3_range
        rw [hEq]; exact D.locallyFinite_hiBelt3
      hiBelt3_collar := fun j q => D.hiBelt3_collar j (e3B j q)
      hiFlow := (Homeomorph.setCongr hHiDomEq).trans (D.hiFlow.trans (Homeomorph.setCongr hHiCodEq.symm))
      hiFlow_collar := fun m => D.hiFlow_collar ⟨m.1, hHiDomEq ▸ m.2⟩
      hiFlow_corner := fun j q hB hm =>
        D.hiFlow_corner j ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩
          ((hB3_inv j ⟨q.1, q.2.1⟩).mpr hB) (hHiDomEq ▸ hm)
      hi_inter_collar_H3 := fun j m₁ s q hEq => by
        obtain ⟨hB', hs, hm₁⟩ := D.hi_inter_collar_H3 j m₁ s ((e3 j).symm q) hEq
        exact ⟨(hB3_inv j q).mp hB', hs, hm₁⟩
      hi_inter_bot_collar := fun m m₁ s hEq => by
        obtain ⟨hs, hm, hm₁⟩ := D.hi_inter_bot_collar m m₁ s hEq
        exact ⟨hs, hHiDomEq.symm ▸ hm, hm₁⟩
      hi_inter_bot_H3 := fun j m q hEq => by
        obtain ⟨hA', hm⟩ := D.hi_inter_bot_H3 j m ((e3 j).symm q) hEq
        exact ⟨(hA3_inv j q).mp hA', hm⟩
      loTube := loTube
      continuous_loTube := fun i => by
        have h1 : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 => (q.2 : SphereS2)) :=
          continuous_snd
        have h2_val : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 => D.cS i • q.1.1) :=
          (continuous_subtype_val.comp continuous_fst).const_smul (D.cS i)
        have h2 : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
            (⟨D.cS i • q.1.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hcS_pos i)]
              have hu : ‖q.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.1.2
              nlinarith only [hu, D.hcS_pos i, D.hcS_le i]⟩ : ClosedD2)) :=
          h2_val.subtype_mk _
        exact (D.L2.beltCInf i).framing.continuous.comp (h1.prodMk h2)
      injective_loTube := fun i q₁ q₂ hEq => by
        have h1 := D.beltCInf_framing_inj i hEq
        have h2 : q₁.2 = q₂.2 := Subtype.ext (congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) h1)
        have h3 : D.cS i • q₁.1.1 = D.cS i • q₂.1.1 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) h1
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (D.hcS_pos i).ne' h3)) h2
      disjoint_loTube := fun i₁ i₂ hne =>
        (D.beltCInf_framing_disjoint hne).mono
          (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩)
      locallyFinite_loTube :=
        D.beltCInf_framing_lf.subset (fun i _ ⟨q, hq⟩ => ⟨_, hq⟩)
      lo_r₀ := fun _ => 1
      lo_r₀_pos := fun _ => one_pos
      loBelt_eq_loTube := fun i q => by
        change lo0.belt2 i ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, _⟩ = _
        rw [D.lo_belt_eq_cinf i]
        have hEq : modelH2HomeoDisk ((e2 i).symm ⟨q.1, q.2.1⟩) = modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩ :=
          modelH2DiskToCapEquiv_symm_disk one_pos ⟨q.1, q.2.1⟩
        congr 1; apply Prod.ext
        · exact Subtype.ext (congrArg (fun p : unitDisk 2 × unitDisk 3 => p.2.1) hEq)
        · exact Subtype.ext (congrArg (fun p : unitDisk 2 × unitDisk 3 => D.cS i • p.1.1) hEq)
      hiTube := hiTube
      continuous_hiTube := fun j => by
        have h1 : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => (q.1 : SphereS2)) :=
          continuous_fst
        have h2_val : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => D.cT j • q.2.1) :=
          (continuous_subtype_val.comp continuous_snd).const_smul (D.cT j)
        have h2 : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 =>
            (⟨D.cT j • q.2.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (D.hcT_pos j)]
              have hv : ‖q.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.2.2
              nlinarith only [hv, D.hcT_pos j, D.hcT_le j]⟩ : ClosedD2)) :=
          h2_val.subtype_mk _
        exact (D.L3.attCInf j).framing.continuous.comp (h1.prodMk h2)
      injective_hiTube := fun j q₁ q₂ hEq => by
        have h1 := D.attCInf_framing_inj j hEq
        have h2 : q₁.1 = q₂.1 := Subtype.ext (congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) h1)
        have h3 : D.cT j • q₁.2.1 = D.cT j • q₂.2.1 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) h1
        exact Prod.ext h2 (Subtype.ext (smul_right_injective (Euc 2) (D.hcT_pos j).ne' h3))
      disjoint_hiTube := fun j₁ j₂ hne =>
        (D.attCInf_framing_disjoint hne).mono
          (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩) (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩)
      locallyFinite_hiTube :=
        D.attCInf_framing_lf.subset (fun j _ ⟨q, hq⟩ => ⟨_, hq⟩)
      hi_r₀ := fun _ => 1
      hi_r₀_pos := fun _ => one_pos
      hiAtt_eq_hiTube := fun j q => by
        change (hi0.attach3 j ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, _⟩).1 = _
        rw [D.hi_att_eq_cinf j]
        have hEq : modelH3HomeoDisk ((e3 j).symm ⟨q.1, q.2.1⟩) = modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩ :=
          modelH3DiskToCapEquiv_symm_disk one_pos ⟨q.1, q.2.1⟩
        congr 1; apply Prod.ext
        · exact Subtype.ext (congrArg (fun p : unitDisk 3 × unitDisk 2 => p.1.1) hEq)
        · exact Subtype.ext (congrArg (fun p : unitDisk 3 × unitDisk 2 => D.cT j • p.2.1) hEq) }

end Part2SmoothMorse23ToRegular

/-! ## Part 3 — Pillar 2A → Step 1–2 Controlled Folding / Double-Scale / Split-Collar Package &
Unified Steps 1–5 Product Theorems -/

section Part3UnifiedSteps1To5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Pillar 2A → Step 1–2 Unconditional Controlled Folding, Double-Scale `1`-Connectedness, &
Split-Collar Package on `CappedCylinder U`**:
Starting ONLY from Layer A's contractible smooth 4-manifold `P`, open Euclidean cap `(U, eU)`,
and proper end data `(D, L₀, hL₀_proper)` — together with ANY initial scale `δ_in`, target DET
scale `δ_det`, and band bound `C_band > 0` — unconditionally constructs:
1. `S_wt : WallTrappedSelfIndexedStructure hU D eU (clampControlRadiusEighth δ_in)` and
   `M_ms : WallTrappedMorseSmaleData S_wt` (from Pillar 2A),
2. Folded 2/3-handle ranks `(a, b)`, `SpreadOneIso a b`, `MiddleLevelHandleData`, AND parallel
   bounded-spread handle-slide matrices `(U_sl, V_sl, perm)` diagonalizing the pairing to
   `if perm x = y then 1 else 0`,
3. A bisected middle collar `(C_split, U_bot)` around `M₅₂ = {w : CappedInterior U // S_wt.F_self w.1 = 5 / 2}`,
4. A proper rescaled control map `r_mid : M₅₂ → HalfLine` achieving BOTH `IsDeltaEtaOneConnected`
   at `(δ_circ, δ_det)` AND at `(chainControlRadius ρ 2, ρ)` (for every `δ_det ≤ chainControlRadius ρ 2`)
   on `M₅₂` AND on EVERY locally finite punctured complement `M₅₂ \ Set.range p`! -/
theorem exists_wallTrapped_step12_folded_doubleScale_and_splitCollar_5d
    [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ_in δ_det : ControlRadius) {C_band : ℝ} (hCband_pos : 0 < C_band) :
    ∃ (S_wt : WallTrappedSelfIndexedStructure hU D eU (clampControlRadiusEighth δ_in))
      (M_ms : WallTrappedMorseSmaleData S_wt),
      let H := (mkControlled5DHandleDecomp_of_wallTrappedMorseSmale S_wt M_ms).1
      let a := foldedRank2 H.c₀ H.c₂ H.c₄ H.spread
      let b := foldedRank3 H.c₁ H.c₃ H.c₅ H.spread
      let M52 := {w : CappedInterior U // S_wt.F_self w.1 = 5 / 2}
      let δ_circ : ControlRadius := chainControlRadius δ_det 2 (by omega)
      (∃ (S_iso : SpreadOneIso a b) (U_sl : BlockElementaryG b) (V_sl : BlockElementaryF a)
         (perm : (Σ k : ℕ, Fin (a k)) ≃ (Σ m : ℕ, Fin (b m))),
         (∀ (k : ℕ) (i : Fin (a k)), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U_sl.toLinearEquiv.toLinearMap.comp S_iso.equiv.toLinearMap).comp V_sl.toLinearEquiv.toLinearMap)
           x y = if perm x = y then 1 else 0)) ∧
      (∃ (C_split : CobordismMiddleCollar (CappedCylinder U) M52),
        Nonempty (UpperBottomCollar C_split)) ∧
      (∃ φ : HalfLine ≃ₜ HalfLine,
        let r_mid : M52 → HalfLine := fun x => φ.symm (S_wt.Wctrl.r x.1.1)
        Continuous r_mid ∧
        Filter.Tendsto r_mid (Filter.cocompact M52) (Filter.cocompact HalfLine) ∧
        (∀ A : Set M52,
          (∀ x ∈ A, ∀ y ∈ A, dist (S_wt.Wctrl.r x.1.1) (S_wt.Wctrl.r y.1.1) ≤ C_band) →
          HasControlDiameter r_mid δ_circ A) ∧
        IsDeltaEtaOneConnected r_mid δ_circ δ_det ∧
        (∀ ρ : ControlRadius, (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
          IsDeltaEtaOneConnected r_mid (chainControlRadius ρ 2 (by omega)) ρ) ∧
        (∀ {J : Type} (p : J → M52), LocallyFinite (fun j => ({p j} : Set M52)) →
          IsDeltaEtaOneConnected (fun x : ((Set.range p)ᶜ : Set M52) => r_mid x.1) δ_circ δ_det ∧
          ∀ ρ : ControlRadius, (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
            IsDeltaEtaOneConnected (fun x : ((Set.range p)ᶜ : Set M52) => r_mid x.1)
              (chainControlRadius ρ 2 (by omega)) ρ)) := by
  obtain ⟨S_wt, hδ_le, ⟨M_ms⟩⟩ :=
    exists_unconditional_small_wallTrappedMorseSmaleData_5d hU D eU L₀ hL₀_proper δ_in
  have hMid :=
    exists_unconditional_middleLevel_doubleScale_and_collar_5d.{0} S_wt hδ_le δ_det hCband_pos
  refine ⟨S_wt, M_ms, ?_, ?_, ?_⟩
  · let H := (mkControlled5DHandleDecomp_of_wallTrappedMorseSmale S_wt M_ms).1
    obtain ⟨S_iso, _, _, _, _, _, _, _, _, ⟨U_sl, V_sl, perm, hsp, hdiag⟩⟩ :=
      controlled_handle_trading_to_spreadOneIso H
    exact ⟨S_iso, U_sl, V_sl, perm, hsp, hdiag⟩
  · obtain ⟨C₀⟩ := hMid.1
    let sp := splitCobordismMiddleCollar C₀
    exact ⟨sp.1, ⟨sp.2⟩⟩
  · obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := hMid.2
    exact ⟨φ, h1, h2, h3, h4, h5, fun p hp => h6 p hp⟩

/-- **Unified End-to-End 5D Product Theorem from `Regular23HandleCobordism5D` + `CInfFramedSphere`s +
`BKKPR20Step34GeomData` + `TwoScaleGenuineSmoothCInfDETStatement`**:
Chains Part 1 (`mkLocalC1TransversePairData_of_cinfSpheres`), `BKKPR20Step34GeomData.toBKKPR20Step34Input`,
`exists_geometric_transverse_isotopy_from_DET_statement`, and `product_of_regular23_and_openFix_geomTransverse_5d`
— requiring ZERO `LocalC1TransversePairData`, ZERO `DS/DT`, ZERO 16 pairing/chart fields, and ZERO
smooth structure on any collar-twisted 5-manifold `W'`! -/
theorem product_of_regular23_and_cinfSpheres_and_step34Geom_and_DET_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {W M₀ M_mid M₁ ι κ χ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [SecondCountableTopology M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (beltCInf : ι → CInfFramedSphere M_mid ∅)
    (attCInf : κ → CInfFramedSphere M_mid ∅)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltCInf i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (attCInf j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, (beltCInf i).core (θ_S i) = p i)
    (hp_T : ∀ i, (attCInf (perm i)).core (θ_T i) = p i)
    (hbelt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (beltCInf i) (θ_S i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)))))
    (hatt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (attCInf (perm i)) (θ_T i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)))))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (sphereLocalCoreMap4D (beltCInf i) (θ_S i))
      (sphereLocalCoreMap4D (attCInf (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)))
    (buildGeom : ∀ δ_det : ControlRadius,
      Σ (r : M_mid → HalfLine), BKKPR20Step34GeomData r δ_det ι κ χ)
    (hperm_eq : ∀ δ_det, (buildGeom δ_det).2.perm = perm)
    (hp_eq : ∀ δ_det, (buildGeom δ_det).2.p = p)
    (hS_eq : ∀ δ_det (i : ι),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core = Set.range (beltCInf i).core)
    (hT_eq : ∀ δ_det (j : κ),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core = Set.range (attCInf j).core) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (R.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  let T : LocalC1TransversePairData R :=
    mkLocalC1TransversePairData_of_cinfSpheres R beltCInf attCInf cS hcS_pos hcS_le
      cT hcT_pos hcT_le hloTube_eq hhiTube_eq perm p θ_S θ_T hp_S hp_T hbelt_bij hatt_bij hTrans
  obtain ⟨δ_det, U_fix, F, hU_open, hp_sub, hF_fix, hGeom⟩ :=
    exists_geometric_transverse_isotopy_from_DET_statement hDET ε
      (fun δ_det => ⟨(buildGeom δ_det).1, (buildGeom δ_det).2.toBKKPR20Step34Input⟩)
  have hp_sub' : Set.range T.p ⊆ U_fix := by
    have hEq : (buildGeom δ_det).2.toBKKPR20Step34Input.p = T.p := hp_eq δ_det
    rwa [← hEq]
  have hGeom' : ∀ i j,
      ((F.homeo 1) '' Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) ∩
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)) =
      if T.perm i = j then {T.p i} else ∅ := by
    intro i j
    have hLo : Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)) =
        Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core := by
      rw [hS_eq δ_det i]
      ext m; simp only [mem_range, hloTube_eq i, smul_zero]; rfl
    have hHi : Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩)) =
        Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core := by
      rw [hT_eq δ_det j]
      ext m; simp only [mem_range, hhiTube_eq j, smul_zero]; rfl
    rw [hLo, hHi]
    have h : ((F.homeo 1) '' Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core) ∩
        Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core =
        if (buildGeom δ_det).2.perm i = j then {(buildGeom δ_det).2.p i} else ∅ := hGeom i j
    rw [hperm_eq δ_det, hp_eq δ_det] at h
    exact h
  exact product_of_regular23_and_openFix_geomTransverse_5d R T U_fix hU_open hp_sub' F hF_fix hGeom'

/-- **Direct End-to-End 5D Product Theorem from `SmoothMorse23Cobordism5D` + `BKKPR20Step34GeomData` +
`TwoScaleGenuineSmoothCInfDETStatement`**:
Combines Part 2 (`SmoothMorse23Cobordism5D.toRegular23HandleCobordism5D`) with Part 1 and Steps 3–5! -/
theorem product_of_smoothMorse23_and_step34Geom_and_DET_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {W M₀ M_mid M₁ ι κ χ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [SecondCountableTopology M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (D : SmoothMorse23Cobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, (D.L2.beltCInf i).core (θ_S i) = p i)
    (hp_T : ∀ i, (D.L3.attCInf (perm i)).core (θ_T i) = p i)
    (hbelt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (D.L2.beltCInf i) (θ_S i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_S i), (0 : Euc 2)))))
    (hatt_bij : ∀ i, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p i) ∘ sphereLocalFramedMap4D (D.L3.attCInf (perm i)) (θ_T i))
        (euc2ProdToEuc4 (sphereLocalCoord4D (θ_T i), (0 : Euc 2)))))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (sphereLocalCoreMap4D (D.L2.beltCInf i) (θ_S i))
      (sphereLocalCoreMap4D (D.L3.attCInf (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)))
    (buildGeom : ∀ δ_det : ControlRadius,
      Σ (r : M_mid → HalfLine), BKKPR20Step34GeomData r δ_det ι κ χ)
    (hperm_eq : ∀ δ_det, (buildGeom δ_det).2.perm = perm)
    (hp_eq : ∀ δ_det, (buildGeom δ_det).2.p = p)
    (hS_eq : ∀ δ_det (i : ι),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core = Set.range (D.L2.beltCInf i).core)
    (hT_eq : ∀ δ_det (j : κ),
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core = Set.range (D.L3.attCInf j).core) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (D.L2.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) :=
  product_of_regular23_and_cinfSpheres_and_step34Geom_and_DET_5d hDET ε
    D.toRegular23HandleCobordism5D D.L2.beltCInf D.L3.attCInf D.cS D.hcS_pos D.hcS_le
    D.cT D.hcT_pos D.hcT_le (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    perm p θ_S θ_T hp_S hp_T hbelt_bij hatt_bij hTrans buildGeom hperm_eq hp_eq hS_eq hT_eq

end Part3UnifiedSteps1To5

/-! ## Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms` -/

section Part4NonVacuity

/-- **Non-Vacuity Witness 1 (Gnomonic-to-Stereographic Local Diffeomorphism in BOTH Hemispheres)**:
Verifies Part 1's `gnomonicToStereoN` / `gnomonicToStereoS` transition calculus explicitly at a
genuinely non-polar **southern-hemisphere** point `θ_south = (3/5, 0, -4/5)` (`θ₂ < 0`) AND a
genuinely non-polar **northern-hemisphere** point `θ_north = (0, 3/5, 4/5)` (`θ₂ ≥ 0`), proving
smoothness, exact basepoint values, local identity `sphereLocalParam4D ∘ gnomonicToStereo = H ∘ gnomonic`,
and bijective differentials at `0`! -/
theorem nonvacuity_gnomonicToStereo_both_hemispheres :
    let θ_south : SphereS2 := ⟨WithLp.toLp 2 ![(3 / 5 : ℝ), 0, -4 / 5], by
      rw [SphereS2, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      norm_num⟩
    let θ_north : SphereS2 := ⟨WithLp.toLp 2 ![(0 : ℝ), 3 / 5, 4 / 5], by
      rw [SphereS2, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      norm_num⟩
    ContDiffAt ℝ ∞ (gnomonicToStereoN θ_south) 0 ∧
    Function.Bijective (fderiv ℝ (gnomonicToStereoN θ_south) 0) ∧
    ContDiffAt ℝ ∞ (gnomonicToStereoS θ_north) 0 ∧
    Function.Bijective (fderiv ℝ (gnomonicToStereoS θ_north) 0) ∧
    gnomonicToStereoN θ_south 0 = sphereLocalCoord4D θ_south ∧
    gnomonicToStereoS θ_north 0 = sphereLocalCoord4D θ_north := by
  intro θ_south θ_north
  exact ⟨contDiffAt_gnomonicToStereoN_zero θ_south,
    bijective_fderiv_gnomonicToStereoN_zero θ_south,
    contDiffAt_gnomonicToStereoS_zero θ_north,
    bijective_fderiv_gnomonicToStereoS_zero θ_north,
    gnomonicToStereoN_zero θ_south,
    gnomonicToStereoS_zero θ_north⟩

/-- **Non-Vacuity Witness 2 (Cap-Aligned Smooth Morse 2-Handle & 3-Handle Homeomorphisms)**:
Instantiates `handleAddedRegion23HomeoModelH2Cap` and `handleAddedRegion32HomeoModelH3Cap` at
`ε = 1, r₀ = 1/2`, confirming exact boundary identifications `ModelA2`, `ModelBelt2`,
`ModelAttach3`, `ModelBelt3`! -/
theorem nonvacuity_cap_aligned_morse_handle_homeos :
    ∃ (e2 : handleAddedRegion 2 3 1 ≃ₜ ModelH2) (e3 : handleAddedRegion 3 2 1 ≃ₜ ModelH3),
      (∀ p, (e2 p).1 ∈ ModelA2 ↔ morseModel 2 3 p.1 = -1) ∧
      (∀ p, (e2 p).1 ∈ ModelBelt2 ↔ F_μ 2 3 1 p.1 = -1) ∧
      (∀ p, (e3 p).1 ∈ ModelAttach3 ↔ morseModel 3 2 p.1 = -1) ∧
      (∀ p, (e3 p).1 ∈ ModelBelt3 ↔ F_μ 3 2 1 p.1 = -1) :=
  ⟨handleAddedRegion23HomeoModelH2Cap one_pos (by norm_num : (0 : ℝ) < 1 / 2),
   handleAddedRegion32HomeoModelH3Cap one_pos (by norm_num : (0 : ℝ) < 1 / 2),
   handleAddedRegion23HomeoModelH2Cap_attach one_pos (by norm_num),
   handleAddedRegion23HomeoModelH2Cap_belt one_pos (by norm_num),
   handleAddedRegion32HomeoModelH3Cap_attach one_pos (by norm_num),
   handleAddedRegion32HomeoModelH3Cap_belt one_pos (by norm_num)⟩

/-- **Non-Vacuity Witness 3 (End-to-End Pillar 2A → Step 1–2 Controlled Folding, Double-Scale
`1`-Connectedness, & Split Middle Collar on `CappedCylinder (Set.univ : Set Euc4)`)**:
Executes `exists_wallTrapped_step12_folded_doubleScale_and_splitCollar_5d` on the concrete
contractible smooth 4-manifold `Euc4` for arbitrary control radii `(δ_in, δ_det)`! -/
theorem nonvacuity_wallTrapped_step12_euc4 (δ_in δ_det : ControlRadius) :
    let D : CappedProperEndData (Set.univ : Set Euc4) :=
      { r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
        R₀ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                mul_nonneg p.1.2.1 p.2.1.2.2.1,
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                (((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedBottom])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₀_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
        r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
        R₁ :=
          { toFun := fun p =>
              ⟨(p.2.1.1, ⟨1 - (p.1 : ℝ) * (1 - (p.2.1.2 : ℝ)),
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2],
                by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
            continuous_toFun :=
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.sub (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
            map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedTop])))
            map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
        hR₁_proper := by
          rw [isProperMap_iff_isCompact_preimage]
          refine ⟨by fun_prop, fun K hK => ?_⟩
          have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
            hK.image (continuous_fst.comp continuous_subtype_val)
          let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
            { toFun := fun w => w.1
              invFun := fun q => ⟨q, Or.inr trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk _ }
          have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
              ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
            have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
              ext w; constructor
              · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
              · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
            rw [hpre]
            exact (hK1.prod isCompact_univ).image eC.symm.continuous
          refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
            (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.sub (continuous_subtype_val.comp
                (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _ }
    ∃ (S_wt : WallTrappedSelfIndexedStructure isOpen_univ D (Homeomorph.Set.univ Euc4) (clampControlRadiusEighth δ_in))
      (_M_ms : WallTrappedMorseSmaleData S_wt),
      let M52 := {w : CappedInterior (Set.univ : Set Euc4) // S_wt.F_self w.1 = 5 / 2}
      ∃ (C_split : CobordismMiddleCollar (CappedCylinder (Set.univ : Set Euc4)) M52),
        Nonempty (UpperBottomCollar C_split) := by
  have : ContractibleSpace Euc4 :=
    { hequiv_unit' := ⟨{
        toFun := ContinuousMap.const Euc4 ()
        invFun := ContinuousMap.const Unit (0 : Euc4)
        left_inv := ⟨{
          toFun := fun p => (p.1 : ℝ) • p.2
          continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun _ => by simp
          map_one_left := fun _ => by simp }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩ }
  intro D
  let L₀ : (D.r₀.comp (cappedBottom (Set.univ : Set Euc4))).Homotopy (ContinuousMap.id Euc4) :=
    ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)
  have hL₀_prop : IsProperMap L₀ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨L₀.continuous, fun K hK => ?_⟩
    have hpre : L₀ ⁻¹' K = Set.univ ×ˢ K := by
      ext ⟨t, x⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]; rfl
    rw [hpre]; exact isCompact_univ.prod hK
  obtain ⟨S_wt, M_ms, _, hCol, _⟩ :=
    exists_wallTrapped_step12_folded_doubleScale_and_splitCollar_5d
      isOpen_univ D (Homeomorph.Set.univ Euc4) L₀ hL₀_prop δ_in δ_det one_pos
  exact ⟨S_wt, M_ms, hCol⟩

end Part4NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.mkLocalC1TransversePairData_of_cinfSpheres
#print axioms Poincare4DModern.Outer.SmoothMorse23Cobordism5D.toRegular23HandleCobordism5D
#print axioms Poincare4DModern.Outer.exists_wallTrapped_step12_folded_doubleScale_and_splitCollar_5d
#print axioms Poincare4DModern.Outer.product_of_regular23_and_cinfSpheres_and_step34Geom_and_DET_5d
#print axioms Poincare4DModern.Outer.product_of_smoothMorse23_and_step34Geom_and_DET_5d
#print axioms Poincare4DModern.Outer.nonvacuity_gnomonicToStereo_both_hemispheres
#print axioms Poincare4DModern.Outer.nonvacuity_cap_aligned_morse_handle_homeos
#print axioms Poincare4DModern.Outer.nonvacuity_wallTrapped_step12_euc4
