/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_05_MultiCrossingBPartnerPushCap4D

/-!
# Path Alpha `V3B` Unified A/B Outer-Collar Angular Routing & Radial Exit Slides (`SwM1Donor_06`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_06_OuterCollarAngleRouting4D`)

Ultra-compact (`≤ 16 KB`), zero-overlap bridge for `#432` (unified A-partner & B-partner `#235`
actual-torus finger-push architecture):
1. **`swM1Donor06_outerCollar_angleRoute_slide`**:
   Inside any generic parallel cap `G.C y`'s embedded outer collar (`G.r_col y < r₀ < 1`, distinct
   `r₀` separating multiple crossings on the same partner `y`!), slides `(G.C y).disc.core (r₀ • rot θ₀)`
   to `(G.C y).disc.core (r₀ • rot θ_tgt)` for ANY prescribed target angle `θ_tgt` (e.g.
   `θ_tgt ∈ [-5/4, -3/4]` for B-partner `#429`/`SwV3BGlue_06` OR `θ_tgt ∈ [-5/8, -1/4]` for
   A-partner `SwAlphaBody_08/09/10`), via a compactly-supported global `SmoothDiffeo4D M` whose
   support is 100% disjoint from `s2bZopen Qv S1 ∪ s2bZcore sep y ∪ (⋃ w ≠ y, range (G.C w).disc.core) ∪ Z_avoid`
   (hence ALL `swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv` for every branch `x`!).
2. **`swM1Donor06_outerCollar_radialExit_slide`**:
   Straight radial collar slide along `r ∈ [r₀, r₁] ⊂ (G.r_col y, 1)` at fixed angle `θ_tgt`,
   100% disjoint from all obstacles and third sheets.
3. **`swM1Donor06_outerCollar_route_to_torusEntryNhds`**:
   Composes angular routing + radial exit into ONE compactly-supported global `SmoothDiffeo4D M`
   delivering `(G.C y).disc.core (r₀ • rot θ₀)` into ANY prescribed open neighborhood `U_entry` of
   the exact Stage-1 torus attaching point `(s2bParBdry y).map (rot θ_tgt, 0)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Regular Polar-Arc & Radial-Exit 4D Charts -/

section PolarAndRadialCharts

/-- Explicit polar-arc chart on `Euc4` routing radius `r₀ + z 1` and angle `θ₀ + Δθ * z 0`. -/
def swM1Donor06PolarArc4D (r₀ θ₀ Δθ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((r₀ + z 1) • rotAngle2D (θ₀ + Δθ * z 0) torusBaseE0, (euc4ToEuc2Prod z).2)

/-- Explicit radial-exit affine chart on `Euc4` moving radially `r₀ → r₁` at fixed angle `θ`. -/
def swM1Donor06RadExit4D (r₀ r₁ θ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((r₀ + (r₁ - r₀) * z 0) • rotAngle2D θ torusBaseE0 + z 1 • rotAngle2D (θ + Real.pi / 2) torusBaseE0,
      (euc4ToEuc2Prod z).2)

private lemma swM1Donor06_rotBase_coords (φ : ℝ) :
    (rotAngle2D φ torusBaseE0) 0 = Real.cos φ ∧ (rotAngle2D φ torusBaseE0) 1 = Real.sin φ := by
  constructor <;> simp [rotAngle2D, torusBaseE0]

private lemma swM1Donor06_rotBase_norm (φ : ℝ) : ‖rotAngle2D φ torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]

private lemma swM1Donor06_rotBase_inj_of_abs_le_pi {a b : ℝ} (hab : |a - b| ≤ Real.pi)
    (hEq : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hc : Real.cos a = Real.cos b := by
    have h0 := congrArg (fun u : Euc 2 => u 0) hEq
    simpa only [(swM1Donor06_rotBase_coords a).1, (swM1Donor06_rotBase_coords b).1] using h0
  have hs : Real.sin a = Real.sin b := by
    have h1 := congrArg (fun u : Euc 2 => u 1) hEq
    simpa only [(swM1Donor06_rotBase_coords a).2, (swM1Donor06_rotBase_coords b).2] using h1
  have hcos1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rcases le_total b a with hba | hab'
  · have hmem : a - b ∈ Set.Icc 0 Real.pi := ⟨sub_nonneg.mpr hba, (abs_le.mp hab).2⟩
    have h0 := Real.strictAntiOn_cos.injOn hmem ⟨le_rfl, Real.pi_pos.le⟩ (hcos1.trans Real.cos_zero.symm)
    linarith
  · have hmem : b - a ∈ Set.Icc 0 Real.pi := ⟨sub_nonneg.mpr hab', by linarith [(abs_le.mp hab).1]⟩
    have hcos1' : Real.cos (b - a) = 1 := by rw [show b - a = -(a - b) by ring, Real.cos_neg, hcos1]
    have h0 := Real.strictAntiOn_cos.injOn hmem ⟨le_rfl, Real.pi_pos.le⟩ (hcos1'.trans Real.cos_zero.symm)
    linarith

/-- Regularity (`C^∞` + bijective derivative) of `swM1Donor06PolarArc4D` whenever `Δθ ≠ 0` and `0 < r₀ + z 1`. -/
theorem swM1Donor06_polarArcMap4D_regular (r₀ θ₀ Δθ : ℝ) :
    ContDiff ℝ ∞ (swM1Donor06PolarArc4D r₀ θ₀ Δθ) ∧
    ∀ z : Euc4, Δθ ≠ 0 → 0 < r₀ + z 1 →
      Function.Bijective (fderiv ℝ (swM1Donor06PolarArc4D r₀ θ₀ Δθ) z) := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hφ_cd : ContDiff ℝ ∞ (fun z : Euc4 => θ₀ + Δθ * z 0) :=
    contDiff_const.add (contDiff_const.mul (hp 0))
  have hEq_fun : swM1Donor06PolarArc4D r₀ θ₀ Δθ = fun z =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![(r₀ + z 1) * Real.cos (θ₀ + Δθ * z 0),
          (r₀ + z 1) * Real.sin (θ₀ + Δθ * z 0), z 2, z 3] := by
    funext z; ext i
    fin_cases i
    · change ((r₀ + z 1) • rotAngle2D (θ₀ + Δθ * z 0) torusBaseE0) 0 = _
      simp [(swM1Donor06_rotBase_coords _).1]
    · change ((r₀ + z 1) • rotAngle2D (θ₀ + Δθ * z 0) torusBaseE0) 1 = _
      simp [(swM1Donor06_rotBase_coords _).2]
    · rfl
    · rfl
  have hcd : ContDiff ℝ ∞ (swM1Donor06PolarArc4D r₀ θ₀ Δθ) := by
    rw [hEq_fun]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (contDiff_const.add (hp 1)).mul (Real.contDiff_cos.comp hφ_cd)
        · exact (contDiff_const.add (hp 1)).mul (Real.contDiff_sin.comp hφ_cd)
        · exact hp 2
        · exact hp 3)
  refine ⟨hcd, fun z hΔ hr => ?_⟩
  have hdiff := hcd.differentiable (by simp) z
  have hinj : Function.Injective (fderiv ℝ (swM1Donor06PolarArc4D r₀ θ₀ Δθ) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hrow (i : Fin 4) : fderiv ℝ (fun q : Euc4 => (swM1Donor06PolarArc4D r₀ θ₀ Δθ q) i) z v = 0 := by
      have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hdiff
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ swM1Donor06PolarArc4D r₀ θ₀ Δθ) z v = 0
      rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hproj (i : Fin 4) : HasFDerivAt (fun q : Euc4 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hφ_d : HasFDerivAt (fun q : Euc4 => θ₀ + Δθ * q 0) (Δθ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z :=
      ((hproj 0).const_mul Δθ).const_add θ₀
    have hcos_d : HasFDerivAt (fun q : Euc4 => Real.cos (θ₀ + Δθ * q 0))
        ((-Real.sin (θ₀ + Δθ * z 0)) • (Δθ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ₀ + Δθ * z 0)).comp_hasFDerivAt z hφ_d
    have hsin_d : HasFDerivAt (fun q : Euc4 => Real.sin (θ₀ + Δθ * q 0))
        ((Real.cos (θ₀ + Δθ * z 0)) • (Δθ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ₀ + Δθ * z 0)).comp_hasFDerivAt z hφ_d
    have hr_d : HasFDerivAt (fun q : Euc4 => r₀ + q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z :=
      (hproj 1).const_add r₀
    have h0_eq : (fun q : Euc4 => (swM1Donor06PolarArc4D r₀ θ₀ Δθ q) 0) =
        fun q => (r₀ + q 1) * Real.cos (θ₀ + Δθ * q 0) := funext fun q => by rw [hEq_fun]; rfl
    have h1_eq : (fun q : Euc4 => (swM1Donor06PolarArc4D r₀ θ₀ Δθ q) 1) =
        fun q => (r₀ + q 1) * Real.sin (θ₀ + Δθ * q 0) := funext fun q => by rw [hEq_fun]; rfl
    have h2_eq : (fun q : Euc4 => (swM1Donor06PolarArc4D r₀ θ₀ Δθ q) 2) = fun q => q 2 := funext fun _ => rfl
    have h3_eq : (fun q : Euc4 => (swM1Donor06PolarArc4D r₀ θ₀ Δθ q) 3) = fun q => q 3 := funext fun _ => rfl
    have hr0 := hrow 0; rw [h0_eq, (hr_d.fun_mul hcos_d).fderiv] at hr0
    have hr1 := hrow 1; rw [h1_eq, (hr_d.fun_mul hsin_d).fderiv] at hr1
    have hr2 := hrow 2; rw [h2_eq, (hproj 2).fderiv] at hr2
    have hr3 := hrow 3; rw [h3_eq, (hproj 3).fderiv] at hr3
    have hpa (k : Fin 4) : (EuclideanSpace.proj (𝕜 := ℝ) k : Euc4 →L[ℝ] ℝ) v = v k := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, hpa] at hr0 hr1 hr2 hr3
    have hcs := Real.cos_sq_add_sin_sq (θ₀ + Δθ * z 0)
    have hv1 : v 1 = 0 := by
      linear_combination Real.cos (θ₀ + Δθ * z 0) * hr0 + Real.sin (θ₀ + Δθ * z 0) * hr1 - v 1 * hcs
    have hv0 : v 0 = 0 := by
      have hprod : (r₀ + z 1) * Δθ * v 0 = 0 := by
        linear_combination -Real.sin (θ₀ + Δθ * z 0) * hr0 + Real.cos (θ₀ + Δθ * z 0) * hr1 -
          (r₀ + z 1) * Δθ * v 0 * hcs
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hr.ne' hΔ)
    ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hr2
    · exact hr3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Regularity (`C^∞` + bijective derivative) of `swM1Donor06RadExit4D` whenever `r₀ < r₁`. -/
theorem swM1Donor06_radExitMap4D_regular (r₀ r₁ θ : ℝ) :
    ContDiff ℝ ∞ (swM1Donor06RadExit4D r₀ r₁ θ) ∧
    ∀ z : Euc4, r₀ < r₁ → Function.Bijective (fderiv ℝ (swM1Donor06RadExit4D r₀ r₁ θ) z) := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hEq_fun : swM1Donor06RadExit4D r₀ r₁ θ = fun z =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![(r₀ + (r₁ - r₀) * z 0) * Real.cos θ - z 1 * Real.sin θ,
          (r₀ + (r₁ - r₀) * z 0) * Real.sin θ + z 1 * Real.cos θ, z 2, z 3] := by
    funext z; ext i
    fin_cases i
    · change ((r₀ + (r₁ - r₀) * z 0) • rotAngle2D θ torusBaseE0 + z 1 • rotAngle2D (θ + Real.pi / 2) torusBaseE0) 0 = _
      simp [(swM1Donor06_rotBase_coords _).1, Real.cos_add_pi_div_two]; ring
    · change ((r₀ + (r₁ - r₀) * z 0) • rotAngle2D θ torusBaseE0 + z 1 • rotAngle2D (θ + Real.pi / 2) torusBaseE0) 1 = _
      simp [(swM1Donor06_rotBase_coords _).2, Real.sin_add_pi_div_two]
    · rfl
    · rfl
  have hcd : ContDiff ℝ ∞ (swM1Donor06RadExit4D r₀ r₁ θ) := by
    rw [hEq_fun]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((contDiff_const.add (contDiff_const.mul (hp 0))).mul contDiff_const).sub ((hp 1).mul contDiff_const)
        · exact ((contDiff_const.add (contDiff_const.mul (hp 0))).mul contDiff_const).add ((hp 1).mul contDiff_const)
        · exact hp 2
        · exact hp 3)
  refine ⟨hcd, fun z hr => ?_⟩
  have hdiff := hcd.differentiable (by simp) z
  have hinj : Function.Injective (fderiv ℝ (swM1Donor06RadExit4D r₀ r₁ θ) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hrow (i : Fin 4) : fderiv ℝ (fun q : Euc4 => (swM1Donor06RadExit4D r₀ r₁ θ q) i) z v = 0 := by
      have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hdiff
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ swM1Donor06RadExit4D r₀ r₁ θ) z v = 0
      rw [hcomp, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hproj (i : Fin 4) : HasFDerivAt (fun q : Euc4 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hd0 : HasFDerivAt (fun q : Euc4 => (r₀ + (r₁ - r₀) * q 0) * Real.cos θ - q 1 * Real.sin θ)
        (((r₁ - r₀) * Real.cos θ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) -
          Real.sin θ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z := by
      have h1 := (((hproj 0).const_mul (r₁ - r₀)).const_add r₀).mul_const (Real.cos θ)
      have h2 := (hproj 1).mul_const (Real.sin θ)
      convert h1.fun_sub h2 using 1; ext w; simp [smul_eq_mul]; ring
    have hd1 : HasFDerivAt (fun q : Euc4 => (r₀ + (r₁ - r₀) * q 0) * Real.sin θ + q 1 * Real.cos θ)
        (((r₁ - r₀) * Real.sin θ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
          Real.cos θ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z := by
      have h1 := (((hproj 0).const_mul (r₁ - r₀)).const_add r₀).mul_const (Real.sin θ)
      have h2 := (hproj 1).mul_const (Real.cos θ)
      convert h1.fun_add h2 using 1; ext w; simp [smul_eq_mul]; ring
    have h0_eq : (fun q : Euc4 => (swM1Donor06RadExit4D r₀ r₁ θ q) 0) =
        fun q => (r₀ + (r₁ - r₀) * q 0) * Real.cos θ - q 1 * Real.sin θ := funext fun q => by rw [hEq_fun]; rfl
    have h1_eq : (fun q : Euc4 => (swM1Donor06RadExit4D r₀ r₁ θ q) 1) =
        fun q => (r₀ + (r₁ - r₀) * q 0) * Real.sin θ + q 1 * Real.cos θ := funext fun q => by rw [hEq_fun]; rfl
    have h2_eq : (fun q : Euc4 => (swM1Donor06RadExit4D r₀ r₁ θ q) 2) = fun q => q 2 := funext fun _ => rfl
    have h3_eq : (fun q : Euc4 => (swM1Donor06RadExit4D r₀ r₁ θ q) 3) = fun q => q 3 := funext fun _ => rfl
    have hr0 := hrow 0; rw [h0_eq, hd0.fderiv] at hr0
    have hr1 := hrow 1; rw [h1_eq, hd1.fderiv] at hr1
    have hr2 := hrow 2; rw [h2_eq, (hproj 2).fderiv] at hr2
    have hr3 := hrow 3; rw [h3_eq, (hproj 3).fderiv] at hr3
    have hpa (k : Fin 4) : (EuclideanSpace.proj (𝕜 := ℝ) k : Euc4 →L[ℝ] ℝ) v = v k := rfl
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hpa] at hr0 hr1 hr2 hr3
    have hcs := Real.cos_sq_add_sin_sq θ
    have hv1 : v 1 = 0 := by linear_combination -Real.sin θ * hr0 + Real.cos θ * hr1 - v 1 * hcs
    have hv0 : v 0 = 0 := by
      have hprod : (r₁ - r₀) * v 0 = 0 := by
        linear_combination Real.cos θ * hr0 + Real.sin θ * hr1 - (r₁ - r₀) * v 0 * hcs
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hr.ne')
    ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hr2
    · exact hr3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end PolarAndRadialCharts

/-! ## Section 2: Embedded Outer-Collar Angular Routing & Radial Exit Diffeomorphisms -/

section OuterCollarRouting

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma swM1Donor06_isClosed_fullCollarObs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    IsClosed (s2bZopen Qv S1 ∪ s2bZcore sep y ∪
      ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hZo : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZc : IsClosed (s2bZcore sep y) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 y.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hOther : IsClosed (⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y},
      Set.range (G.C w.1).disc.core) :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun w => (G.C w.1).disc.range_core_subset).isClosed_iUnion
      fun w => (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  exact (hZo.union hZc).union hOther

private lemma swM1Donor06_openCollarCore_clear_all
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2) (hlo : G.r_col y ≤ ‖u.1‖) (hhi : ‖u.1‖ < 1) :
    (G.C y).disc.core u ∉ (s2bZopen Qv S1 ∪ s2bZcore sep y ∪
      ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core) := by
  rintro ((hZo | hZc) | hO)
  · exact G.open_disj y u (mem_ball_zero_iff.mpr hhi) hZo
  · exact disjoint_left.mp (G.core_disj y) ⟨u, rfl⟩ hZc
  · rcases Set.mem_iUnion.mp hO with ⟨⟨w, hwy⟩, v, hv⟩
    have hlt := (G.hit_lt_rcol_pair w y hwy v u hv).2
    linarith

omit [SecondCountableTopology M] in
private lemma swM1Donor06_lift_collar_tube_slide
    {F : Euc4 → M} {U_dom : Set Euc4}
    (hU_open : IsOpen U_dom)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_dom)
    (hF_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_injK : Set.InjOn F {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
    (hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_dom)
    {Z_obs W_open : Set M} (hZ_cl : IsClosed Z_obs) (hW_open : IsOpen W_open)
    (hArc_ok : ∀ s ∈ Set.Icc (0 : ℝ) 1, F (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ Z_obs ∧
      F (WithLp.toLp 2 ![s, 0, 0, 0]) ∈ W_open) :
    ∃ (S : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact S ∧ S ⊆ W_open ∧ Disjoint S Z_obs ∧
      (∀ x : M, x ∉ S → Φ x = x) ∧ MapsTo Φ S S ∧
      Φ (F (WithLp.toLp 2 ![0, 0, 0, 0])) = F (WithLp.toLp 2 ![1, 0, 0, 0]) := by
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hK_eq : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext k; fin_cases k <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hK_cpt : IsCompact K_seg := by
    rw [hK_eq]
    exact isCompact_Icc.image <| (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k; exact continuous_id; all_goals exact continuous_const)
  let U_ok : Set Euc4 := U_dom ∩ F ⁻¹' (W_open ∩ Z_obsᶜ)
  have hUok_open : IsOpen U_ok :=
    hF_cd.continuousOn.isOpen_inter_preimage hU_open (hW_open.inter hZ_cl.isOpen_compl)
  have hK_ok : K_seg ⊆ U_ok := fun z hz => by
    refine ⟨hK_sub hz, ?_⟩
    rw [hK_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
    exact ⟨(hArc_ok s hs).2, (hArc_ok s hs).1⟩
  obtain ⟨ε, hε0, hε_sub, hε_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUok_open hK_cpt hK_ok
      (hF_cd.mono Set.inter_subset_left) (fun z hz => hF_bij z hz.1) hF_injK
  let δ : ℝ := ε / 4
  have hδ0 : 0 < δ := by positivity
  let U_box : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ) (1 + δ) ∧ |z 1| < δ ∧ |z 2| < δ ∧ |z 3| < δ}
  have hUbox_open : IsOpen U_box :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hUbox_sub : U_box ⊆ Metric.thickening ε K_seg := fun z hz => by
    let t_cl : ℝ := min 1 (max 0 (z 0))
    have ht_mem : t_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hd0 : |z 0 - t_cl| < δ := by
      rw [abs_lt]; constructor <;> dsimp only [t_cl]
      · rcases le_total (z 0) 0 with h | h
        · rw [max_eq_left h, min_eq_right zero_le_one]; linarith [hz.1.1]
        · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
          · rw [min_eq_left h1]; linarith
          · rw [min_eq_right h1]; linarith
      · rcases le_total (z 0) 0 with h | h
        · rw [max_eq_left h, min_eq_right zero_le_one]; linarith
        · rw [max_eq_right h]; rcases le_total 1 (z 0) with h1 | h1
          · rw [min_eq_left h1]; linarith [hz.1.2]
          · rw [min_eq_right h1]; linarith
    have hsq : ‖z - WithLp.toLp 2 ![t_cl, 0, 0, 0]‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs]
      change |z 0 - t_cl| ^ 2 + |z 1 - 0| ^ 2 + |z 2 - 0| ^ 2 + |z 3 - 0| ^ 2 < ε ^ 2
      simp only [sub_zero]
      have hδ_eq : δ = ε / 4 := rfl
      nlinarith [abs_nonneg (z 0 - t_cl), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3),
        hz.2.1, hz.2.2.1, hz.2.2.2, hε0, hδ_eq]
    exact Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![t_cl, 0, 0, 0], ⟨ht_mem, rfl, rfl, rfl⟩,
      by rw [dist_eq_norm]; nlinarith [norm_nonneg (z - WithLp.toLp 2 ![t_cl, 0, 0, 0])]⟩
  obtain ⟨Φ, hK_box_sub, hS_cpt, hFix, hMaps, hSlide⟩ :=
    swM1Donor05_dockTube_slide_diffeo hδ0 (half_pos hδ0) le_rfl hUbox_open
      ((hF_cd.mono Set.inter_subset_left).mono (hUbox_sub.trans hε_sub))
      (fun z hz => hF_bij z (hε_sub (hUbox_sub hz)).1)
      (hε_inj.mono hUbox_sub)
  refine ⟨_, Φ, hS_cpt, ?_, Set.disjoint_left.mpr ?_, hFix, hMaps, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hε_sub (hUbox_sub (hK_box_sub hz))).2.1
  · rintro _ ⟨z, hz, rfl⟩; exact (hε_sub (hUbox_sub (hK_box_sub hz))).2.2
  · have h0 := hSlide 0 0 0 (by simp; positivity) (by simp; positivity) (by simp; positivity)
    simpa only [add_zero, PiLp.zero_apply] using h0

/-- **Outer-Collar Polar-Arc Angular Routing Slide (`swM1Donor06_outerCollar_angleRoute_slide`)**:
Inside `G.C y`'s embedded outer collar (`G.r_col y < r₀ < 1`), slides `(G.C y).disc.core (r₀ • rot θ₀)`
to `(G.C y).disc.core (r₀ • rot θ_tgt)` for ANY prescribed target angle `θ_tgt`, clearing all obstacles
and third sheets (and keeping the support inside any open `W_open` containing the collar circle). -/
theorem swM1Donor06_outerCollar_angleRoute_slide
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {r₀ θ₀ θ_tgt : ℝ} (hr_lo : G.r_col y < r₀) (hr_hi : r₀ < 1)
    {Z_avoid W_open : Set M} (hZ_cl : IsClosed Z_avoid) (hW_open : IsOpen W_open)
    (hCirc_ok : ∀ φ : ℝ,
      let u : ClosedD2 := ⟨r₀ • rotAngle2D φ torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
          swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
      (G.C y).disc.core u ∉ Z_avoid ∧ (G.C y).disc.core u ∈ W_open) :
    let u₀ : ClosedD2 := ⟨r₀ • rotAngle2D θ₀ torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
        swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
    let u₁ : ClosedD2 := ⟨r₀ • rotAngle2D θ_tgt torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
        swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
    ∃ (S_arc : Set M) (Φ_arc : SmoothDiffeo4D M),
      IsCompact S_arc ∧ S_arc ⊆ W_open ∧
      Disjoint S_arc (Z_avoid ∪ s2bZopen Qv S1 ∪ s2bZcore sep y ∪
        ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core) ∧
      (∀ x : M, x ∉ S_arc → Φ_arc x = x) ∧ MapsTo Φ_arc S_arc S_arc ∧
      Φ_arc ((G.C y).disc.core u₀) = (G.C y).disc.core u₁ := by
  intro u₀ u₁
  let k_int : ℤ := ⌊(θ_tgt - θ₀ + Real.pi) / (2 * Real.pi)⌋
  let Δθ : ℝ := θ_tgt - θ₀ - (k_int : ℝ) * (2 * Real.pi)
  have hrot_end : rotAngle2D (θ₀ + Δθ) torusBaseE0 = rotAngle2D θ_tgt torusBaseE0 := by
    have hEq : θ₀ + Δθ = θ_tgt - (k_int : ℝ) * (2 * Real.pi) := by dsimp only [Δθ]; ring
    ext i; fin_cases i
    · simp [(swM1Donor06_rotBase_coords _).1, hEq, Real.cos_sub_int_mul_two_pi]
    · simp [(swM1Donor06_rotBase_coords _).2, hEq, Real.sin_sub_int_mul_two_pi]
  have hΔ_le : |Δθ| ≤ Real.pi := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlo : (k_int : ℝ) * (2 * Real.pi) ≤ θ_tgt - θ₀ + Real.pi :=
      (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hhi : θ_tgt - θ₀ + Real.pi < ((k_int : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    exact abs_le.mpr ⟨by dsimp only [Δθ]; linarith, by dsimp only [Δθ]; linarith⟩
  by_cases hΔ0 : Δθ = 0
  · refine ⟨∅, SmoothDiffeo4D.refl M, isCompact_empty, empty_subset _, Set.empty_disjoint _,
      fun _ _ => rfl, mapsTo_empty _ _, ?_⟩
    have hu_eq : u₀ = u₁ := Subtype.ext (by
      change r₀ • rotAngle2D θ₀ torusBaseE0 = r₀ • rotAngle2D θ_tgt torusBaseE0
      rw [← hrot_end, hΔ0, add_zero])
    rw [hu_eq]; rfl
  · obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C y).exists_open_bij_nhds
    let g := swM1Donor06PolarArc4D r₀ θ₀ Δθ
    obtain ⟨hg_cd, hg_bij⟩ := swM1Donor06_polarArcMap4D_regular r₀ θ₀ Δθ
    let U_dom : Set Euc4 := {z : Euc4 | 0 < r₀ + z 1} ∩ g ⁻¹' U_bij
    have hUdom_open : IsOpen U_dom :=
      (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)).inter
        (hUbij_open.preimage hg_cd.continuous)
    let F : Euc4 → M := (G.C y).disc.extMap ∘ g
    have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_dom :=
      ((G.C y).disc.contMDiff_extMap.comp hg_cd.contMDiff).contMDiffOn
    have hF_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
      have hc : ContDiffAt ℝ ∞ (chartAt Euc4 ((G.C y).disc.extMap (g z)) ∘ (G.C y).disc.extMap) (g z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (G.C y).disc.extMap (g z))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (g z)
            (G.C y).disc.contMDiff_extMap.contMDiffAt)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((G.C y).disc.extMap (g z)) ∘ (G.C y).disc.extMap) ∘ g) z)
      rw [fderiv_comp z (hc.differentiableAt (by simp)) (hg_cd.differentiable (by simp) z)]
      exact (hUbij (g z) hz.2).comp (hg_bij z hΔ0 hz.1)
    have hAxis_core : ∀ s : ℝ,
        let us : ClosedD2 := ⟨r₀ • rotAngle2D (θ₀ + Δθ * s) torusBaseE0, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
            swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
        g (WithLp.toLp 2 ![s, 0, 0, 0]) = handleToEuc4 (us, ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        F (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C y).disc.core us := fun s => by
      have hg_eq : g (WithLp.toLp 2 ![s, 0, 0, 0]) =
          handleToEuc4 (⟨r₀ • rotAngle2D (θ₀ + Δθ * s) torusBaseE0, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
              swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        dsimp only [g, swM1Donor06PolarArc4D, handleToEuc4]
        congr 1; apply Prod.ext
        · simp
        · ext i; fin_cases i <;> rfl
      refine ⟨hg_eq, ?_⟩
      change (G.C y).disc.extMap (g (WithLp.toLp 2 ![s, 0, 0, 0])) = _
      rw [hg_eq, (G.C y).disc.extMap_eq]; rfl
    have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_dom := by
      rintro z ⟨_, h1, h2, h3⟩
      have hz_eq : z = WithLp.toLp 2 ![z 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1, h2, h3]
      refine ⟨by change 0 < r₀ + z 1; rw [h1, add_zero]; linarith [(G.hr_col y).1], ?_⟩
      change g z ∈ U_bij; rw [hz_eq, (hAxis_core (z 0)).1]; exact hUbij_sub ⟨_, trivial, rfl⟩
    have hF_injK : Set.InjOn F {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
      rintro z₁ ⟨hs₁, h1a, h2a, h3a⟩ z₂ ⟨hs₂, h1b, h2b, h3b⟩ hEq
      have hz₁ : z₁ = WithLp.toLp 2 ![z₁ 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1a, h2a, h3a]
      have hz₂ : z₂ = WithLp.toLp 2 ![z₂ 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1b, h2b, h3b]
      rw [hz₁, hz₂, (hAxis_core (z₁ 0)).2, (hAxis_core (z₂ 0)).2] at hEq
      have hu_eq : r₀ • rotAngle2D (θ₀ + Δθ * z₁ 0) torusBaseE0 = r₀ • rotAngle2D (θ₀ + Δθ * z₂ 0) torusBaseE0 := by
        by_contra hne
        have hlt := (G.hit_lt_rcol_self y _ _ (fun h => hne (congrArg Subtype.val h)) hEq).1
        change ‖r₀ • rotAngle2D (θ₀ + Δθ * z₁ 0) torusBaseE0‖ < G.r_col y at hlt
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]), swM1Donor06_rotBase_norm, mul_one] at hlt
        linarith
      have hrot_eq := smul_right_injective (Euc 2) (by linarith [(G.hr_col y).1] : r₀ ≠ 0) hu_eq
      have hdiff_le : |(θ₀ + Δθ * z₁ 0) - (θ₀ + Δθ * z₂ 0)| ≤ Real.pi := by
        rw [show (θ₀ + Δθ * z₁ 0) - (θ₀ + Δθ * z₂ 0) = Δθ * (z₁ 0 - z₂ 0) by ring, abs_mul]
        have hs_le : |z₁ 0 - z₂ 0| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
        exact (mul_le_of_le_one_right (abs_nonneg _) hs_le).trans hΔ_le
      have hang := swM1Donor06_rotBase_inj_of_abs_le_pi hdiff_le hrot_eq
      have h0eq : z₁ 0 = z₂ 0 := mul_left_cancel₀ hΔ0 (by linarith)
      rw [hz₁, hz₂, h0eq]
    let Z_full := Z_avoid ∪ (s2bZopen Qv S1 ∪ s2bZcore sep y ∪
      ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core)
    obtain ⟨S_arc, Φ_arc, hS_cpt, hS_W, hS_Z, hFix, hMaps, hSlide⟩ :=
      swM1Donor06_lift_collar_tube_slide hUdom_open hF_cd hF_bij hF_injK hK_sub
        (hZ_cl.union (swM1Donor06_isClosed_fullCollarObs hFull G y)) hW_open
        (fun s _ => by
          rw [(hAxis_core s).2]
          refine ⟨fun h => ?_, (hCirc_ok (θ₀ + Δθ * s)).2⟩
          rcases h with hZa | hAll
          · exact (hCirc_ok (θ₀ + Δθ * s)).1 hZa
          · refine swM1Donor06_openCollarCore_clear_all G y _ ?_ ?_ hAll
            · change G.r_col y ≤ ‖r₀ • rotAngle2D (θ₀ + Δθ * s) torusBaseE0‖
              rw [norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]), swM1Donor06_rotBase_norm, mul_one]
              exact hr_lo.le
            · change ‖r₀ • rotAngle2D (θ₀ + Δθ * s) torusBaseE0‖ < 1
              rw [norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]), swM1Donor06_rotBase_norm, mul_one]
              exact hr_hi)
    refine ⟨S_arc, Φ_arc, hS_cpt, hS_W, hS_Z.mono_right fun m hm => by
      rcases hm with ((hZa | hZo) | hZc) | hO
      · exact Or.inl hZa
      · exact Or.inr (Or.inl (Or.inl hZo))
      · exact Or.inr (Or.inl (Or.inr hZc))
      · exact Or.inr (Or.inr hO), hFix, hMaps, ?_⟩
    have h0_eq : F (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C y).disc.core u₀ := by
      rw [(hAxis_core 0).2]; congr 1; exact Subtype.ext (by simp [u₀])
    have h1_eq : F (WithLp.toLp 2 ![1, 0, 0, 0]) = (G.C y).disc.core u₁ := by
      rw [(hAxis_core 1).2]; congr 1; exact Subtype.ext (by simp [u₁, hrot_end])
    rw [← h0_eq, hSlide, h1_eq]

/-- **Outer-Collar Radial Exit Slide (`swM1Donor06_outerCollar_radialExit_slide`)**:
Inside `G.C y`'s embedded outer collar (`G.r_col y < r₀ < r₁ < 1`), slides `(G.C y).disc.core (r₀ • rot θ_tgt)`
radially to `(G.C y).disc.core (r₁ • rot θ_tgt)`, clearing all obstacles and third sheets. -/
theorem swM1Donor06_outerCollar_radialExit_slide
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {r₀ r₁ θ_tgt : ℝ} (hr_lo : G.r_col y < r₀) (hr01 : r₀ < r₁) (hr_hi : r₁ < 1)
    {Z_avoid W_open : Set M} (hZ_cl : IsClosed Z_avoid) (hW_open : IsOpen W_open)
    (hSeg_ok : ∀ (r' : ℝ) (hr' : r' ∈ Set.Icc r₀ r₁),
      let ur : ClosedD2 := ⟨r' • rotAngle2D θ_tgt torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1, hr'.1]),
          swM1Donor06_rotBase_norm, mul_one]; linarith [hr'.2]⟩
      (G.C y).disc.core ur ∉ Z_avoid ∧ (G.C y).disc.core ur ∈ W_open) :
    let u₀ : ClosedD2 := ⟨r₀ • rotAngle2D θ_tgt torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
        swM1Donor06_rotBase_norm, mul_one]; linarith⟩
    let u₁ : ClosedD2 := ⟨r₁ • rotAngle2D θ_tgt torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
        swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
    ∃ (S_rad : Set M) (Φ_rad : SmoothDiffeo4D M),
      IsCompact S_rad ∧ S_rad ⊆ W_open ∧
      Disjoint S_rad (Z_avoid ∪ s2bZopen Qv S1 ∪ s2bZcore sep y ∪
        ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core) ∧
      (∀ x : M, x ∉ S_rad → Φ_rad x = x) ∧ MapsTo Φ_rad S_rad S_rad ∧
      Φ_rad ((G.C y).disc.core u₀) = (G.C y).disc.core u₁ := by
  intro u₀ u₁
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C y).exists_open_bij_nhds
  let g := swM1Donor06RadExit4D r₀ r₁ θ_tgt
  obtain ⟨hg_cd, hg_bij⟩ := swM1Donor06_radExitMap4D_regular r₀ r₁ θ_tgt
  let U_dom : Set Euc4 := g ⁻¹' U_bij
  have hUdom_open : IsOpen U_dom := hUbij_open.preimage hg_cd.continuous
  let F : Euc4 → M := (G.C y).disc.extMap ∘ g
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_dom :=
    ((G.C y).disc.contMDiff_extMap.comp hg_cd.contMDiff).contMDiffOn
  have hF_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    have hc : ContDiffAt ℝ ∞ (chartAt Euc4 ((G.C y).disc.extMap (g z)) ∘ (G.C y).disc.extMap) (g z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (G.C y).disc.extMap (g z))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (g z)
          (G.C y).disc.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((G.C y).disc.extMap (g z)) ∘ (G.C y).disc.extMap) ∘ g) z)
    rw [fderiv_comp z (hc.differentiableAt (by simp)) (hg_cd.differentiable (by simp) z)]
    exact (hUbij (g z) hz).comp (hg_bij z hr01)
  have hAxis_core : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      let rs := r₀ + (r₁ - r₀) * s
      let us : ClosedD2 := ⟨rs • rotAngle2D θ_tgt torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (by dsimp only [rs]; nlinarith [(G.hr_col y).1, hs.1, hs.2]),
          swM1Donor06_rotBase_norm, mul_one]; dsimp only [rs]; nlinarith [hs.1, hs.2]⟩
      g (WithLp.toLp 2 ![s, 0, 0, 0]) = handleToEuc4 (us, ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      F (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C y).disc.core us := fun s hs => by
    have hg_eq : g (WithLp.toLp 2 ![s, 0, 0, 0]) =
        handleToEuc4 (⟨(r₀ + (r₁ - r₀) * s) • rotAngle2D θ_tgt torusBaseE0, by
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs.1, hs.2]),
            swM1Donor06_rotBase_norm, mul_one]; nlinarith [hs.1, hs.2]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩) := by
      dsimp only [g, swM1Donor06RadExit4D, handleToEuc4]
      congr 1; apply Prod.ext
      · simp
      · ext i; fin_cases i <;> rfl
    refine ⟨hg_eq, ?_⟩
    change (G.C y).disc.extMap (g (WithLp.toLp 2 ![s, 0, 0, 0])) = _
    rw [hg_eq, (G.C y).disc.extMap_eq]; rfl
  have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_dom := by
    rintro z ⟨hs, h1, h2, h3⟩
    have hz_eq : z = WithLp.toLp 2 ![z 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1, h2, h3]
    change g z ∈ U_bij; rw [hz_eq, (hAxis_core (z 0) hs).1]; exact hUbij_sub ⟨_, trivial, rfl⟩
  have hF_injK : Set.InjOn F {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
    rintro z₁ ⟨hs₁, h1a, h2a, h3a⟩ z₂ ⟨hs₂, h1b, h2b, h3b⟩ hEq
    have hz₁ : z₁ = WithLp.toLp 2 ![z₁ 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1a, h2a, h3a]
    have hz₂ : z₂ = WithLp.toLp 2 ![z₂ 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [h1b, h2b, h3b]
    rw [hz₁, hz₂, (hAxis_core (z₁ 0) hs₁).2, (hAxis_core (z₂ 0) hs₂).2] at hEq
    have hu_eq : (r₀ + (r₁ - r₀) * z₁ 0) • rotAngle2D θ_tgt torusBaseE0 =
        (r₀ + (r₁ - r₀) * z₂ 0) • rotAngle2D θ_tgt torusBaseE0 := by
      by_contra hne
      have hlt := (G.hit_lt_rcol_self y _ _ (fun h => hne (congrArg Subtype.val h)) hEq).1
      change ‖(r₀ + (r₁ - r₀) * z₁ 0) • rotAngle2D θ_tgt torusBaseE0‖ < G.r_col y at hlt
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs₁.1, hs₁.2]),
        swM1Donor06_rotBase_norm, mul_one] at hlt
      nlinarith [hs₁.1]
    have hn := congrArg norm hu_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs₁.1, hs₁.2]),
      Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs₂.1, hs₂.2]),
      swM1Donor06_rotBase_norm, mul_one, mul_one] at hn
    have h0eq : z₁ 0 = z₂ 0 := by nlinarith
    rw [hz₁, hz₂, h0eq]
  obtain ⟨S_rad, Φ_rad, hS_cpt, hS_W, hS_Z, hFix, hMaps, hSlide⟩ :=
    swM1Donor06_lift_collar_tube_slide hUdom_open hF_cd hF_bij hF_injK hK_sub
      (hZ_cl.union (swM1Donor06_isClosed_fullCollarObs hFull G y)) hW_open
      (fun s hs => by
        rw [(hAxis_core s hs).2]
        have hrs_mem : r₀ + (r₁ - r₀) * s ∈ Set.Icc r₀ r₁ := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        refine ⟨fun h => ?_, (hSeg_ok _ hrs_mem).2⟩
        rcases h with hZa | hAll
        · exact (hSeg_ok _ hrs_mem).1 hZa
        · refine swM1Donor06_openCollarCore_clear_all G y _ ?_ ?_ hAll
          · change G.r_col y ≤ ‖(r₀ + (r₁ - r₀) * s) • rotAngle2D θ_tgt torusBaseE0‖
            rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs.1]), swM1Donor06_rotBase_norm, mul_one]
            nlinarith [hs.1]
          · change ‖(r₀ + (r₁ - r₀) * s) • rotAngle2D θ_tgt torusBaseE0‖ < 1
            rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(G.hr_col y).1, hs.1]), swM1Donor06_rotBase_norm, mul_one]
            nlinarith [hs.2])
  refine ⟨S_rad, Φ_rad, hS_cpt, hS_W, hS_Z.mono_right fun m hm => by
    rcases hm with ((hZa | hZo) | hZc) | hO
    · exact Or.inl hZa
    · exact Or.inr (Or.inl (Or.inl hZo))
    · exact Or.inr (Or.inl (Or.inr hZc))
    · exact Or.inr (Or.inr hO), hFix, hMaps, ?_⟩
  have h0_eq : F (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C y).disc.core u₀ := by
    rw [(hAxis_core 0 ⟨le_rfl, zero_le_one⟩).2]; congr 1; exact Subtype.ext (by simp [u₀])
  have h1_eq : F (WithLp.toLp 2 ![1, 0, 0, 0]) = (G.C y).disc.core u₁ := by
    rw [(hAxis_core 1 ⟨zero_le_one, le_rfl⟩).2]; congr 1; exact Subtype.ext (by simp [u₁])
  rw [← h0_eq, hSlide, h1_eq]

/-- **Combined Outer-Collar Route to Any Prescribed Torus-Entry Neighborhood (`swM1Donor06_outerCollar_route_to_torusEntryNhds`)**:
Composes `swM1Donor06_outerCollar_angleRoute_slide` + `swM1Donor06_outerCollar_radialExit_slide` into
ONE compactly-supported global `SmoothDiffeo4D M` sliding `(G.C y).disc.core (r₀ • rot θ₀)` directly
into ANY open neighborhood `U_entry` of `(s2bParBdry y).map (rot θ_tgt, 0)` (exact `#429`/`SwV3BGlue_06`
B-partner or `SwAlphaBody_08/09` A-partner entry!), clearing ALL `s2bZopen ∪ s2bZcore y ∪ ⋃ w ≠ y, G.C w.core ∪ Z_avoid`
(hence ALL `swBBPush06ParBranchP1Obs sep x ∪ v6StepDKbB Qv` for every branch `x`!). -/
theorem swM1Donor06_outerCollar_route_to_torusEntryNhds
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {r₀ θ₀ θ_tgt : ℝ} (hr_lo : G.r_col y < r₀) (hr_hi : r₀ < 1)
    {U_entry Z_avoid W_open : Set M}
    (hU_open : IsOpen U_entry)
    (hEntry_mem : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map
      ⟨(⟨rotAngle2D θ_tgt torusBaseE0, by rw [mem_closedBall_zero_iff, swM1Donor06_rotBase_norm]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D θ_tgt torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, swM1Donor06_rotBase_norm]⟩ ∈ U_entry)
    (hZ_cl : IsClosed Z_avoid) (hW_open : IsOpen W_open)
    (hCirc_ok : ∀ φ : ℝ,
      let u : ClosedD2 := ⟨r₀ • rotAngle2D φ torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
          swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
      (G.C y).disc.core u ∉ Z_avoid ∧ (G.C y).disc.core u ∈ W_open)
    (hRay_ok : ∀ (r' : ℝ) (hr' : r' ∈ Set.Ico r₀ 1),
      let ur : ClosedD2 := ⟨r' • rotAngle2D θ_tgt torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1, hr'.1]),
          swM1Donor06_rotBase_norm, mul_one]; exact hr'.2.le⟩
      (G.C y).disc.core ur ∉ Z_avoid ∧ (G.C y).disc.core ur ∈ W_open) :
    let u₀ : ClosedD2 := ⟨r₀ • rotAngle2D θ₀ torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
        swM1Donor06_rotBase_norm, mul_one]; exact hr_hi.le⟩
    ∃ (r₁ : ℝ) (hr01 : r₀ < r₁) (hr1 : r₁ < 1) (S_route : Set M) (Φ_route : SmoothDiffeo4D M),
      let u₁ : ClosedD2 := ⟨r₁ • rotAngle2D θ_tgt torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
          swM1Donor06_rotBase_norm, mul_one]; exact hr1.le⟩
      IsCompact S_route ∧ S_route ⊆ W_open ∧
      Disjoint S_route (Z_avoid ∪ s2bZopen Qv S1 ∪ s2bZcore sep y ∪
        ⋃ w : {w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // w ≠ y}, Set.range (G.C w.1).disc.core) ∧
      (∀ x : M, x ∉ S_route → Φ_route x = x) ∧ MapsTo Φ_route S_route S_route ∧
      (G.C y).disc.core u₁ ∈ U_entry ∧
      Φ_route ((G.C y).disc.core u₀) = (G.C y).disc.core u₁ := by
  intro u₀
  let u_bdy : ClosedD2 := ⟨rotAngle2D θ_tgt torusBaseE0, by
    rw [mem_closedBall_zero_iff, swM1Donor06_rotBase_norm]⟩
  have hbdy_mem : (G.C y).disc.core u_bdy ∈ U_entry := by
    let pa : attachingRegion := ⟨(u_bdy, ⟨0, mem_closedBall_self zero_le_one⟩),
      by change rotAngle2D θ_tgt torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, swM1Donor06_rotBase_norm]⟩
    change (G.C y).disc.framing pa.1 ∈ U_entry
    rw [(G.C y).disc.agrees_boundary pa]; exact hEntry_mem
  have hcont : Continuous (fun s : ℝ => (G.C y).disc.extMap (euc2ProdToEuc4 (s • rotAngle2D θ_tgt torusBaseE0, 0))) :=
    (G.C y).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
  have h1_mem : (G.C y).disc.extMap (euc2ProdToEuc4 ((1 : ℝ) • rotAngle2D θ_tgt torusBaseE0, 0)) ∈ U_entry := by
    rw [one_smul]
    change (G.C y).disc.extMap (handleToEuc4 (u_bdy, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ U_entry
    rw [(G.C y).disc.extMap_eq]; exact hbdy_mem
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp (hU_open.preimage hcont) 1 h1_mem
  let r₁ : ℝ := max ((r₀ + 1) / 2) (1 - δ / 2)
  have hr01 : r₀ < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr1 : r₁ < 1 := max_lt (by linarith) (by linarith)
  let u₁ : ClosedD2 := ⟨r₁ • rotAngle2D θ_tgt torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [(G.hr_col y).1]),
      swM1Donor06_rotBase_norm, mul_one]; exact hr1.le⟩
  have hr1_in : (G.C y).disc.core u₁ ∈ U_entry := by
    have hd : dist r₁ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right ((r₀ + 1) / 2) (1 - δ / 2)]
    have hm := hδ hd
    change (G.C y).disc.extMap (handleToEuc4 (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ U_entry at hm
    rwa [(G.C y).disc.extMap_eq] at hm
  obtain ⟨S_arc, Φ_arc, hSa_cpt, hSa_W, hSa_Z, hSa_fix, hSa_maps, hSa_slide⟩ :=
    swM1Donor06_outerCollar_angleRoute_slide hFull G y hr_lo hr_hi hZ_cl hW_open hCirc_ok
  obtain ⟨S_rad, Φ_rad, hSr_cpt, hSr_W, hSr_Z, hSr_fix, hSr_maps, hSr_slide⟩ :=
    swM1Donor06_outerCollar_radialExit_slide hFull G y hr_lo hr01 hr1 hZ_cl hW_open
      (fun r' hr' => hRay_ok r' ⟨hr'.1, hr'.2.trans_lt hr1⟩)
  refine ⟨r₁, hr01, hr1, S_arc ∪ S_rad, Φ_arc.trans Φ_rad, hSa_cpt.union hSr_cpt,
    union_subset hSa_W hSr_W, Disjoint.union_left hSa_Z hSr_Z, ?_, ?_, hr1_in, ?_⟩
  · intro z hz
    change Φ_rad (Φ_arc z) = z
    rw [hSa_fix z (fun h => hz (Or.inl h)), hSr_fix z (fun h => hz (Or.inr h))]
  · intro z hz
    change Φ_rad (Φ_arc z) ∈ S_arc ∪ S_rad
    by_cases h1 : z ∈ S_arc
    · have h2 := hSa_maps h1
      by_cases h3 : Φ_arc z ∈ S_rad
      · exact Or.inr (hSr_maps h3)
      · rw [hSr_fix _ h3]; exact Or.inl h2
    · rw [hSa_fix z h1]
      exact Or.inr (hSr_maps (hz.resolve_left h1))
  · change Φ_rad (Φ_arc ((G.C y).disc.core u₀)) = _
    rw [hSa_slide, hSr_slide]

end OuterCollarRouting

#print axioms swM1Donor06_polarArcMap4D_regular
#print axioms swM1Donor06_radExitMap4D_regular
#print axioms swM1Donor06_outerCollar_angleRoute_slide
#print axioms swM1Donor06_outerCollar_radialExit_slide
#print axioms swM1Donor06_outerCollar_route_to_torusEntryNhds

end Poincare4DModern.Core
