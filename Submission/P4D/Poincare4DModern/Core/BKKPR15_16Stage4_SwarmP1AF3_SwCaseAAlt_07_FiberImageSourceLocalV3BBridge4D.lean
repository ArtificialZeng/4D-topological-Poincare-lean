/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02P_MultiSheetSourcePush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_05_FiberImageRealWallAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwCaseAAlt_07`: Weakened Fiber-Image (`∀ v, ∃ n : ClosedD2`) Source-Local & Convex `V3B` StagePaths Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_07_FiberImageSourceLocalV3BBridge4D`)

Absorbs the `GPT-V3B-38` (`#300`) fiber-image relaxation directly into production `Poincare4DModern.Core`
with 100% self-hit-safe source-local patching (`CdxAstraV3B_02P`) and zero-`hExit` convex room exits
(`Sub24Seal_03`):

1. **`swCaseAAlt07_contractive_normal_mem_closedD2`**:
   Any signed/scaled normal parameter `(s₀ * (ε * v 0), s₁ * (ε * v 1))` (`|s₀|, |s₁| ≤ 1`,
   `0 ≤ ε ≤ 1`) remains in `ClosedD2` — directly plugging `SwBBPush_03`'s `n = (sgn · ε v₀, ε v₁)`
   reframings into the theorems below with zero extra parameter alignment!
2. **`swCaseAAlt07_sourceLocal_fiberImage_patches`**:
   Upgrades `CdxSolUltra_01.cdxSolUltra_source_real_wall_patches_of_compatible_diffeos` to:
   - weakened fiber-image matching (`∀ v : ClosedD2, ∃ n : ClosedD2, ...`, no `n = v` needed!),
   - arbitrary outer preservation radius `R_fix` (no `ball 0 (1/2)` bottleneck; preserves
     `{R_fix ≤ ‖u‖}` and `{3/4 ≤ ‖u‖ < 1}` whenever `R_fix ≤ 3/4`),
   - 100% self-hit-safe source-local patching via `CdxAstraV3B_02P.cdxAstraV3B_simultaneous_source_patches`!
3. **`swCaseAAlt07_stagePaths_of_convex_fiberImage_patches`**:
   Discharges ALL 4 fields of compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st (v6StepDKbB Qv)`
   from weakened fiber-image matching + convex wall footprint (`hConvex`) — ZERO `hExit`, ZERO `hLocal`,
   and ZERO `n = v` alignment!
4. **`swCaseAAlt07_stagePaths_of_local_fiberImage_walls`**:
   Direct `CdxAstraV3B_01H1` counterpart for arbitrary wall footprints `W i` with connected local
   complement `ball (c i) (D i) \ W i` and weakened fiber-image matching (`∀ v, ∃ n : ClosedD2, ...`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section NormalDiskContraction

/-- Any axis-scaled/reflected normal vector `(s₀ * (ε * v 0), s₁ * (ε * v 1))` (`|s₀|, |s₁| ≤ 1`,
`0 ≤ ε ≤ 1`) remains in `ClosedD2`, directly matching `SwBBPush_03`'s `n = (sgn · ε v₀, ε v₁)`. -/
theorem swCaseAAlt07_contractive_normal_mem_closedD2
    (v : ClosedD2) {s₀ s₁ ε : ℝ}
    (hs₀ : |s₀| ≤ 1) (hs₁ : |s₁| ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ n : ClosedD2, n.1 0 = s₀ * (ε * v.1 0) ∧ n.1 1 = s₁ * (ε * v.1 1) := by
  let w : Euc 2 := WithLp.toLp 2 ![s₀ * (ε * v.1 0), s₁ * (ε * v.1 1)]
  have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hs0_sq : s₀ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s₀]
  have hs1_sq : s₁ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s₁]
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have hv_sq : v.1 0 ^ 2 + v.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (ε * v.1 0), sq_nonneg (ε * v.1 1), sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have hw_le : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
  exact ⟨⟨w, mem_closedBall_zero_iff.mpr hw_le⟩, rfl, rfl⟩

end NormalDiskContraction

section SourceLocalFiberImage

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **3-Radii Self-Hit-Safe Source-Local Fiber-Image Real-Wall Patch Assembly**:
Upgrades `CdxSolUltra_01` in THREE ways simultaneously:
1. Separates THREE strict radii `0 < r_p i < a i < d i` (eliminating `CdxSolUltra_01`'s `r_p = a`
   continuity trap so `Φ i` transitions smoothly on `r_p i < ‖u - c i‖ ≤ a i` and equals `id` on
   `a i < ‖u - c i‖ < d i`),
2. Absorbs `GPT-V3B-38`'s weakened fiber-image matching (`∀ v : ClosedD2, ∃ n : ClosedD2, ...`,
   no `n = v` alignment required!),
3. Generalizes `ball 0 (1/2)` to ANY outer preservation radius `R_fix` (preserving `{R_fix ≤ ‖u‖}`
   and `{3/4 ≤ ‖u‖ < 1}` whenever `R_fix ≤ 3/4`)!
Uses compiled `CdxAstraV3B_02P.cdxAstraV3B_simultaneous_source_patches` (annulus-only, 100% self-hit safe). -/
theorem swCaseAAlt07_sourceLocal_fiberImage_patches
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc 2) (r_p a d : Fin m → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrpa : ∀ i, r_p i < a i) (had : ∀ i, a i < d i)
    (hInt : ∀ i, closedBall (c i) (d i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j)))
    {R_fix : ℝ} (hInRad : ∀ i, ball (c i) (d i) ⊆ ball (0 : Euc 2) R_fix)
    (Φ : Fin m → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K_obs ∪ range b.map))
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i u, u ∈ closedBall (c i) (r_p i) → 0 < ru_of i u)
    (hru_le : ∀ i u, u ∈ closedBall (c i) (r_p i) → ru_of i u ≤ 3 / 2)
    (hw_le : ∀ i u, u ∈ closedBall (c i) (r_p i) → |w_of i u| ≤ 2)
    (hFiberImage : ∀ i u, u ∈ closedBall (c i) (r_p i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1]))
    (hTransition : ∀ i u, u ∈ ball (c i) (d i) →
      u ∉ closedBall (c i) (r_p i) → ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hOutside : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ ball (c i) (d i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    ∃ C' : SmoothCap4D b,
      (∀ i u, u ∈ closedBall (c i) (r_p i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1])) ∧
      (∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c i) (r_p i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : StandardHandle, R_fix ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      (∀ u, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
      (∀ u, R_fix ≤ ‖u‖ → ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  have ha : ∀ i, 0 < a i := fun i => lt_trans (hrp i) (hrpa i)
  obtain ⟨D, hIn, hOut⟩ :=
    cdxAstraV3B_simultaneous_source_patches C c a d ha had hInt hSep Φ hAnn hAvoid
  have hSmall (i : Fin m) : closedBall (c i) (r_p i) ⊆ ball (c i) (d i) :=
    closedBall_subset_ball (lt_trans (hrpa i) (had i))
  have hPatch : ∀ i u, u ∈ closedBall (c i) (r_p i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      D.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1]) := by
    intro i u hu v
    rw [hIn i _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hSmall i hu)]
    exact hFiberImage i u hu v
  have hClear : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ closedBall (c i) (r_p i)) →
      ∀ v : ClosedD2, D.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
    intro u hu huu v
    by_cases hin : ∃ i, u ∈ ball (c i) (d i)
    · obtain ⟨i, hi⟩ := hin
      rw [hIn i _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hi)]
      exact hTransition i u hi (huu i) v
    · have hout : ∀ i, u ∉ ball (c i) (d i) := fun i hi => hin ⟨i, hi⟩
      rw [hOut _ (by simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hout)]
      exact hOutside u hu hout v
  have hfixRad : ∀ u, R_fix ≤ ‖u‖ → ∀ i, u ∉ ball (c i) (d i) := fun u hu i hi =>
    (not_lt_of_ge hu) (mem_ball_zero_iff.mp (hInRad i hi))
  refine ⟨D, hPatch, hClear, ?_, ?_, ?_⟩
  · intro p hp
    rw [← D.disc.extMap_eq, ← C.disc.extMap_eq]
    apply hOut
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hfixRad (p.1 : Euc 2) hp
  · intro u hu v
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    by_cases hin : ∃ i, u ∈ closedBall (c i) (r_p i)
    · obtain ⟨i, hi⟩ := hin
      obtain ⟨nv, hnv⟩ := hPatch i u hi v
      obtain ⟨n0, hn0⟩ := hPatch i u hi z0
      change D.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        D.disc.extMap (euc2ProdToEuc4 (u, z0.1)) ∈ v6StepDKbB Qv
      rw [hnv, hn0,
        swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i) (he_of i) (hru_pos i u hi) (hru_le i u hi) (hw_le i u hi) nv,
        swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i) (he_of i) (hru_pos i u hi) (hru_le i u hi) (hw_le i u hi) n0]
    · have hout : ∀ i, u ∉ closedBall (c i) (r_p i) := fun i hi => hin ⟨i, hi⟩
      exact ⟨fun h => False.elim (hClear u hu hout v h),
        fun h => False.elim (hClear u hu hout z0 h)⟩
  · intro u hlo hhi v
    exact hClear u hhi (fun i hi => hfixRad u hlo i (hSmall i hi)) v

end SourceLocalFiberImage

section FiberImageStagePaths

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Direct `CdxAstraV3B_01H1` StagePaths Closer Under Weakened Fiber-Image Matching (`GPT-V3B-38`)**:
Only requires `∀ v : ClosedD2, ∃ n : ClosedD2, st.baseMap (u, v) = swCaseAAltRealWallChart ... n`
(no `n = v` alignment!). -/
theorem swCaseAAlt07_stagePaths_of_local_fiberImage_walls
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    {m : ℕ} (c : Fin m → Euc 2) (d D : Fin m → ℝ) (W : Fin m → Set (Euc 2))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hWall : ∀ i, W i ⊆ closedBall (c i) (d i))
    (hInner : ∀ i, ∀ u ∈ W i, ‖u‖ < (3 / 4 : ℝ))
    (hLocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
      JoinedIn (ball (c i) (D i) \ W i) x y)
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hBounds : ∀ i u, u ∈ closedBall (c i) (d i) →
      0 < ru_of i u ∧ ru_of i u ≤ 3 / 2 ∧ |w_of i u| ≤ 2)
    (hFoot : ∀ i u, u ∈ closedBall (c i) (d i) →
      (u ∈ W i ↔ ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1))
    (hFiberImage : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1]))
    (hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) → ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  classical
  refine cdxAstraV3B_stagePaths_of_local_wall_charts st c d D W hd hD hRoom hSep hWall
    hInner hLocal hTor ?_
  intro u hu hp v
  have onPatch (i : Fin m) (hi : u ∈ closedBall (c i) (d i)) :
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔ u ∈ W i := by
    obtain ⟨n, hn⟩ := hFiberImage i u hi v
    obtain ⟨hr0, hr32, hw⟩ := hBounds i u hi
    rw [hn]
    exact (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
      (hθ_of i) (he_of i) hr0 hr32 hw n).trans (hFoot i u hi).symm
  constructor
  · intro h
    by_cases hin : ∃ i, u ∈ closedBall (c i) (d i)
    · obtain ⟨i, hi⟩ := hin
      exact mem_iUnion.mpr ⟨i, (onPatch i hi).mp h⟩
    · exact False.elim (hOutside u hu hp (fun i hi => hin ⟨i, hi⟩) v h)
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (onPatch i (hWall i hi)).mpr hi

/-- **Zero-`hExit`, Zero-`hLocal`, Weakened Fiber-Image (`∀ v, ∃ n : ClosedD2`) Convex `StagePaths` Closer**:
Combines `GPT-V3B-38`'s weakened fiber-image matching with `Sub24Seal_03.sub24Seal_convexPatch_rayExit`
to prove ALL 4 fields of compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st (v6StepDKbB Qv)` directly
from convexity of the projected wall footprint — ZERO `hExit`, ZERO `hLocal`, ZERO `n = v` alignment! -/
theorem swCaseAAlt07_stagePaths_of_convex_fiberImage_patches
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    {m : ℕ} (c : Fin m → Euc 2) (d D : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hIn34 : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ))
    (hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) → ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hBounds : ∀ i u, u ∈ closedBall (c i) (d i) →
      0 < ru_of i u ∧ ru_of i u ≤ 3 / 2 ∧ |w_of i u| ≤ 2)
    (hFiberImage : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1]))
    (hConvex : ∀ i, Convex ℝ {u | u ∈ closedBall (c i) (d i) ∧
      ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  let W : Fin m → Set (Euc 2) := fun i =>
    {u | u ∈ closedBall (c i) (d i) ∧ ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}
  exact swCaseAAlt07_stagePaths_of_local_fiberImage_walls Qv hLift hCorner_pw st
    c d D W hd hD hRoom hSep (fun _ _ hu => hu.1) (fun i u hu => hIn34 i u hu.1)
    (fun i _ hx _ hy =>
      swRootWire_ball_minus_convex_joinedIn (c i) (hd i) (hD i) (by exact fun _ hu => hu.1) (hConvex i) hx hy)
    hTor l_of θ_of θ₀_of e_of ru_of w_of hθ_of he_of hBounds
    (fun _ _ hu => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩) hFiberImage hOutside

end FiberImageStagePaths

#print axioms swCaseAAlt07_contractive_normal_mem_closedD2
#print axioms swCaseAAlt07_sourceLocal_fiberImage_patches
#print axioms swCaseAAlt07_stagePaths_of_local_fiberImage_walls
#print axioms swCaseAAlt07_stagePaths_of_convex_fiberImage_patches

end Poincare4DModern.Core
