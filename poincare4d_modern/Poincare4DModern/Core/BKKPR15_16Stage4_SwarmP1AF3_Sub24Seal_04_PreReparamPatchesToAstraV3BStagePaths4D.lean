/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D

/-!
# `Sub24Seal_04`: Pre-Reparametrization Convex/Segment Wall Patches & Carrier-Only Assembly Directly to Compiled `CdxAstraV3B_01B5` (`hP1A_v3`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_04_PreReparamPatchesToAstraV3BStagePaths4D`)

Zero-duplication glue connecting already-compiled Cluster A `.olean`s:
- `Sub24Seal_03_MultiCrossingV3BAssembly4D`
- `Sub24_07B_HalfIdMultiPuncture4D`
- `CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D` (compiled full-width `b_B` `V3B → hP1A_v3` bridge)

## Exports
1. **`sub24Seal04_stagePaths_of_sub24V3BStageClearAt`** &
   **`sub24Seal04_stagePaths_of_sub24SealV3BStageClear`** &
   **`sub24Seal04_stagePaths_of_openThick_disj`**:
   1-call conversions from `Sub24_07B.Sub24V3BStageClearAt`, `Sub24Seal_03.Sub24SealV3BStageClear`,
   and open-thickening disjointness (`.localFill` or `K_bB`-clear branches) straight into compiled
   `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st wall`.
2. **`sub24Seal04_centerSegment_convex`**:
   Convexity of the `signedWallFrame` projected wall segment `{x | (x - c) 0 = 0 ∧ |(x - c) 1| ≤ d}`.
3. **`sub24Seal04_preReparam_convexPatches_to_stage_and_stagePaths`**:
   Takes ANY pre-reparametrization base cap `(F, UF, ...)` with `g ≥ 1` punctures `(u j, δ j)` in
   `ball 0 R_src` (`0 < R_src < 1`) and `m` pairwise-disjoint convex wall patches
   `K_bad i ⊆ closedBall (w i) (r_bad i) ⊂ closedBall (w i) (R_bad i) ⊂ ball 0 R_src` avoiding the
   punctures (covering straight or rotated `signedWallFrame` segments), passes directly through
   compiled `sub24_07B_ofMultiPuncturedBase_outerAnnulus` at `R_out = 1/2`, and returns a literal
   `S : SmoothModelSurfaceStage4D b` carrying BOTH `CdxAstraV3BStagePaths S wall` AND the stronger
   `Sub24V3BStageClearAt S (1/2) wall`, with exact `thickening`, `torusMap`, `basisA`, and `basisB`.
4. **`sub24Seal04_controlledInvariant_of_stage2_and_carrier`** &
   **`sub24Seal04_hP1A_v3_of_parBranch_carrier_and_stagePaths`**:
   Directly lifts carrier-only `R` + `S2_r1` + `.parallelTorus`-only `CdxAstraV3BStagePaths`
   (discharging `V0Round1WitnessV2` with ZERO `hOpen_bB` and EVERY `.localFill` branch automatically!)
   into compiled `CdxAstraV3BControlledInvariant` and untouched frozen **`Poincare4DModern.Core.hP1A_v3`**.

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

section StagePathsBridges

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K' : Set M} {b : FramedDiskBoundary M K'}

/-- Convert `Sub24_07B.Sub24V3BStageClearAt st R_out K_bB` (`R_out ≤ 3/4`) into compiled
`CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB`. -/
theorem sub24Seal04_stagePaths_of_sub24V3BStageClearAt
    {st : SmoothModelSurfaceStage4D b} {R_out : ℝ} {K_bB : Set M}
    (hR : R_out ≤ (3 / 4 : ℝ))
    (h : Sub24V3BStageClearAt st R_out K_bB) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hu_ge hu_lt => h.hOuter_clear u v (hR.trans hu_ge) hu_lt
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαP⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαP s).1, (hαP s).2.1⟩, (hαP s).2.2⟩⟩

/-- Convert `Sub24Seal_03.Sub24SealV3BStageClear st K_bB ρ_out` (`ρ_out ≤ 3/4`) into compiled
`CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB`. -/
theorem sub24Seal04_stagePaths_of_sub24SealV3BStageClear
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M} {ρ_out : ℝ}
    (hρ : ρ_out ≤ (3 / 4 : ℝ))
    (h : Sub24SealV3BStageClear st K_bB ρ_out) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hu_ge hu_lt => h.hOuter_clear u v (hρ.trans hu_ge) hu_lt
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαP⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαP s).1, (hαP s).2.1⟩, (hαP s).2.2⟩⟩

/-- 1-call `CdxAstraV3BStagePaths` for any stage whose open thickening avoids `K_bB`
(every `.localFill` branch and every `K_bB`-clear `.embedded` branch). -/
theorem sub24Seal04_stagePaths_of_openThick_disj
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    (hOpen : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    CdxAstraV3BStagePaths st K_bB :=
  sub24Seal04_stagePaths_of_sub24V3BStageClearAt (R_out := 3 / 4) le_rfl
    (sub24_07B_v3bStageClear_of_openThick_disj st (by norm_num) hOpen)

/-- Every straight `signedWallFrame` projected wall segment `{x | (x - c) 0 = 0 ∧ |(x - c) 1| ≤ d}`
is convex in `Euc 2`. -/
theorem sub24Seal04_centerSegment_convex (c : Euc 2) (d : ℝ) :
    Convex ℝ {x : Euc 2 | (x - c) 0 = 0 ∧ |(x - c) 1| ≤ d} := by
  intro x hx y hy a b ha hb hab
  have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c
        = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = (a • x + b • y) - (a • c + b • c) := by rw [add_smul]
      _ = a • (x - c) + b • (y - c) := by rw [smul_sub, smul_sub]; abel
  constructor
  · change ((a • x + b • y) - c) 0 = 0
    rw [hsub]
    change a * (x - c) 0 + b * (y - c) 0 = 0
    rw [hx.1, hy.1]
    ring
  · change |((a • x + b • y) - c) 1| ≤ d
    rw [hsub]
    change |a * (x - c) 1 + b * (y - c) 1| ≤ d
    calc |a * (x - c) 1 + b * (y - c) 1|
        ≤ |a * (x - c) 1| + |b * (y - c) 1| := abs_add_le _ _
      _ = a * |(x - c) 1| + b * |(y - c) 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * d + b * d := by nlinarith [hx.2, hy.2]
      _ = d := by rw [← add_mul, hab, one_mul]

/-- **Pre-Reparametrization Convex Wall Patches → Literal `SmoothModelSurfaceStage4D b` +
`CdxAstraV3BStagePaths` + `Sub24V3BStageClearAt S (1/2)`**:
Given ANY pre-reparametrization base cap `(F, UF, ...)` with `g ≥ 1` punctures `(u j, δ j)` inside
`ball 0 R_src` (`0 < R_src < 1`) and `m` pairwise-disjoint convex wall patches
`K_bad i ⊆ closedBall (w i) (r_bad i) ⊂ closedBall (w i) (R_bad i) ⊂ ball 0 R_src` avoiding the
punctures (including straight/rotated `signedWallFrame` segments), constructs `S : SmoothModelSurfaceStage4D b`
via `sub24_07B_ofMultiPuncturedBase_outerAnnulus` (at `R_out = 1/2`), directly certifying BOTH
`CdxAstraV3BStagePaths S wall` AND `Sub24V3BStageClearAt S (1/2) wall` alongside exact carrier/basis identities. -/
theorem sub24Seal04_preReparam_convexPatches_to_stage_and_stagePaths
    {g m : ℕ} (hg : 1 ≤ g)
    {R_src : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < R_src)
    (hw_disj : Pairwise fun i₁ i₂ => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_u : ∀ (i : Fin m) (j : Fin g), R_bad i + δ j < ‖w i - u j‖)
    (K_bad : Fin m → Set (Euc 2))
    (hK_conv : ∀ i, Convex ℝ (K_bad i))
    (hK_sub : ∀ i, K_bad i ⊆ Metric.closedBall (w i) (r_bad i))
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) K')
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K')
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    {wall : Set M}
    (hTor_pre : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) wall)
    (hChart_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∈ wall ↔ u' ∈ ⋃ i : Fin m, K_bad i) :
    ∃ S : SmoothModelSurfaceStage4D b,
      CdxAstraV3BStagePaths S wall ∧
      Sub24V3BStageClearAt S (1 / 2) wall ∧
      ∃ hG : S.toThickened.genus = g,
        (∀ j : Fin g, S.torusMap (j.cast hG.symm) = torusMap j) ∧
        S.toThickened.thickening =
          F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∪
          ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p)) ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p)) := by
  let S_sub := sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1
    (R_out := 1 / 2) (by norm_num) (by norm_num)
    u δ hδ0 hu_in hu_disj
    F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG, ψ, hψ_fix, hψ_outer, hψ_map, hBase_eq, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ :=
    S_sub.property
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      F (euc2ProdToEuc4 (u', v.1)) ∉ wall := by
    intro u' v hu'_ge hu'_lt hmem
    have hp : ∀ j : Fin g, δ j ≤ ‖u' - u j‖ := fun j => by
      have htri : ‖u'‖ ≤ ‖u' - u j‖ + ‖u j‖ := by
        simpa [sub_add_cancel] using norm_add_le (u' - u j) (u j)
      linarith [hu_in j]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((hChart_pre u' hu'_lt hp v).mp hmem)
    have hball : ‖u' - w i‖ ≤ r_bad i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hK_sub i hi
    have htri : ‖u'‖ ≤ ‖u' - w i‖ + ‖w i‖ := by
      simpa [sub_add_cancel] using norm_add_le (u' - w i) (w i)
    linarith [hrR i, hw_in i]
  have hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∈ wall ↔ F (euc2ProdToEuc4 (u', 0)) ∈ wall :=
    fun u' hu' hp v => (hChart_pre u' hu' hp v).trans (hChart_pre u' hu' hp z0).symm
  have hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      F (euc2ProdToEuc4 (u₀', 0)) ∉ wall → F (euc2ProdToEuc4 (u₁', 0)) ∉ wall →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          F (euc2ProdToEuc4 (β s, 0)) ∉ wall := by
    intro u₀' u₁' h0_lt h1_lt h0_p h1_p h0_cl h1_cl
    have h0_ok : ∀ i : Fin m, u₀' ∉ K_bad i := fun i hi =>
      h0_cl ((hChart_pre u₀' h0_lt (fun j => (h0_p j).le) z0).mpr (Set.mem_iUnion.mpr ⟨i, hi⟩))
    have h1_ok : ∀ i : Fin m, u₁' ∉ K_bad i := fun i hi =>
      h1_cl ((hChart_pre u₁' h1_lt (fun j => (h1_p j).le) z0).mpr (Set.mem_iUnion.mpr ⟨i, hi⟩))
    obtain ⟨β, hβ0, hβ1, hβ_ok⟩ :=
      sub24Seal_puncturedDisk_path_avoiding_convex_patches u δ hδ0
        (fun j => (hu_in j).trans hRsrc1) hu_disj w r_bad R_bad hr0 hrR
        (fun i => (hw_in i).trans hRsrc1) hw_disj hw_avoid_u K_bad hK_conv hK_sub
        h0_lt h1_lt h0_p h1_p h0_ok h1_ok
    refine ⟨β, hβ0, hβ1, fun s => ⟨(hβ_ok s).1, (hβ_ok s).2.1, fun hmem => ?_⟩⟩
    obtain ⟨i, hi⟩ :=
      Set.mem_iUnion.mp ((hChart_pre (β s) (hβ_ok s).1 (fun j => ((hβ_ok s).2.1 j).le) z0).mp hmem)
    exact (hβ_ok s).2.2 i hi
  have hClearHalf : Sub24V3BStageClearAt S (1 / 2) wall :=
    sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 (by norm_num) u δ hδ0 F torusMap S hG ψ
      hψ_fix hψ_outer hψ_map hBase_eq hTor_eq hTor_pre hOuter_pre hFiber_pre hPath_pre
  exact ⟨S, sub24Seal04_stagePaths_of_sub24V3BStageClearAt (by norm_num) hClearHalf,
    hClearHalf, hG, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩

end StagePathsBridges

section ControlledSupplyBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Carrier-Only `CdxAstraV3BControlledInvariant` Assembler**:
Plugs `Sub24Seal_03.sub24Seal_round1V2_of_stage2_and_carrier` straight into compiled
`CdxAstraV3B_01B5.CdxAstraV3BControlledInvariant`: you supply `CdxAstraV3BStagePaths` ONLY on the
`.parallelTorus` branches, while `V0Round1WitnessV2` (with ZERO `hOpen_bB`!) and EVERY `.localFill`
branch's `CdxAstraV3BStagePaths` are discharged automatically! -/
theorem sub24Seal04_controlledInvariant_of_stage2_and_carrier
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hGA_body : ∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j))
    (hGB_body : ∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j))
    (hGA_open : ∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j))
    (hGB_open : ∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j))
    (hChildren : ∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
      Extra05EBranchChildrenMatch (R.branchA k j h) (S2_r1.GA k j) ∧
      Extra05EBranchChildrenMatch (R.branchB k j h) (S2_r1.GB k j))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i)))
    (hPar_stagePaths : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      S1.isParTorus l (j.cast (sep.hG_eq l)) →
      CdxAstraV3BStagePaths (S2_r1.GA l j).stage (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths (S2_r1.GB l j).stage (v6StepDKbB Qv)) :
    CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1 := by
  obtain ⟨hW, hLoc⟩ :=
    sub24Seal_round1V2_of_stage2_and_carrier (sep := sep) probe hClear R S2_r1
      hGA_body hGB_body hGA_open hGB_open hChildren hBody_diam hExact hCresc hParTop
  refine ⟨hW, fun x => ?_⟩
  rcases x with ⟨l, j | j⟩
  · by_cases hp : S1.isParTorus l (j.cast (sep.hG_eq l))
    · exact (hPar_stagePaths l j hp).1
    · exact sub24Seal04_stagePaths_of_sub24SealV3BStageClear le_rfl (hLoc l j hp (3 / 4) (by norm_num)).1
  · by_cases hp : S1.isParTorus l (j.cast (sep.hG_eq l))
    · exact (hPar_stagePaths l j hp).2
    · exact sub24Seal04_stagePaths_of_sub24SealV3BStageClear le_rfl (hLoc l j hp (3 / 4) (by norm_num)).2

/-- **Direct 1-Call Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Routes carrier-only `R` + `S2_r1` + `.parallelTorus`-only `CdxAstraV3BStagePaths` directly into
compiled `CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply`. -/
theorem sub24Seal04_hP1A_v3_of_parBranch_carrier_and_stagePaths
    (hSupply :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∀ (outCaps : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
          (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
            ∃ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
              (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
              (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
              (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
              (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
              (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
              (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
              (∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
                Extra05EBranchChildrenMatch (R.branchA k j h) (S2_r1.GA k j) ∧
                Extra05EBranchChildrenMatch (R.branchB k j h) (S2_r1.GB k j)) ∧
              (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
                HasControlDiameter r (extra05E_r1BodyRadius η_fill)
                  (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
                Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
                  (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
                Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv
                  ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
              (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
                (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
                Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
                G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
                (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
                (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) ∧
              (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
                S1.isParTorus l (j.cast (sep.hG_eq l)) →
                CdxAstraV3BStagePaths (S2_r1.GA l j).stage (v6StepDKbB Qv) ∧
                CdxAstraV3BStagePaths (S2_r1.GB l j).stage (v6StepDKbB Qv))) :
    Poincare4DModern.Core.hP1A_v3 := by
  apply cdxAstraV3B_hP1A_v3_of_controlled_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway hSep
  obtain ⟨sep, R, S2_r1, hGA_b, hGB_b, hGA_o, hGB_o, hCh, hDiam, hExact, hCresc, hTop, hPar⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway hSep
  have hClearBase : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 :=
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1
  exact ⟨S2_r1, sub24Seal04_controlledInvariant_of_stage2_and_carrier (sep := sep)
    probe hClearBase R S2_r1 hGA_b hGB_b hGA_o hGB_o hCh hDiam hExact hCresc hTop hPar⟩

end ControlledSupplyBridge

#print axioms sub24Seal04_stagePaths_of_sub24V3BStageClearAt
#print axioms sub24Seal04_stagePaths_of_sub24SealV3BStageClear
#print axioms sub24Seal04_stagePaths_of_openThick_disj
#print axioms sub24Seal04_centerSegment_convex
#print axioms sub24Seal04_preReparam_convexPatches_to_stage_and_stagePaths
#print axioms sub24Seal04_controlledInvariant_of_stage2_and_carrier
#print axioms sub24Seal04_hP1A_v3_of_parBranch_carrier_and_stagePaths

end Poincare4DModern.Core
