import Poincare4DModern.Core.BKKPR26_ParallelCollarAdding4D

/-!
# Pillar 1B Parallel Slice-Disc Assembly (Audit #2 Finding B4)

Retypes the active Pillar 1B package from the legacy `RamifiedBWSpec`
(`Pillar1BSliceDiscDesignPackage4D`) to the parallel-before-Bing / signed-Whitehead
`ParallelRamifiedBWSpec` (`ParallelPillar1BSliceDiscDesignPackage4D`), wiring directly into
`TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`.

Main exports:
- `ParallelPillar1BSliceDiscDesignPackage4D`: non-contractible parallel slice-disc + Ch. 28
  design target for Ch. 17–18 + Ch. 28 producers.
- `flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign`: extracts
  `Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)` directly from a
  `ParallelPillar1BSliceDiscDesignPackage4D`.
- `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign`:
  retyped master DET assembly combining `hP1A` and the parallel `hCh17_28` obligation.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop hiding Euc
open Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-- **Parallel Pillar 1B Non-Contractible Slice-Disc Package (`ParallelPillar1BSliceDiscDesignPackage4D`)**:
Retyped over `ParallelRamifiedBWSpec` (`ParallelSliceDiscTowerStep4D` + `ParallelSliceDiscCh28DesignExtension`)
per Audit #2 Finding B4, supporting arbitrary genus `g ≥ 1` surface stages (parallel-before-Bing)
and balanced signed Whitehead kinky-handle stages! -/
structure ParallelPillar1BSliceDiscDesignPackage4D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (ε_int : ControlRadius)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) where
  N_sep : OG.κ → Set M
  N_sep_pw : Pairwise (fun k₁ k₂ => Disjoint (N_sep k₁) (N_sep k₂))
  N_sep_sub : ∀ k, N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ
  N_sep_small : ∀ k, HasControlDiameter r ε_int (N_sep k)
  towerHeight : OG.κ → ℕ
  T₀ : ∀ k : OG.κ, OneStoreyCappedTower M (Set.range (OG.b_W k).map) (towerHeight k)
  T₀_sub : ∀ k, (T₀ k).carrier ⊆ N_sep k
  spec : OG.κ → ParallelRamifiedBWSpec
  hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight
  step : ∀ k : OG.κ, ParallelSliceDiscTowerStep4D (OG.b_W k) (N_sep k) (T₀ k) (T₀_sub k)
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (N_sep_sub k)).1.mono_left (T₀_sub k))
    (spec k) (hsched k)
  design : ∀ k : OG.κ, ParallelSliceDiscCh28DesignExtension (step k)
  stage1_open_subset : ∀ k, (G_W k).stage1.toThickened.intSet ⊆ (step k).openInt (step k).initStage
  stage1_disj_initCharts : ∀ k (p : List ℕ) (hp : p ∈ (spec k).paths ((step k).depth (step k).initStage)),
    Disjoint (G_W k).stage1.toThickened.intSet ((step k).capChart (step k).initStage p hp).imgBall

/-- **Master Parallel Non-Contractible `hP1B` Conclusion (`flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign`)**:
Chains `ParallelSliceDiscTowerStep4D` → `Nat.rec` `< 1 / 2^k` cap squeezing → `ParallelRamifiedBWSpec`
collar adding (`BKKPR26_ParallelCollarAdding4D`) → BKKPR Thm. 27.1 (`flatFramedDiskEmbedding_of_parallelSliceDiscDesign`)
→ `FlatFramedDiskEmbedding.glueOuterCollar` → `Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)`. -/
theorem flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hSW_sub : ∀ k, Set.range (_S_W k).framing ⊆ interior (N₀ k))
      (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (_S_W k))
      (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (Set.range (_S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet),
      Nonempty (ParallelPillar1BSliceDiscDesignPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W) →
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj _hN₀_small G_W
    _S_W _hGW_sub _hGW_int _hSW_sub _hSW_transv _hSW_offdiag hN₀_outer _hN₀_other _hBody_pw
    _hCapBody_cross hInner_GW ⟨pkg⟩
  let W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k) :=
    fun k => flatFramedDiskEmbedding_of_parallelSliceDiscDesign (pkg.step k) (pkg.design k)
  have hWint_sub : ∀ k, Set.range (W_int k).map ⊆ pkg.N_sep k :=
    fun k => range_flatFramedDiskEmbedding_of_parallelSliceDiscDesign_subset (pkg.step k) (pkg.design k)
  have hWint_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) :=
    fun k₁ k₂ hne => (pkg.N_sep_pw hne).mono (hWint_sub k₁) (hWint_sub k₂)
  have hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map) :=
    fun k x hx y hy => pkg.N_sep_small k x (hWint_sub k hx) y (hWint_sub k hy)
  have hWint_outer : ∀ k₁ k₂,
      Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf) (Set.range (W_int k₁).map) :=
    fun k₁ k₂ =>
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer
        (pkg.N_sep_sub k₁)).2 k₂).mono_right (hWint_sub k₁)
  have hWint_inner : ∀ k,
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W_int k).map '' handleInterior :=
    fun k => (hInner_GW k).trans
      (subset_handleInterior_of_parallelSliceDiscDesign (pkg.step k) (pkg.design k)
        (pkg.stage1_open_subset k) (pkg.stage1_disj_initCharts k))
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs ε P OG W_int
    hWint_pw hWint_small hWint_outer hWint_inner

/-- **Compile-Time Seam Alignment Theorem (`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign`)**:
Plugs `flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign` directly into
`TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18`. -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign
    (hP1A :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
              (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
              (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet))
    (hCh17_28 :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (ParallelPillar1BSliceDiscDesignPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W)) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  refine twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 hP1A ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
  exact flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign ε P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
    (hCh17_28 ε P OG N₀ hN₀_disj hN₀_small G_W S_W hGW_sub hGW_int hSW_sub hSW_transv
      hSW_offdiag hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW)

#print axioms flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign
#print axioms twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign

end Poincare4DModern.Core
