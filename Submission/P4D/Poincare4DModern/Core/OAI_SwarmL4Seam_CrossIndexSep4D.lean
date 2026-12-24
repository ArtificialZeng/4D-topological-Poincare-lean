import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4OnlyPreparation4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_OddBatch4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Core-Surgery Seam — Module 2: Seam-Relative Split Assembly & Adaptive Cross-Index Separation

Building on Module 1 (`OAI_SwarmL4Seam_BalancedDual4D`), `OAI_SwarmL4Disk_Assemble4D`,
Codex #3's compiled Item 1 (`OAI_SwarmTower_RerootedActualChart4D`,
`OAI_SwarmTower_Level4OnlyPreparation4D`, `OAI_SwarmTower_SeamRoomObstruction4D`), and the
adaptive `r`-shell separation engines (`OAI_SwarmSep_ShellBatch4D`, `OAI_SwarmSep_Assemble4D`,
`OAI_SwarmSep_OddBatch4D`, `OAI_SwarmSep_FinitePush4D`), this module proves:

1. **Exact Diagnosis of the `openA` Seam-Room Obstruction & Repaired Split-Room Assembly**:
   - `l4Seam_openRoom_threeLevelBase_impossible`: proves directly that `SwarmL4ThreeLevelBase`
     with ambient-open `A₀ k ⊆ N₀ k ∪ OG.obstacleWExtᶜ` containing `range collar.collarMap` is
     uninhabitable whenever `Nonempty OG.κ` (hence `SwarmL4CoreSurgerySeam` in the frozen
     `OAI_SwarmL4Disk_Assemble4D` cannot be inhabited for nonempty index sets).
   - `SwarmL4ActualPreOutletCap` & `SwarmL4SplitCoreSurgerySeam`: repaired, genuinely habitable
     Level-4 pre-cap interface directly on top of Codex #3's **already-proved** Item 1
     (`T k : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`). The open room `A_int k` holds only
     `T.Φ '' (T.tower.support ∪ T.L)` and the Level-4 disk cores, while `range (T k).collar.collarMap ⊆ N₀ k`
     enters separately in the non-open final room `A_full k = Ω_int k ∪ range (T k).collar.collarMap`,
     which the frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` explicitly permits!
   - `l4Seam_build_level4Only_of_preCaps`: automatically builds a literal
     `SwarmRouteBLevel4Only_ST (T k) Ω_int` from unbalanced, regular, self-transverse,
     triple-free, pairwise open-core-disjoint pre-caps carrying the kink-adjusted angle lift
     (`e(νD, Φ_col) + 2 s_D k(D) = 0`) — ZERO `SwarmLevel4OutletDisk`, ZERO `balanced = 0`,
     ZERO collar-germ agreement, ZERO `U_mod`/`V_t` assumed!
   - `l4Seam_P1B_assembly_of_splitCoreSeam` & `l4Seam_hP1B_v3_of_splitCoreSeam`: non-vacuously
     reduce literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` and `hP1B_v3` to
     `SwarmL4SplitCoreSurgerySeam`.
2. **Level-4 Control-Radius Scale Bounds & 2-Round Adaptive `r`-Shell Cross-Index Engine**:
   - `l4Seam_level4_controlRadius_shell_bounds`: proves `δ_out`, `η₀`, and `chainControlRadius η_fill 3`
     all lie `≤ sepBaseRadius ε_T / 20`, and `η_fill ≤ sepBaseRadius ε_int / 20`.
   - `l4Seam_small_set_subset_sepShellBand_of_le_div20`: generalizes `small_set_subset_sepShellBand`
     to ANY control radius `ρ ≤ sepBaseRadius δ / 20`.
   - `l4Seam_level4_shell_fiber_finite` & `l4Seam_preCarrier_pairwise_of_shell_neighbors`: proves
     every Level-4 `ε_T`-shell fiber is finite, every pre-carrier in `r ⁻¹' sepShellBand ε_T (shell k)`
     automatically has `HasControlDiameter r ε_T` and meets `N_sep k`, and global cross-index
     pre-carrier disjointness reduces strictly to overlapping-shell neighbors!
   - `l4Seam_evenOdd_crossIndex_assembly`: 2-round even/odd adaptive `r`-shell cross-index
     assembly reducing `SwarmL4SplitCoreSurgerySeam` (and hence `P1BSeparatedGeometricTowerAssemblyV3_v2`
     & `hP1B_v3`) directly to Codex #3's already-proved Item 1 + purely finite within-band even/odd
     Level-4 pre-cap batches!
3. **Finite-Batch Core Separation, Proper Thinning & Zero-Winding Pre-Cap Packaging**:
   - `l4Seam_finiteBatch_separate_and_thin`: wraps `sepFinite_batchedCorePush` +
     `l4Disk_properThin_level4_cap` to separate a finite batch of self-transverse Level-4 caps
     and properly thin their open-base framings into any clean open room preserving all invariants.
   - `l4Seam_orient_and_extract_winding` & `l4Seam_actualPreOutletCap_of_zeroWinding`: runs
     `l4Seam_flipV_positive_det` + `l4Seam_annulus_angleLift_with_winding` to orient the normal
     block (`det > 0`), extract the exact kink-adjusted winding number, and automatically package
     any zero-winding (`w = 0`, i.e. `e(νD, Φ_col) + 2 s_D k(D) = 0`) Level-4 cap into a literal
     `SwarmL4ActualPreOutletCap` — eliminating manual `θ₀` and `A_det` proofs completely!
   - `l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches`: flagship reduction theorem reducing
     literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` and `hP1B_v3` strictly to finite
     within-shell even/odd body-clear zero-winding Level-4 pre-cap batches on Codex #3's actual
     re-rooted 3-level charts!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — `openA` Seam Obstruction Diagnosis & Seam-Relative Split-Room Assembly -/

section SplitRoomAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Exact Diagnosis of the `openA` Seam-Room Obstruction (`l4Seam_openRoom_threeLevelBase_impossible`)**:
Because `(OG.b_W k).map p` lies in `closure ((OG.outerCollar k).collarMap '' outerCollarOuterHalf)`
and every point of `outerCollarOuterHalf` lies outside `N₀ k ∪ OG.obstacleWExtᶜ`, NO ambient-open
set `A₀ ⊆ N₀ k ∪ OG.obstacleWExtᶜ` can contain `range B.collar.collarMap`.
Consequently, `SwarmL4ThreeLevelBase` (and `SwarmL4CoreSurgerySeam` in `OAI_SwarmL4Disk_Assemble4D`)
is uninhabitable whenever `Nonempty OG.κ`. -/
theorem l4Seam_openRoom_threeLevelBase_impossible
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (k : OG.κ) {A₀ : Set M} (hA₀_sub : A₀ ⊆ N₀ k ∪ OG.obstacleWExtᶜ)
    (B : SwarmL4ThreeLevelBase (OG.b_W k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) A₀ OG.obstacleWExt) :
    False := by
  let p : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hp : (OG.b_W k).map p ∈ range B.collar.collarMap :=
    ⟨⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩,
      B.collar.outer_eq p⟩
  exact swarm_old_seam_not_in_open_allowed N₀ hN₀_outer k p B.openA hA₀_sub (B.collar_sub hp)

/-- **Repaired Seam-Relative Level-4 Pre-Outlet Cap (`SwarmL4ActualPreOutletCap`)**:
Defined directly on Codex #3's already-proved Item 1 (`T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`)
and an open chart/core room `A_int` (which need NOT contain `range T.collar.collarMap` at the
excluded outer seam `OG.b_W k`!).
- NOT required to be algebraically balanced (`discSelfInterSignSum` may be arbitrary `k : ℤ`),
- NOT required to satisfy collar-germ agreement `T.Φ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle] ...`,
- Carries core matching on an annulus `{d < ‖u‖ < R_col}`, local collar chart inverse, and
  the kink-adjusted normal-block angle lift `θ₀` (expressing `e(νD, Φ_col) + 2 s_D k(D) = 0`). -/
structure SwarmL4ActualPreOutletCap
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (A_int : Set M)
    (t : T.tower.Terminal) where
  b_t : FramedDiskBoundary M OG.obstacleWExt
  D : SmoothCap4D b_t
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w
  core_sub_A : range D.disc.core ⊆ A_int
  openCore_avoid_base : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L)
  openCore_avoid_collar : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf
  U_col : Set Euc4
  V_col : Set M
  Φ_inv : M → Euc4
  Ucol_open : IsOpen U_col
  Vcol_open : IsOpen V_col
  d : ℝ
  R_col : ℝ
  ε_col : ℝ
  d_pos : 0 < d
  d_lt1 : d < 1
  R_col_gt1 : 1 < R_col
  ε_col_pos : 0 < ε_col
  ann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col
  Φcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col
  Φcol_bij : ∀ q ∈ U_col, Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)
  Φcol_maps : MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col
  Φinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col
  Φ_left : ∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q
  Φ_right : ∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y
  core_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  θ₀ : Euc2 → ℝ
  A_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  θ₀_cd : ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_col}
  θ₀_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.cos (θ₀ u) = A_adj (euc2BasisFun 0) 0 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)
  θ₀_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.sin (θ₀ u) = A_adj (euc2BasisFun 0) 1 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)

/-- Restrict a `SwarmL4ActualPreOutletCap` to any smaller open room `A'` containing `range D.disc.core`. -/
def SwarmL4ActualPreOutletCap.restrictRoom
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {A_int : Set M}
    {t : T.tower.Terminal} (C : SwarmL4ActualPreOutletCap T A_int t)
    {A' : Set M} (hCore : range C.D.disc.core ⊆ A') :
    SwarmL4ActualPreOutletCap T A' t where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  core_sub_A := hCore
  openCore_avoid_base := C.openCore_avoid_base
  openCore_avoid_collar := C.openCore_avoid_collar
  U_col := C.U_col
  V_col := C.V_col
  Φ_inv := C.Φ_inv
  Ucol_open := C.Ucol_open
  Vcol_open := C.Vcol_open
  d := C.d
  R_col := C.R_col
  ε_col := C.ε_col
  d_pos := C.d_pos
  d_lt1 := C.d_lt1
  R_col_gt1 := C.R_col_gt1
  ε_col_pos := C.ε_col_pos
  ann_sub_U := C.ann_sub_U
  Φcol_cd := C.Φcol_cd
  Φcol_bij := C.Φcol_bij
  Φcol_maps := C.Φcol_maps
  Φinv_cd := C.Φinv_cd
  Φ_left := C.Φ_left
  Φ_right := C.Φ_right
  core_match := C.core_match
  θ₀ := C.θ₀
  A_det := C.A_det
  θ₀_cd := C.θ₀_cd
  θ₀_cos := C.θ₀_cos
  θ₀_sin := C.θ₀_sin

/-- Compact base carrier (`T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap`) of Codex #3's
re-rooted 3-level chart `T`. -/
def swarmL4ActualBaseCarrier {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) : Set M :=
  T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap

lemma isCompact_swarmL4ActualBaseCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    IsCompact (swarmL4ActualBaseCarrier T) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace outerCollarAnnulus := by
    have hc : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    let : CompactSpace StandardHandle := inferInstanceAs (CompactSpace (ClosedD2 × ClosedD2))
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact ((T.tower.compact_support.union T.compactL).image_of_continuousOn
    (T.smooth.continuousOn.mono T.base_sub)).union (isCompact_range T.collar.isEmbedding.continuous)

/-- Compact seam-relative pre-carrier before kink balancing and collar blending:
`T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap ∪ ⋃ t, range (P_cap t).D.disc.core`. -/
def swarmL4ActualPreCarrier {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {A_int : Set M} (P_cap : ∀ t : T.tower.Terminal, SwarmL4ActualPreOutletCap T A_int t) : Set M :=
  swarmL4ActualBaseCarrier T ∪ ⋃ t : T.tower.Terminal, range (P_cap t).D.disc.core

lemma isCompact_swarmL4ActualPreCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) {A_int : Set M}
    (P_cap : ∀ t : T.tower.Terminal, SwarmL4ActualPreOutletCap T A_int t) :
    IsCompact (swarmL4ActualPreCarrier T P_cap) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_swarmL4ActualBaseCarrier T).union
    (isCompact_iUnion fun t => isCompact_range (P_cap t).D.disc.core.continuous)

/-- Every `swarmL4ActualBaseCarrier T` contains `sepGropeAnchor OG k` (on `range (OG.b_W k).map ⊆ range T.collar.collarMap`)! -/
lemma sepGropeAnchor_mem_actualBaseCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    sepGropeAnchor OG k ∈ swarmL4ActualBaseCarrier T := by
  right
  let p : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  exact ⟨⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩,
    T.collar.outer_eq p⟩

/-- **Single-Index Seam-Relative `SwarmRouteBLevel4Only_ST` Builder (`l4Seam_build_level4Only_of_preCaps`)**:
Takes Codex #3's re-rooted 3-level chart `T`, an open room `Ω_int` containing
`T.Φ '' (T.tower.support ∪ T.L)`, embedded model outlet disks `D_o`, and unbalanced, regular,
self-transverse, triple-free, pairwise open-core-disjoint pre-caps `P_cap` inside `Ω_int`
carrying kink-adjusted angle lifts (`e + 2 s_D k = 0`), and automatically constructs a literal
`SwarmRouteBLevel4Only_ST T Ω_int` whose `.toUniv.carrier` lies inside
`Ω_int ∪ range T.collar.collarMap`! -/
theorem l4Seam_build_level4Only_of_preCaps
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {Ω_int : Set M} (hΩo : IsOpen Ω_int)
    (hChart_sub : T.Φ '' (T.tower.support ∪ T.L) ⊆ Ω_int)
    (D_o : T.tower.Terminal → ambientSelfMap)
    (hD_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ t, SameBoundaryGerm (D_o t) (T.tower.terminalBoundary t).chart)
    (hD_avoid : ∀ t, Disjoint (D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1)) (T.tower.support ∪ T.L))
    (hD_pair : Pairwise fun t₁ t₂ =>
      Disjoint (D_o t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
        (D_o t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1)))
    (P_cap : ∀ t : T.tower.Terminal, SwarmL4ActualPreOutletCap T Ω_int t)
    (hCorePair : Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap t₂).D.disc '' OpenD2)) :
    ∃ F : SwarmRouteBLevel4Only_ST T Ω_int,
      F.toUniv.carrier ⊆ Ω_int ∪ range T.collar.collarMap := by
  classical
  -- Step 1: Separated model outlet rooms `U_mod`:
  obtain ⟨U_mod, hU_open, hU_avoid, hU_pair, hU_disk⟩ :=
    l4Disk_separated_modelRooms_of_outletDisks T.tower T.L T.compactL D_o
      hD_diffeo hD_germ hD_avoid hD_pair
  -- Step 2: Separated manifold outlet rooms `V_t ⊆ Ω_int` avoiding base, outer collar half, and `OG.obstacleWExt`:
  let K_base : Set M :=
    (T.Φ '' (T.tower.support ∪ T.L) ∪ T.collar.collarMap '' outerCollarClosedHalf) ∪ OG.obstacleWExt
  have hKbase_closed : IsClosed K_base := by
    have h1 : IsCompact (T.Φ '' (T.tower.support ∪ T.L)) :=
      (T.tower.compact_support.union T.compactL).image_of_continuousOn
        (T.smooth.continuousOn.mono T.base_sub)
    have h2 : IsCompact (T.collar.collarMap '' outerCollarClosedHalf) :=
      isCompact_outerCollarClosedHalf.image T.collar.isEmbedding.continuous
    exact ((h1.union h2).isClosed).union OG.isClosed_obstacleWExt
  let A_M : T.tower.Terminal → Set M := fun t => discCoreMap4D (P_cap t).D.disc '' OpenD2
  have hAM_avoid : ∀ t, Disjoint (A_M t) K_base := by
    intro t
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ((h1 | h2) | h3)
    · exact (P_cap t).openCore_avoid_base u (mem_ball_zero_iff.mp hu) h1
    · exact (P_cap t).openCore_avoid_collar u (mem_ball_zero_iff.mp hu) h2
    · have hmem : discCoreMap4D (P_cap t).D.disc u ∈ range (P_cap t).D.disc.framing := by
        let p : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨p, ((P_cap t).D.disc.extMap_eq p).symm⟩
      exact disjoint_left.mp (P_cap t).D.disc.disjoint_K hmem h3
  have hAM_cl : ∀ t, closure (A_M t) ⊆ range (P_cap t).D.disc.core := by
    intro t
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcpt : IsCompact (range (P_cap t).D.disc.core) :=
      isCompact_range (P_cap t).D.disc.core.continuous
    refine closure_minimal ?_ hcpt.isClosed
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
      (discCoreMap4D_eq_core (P_cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩).symm⟩
  have hAM_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_M t₁)) (A_M t₂) := by
    intro t₁ t₂ hne
    refine (Set.disjoint_left.mpr ?_).mono_left (hAM_cl t₁)
    rintro _ ⟨u, rfl⟩ hy₂
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    rcases hu_le.eq_or_lt with hu1 | hult
    · have hcm := (P_cap t₁).core_match u.1 (hu1 ▸ (P_cap t₁).d_lt1) (hu1 ▸ (P_cap t₁).R_col_gt1)
      rw [← discCoreMap4D_eq_core (P_cap t₁).D.disc u] at hy₂
      have hmem_base : discCoreMap4D (P_cap t₁).D.disc u.1 ∈ K_base := by
        change (P_cap t₁).D.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ K_base
        rw [hcm]
        have hatt : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, 0)) ∈ attachingCircle := by
          rw [attachingCircle_iff]
          simp [complexToEuc2CLE_A8_symm_norm, hu1]
        have hsupp : (T.tower.terminalBoundary t₁).chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, 0))) ∈
            T.tower.support :=
          T.tower.outlet_subset t₁ (mem_image_of_mem _ hatt)
        exact Or.inl (Or.inl (mem_image_of_mem T.Φ (Or.inl hsupp)))
      exact Set.disjoint_left.mp (hAM_avoid t₂) hy₂ hmem_base
    · have hmem1 : (P_cap t₁).D.disc.core u ∈ A_M t₁ :=
        ⟨u.1, mem_ball_zero_iff.mpr hult, discCoreMap4D_eq_core (P_cap t₁).D.disc u⟩
      exact Set.disjoint_left.mp (hCorePair hne) hmem1 hy₂
  obtain ⟨V₀, hV₀_open, hV₀_sub, hV₀_avoid, hV₀_pair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKbase_closed A_M hAM_avoid hAM_AA
  let V_t : T.tower.Terminal → Set M := fun t => V₀ t ∩ Ω_int
  have hVt_open : ∀ t, IsOpen (V_t t) := fun t => (hV₀_open t).inter hΩo
  have hVt_sub : ∀ t, A_M t ⊆ V_t t := fun t _ hx => by
    refine ⟨hV₀_sub t hx, ?_⟩
    rcases hx with ⟨u, hu, rfl⟩
    rw [discCoreMap4D_eq_core (P_cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩]
    exact (P_cap t).core_sub_A (mem_range_self _)
  have hVt_avoid_base : ∀ t, Disjoint (V_t t) (T.Φ '' (T.tower.support ∪ T.L)) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_left.trans subset_union_left)
  have hVt_avoid_col : ∀ t, Disjoint (V_t t) (T.collar.collarMap '' outerCollarClosedHalf) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_right.trans subset_union_left)
  have hVt_avoid_obs : ∀ t, Disjoint (V_t t) OG.obstacleWExt := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right subset_union_right
  have hVt_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s)) := fun _ _ h =>
    (hV₀_pair h).mono inter_subset_left inter_subset_left
  -- Step 3: Simultaneously kink-balance and collar-blend every outlet disk strictly inside `V_t t ⊆ Ω_int`!
  let Ω_clean : Set M := Ω_int ∩ OG.obstacleWExtᶜ
  have hΩclean_open : IsOpen Ω_clean := hΩo.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hΩclean_disj : Disjoint Ω_clean OG.obstacleWExt := disjoint_left.mpr fun _ hx ho => hx.2 ho
  have hOutlet : ∀ t : T.tower.Terminal,
      ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T.tower.terminalBoundary t) T.Φ (D_o t) (U_mod t),
        range F.disc.disc.core ⊆ Ω_int ∧
        (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
    intro t
    have hcore_clean : range (P_cap t).D.disc.core ⊆ Ω_clean := fun x hx =>
      ⟨(P_cap t).core_sub_A hx, fun ho =>
        disjoint_left.mp (P_cap t).D.disc.disjoint_K ((P_cap t).D.disc.range_core_subset hx) ho⟩
    have hFree : ∃ u : Euc2, ‖u‖ < (P_cap t).d ∧ discCoreMap4D (P_cap t).D.disc u ∉ (V_t t)ᶜ :=
      ⟨0, by simpa using (P_cap t).d_pos, not_not.mpr (hVt_sub t ⟨0, mem_ball_zero_iff.mpr (by norm_num), rfl⟩)⟩
    obtain ⟨F, hOut_F, hCore_sub_F, _⟩ :=
      l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift P.orient OG.isClosed_obstacleWExt (P_cap t).D
        (T.tower.terminalBoundary t) T.Φ (D_o t) (U_mod t)
        (hD_diffeo t) (hD_germ t) (hU_open t) (hU_disk t)
        (P_cap t).dp_open (P_cap t).transverse (P_cap t).no_triple
        (P_cap t).Ucol_open (P_cap t).Vcol_open (P_cap t).d_pos (P_cap t).d_lt1
        (P_cap t).R_col_gt1 (P_cap t).ε_col_pos (P_cap t).ann_sub_U
        (P_cap t).Φcol_cd (P_cap t).Φcol_bij (P_cap t).Φcol_maps (P_cap t).Φinv_cd
        (P_cap t).Φ_left (P_cap t).Φ_right (P_cap t).core_match (P_cap t).θ₀
        (P_cap t).A_det (P_cap t).θ₀_cd (P_cap t).θ₀_cos (P_cap t).θ₀_sin
        hΩclean_open hΩclean_disj hcore_clean (hVt_open t).isClosed_compl hFree
    refine ⟨F, ?_, ?_⟩
    · refine hCore_sub_F.trans (union_subset (P_cap t).core_sub_A ?_)
      rintro x ⟨hxΩ, _⟩; exact hxΩ.1
    · intro u hu1
      have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu1.le
      have hmem : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range (P_cap t).D.disc.core ∪ (Ω_clean \ (V_t t)ᶜ) :=
        hCore_sub_F ⟨⟨u, hu_in⟩, (discCoreMap4D_eq_core F.disc.disc ⟨u, hu_in⟩).symm⟩
      rcases hmem with ⟨v, hv⟩ | ⟨_, hv⟩
      · have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        rcases hv_le.eq_or_lt with hv1 | hvlt
        · exfalso
          have hFeq : discCoreMap4D F.disc.disc v.1 = discCoreMap4D (P_cap t).D.disc v.1 :=
            hOut_F v.1 v.2 (hv1 ▸ (P_cap t).d_lt1.le)
          let p_bdy : attachingRegion :=
            ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          have hmem_bdy : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range F.b.map := by
            refine ⟨p_bdy, ?_⟩
            rw [← F.disc.disc.agrees_boundary p_bdy]
            change F.disc.disc.core v = F.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
            rw [← discCoreMap4D_eq_core F.disc.disc v, hFeq, discCoreMap4D_eq_core (P_cap t).D.disc v, hv]
          let p_int : StandardHandle := (⟨u, hu_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hmem_int : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈
              F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            ⟨p_int, mem_ball_zero_iff.mpr hu1, (F.disc.disc.extMap_eq p_int).symm⟩
          exact disjoint_left.mp F.disc.open_disj_bdy hmem_int hmem_bdy
        · rw [← hv]
          exact hVt_sub t ⟨v.1, mem_ball_zero_iff.mpr hvlt, discCoreMap4D_eq_core (P_cap t).D.disc v⟩
      · exact not_not.mp hv
  choose F hF_core hF_int using hOutlet
  let res : SwarmRouteBLevel4Only_ST T Ω_int :=
    { openΩ := hΩo
      chart_carrier_sub := hChart_sub
      D_o := D_o
      U_mod := U_mod
      V_t := V_t
      model_open := hU_open
      model_avoid := hU_avoid
      model_pair := hU_pair
      room_open := hVt_open
      room_avoid := hVt_avoid_base
      room_pair := hVt_pair
      room_collar := hVt_avoid_col
      room_obstacle := hVt_avoid_obs
      F := F
      disk_core := hF_core
      disk_interior := hF_int
      δ := fun _ => 1
      ε := fun _ => 1
      δ_pos := fun _ => zero_lt_one
      ε_pos := fun _ => zero_lt_one }
  refine ⟨res, ?_⟩
  exact union_subset
    (union_subset (hChart_sub.trans subset_union_left) subset_union_right)
    (iUnion_subset fun t => (hF_core t).trans subset_union_left)

/-- **Seam-Relative Cross-Index Assembly from Compact Pre-Carriers (`l4Seam_splitAssembly_of_preCarriers`)**:
Given Codex #3's re-rooted 3-level charts `T k`, open chart/core rooms `A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`,
embedded model outlet disks `D_o k`, and pairwise-disjoint `ε_T`-controlled compact pre-carriers
`swarmL4ActualPreCarrier (T k) (P_cap k)` anchored to locally finite `N_sep k`:
1. Runs `exists_disjoint_controlled_compact_nbhds` on the FULL compact pre-carriers (including
   `range (T k).collar.collarMap`), producing pairwise-disjoint `ε_int`-controlled locally finite
   compact neighborhoods `N_cpt k`,
2. Sets `Ω_int k := interior (N_cpt k) ∩ A_int k` (OPEN, containing `T.Φ '' (tower.support ∪ L)`
   and all Level-4 cores, with `Ω_int k ∪ range (T k).collar.collarMap ⊆ N_cpt k ∩ (N₀ k ∪ OG.obstacleWExtᶜ)`!),
3. Runs `l4Seam_build_level4Only_of_preCaps` strictly inside each `Ω_int k`,
4. Feeds directly into `swarm_level4_only_assembly` to discharge the **exact conclusion of frozen
   `P1BSeparatedGeometricTowerAssemblyV3_v2`** with ZERO `openA` seam obstruction! -/
theorem l4Seam_splitAssembly_of_preCarriers
    {ε_int : ControlRadius}
    (hNsep_lf : LocallyFinite N_sep)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (A_int : OG.κ → Set M)
    (hAint_open : ∀ k, IsOpen (A_int k))
    (hAint_sub : ∀ k, A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ)
    (hChart_A : ∀ k, (T k).Φ '' ((T k).tower.support ∪ (T k).L) ⊆ A_int k)
    (D_o : ∀ k, (T k).tower.Terminal → ambientSelfMap)
    (hD_diffeo : ∀ k t, DiffeoOn (D_o k t) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ k t, SameBoundaryGerm (D_o k t) ((T k).tower.terminalBoundary t).chart)
    (hD_avoid : ∀ k t, Disjoint (D_o k t '' zeroSlice (Metric.ball (0 : ℂ) 1)) ((T k).tower.support ∪ (T k).L))
    (hD_pair : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (D_o k t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
        (D_o k t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1)))
    (P_cap : ∀ k (t : (T k).tower.Terminal), SwarmL4ActualPreOutletCap (T k) (A_int k) t)
    (hCorePair : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2))
    (hPrePair : Pairwise fun k l =>
      Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k)) (swarmL4ActualPreCarrier (T l) (P_cap l)))
    (hPreSmall : ∀ k, HasControlDiameter r (chainControlRadius ε_int 3 (by omega))
      (swarmL4ActualPreCarrier (T k) (P_cap k)))
    (hPreMeet : ∀ k, (swarmL4ActualPreCarrier (T k) (P_cap k) ∩ N_sep k).Nonempty) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let K_pre : OG.κ → Set M := fun k => swarmL4ActualPreCarrier (T k) (P_cap k)
  have hK_lf : LocallyFinite K_pre :=
    l4Disk_locallyFinite_of_controlled_meeting P.continuous_r P.proper_r hNsep_lf hPreSmall hPreMeet
  obtain ⟨N_cpt, _, hN_int, _, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r isClosed_empty
      (fun k => isCompact_swarmL4ActualPreCarrier (T k) (P_cap k))
      (fun _ => disjoint_empty _) hPrePair hK_lf hPreSmall
  let Ω_int : OG.κ → Set M := fun k => interior (N_cpt k) ∩ A_int k
  have hΩo : ∀ k, IsOpen (Ω_int k) := fun k => isOpen_interior.inter (hAint_open k)
  have hChart_Ω : ∀ k, (T k).Φ '' ((T k).tower.support ∪ (T k).L) ⊆ Ω_int k := fun k x hx =>
    ⟨hN_int k (Or.inl (Or.inl hx)), hChart_A k hx⟩
  have hCore_Ω : ∀ k (t : (T k).tower.Terminal), range (P_cap k t).D.disc.core ⊆ Ω_int k := fun k t x hx =>
    ⟨hN_int k (Or.inr (mem_iUnion.mpr ⟨t, hx⟩)), (P_cap k t).core_sub_A hx⟩
  have hBuild : ∀ k, ∃ F : SwarmRouteBLevel4Only_ST (T k) (Ω_int k),
      F.toUniv.carrier ⊆ Ω_int k ∪ range (T k).collar.collarMap := fun k =>
    l4Seam_build_level4Only_of_preCaps (T k) (hΩo k) (hChart_Ω k) (D_o k)
      (hD_diffeo k) (hD_germ k) (hD_avoid k) (hD_pair k)
      (fun t => (P_cap k t).restrictRoom (hCore_Ω k t)) (hCorePair k)
  choose F hF_sub using hBuild
  have hUnion_sub_N : ∀ k, Ω_int k ∪ range (T k).collar.collarMap ⊆ N_cpt k := fun k =>
    union_subset (inter_subset_left.trans interior_subset)
      (fun x hx => interior_subset (hN_int k (Or.inl (Or.inr hx))))
  refine swarm_level4_only_assembly T Ω_int F ?_ ε_int ?_ ?_ ?_
  · intro k
    exact union_subset (inter_subset_right.trans (hAint_sub k))
      ((T k).collar_sub.trans subset_union_left)
  · intro k
    exact (hN_small k).mono (hUnion_sub_N k)
  · exact hN_lf.subset hUnion_sub_N
  · intro k l hkl
    exact (hN_pw hkl).mono ((hF_sub k).trans (hUnion_sub_N k)) ((hF_sub l).trans (hUnion_sub_N l))

end SplitRoomAssembly

/-! ## Section 2 — Repaired `SwarmL4SplitCoreSurgerySeam` → Literal Frozen `hP1B_v3` -/

section RepairedSeam

/-- **Repaired, Non-Vacuous Seam-Relative Frontier #5 Core-Surgery Seam (`SwarmL4SplitCoreSurgerySeam`)**:
Replaces the uninhabitable `openA` clause of `SwarmL4CoreSurgerySeam` with the exact seam-relative
split directly on Codex #3's already-proved Item 1 (`T k : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`):
assumes ONLY embedded model outlet disks `D_o k`, open chart/core rooms `A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`,
and unbalanced, regular, self-transverse, triple-free, body/collar-clear, cross-index pre-carrier-disjoint
`ε_T`-controlled Level-4 pre-caps `P_cap k t` with kink-adjusted angle lifts (`e + 2 s_D k = 0`).
Zero Item 1 assumed again, zero `openA` on `range collar.collarMap`, zero `SwarmLevel4OutletDisk`,
zero `balanced = 0`, zero collar-germ matching, zero `U_mod`/`V_t`/`Ω`! -/
def SwarmL4SplitCoreSurgerySeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (H : OG.κ → C(ClosedD2 × ClosedD2, M))
      (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
        H k (boundaryS1ToD2 z, v) =
          (G_W k).stage1.baseMap
            (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
      (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
      (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
      (_hH_body : ∀ k (v : ClosedD2),
        range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
          range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v)))
      (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
      (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
      (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
      (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
      (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
      (_hW_open : ∀ k, IsOpen (W k))
      (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
      (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
      (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
      (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
      (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
      (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
      (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
      (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
      (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
      (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
      (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
      (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
      (_hCA_disj : ∀ k j, Disjoint
        ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening)
      (_hCB_disj : ∀ k j, Disjoint
        ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening)
      (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
        ⊆ interior (N₀ k))
      (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
        ⊆ interior (N₀ k))
      (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hNlf : LocallyFinite N₀)
      (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
        ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
      (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2, M))
      (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
      (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
      (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
      (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
      (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
        range (E.cap j.1 j.2).disc.framing)),
      ∃ (T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
        (A_int : OG.κ → Set M)
        (D_o : ∀ k, (T k).tower.Terminal → ambientSelfMap)
        (P_cap : ∀ k (t : (T k).tower.Terminal), SwarmL4ActualPreOutletCap (T k) (A_int k) t),
        (∀ k, IsOpen (A_int k)) ∧
        (∀ k, A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
        (∀ k, (T k).Φ '' ((T k).tower.support ∪ (T k).L) ⊆ A_int k) ∧
        (∀ k t, DiffeoOn (D_o k t) (zeroSlice closedUnitDisk)) ∧
        (∀ k t, SameBoundaryGerm (D_o k t) ((T k).tower.terminalBoundary t).chart) ∧
        (∀ k t, Disjoint (D_o k t '' zeroSlice (Metric.ball (0 : ℂ) 1)) ((T k).tower.support ∪ (T k).L)) ∧
        (∀ k, Pairwise fun t₁ t₂ =>
          Disjoint (D_o k t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
            (D_o k t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1))) ∧
        (∀ k, Pairwise fun t₁ t₂ =>
          Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
            (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2)) ∧
        Pairwise (fun k l =>
          Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k)) (swarmL4ActualPreCarrier (T l) (P_cap l))) ∧
        (∀ k, HasControlDiameter r ε_T (swarmL4ActualPreCarrier (T k) (P_cap k))) ∧
        (∀ k, (swarmL4ActualPreCarrier (T k) (P_cap k) ∩ N_sep k).Nonempty)

/-- **Split Core-Seam → Literal Frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`**! -/
theorem l4Seam_P1B_assembly_of_splitCoreSeam (hSeam : SwarmL4SplitCoreSurgerySeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  obtain ⟨T, A_int, D_o, P_cap, hAo, hAsub, hCh, hDd, hDg, hDav, hDp, hCP, hPreP, hPreS, hPreM⟩ :=
    hSeam ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
      W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
      CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
      D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  exact l4Seam_splitAssembly_of_preCarriers E.N_sep_lf T A_int hAo hAsub hCh D_o
    hDd hDg hDav hDp P_cap hCP hPreP hPreS hPreM

/-- **Split Core-Seam + Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`) → Frozen `hP1B_v3`**! -/
theorem l4Seam_hP1B_v3_of_splitCoreSeam
    (hSep : P1BHeight2CoreCapSeparationV3_v2) (hSeam : SwarmL4SplitCoreSurgerySeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep (l4Seam_P1B_assembly_of_splitCoreSeam hSeam)

end RepairedSeam

/-! ## Section 3 — Level-4 Scale Bounds & Adaptive 2-Round `r`-Shell Cross-Index Separation -/

section AdaptiveLevel4Shells

/-- Helper: if `ρ ≤ (ccr δ N₁) / C` with `C * (4 * N₁) ≥ 1280`, then `ρ ≤ sepBaseRadius δ / 20`! -/
private lemma l4Seam_le_sepBase_div20_of_ccr_div
    {δ ρ : ControlRadius} {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {C : ℝ} (hC : 0 < C)
    (h1280 : (1280 : ℝ) ≤ C * (4 * (N₁ : ℝ)))
    (hρ : ∀ x, ρ x ≤ chainControlRadius δ N₁ hN₁ x / C) (x : HalfLine) :
    ρ x ≤ sepBaseRadius δ x / 20 := by
  have h1 : (20 : ℝ) * ρ x ≤ sepBaseRadius δ x := by
    unfold sepBaseRadius chainControlRadius
    change 20 * ρ x ≤ infConvFun δ (4 * ((16 : ℕ) : ℝ)) (1 / (4 * ((16 : ℕ) : ℝ))) x
    have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
    rw [h64]
    refine le_ciInf fun z => ?_
    have hN1_pos : (0 : ℝ) < 4 * (N₁ : ℝ) := by positivity
    have hρx : ρ x ≤ (δ z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z) / C :=
      (hρ x).trans (div_le_div_of_nonneg_right
        (infConvFun_le δ hN1_pos (by positivity) x z) hC.le)
    have hmul : 20 * ρ x ≤ δ z / (C * (4 * (N₁ : ℝ)) / 20) +
        (1 / (C * (4 * (N₁ : ℝ)) / 20)) * dist x z := by
      have hCN : C * (4 * (N₁ : ℝ)) ≠ 0 := (mul_pos hC hN1_pos).ne'
      have h1' : (δ z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z) / C =
          (δ z + dist x z) / (C * (4 * (N₁ : ℝ))) := by field_simp [hC.ne', hN1_pos.ne']
      have h2' : δ z / (C * (4 * (N₁ : ℝ)) / 20) +
          (1 / (C * (4 * (N₁ : ℝ)) / 20)) * dist x z =
          20 * ((δ z + dist x z) / (C * (4 * (N₁ : ℝ)))) := by field_simp [hCN]
      rw [h2', ← h1']; linarith
    have h64_le : (64 : ℝ) ≤ C * (4 * (N₁ : ℝ)) / 20 := by linarith
    refine hmul.trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_left (δ.pos z).le (by norm_num) h64_le
    · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h64_le) dist_nonneg
  linarith

/-- **Level-4 Control-Radius Adaptive Shell Scale Bounds (`l4Seam_level4_controlRadius_shell_bounds`)**:
In the Frontier #5 V2 control-radius chain, ALL of `gropeHeightRaisingRadius δ_out`, `δ_out`, `η₀`,
and `chainControlRadius η_fill 3` sit strictly below `sepBaseRadius ε_T / 20`, AND `η_fill` sits
strictly below `sepBaseRadius ε_int / 20`! -/
theorem l4Seam_level4_controlRadius_shell_bounds (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, chainControlRadius η_fill 3 (by omega) t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, η₀ t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, gropeHeightRaisingRadius δ_out t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, η_fill t ≤ sepBaseRadius ε_int t / 20) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have hηf3 : ∀ t, chainControlRadius η_fill 3 (by omega) t ≤ sepBaseRadius ε_T t / 20 := by
    intro t
    refine l4Seam_le_sepBase_div20_of_ccr_div (δ := ε_T) (N₁ := 3) (by omega) (C := 192)
      (by norm_num) (by norm_num) (fun x => ?_) t
    have h1 := chainControlRadius_le η_fill (N := 3) (by omega) x
    have h2 := chainControlRadius_le ε₁ (N := 4) (by omega) x
    norm_num at h1 h2
    linarith
  have hη₀ : ∀ t, η₀ t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans (hηf3 t)
  have hδout : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans (hη₀ t)
  have hgrope : ∀ t, gropeHeightRaisingRadius δ_out t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    ((l4Disk_controlRadius_chain_bounds ε).1 t).trans (hδout t)
  have hηfill_int : ∀ t, η_fill t ≤ sepBaseRadius ε_int t / 20 := by
    intro t
    refine l4Seam_le_sepBase_div20_of_ccr_div (δ := ε_int) (N₁ := 3) (by omega) (C := 192)
      (by norm_num) (by norm_num) (fun x => ?_) t
    have h1 := chainControlRadius_le ε₁ (N := 4) (by omega) x
    have h2 := chainControlRadius_le ε_T (N := 3) (by omega) x
    norm_num at h1 h2
    linarith
  exact ⟨hηf3, hη₀, hδout, hgrope, hηfill_int⟩

/-- **Generalized Adaptive Shell Inclusion (`l4Seam_small_set_subset_sepShellBand_of_le_div20`)**:
For ANY control radii `δ ρ` with `∀ t, ρ t ≤ sepBaseRadius δ t / 20`, every `ρ`-controlled set `S`
containing `x` lies inside `r ⁻¹' sepShellBand δ (sepShellIdx δ (r x))`! -/
theorem l4Seam_small_set_subset_sepShellBand_of_le_div20
    {M : Type*} {r : M → HalfLine} {δ ρ : ControlRadius}
    (hρ : ∀ t, ρ t ≤ sepBaseRadius δ t / 20)
    {S : Set M} (hS : HasControlDiameter r ρ S) {x : M} (hx : x ∈ S) :
    S ⊆ r ⁻¹' sepShellBand δ (sepShellIdx δ (r x)) := by
  intro y hy
  set m := sepShellIdx δ (r x)
  obtain ⟨hlo_x, hhi_x⟩ := sepShellIdx_spec δ (r x)
  have hrb := (sepBaseRadius_on_shell_bounds δ m hlo_x hhi_x.le).2
  have hd : |(r x).1 - (r y).1| < ρ (r x) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS x hx y hy
  have h20 := hρ (r x)
  have hpos := (sepBaseRadius δ).pos (sepShellPt δ m)
  have hbd : |(r x).1 - (r y).1| < sepShellWidth δ m / 16 := by
    unfold sepShellWidth; linarith
  have habs := abs_lt.mp hbd
  have hlo : (sepShellPt δ m).1 - sepShellWidth δ m / 16 < (r y).1 := by linarith
  have hhi : (r y).1 < (sepShellPt δ (m + 1)).1 + sepShellWidth δ m / 16 := by linarith
  have hwp := sepShellWidth_pos δ m
  change r y ∈ sepShellBand δ m
  unfold sepShellBand
  split_ifs with hev
  · have hm : 2 * (m / 2) = m := by omega
    exact ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  · have hm : 2 * (m / 2) + 1 = m := by omega
    have hm2 : 2 * (m / 2) + 2 = m + 1 := by omega
    have hm3 : 2 * (m / 2) + 3 = m + 2 := by omega
    have hp0 := sepShellPt_succ δ (2 * (m / 2))
    have hp2 := sepShellPt_succ δ (m + 1)
    have hw0 := sepShellWidth_step_bounds δ (2 * (m / 2))
    have hw1 := sepShellWidth_pos δ (m + 1)
    have hwm := sepShellWidth_step_bounds δ m
    refine ⟨?_, ?_⟩
    · rw [hm] at hp0 hw0; linarith
    · rw [hm2, hm3]; linarith

section Level4ShellBatching

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Level-4 adaptive `r`-shell index at arbitrary target scale `δ_shell` (e.g. `ε_T`). -/
def l4SeamShell (δ_shell : ControlRadius) (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) : ℕ :=
  sepShellIdx δ_shell (r (sepGropeAnchor OG k))

/-- Every Level-4 `δ_shell`-shell fiber `{k : OG.κ | l4SeamShell δ_shell OG k = m}` is finite! -/
theorem l4Seam_level4_shell_fiber_finite
    (δ_shell : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (m : ℕ) :
    {k : OG.κ | l4SeamShell δ_shell OG k = m}.Finite := by
  let R : ℝ := (sepShellPt δ_shell (m + 1)).1
  have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
    have hImg : (Subtype.val : HalfLine → ℝ) '' {z : HalfLine | z.1 ≤ R} = Set.Icc (0 : ℝ) R := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h0, hR⟩; exact ⟨⟨t, h0⟩, hR, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := Topology.IsInducing.subtypeVal
    exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)
  have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) := by
    have hmem : r ⁻¹' {z : HalfLine | z.1 ≤ R}ᶜ ∈ Filter.cocompact M :=
      P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩)
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp hmem
    exact hC_cpt.of_isClosed_subset (hH_cpt.isClosed.preimage P.continuous_r)
      (fun x hx => by_contra fun hxC => hC_sub hxC hx)
  have hfin : {k : OG.κ | (N₀ k ∩ (r ⁻¹' {z : HalfLine | z.1 ≤ R})).Nonempty}.Finite := by
    have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {k : OG.κ | (N₀ k ∩ U).Nonempty}.Finite := by
      intro x
      obtain ⟨t, ht, htf⟩ := hNlf x
      obtain ⟨U, hUt, hUo, hxU⟩ := _root_.mem_nhds_iff.mp ht
      exact ⟨U, hUo, hxU, htf.subset fun k ⟨y, hyN, hyU⟩ => ⟨y, hyN, hUt hyU⟩⟩
    choose U hUo hxU hUf using hcov
    obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
    refine (s.finite_toSet.biUnion fun x _ => hUf x).subset ?_
    rintro k ⟨y, hyN, hyK⟩
    rcases mem_iUnion₂.mp (hs hyK) with ⟨x, hxs, hyU⟩
    exact mem_iUnion₂.mpr ⟨x, hxs, y, hyN, hyU⟩
  refine hfin.subset fun k hk => ?_
  refine ⟨sepGropeAnchor OG k, hGW_sub k (sepGropeAnchor_mem_carrier G_W k), ?_⟩
  have hspec := (sepShellIdx_spec δ_shell (r (sepGropeAnchor OG k))).2
  change (r (sepGropeAnchor OG k)).1 ≤ (sepShellPt δ_shell (m + 1)).1
  have hkm : sepShellIdx δ_shell (r (sepGropeAnchor OG k)) = m := hk
  rw [← hkm]; exact hspec.le

/-- **Automatic Global Cross-Index Pre-Carrier Disjointness from Overlapping-Shell Neighbors**:
If every index `k`'s pre-carrier `K_pre k` sits inside its Level-4 shell band
`r ⁻¹' sepShellBand δ_shell (l4SeamShell δ_shell OG k)`, then:
1. Every `K_pre k` automatically has `HasControlDiameter r δ_shell (K_pre k)`,
2. Every non-adjacent shell pair (`sepShellLast m < sepShellFirst n`) is AUTOMATICALLY disjoint,
3. Global `Pairwise (Disjoint on K_pre)` holds as soon as overlapping-shell neighbors are disjoint! -/
theorem l4Seam_preCarrier_pairwise_of_shell_neighbors
    (δ_shell : ControlRadius) (K_pre : OG.κ → Set M)
    (hBand : ∀ k, K_pre k ⊆ r ⁻¹' sepShellBand δ_shell (l4SeamShell δ_shell OG k))
    (hNear : ∀ k l, k ≠ l →
      sepShellFirst (l4SeamShell δ_shell OG k) ≤ sepShellLast (l4SeamShell δ_shell OG l) →
      sepShellFirst (l4SeamShell δ_shell OG l) ≤ sepShellLast (l4SeamShell δ_shell OG k) →
      Disjoint (K_pre k) (K_pre l)) :
    (∀ k, HasControlDiameter r δ_shell (K_pre k)) ∧
    Pairwise (fun k l => Disjoint (K_pre k) (K_pre l)) := by
  refine ⟨fun k => (hasControlDiameter_sepShellBand δ_shell (l4SeamShell δ_shell OG k)).mono (hBand k),
    fun k l hne => ?_⟩
  by_cases h1 : sepShellLast (l4SeamShell δ_shell OG k) < sepShellFirst (l4SeamShell δ_shell OG l)
  · have hd := sepShellBand_disjoint_of_last_lt_first δ_shell h1
    exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hd (hBand k hx) (hBand l hy)
  · by_cases h2 : sepShellLast (l4SeamShell δ_shell OG l) < sepShellFirst (l4SeamShell δ_shell OG k)
    · have hd := sepShellBand_disjoint_of_last_lt_first δ_shell h2
      exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp hd (hBand l hy) (hBand k hx)
    · exact hNear k l hne (le_of_not_gt h2) (le_of_not_gt h1)

/-- **2-Round Even/Odd Adaptive `r`-Shell Cross-Index Pre-Carrier Assembly (`l4Seam_evenOdd_crossIndex_assembly`)**:
Reduces the ENTIRE cross-index separation & frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`
conclusion on Codex #3's re-rooted 3-level charts `T k` strictly to TWO finite-batch rounds:
- **Round 0 (Even shells `2*q`)**: For each even shell `q : ℕ` (a FINITE fiber `F_even q`!),
  supply within-band pre-caps inside `r ⁻¹' sepEvenBand ε_T q` that are pairwise pre-carrier
  disjoint within `F_even q` (different even shells `q ≠ q'` are AUTOMATICALLY disjoint because
  `sepEvenBand ε_T q` are pairwise disjoint!).
- **Round 1 (Odd shells `2*q + 1`)**: For each odd shell `q : ℕ` (a FINITE fiber `F_odd q`!),
  supply within-band pre-caps inside `r ⁻¹' sepOddBand ε_T q` avoiding the already-frozen
  even pre-carriers and adjacent odd shell `2*(q+1)+1` (or avoiding `sepEvenBand` + within-band
  disjointness for `|q₁ - q₂| ≤ 1`)!
In particular, if odd-shell `2*q + 1` pre-carriers are pairwise disjoint inside each `F_odd q`,
avoid all even pre-carriers, and avoid neighboring odd shells `2*(q-1)+1, 2*(q+1)+1`, then
global `Pairwise (Disjoint on swarmL4ActualPreCarrier)` and the full frozen assembly hold
UNCONDITIONALLY! -/
theorem l4Seam_evenOdd_crossIndex_assembly
    {ε_int : ControlRadius}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNsep_sup : ∀ k, N₀ k ⊆ N_sep k)
    (hNsep_lf : LocallyFinite N_sep)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (A_int : OG.κ → Set M)
    (hAint_open : ∀ k, IsOpen (A_int k))
    (hAint_sub : ∀ k, A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ)
    (hChart_A : ∀ k, (T k).Φ '' ((T k).tower.support ∪ (T k).L) ⊆ A_int k)
    (D_o : ∀ k, (T k).tower.Terminal → ambientSelfMap)
    (hD_diffeo : ∀ k t, DiffeoOn (D_o k t) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ k t, SameBoundaryGerm (D_o k t) ((T k).tower.terminalBoundary t).chart)
    (hD_avoid : ∀ k t, Disjoint (D_o k t '' zeroSlice (Metric.ball (0 : ℂ) 1)) ((T k).tower.support ∪ (T k).L))
    (hD_pair : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (D_o k t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
        (D_o k t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1)))
    (P_cap : ∀ k (t : (T k).tower.Terminal), SwarmL4ActualPreOutletCap (T k) (A_int k) t)
    (hCorePair : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2))
    (hBand : ∀ k, swarmL4ActualPreCarrier (T k) (P_cap k) ⊆
      r ⁻¹' sepShellBand (chainControlRadius ε_int 3 (by omega))
        (l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG k))
    -- Round 0: Within each finite even shell `2 * q`, pre-carriers are pairwise disjoint:
    (hEven_same : ∀ (q : ℕ) (k l : OG.κ),
      l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG k = 2 * q →
      l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG l = 2 * q →
      k ≠ l →
      Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k)) (swarmL4ActualPreCarrier (T l) (P_cap l)))
    -- Round 1A: Each odd-shell pre-carrier avoids the two neighboring even shells `2 * q` and `2 * q + 2`:
    (hOdd_even : ∀ (q : ℕ) (k l : OG.κ),
      l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG k = 2 * q + 1 →
      (l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG l = 2 * q ∨
        l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG l = 2 * q + 2) →
      Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k)) (swarmL4ActualPreCarrier (T l) (P_cap l)))
    -- Round 1B: Each odd-shell pre-carrier avoids its own shell and adjacent odd shell `2 * (q + 1) + 1`:
    (hOdd_odd : ∀ (q : ℕ) (k l : OG.κ),
      l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG k = 2 * q + 1 →
      (l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG l = 2 * q + 1 ∨
        l4SeamShell (chainControlRadius ε_int 3 (by omega)) OG l = 2 * q + 3) →
      k ≠ l →
      Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k)) (swarmL4ActualPreCarrier (T l) (P_cap l))) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  let K_pre : OG.κ → Set M := fun k => swarmL4ActualPreCarrier (T k) (P_cap k)
  obtain ⟨hPreSmall, hPrePair⟩ :=
    l4Seam_preCarrier_pairwise_of_shell_neighbors ε_T K_pre hBand (by
      intro k l hne h1 h2
      set m := l4SeamShell ε_T OG k
      set n := l4SeamShell ε_T OG l
      unfold sepShellFirst sepShellLast at h1 h2
      obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' m <;>
      obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' n
      · -- Both even: `q = p`, discharged by `hEven_same`!
        have hqp : q = p := by omega
        subst hqp; exact hEven_same q k l hq hp hne
      · -- `k` even (`2q`), `l` odd (`2p + 1`): `m = 2p` or `m = 2p + 2`!
        have hcase : m = 2 * p ∨ m = 2 * p + 2 := by omega
        exact (hOdd_even p l k hp hcase).symm
      · -- `k` odd (`2q + 1`), `l` even (`2p`): `n = 2q` or `n = 2q + 2`!
        have hcase : n = 2 * q ∨ n = 2 * q + 2 := by omega
        exact hOdd_even q k l hq hcase
      · -- Both odd (`2q + 1`, `2p + 1`): `p = q`, `p = q + 1`, or `q = p + 1`!
        have hcase : (n = 2 * q + 1 ∨ n = 2 * q + 3) ∨ m = 2 * p + 3 := by omega
        rcases hcase with hkl | hlk
        · exact hOdd_odd q k l hq hkl hne
        · exact (hOdd_odd p l k hp (Or.inr hlk) hne.symm).symm)
  have hPreMeet : ∀ k, (K_pre k ∩ N_sep k).Nonempty := fun k =>
    ⟨sepGropeAnchor OG k, Or.inl (sepGropeAnchor_mem_actualBaseCarrier (T k)),
      hNsep_sup k (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))⟩
  exact l4Seam_splitAssembly_of_preCarriers hNsep_lf T A_int hAint_open hAint_sub hChart_A D_o
    hD_diffeo hD_germ hD_avoid hD_pair P_cap hCorePair hPrePair hPreSmall hPreMeet

end Level4ShellBatching

end AdaptiveLevel4Shells

/-! ## Section 4 — Finite-Batch Core Separation, Proper Thinning & Zero-Winding Pre-Cap Packaging -/

section FiniteBatchAndPackaging

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Finite-Batch Core Separation (`l4Seam_finiteBatch_separate`)**:
Given a finite batch `J` of regular, self-transverse caps `C : ∀ j, SmoothCap4D (b j)` inside an
open obstacle-free working room `N_win` with boundaries avoiding foreign framings, runs
`l4Disk_pushDown_separate_within_tower` (`sepFinite_batchedCorePush`) to produce pairwise
core-disjoint caps `G : ∀ j, SmoothCap4D (b j)` inside `N_win` with all self-intersections
strictly in the open disk (`‖u‖ < 1 ∧ ‖v‖ < 1`) and all boundaries fixed pointwise! -/
theorem l4Seam_finiteBatch_separate
    (orient : SmoothOrientation4D M) {K : Set M}
    {J : Type} [Finite J] (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    {N_win : Set M} (hN_open : IsOpen N_win) (hN_disj : Disjoint N_win K)
    (hCN : ∀ j, range (C j).disc.framing ⊆ N_win)
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (hSelf : ∀ i (x y : ClosedD2), x ≠ y → (C i).disc.core x = (C i).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc)
        (discCoreMap4D (C i).disc) x.1 y.1 ≠ 0) :
    ∃ (E G : ∀ j, SmoothCap4D (b j)) (Φ : J → SmoothDiffeo4D M),
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      Pairwise (fun i j => Disjoint (range (G i).disc.core) (range (G j).disc.core)) ∧
      (∀ j, range (G j).disc.framing ⊆ N_win) ∧
      (∀ j x, x ∉ N_win → Φ j x = x) ∧
      (∀ j (p : attachingRegion), Φ j ((b j).map p) = (b j).map p) ∧
      (∀ j p, (G j).disc.framing p = Φ j ((E j).disc.framing p)) ∧
      (∀ j u, (G j).disc.core u = Φ j ((E j).disc.core u)) ∧
      (∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D (G j).disc u = discCoreMap4D (G j).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  classical
  obtain ⟨E, G, Φ, hEsub, hPw, hGN, hOut, hBdyFix, hFr, hCo, _⟩ :=
    l4Disk_pushDown_separate_within_tower orient b C hN_open hN_disj hCN hBdy hSelf
  refine ⟨E, G, Φ, hEsub, hPw, hGN, hOut, hBdyFix, hFr, hCo, ?_⟩
  -- Deduce `dp_open` from `SmoothCap4D.open_disj_bdy` and `FramedDiskBoundary.isEmbedding`:
  intro j u hu v hv huv hEq
  rw [discCoreMap4D_eq_core (G j).disc ⟨u, hu⟩, discCoreMap4D_eq_core (G j).disc ⟨v, hv⟩] at hEq
  have hlt_u : ‖u‖ < 1 := by
    by_contra hnu
    have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hnu)
    have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    rcases hv_le.eq_or_lt with hv1 | hvlt
    · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      have hbm : (b j).map pu = (b j).map pv := by
        rw [← (G j).disc.agrees_boundary pu, ← (G j).disc.agrees_boundary pv]; exact hEq
      exact huv (congrArg (fun p : attachingRegion => p.1.1.1) ((b j).isEmbedding.injective hbm))
    · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hmem_bdy : (G j).disc.core ⟨v, hv⟩ ∈ range (b j).map :=
        ⟨pu, ((G j).disc.agrees_boundary pu).symm.trans hEq⟩
      have hmem_int : (G j).disc.core ⟨v, hv⟩ ∈ (G j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hvlt, rfl⟩
      exact disjoint_left.mp (G j).open_disj_bdy hmem_int hmem_bdy
  have hlt_v : ‖v‖ < 1 := by
    by_contra hnv
    have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hnv)
    let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
    have hmem_bdy : (G j).disc.core ⟨u, hu⟩ ∈ range (b j).map :=
      ⟨pv, ((G j).disc.agrees_boundary pv).symm.trans hEq.symm⟩
    have hmem_int : (G j).disc.core ⟨u, hu⟩ ∈ (G j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt_u, rfl⟩
    exact disjoint_left.mp (G j).open_disj_bdy hmem_int hmem_bdy
  exact ⟨hlt_u, hlt_v⟩

omit [SecondCountableTopology M] in
/-- **Finite-Batch Proper Thinning (`l4Seam_finiteBatch_properThin`)**:
Applies `l4Disk_properThin_level4_cap` across an arbitrary index family `J` to thin every cap's
open-base framing into its assigned open room `V j`, preserving `discCoreMap4D`, `dp_open`,
`transverse`, `no_triple`, `discSelfInterSignSum`, and outer collar framing identically! -/
theorem l4Seam_finiteBatch_properThin
    (orient : SmoothOrientation4D M) {K : Set M} {J : Type}
    (b : J → FramedDiskBoundary M K) (C : ∀ j, SmoothCap4D (b j))
    (V : J → Set M) (hVo : ∀ j, IsOpen (V j))
    (hCore : ∀ j (u : ClosedD2), (u : Euc2) ∈ OpenD2 → (C j).disc.core u ∈ V j)
    (r_col : J → ℝ) (hrcol : ∀ j, r_col j < 1)
    (hCollar : ∀ j (p : StandardHandle), r_col j ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → (C j).disc.framing p ∈ V j)
    (h_dp_open : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C j).disc) (discCoreMap4D (C j).disc) u v)
    (h_no_triple : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc w → u = v ∨ u = w ∨ v = w) :
    ∃ D : ∀ j, SmoothCap4D (b j),
      (∀ j, range (D j).disc.framing ⊆ range (C j).disc.framing) ∧
      (∀ j, (D j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V j) ∧
      (∀ j, discCoreMap4D (D j).disc = discCoreMap4D (C j).disc) ∧
      (∀ j, discSelfInterSignSum orient (D j).disc = discSelfInterSignSum orient (C j).disc) ∧
      (∀ j, ∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ →
        (D j).disc.framing p = (C j).disc.framing p) := by
  classical
  have hEach : ∀ j : J,
      ∃ D : SmoothCap4D (b j),
        range D.disc.framing ⊆ range (C j).disc.framing ∧
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V j ∧
        discCoreMap4D D.disc = discCoreMap4D (C j).disc ∧
        discSelfInterSignSum orient D.disc = discSelfInterSignSum orient (C j).disc ∧
        ∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ →
          D.disc.framing p = (C j).disc.framing p := fun j => by
    obtain ⟨D, h1, h2, h3, _, _, _, h4, h5⟩ :=
      l4Disk_properThin_level4_cap orient (C j) (hVo j) (hCore j) (r_col j) (hrcol j) (hCollar j)
        (h_dp_open j) (h_tr j) (h_no_triple j)
    exact ⟨D, h1, h2, h3, h4, h5⟩
  choose D h1 h2 h3 h4 h5 using hEach
  exact ⟨D, h1, h2, h3, h4, h5⟩

/-- Elementary 2×2 Cramer's-rule injectivity on `Euc2` (zero `whnf` overhead). -/
private lemma l4Seam_euc2_ne_zero_of_det_ne_zero (A : Euc2 →L[ℝ] Euc2)
    (hdet : LinearMap.det A.toLinearMap ≠ 0) {v : Euc2} (hv : v ≠ 0) : A v ≠ 0 := by
  intro h0
  have hdet_eq : LinearMap.det A.toLinearMap =
      A (euc2BasisFun 0) 0 * A (euc2BasisFun 1) 1 -
      A (euc2BasisFun 0) 1 * A (euc2BasisFun 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.toLinearMap,
      Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, euc2BasisFun, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    ring
  have hv_decomp : v = v 0 • euc2BasisFun 0 + v 1 • euc2BasisFun 1 := by
    ext i; fin_cases i <;> simp [euc2BasisFun, EuclideanSpace.basisFun_apply]
  have hA0 : v 0 * A (euc2BasisFun 0) 0 + v 1 * A (euc2BasisFun 1) 0 = 0 := by
    have h := congrArg (fun z : Euc2 => z 0) h0
    rw [hv_decomp, map_add, map_smul, map_smul] at h
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hA1 : v 0 * A (euc2BasisFun 0) 1 + v 1 * A (euc2BasisFun 1) 1 = 0 := by
    have h := congrArg (fun z : Euc2 => z 1) h0
    rw [hv_decomp, map_add, map_smul, map_smul] at h
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hd_ne : A (euc2BasisFun 0) 0 * A (euc2BasisFun 1) 1 -
      A (euc2BasisFun 0) 1 * A (euc2BasisFun 1) 0 ≠ 0 := hdet_eq ▸ hdet
  have hv0 : v 0 = 0 := by
    have hm : v 0 * (A (euc2BasisFun 0) 0 * A (euc2BasisFun 1) 1 -
        A (euc2BasisFun 0) 1 * A (euc2BasisFun 1) 0) = 0 := by
      linear_combination A (euc2BasisFun 1) 1 * hA0 - A (euc2BasisFun 1) 0 * hA1
    exact (mul_eq_zero.mp hm).resolve_right hd_ne
  have hv1 : v 1 = 0 := by
    have hm : v 1 * (A (euc2BasisFun 0) 0 * A (euc2BasisFun 1) 1 -
        A (euc2BasisFun 0) 1 * A (euc2BasisFun 1) 0) = 0 := by
      linear_combination A (euc2BasisFun 0) 0 * hA1 - A (euc2BasisFun 0) 1 * hA0
    exact (mul_eq_zero.mp hm).resolve_right hd_ne
  apply hv; ext i; fin_cases i
  · exact hv0
  · exact hv1

private lemma l4Seam_cross_contDiffOn_circlePow_rot
    (N : ℤ) {d R : ℝ} (hd0 : 0 < d) :
    ContDiffOn ℝ ∞ (fun u : Euc2 =>
      l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
        (euc2BasisFun 0)) {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} := by
  have hpow : ∀ (n : ℕ) (w : ℂ), ContDiffAt ℝ ∞ (fun z : ℂ => z ^ n) w := fun n w => by
    induction n with
    | zero => simpa only [pow_zero] using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) w)
    | succ k ih =>
      have hmul : ContDiffAt ℝ ∞ (fun z : ℂ => (ContinuousLinearMap.mul ℝ ℂ) (z ^ k) z) w :=
        ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contDiffAt).comp w
          (ih.prodMk contDiffAt_id)
      simpa only [pow_succ, ContinuousLinearMap.mul_apply'] using hmul
  have hC : ContDiffOn ℝ ∞ (fun u : Euc2 =>
      (OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
      {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} := by
    intro u hu
    have hne : complexToEuc2CLE_A8.symm u ≠ 0 := by
      rw [← norm_pos_iff, complexToEuc2CLE_A8_symm_norm]; linarith [hu.1]
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w)) (complexToEuc2CLE_A8.symm u) :=
      ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id
    have hunit_ne : ((‖complexToEuc2CLE_A8.symm u‖⁻¹ : ℝ) • complexToEuc2CLE_A8.symm u) ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      norm_num
    have hzpow : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ N) ((‖complexToEuc2CLE_A8.symm u‖⁻¹ : ℝ) • complexToEuc2CLE_A8.symm u) := by
      cases N with
      | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n _
      | negSucc n =>
        have hEq : (fun z : ℂ => z ^ Int.negSucc n) = fun z : ℂ => (z ^ (n + 1))⁻¹ := by
          funext z; exact zpow_negSucc z n
        rw [hEq]
        exact (hpow (n + 1) _).inv (pow_ne_zero (n + 1) hunit_ne)
    have hcd : ContDiffAt ℝ ∞ (fun w : ℂ => (((‖w‖⁻¹ : ℝ) • w) ^ N)) (complexToEuc2CLE_A8.symm u) :=
      ContDiffAt.comp (g := fun s : ℂ => s ^ N) (f := fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w)) _ hzpow hnorm_cd
    have hrad_cd : ContDiffAt ℝ ∞ (fun w : ℂ => (OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection w)).val) (complexToEuc2CLE_A8.symm u) := by
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      rw [OAIBridge.circlePow_val]; congr 1
      simp only [OAI.DifferentialTopology.radialDirection, dite_eq_left hw, OAI.DifferentialTopology.normalize]
    exact (hrad_cd.comp u complexToEuc2CLE_A8.symm.contDiff.contDiffAt).contDiffWithinAt
  have hEq : (fun u : Euc2 =>
      l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (euc2BasisFun 0)) =
      fun u => complexToEuc2CLE_A8
        ((OAIBridge.circlePow N
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val *
          complexToEuc2CLE_A8.symm (euc2BasisFun 0)) := by
    funext u; rfl
  rw [hEq]
  exact complexToEuc2CLE_A8.contDiff.comp_contDiffOn (hC.mul contDiffOn_const)

omit [SecondCountableTopology M] in
/-- **Automatic Orientation Alignment & Kink-Adjusted Winding Extraction (`l4Seam_orient_and_extract_winding`)**:
Given ANY `SmoothCap4D b` whose core maps into a collar chart inverse `(V_col, Φ_inv)` with
invertible normal block on `{d < ‖u‖ < R}`, automatically:
1. Aligns the normal-block determinant to `> 0` everywhere on `{d < ‖u‖ < R}` (leaving `D` or
   applying `D.flipV`, preserving `discCoreMap4D`, `range core`, and `range framing` identically),
2. Extracts the exact integer kink-adjusted winding number `w : ℤ` of the rotated normal column
   `A_adj(u) (euc2BasisFun 0)` together with a shrunken annulus `{d' < ‖u‖ < R'}` and a `C^∞`
   real angle lift `θ₀`! -/
theorem l4Seam_orient_and_extract_winding
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    {V_col : Set M} {Φ_inv : M → Euc4} (hVcol_o : IsOpen V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R)
    (hMaps : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col)
    (hDet_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0) :
    ∃ (b' : FramedDiskBoundary M K) (D' : SmoothCap4D b') (w : ℤ) (d' R' : ℝ) (θ₀ : Euc2 → ℝ),
      discCoreMap4D D'.disc = discCoreMap4D D.disc ∧
      range D'.disc.core = range D.disc.core ∧
      range D'.disc.framing = range D.disc.framing ∧
      d ≤ d' ∧ d' < 1 ∧ 1 < R' ∧ R' ≤ R ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d' < ‖u‖ ∧ ‖u‖ < R'} ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        let N : ℤ := 2 * (frameOrientSign4D orient D'.disc.extMap * (-discSelfInterSignSum orient D'.disc))
        let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
          (l4Disk_complexMulCLM ((OAIBridge.circlePow N
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
        let G := l4Disk_complexMulCLM
          ((OAIBridge.circlePow (-w)
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
          (A_adj (euc2BasisFun 0))
        Real.cos (θ₀ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
        Real.sin (θ₀ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2)) := by
  obtain ⟨b', D', hCoreEq, hRangeCore, hRangeFr, hDetPos⟩ :=
    l4Seam_flipV_positive_det D hVcol_o hΦinv_cd hd0 hd1 hR1 hMaps hDet_ne
  let N : ℤ := 2 * (frameOrientSign4D orient D'.disc.extMap * (-discSelfInterSignSum orient D'.disc))
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  let W_H : Set Euc4 := D'.disc.extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage D'.disc.contMDiff_extMap.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D'.disc.extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp
      (hΦinv_cd.comp D'.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hAnn_WH : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => by
    change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
    have h1 : discCoreMap4D D'.disc u = discCoreMap4D D.disc u := congrFun hCoreEq u
    change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = D.disc.extMap (euc2ProdToEuc4 (u, 0)) at h1
    rw [h1]; exact hMaps u hu.1 hu.2
  have hNB_cd := l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  let F : Euc2 → Euc2 := fun u =>
    ((normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)))
      (euc2BasisFun 0)
  have hF_eq : F = fun u =>
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        (l4Disk_complexMulCLM ((OAIBridge.circlePow N
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
          (euc2BasisFun 0)) := funext fun _ => ContinuousLinearMap.comp_apply _ _ _
  have hRot_cd : ContDiffOn ℝ ∞ (fun u : Euc2 =>
      l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (euc2BasisFun 0)) Ann :=
    l4Seam_cross_contDiffOn_circlePow_rot N hd0
  have hF_cd : ContDiffOn ℝ ∞ F Ann := by
    have hcomp := hNB_cd.comp (contDiffOn_id.prodMk hRot_cd) (fun u hu => ⟨hu, trivial⟩)
    exact hcomp.congr fun u _ => ContinuousLinearMap.comp_apply _ _ _
  have hF_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → F u ≠ 0 := by
    intro u h1 h2
    rw [congrFun hF_eq u]
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    let v := l4Disk_complexMulCLM ((OAIBridge.circlePow N
      (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (euc2BasisFun 0)
    have hv_ne : v ≠ 0 := by
      rw [← norm_pos_iff]; dsimp only [v, l4Disk_complexMulCLM_apply]
      rw [complexToEuc2CLE_A8_norm, norm_mul, unitSphere.unit, one_mul,
        complexToEuc2CLE_A8_symm_norm, show ‖euc2BasisFun 0‖ = 1 by simp [euc2BasisFun]]
      norm_num
    exact l4Seam_euc2_ne_zero_of_det_ne_zero A (hDetPos u h1 h2).ne' hv_ne
  obtain ⟨w, d', R', θ₀, hd_le, hd'_lt, hR'_gt, hR'_le, hθ₀_cd, hθ₀_trig⟩ :=
    l4Seam_annulus_angleLift_with_winding hd0 hd1 hR1 hF_cd hF_ne
  exact ⟨b', D', w, d', R', θ₀, hCoreEq, hRangeCore, hRangeFr, hd_le, hd'_lt, hR'_gt, hR'_le,
    hDetPos, hθ₀_cd, hθ₀_trig⟩

/-- **Zero-Winding Packaging into `SwarmL4ActualPreOutletCap` (`l4Seam_actualPreOutletCap_of_zeroWinding`)**:
Any body/collar-clear, regular, self-transverse, triple-free Level-4 cap attached to a terminal
outlet `t` of Codex #3's `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` whose oriented normal
block satisfies `0 < det A` and vanishing kink-adjusted winding (`w = 0`, i.e.
`e(νD, Φ_col) + 2 s_D k(D) = 0`) is AUTOMATICALLY upgraded to a literal `SwarmL4ActualPreOutletCap`
with ZERO manual `θ₀` construction! -/
theorem l4Seam_actualPreOutletCap_of_zeroWinding
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) {A_int : Set M}
    (t : T.tower.Terminal)
    {b_t : FramedDiskBoundary M OG.obstacleWExt} (D : SmoothCap4D b_t)
    (hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (htransverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hno_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    (hcore_sub_A : range D.disc.core ⊆ A_int)
    (hopenCore_avoid_base : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L))
    (hopenCore_avoid_collar : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_open : IsOpen U_col) (hVcol_open : IsOpen V_col)
    {d R_col ε_col : ℝ} (hd_pos : 0 < d) (hd_lt1 : d < 1) (hR_col_gt1 : 1 < R_col) (hε_col_pos : 0 < ε_col)
    (hann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hcore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    -- Zero-winding condition `e(νD, Φ_col) + 2 s_D k(D) = 0` on the unit circle `S¹`:
    (hZeroWind : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 2 * Real.pi) = α s) ∧
      ∀ s,
        let u : Euc2 := WithLp.toLp 2 ![Real.cos s, Real.sin s]
        let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
        let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
          (l4Disk_complexMulCLM ((OAIBridge.circlePow N
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
        Real.cos (α s) = A_adj (euc2BasisFun 0) 0 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (α s) = A_adj (euc2BasisFun 0) 1 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)) :
    ∃ P_cap : SwarmL4ActualPreOutletCap T A_int t,
      discCoreMap4D P_cap.D.disc = discCoreMap4D D.disc ∧
      range P_cap.D.disc.core = range D.disc.core := by
  -- Extract winding `w` via `l4Seam_annulus_angleLift_with_winding`, and show `w = 0` by comparing
  -- `α` with the continuous lift on `S¹`!
  let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_col}
  have hMaps : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col → D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := fun u h1 h2 => by
    rw [hcore_match u h1 h2]
    exact hΦcol_maps (hann_sub_U ⟨by simpa using h1, by simpa using h2, by simpa using hε_col_pos⟩)
  let W_H : Set Euc4 := D.disc.extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_open.preimage D.disc.contMDiff_extMap.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D.disc.extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hAnn_WH : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => hMaps u hu.1 hu.2
  have hNB_cd := l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  let F : Euc2 → Euc2 := fun u =>
    ((normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)))
      (euc2BasisFun 0)
  have hF_eq : F = fun u =>
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        (l4Disk_complexMulCLM ((OAIBridge.circlePow N
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val)
          (euc2BasisFun 0)) := funext fun _ => ContinuousLinearMap.comp_apply _ _ _
  have hRot_cd : ContDiffOn ℝ ∞ (fun u : Euc2 =>
      l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (euc2BasisFun 0)) Ann :=
    l4Seam_cross_contDiffOn_circlePow_rot N hd_pos
  have hF_cd : ContDiffOn ℝ ∞ F Ann := by
    have hcomp := hNB_cd.comp (contDiffOn_id.prodMk hRot_cd) (fun u hu => ⟨hu, trivial⟩)
    exact hcomp.congr fun u _ => ContinuousLinearMap.comp_apply _ _ _
  have hF_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col → F u ≠ 0 := by
    intro u h1 h2
    rw [congrFun hF_eq u]
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    let v := l4Disk_complexMulCLM ((OAIBridge.circlePow N
      (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (euc2BasisFun 0)
    have hv_ne : v ≠ 0 := by
      rw [← norm_pos_iff]; dsimp only [v, l4Disk_complexMulCLM_apply]
      rw [complexToEuc2CLE_A8_norm, norm_mul, unitSphere.unit, one_mul,
        complexToEuc2CLE_A8_symm_norm, show ‖euc2BasisFun 0‖ = 1 by simp [euc2BasisFun]]
      norm_num
    exact l4Seam_euc2_ne_zero_of_det_ne_zero A (hA_det u h1 h2).ne' hv_ne
  obtain ⟨w, d', R', θ₀, hd_le, hd'_lt, hR'_gt, hR'_le, hθ₀_cd, hθ₀_trig⟩ :=
    l4Seam_annulus_angleLift_with_winding hd_pos hd_lt1 hR_col_gt1 hF_cd hF_ne
  -- Show `w = 0` from `hZeroWind` via `circleParam` constancy on connected `ℝ`!
  obtain ⟨α, hα_cd, hα_per, hα_trig⟩ := hZeroWind
  have hw0 : w = 0 := by
    let γ : ℝ → Euc2 := fun s => WithLp.toLp 2 ![Real.cos s, Real.sin s]
    have hγ_norm : ∀ s, ‖γ s‖ = 1 := fun s => by
      have hsq : ‖γ s‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [γ, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (γ s)]
    have hγ_cont : Continuous γ :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)
    have hγ_mem : ∀ s, γ s ∈ {u : Euc2 | d' < ‖u‖ ∧ ‖u‖ < R'} := fun s =>
      ⟨by rw [hγ_norm s]; exact hd'_lt, by rw [hγ_norm s]; exact hR'_gt⟩
    -- For every `s : ℝ`, `exp(I * (α s - w * s)) = exp(I * θ₀ (γ s))`!
    let Δ : ℝ → ℝ := fun s => (α s - (w : ℝ) * s - θ₀ (γ s)) / (2 * Real.pi)
    have hΔ_cont : Continuous Δ :=
      ((hα_cd.continuous.sub (continuous_const.mul continuous_id)).sub
        (hθ₀_cd.continuousOn.comp_continuous hγ_cont hγ_mem)).div_const _
    have hΔ_one : ∀ s, Circle.exp (2 * Real.pi * Δ s) = 1 := by
      intro s
      have hEq2π : 2 * Real.pi * Δ s = α s - (w : ℝ) * s - θ₀ (γ s) := by
        dsimp only [Δ]; field_simp [Real.pi_ne_zero]
      rw [hEq2π]
      apply Subtype.ext
      change Complex.exp (((α s - (w : ℝ) * s - θ₀ (γ s) : ℝ) : ℂ) * Complex.I) = 1
      have hFpos : 0 < ‖F (γ s)‖ := norm_pos_iff.mpr (hF_ne (γ s) (by rw [hγ_norm s]; exact hd_lt1)
        (by rw [hγ_norm s]; exact hR_col_gt1))
      have hsqF : Real.sqrt (F (γ s) 0 ^ 2 + F (γ s) 1 ^ 2) = ‖F (γ s)‖ := by
        rw [← euc2_norm_sq_expand, Real.sqrt_sq (norm_nonneg _)]
      have hF_exp : complexToEuc2CLE_A8.symm (F (γ s)) =
          (‖F (γ s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I) := by
        obtain ⟨hc, hs⟩ := hα_trig s
        change Real.cos (α s) = F (γ s) 0 / Real.sqrt (F (γ s) 0 ^ 2 + F (γ s) 1 ^ 2) at hc
        change Real.sin (α s) = F (γ s) 1 / Real.sqrt (F (γ s) 0 ^ 2 + F (γ s) 1 ^ 2) at hs
        rw [hsqF] at hc hs
        apply Complex.ext
        · change (Complex.equivRealProdCLM.symm (F (γ s) 0, F (γ s) 1)).re = _
          simp [Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_re, hc, mul_div_cancel₀ _ hFpos.ne']
        · change (Complex.equivRealProdCLM.symm (F (γ s) 0, F (γ s) 1)).im = _
          simp [Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_im, hs, mul_div_cancel₀ _ hFpos.ne']
      let rot : ℂ := (OAIBridge.circlePow (-w)
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm (γ s)))).val
      have hrot_exp : rot = Complex.exp (((-(w : ℝ) * s : ℝ) : ℂ) * Complex.I) := by
        dsimp only [rot]; rw [OAIBridge.circlePow_val]
        have hz : complexToEuc2CLE_A8.symm (γ s) = Complex.exp ((s : ℂ) * Complex.I) := by
          apply Complex.ext
          · change (Complex.equivRealProdCLM.symm (γ s 0, γ s 1)).re = _
            rw [Complex.exp_ofReal_mul_I_re]
            simp [Complex.equivRealProdCLM_symm_apply, γ, Complex.cos_ofReal_re]
          · change (Complex.equivRealProdCLM.symm (γ s 0, γ s 1)).im = _
            rw [Complex.exp_ofReal_mul_I_im]
            simp [Complex.equivRealProdCLM_symm_apply, γ, Complex.sin_ofReal_re]
        have hrad : (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm (γ s))).val =
            Complex.exp ((s : ℂ) * Complex.I) := by
          simp [OAI.DifferentialTopology.radialDirection, OAI.DifferentialTopology.normalize, hz]
        change ((OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm (γ s))).val) ^ (-w) = _
        rw [hrad, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      let G := l4Disk_complexMulCLM rot (F (γ s))
      have hG_norm : ‖G‖ = ‖F (γ s)‖ := by
        dsimp only [G, l4Disk_complexMulCLM_apply]
        rw [complexToEuc2CLE_A8_norm, norm_mul, hrot_exp, Complex.norm_exp_ofReal_mul_I, one_mul,
          complexToEuc2CLE_A8_symm_norm]
      have hsqG : Real.sqrt (G 0 ^ 2 + G 1 ^ 2) = ‖F (γ s)‖ := by
        rw [← euc2_norm_sq_expand, Real.sqrt_sq (norm_nonneg _), hG_norm]
      have hG_exp : complexToEuc2CLE_A8.symm G =
          (‖F (γ s)‖ : ℂ) * Complex.exp ((θ₀ (γ s) : ℂ) * Complex.I) := by
        obtain ⟨hc, hs⟩ := hθ₀_trig (γ s) (hγ_mem s).1 (hγ_mem s).2
        change Real.cos (θ₀ (γ s)) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) at hc
        change Real.sin (θ₀ (γ s)) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) at hs
        rw [hsqG] at hc hs
        apply Complex.ext
        · change (Complex.equivRealProdCLM.symm (G 0, G 1)).re = _
          simp [Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_re, hc, mul_div_cancel₀ _ hFpos.ne']
        · change (Complex.equivRealProdCLM.symm (G 0, G 1)).im = _
          simp [Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_im, hs, mul_div_cancel₀ _ hFpos.ne']
      have hG_eq : complexToEuc2CLE_A8.symm G = rot * complexToEuc2CLE_A8.symm (F (γ s)) := by
        dsimp only [G, l4Disk_complexMulCLM_apply]; exact complexToEuc2CLE_A8.symm_apply_apply _
      rw [hG_exp, hrot_exp, hF_exp] at hG_eq
      have hNorm_ne : (‖F (γ s)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFpos.ne'
      have hexp_eq : Complex.exp ((θ₀ (γ s) : ℂ) * Complex.I) =
          Complex.exp (((α s - (w : ℝ) * s : ℝ) : ℂ) * Complex.I) := by
        apply mul_left_cancel₀ hNorm_ne
        calc (‖F (γ s)‖ : ℂ) * Complex.exp ((θ₀ (γ s) : ℂ) * Complex.I)
            = Complex.exp (((-(w : ℝ) * s : ℝ) : ℂ) * Complex.I) *
                ((‖F (γ s)‖ : ℂ) * Complex.exp ((α s : ℂ) * Complex.I)) := hG_eq
          _ = (‖F (γ s)‖ : ℂ) * (Complex.exp (((-(w : ℝ) * s : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((α s : ℂ) * Complex.I)) := by ring
          _ = (‖F (γ s)‖ : ℂ) * Complex.exp (((α s - (w : ℝ) * s : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have hsub_exp : Complex.exp (((α s - (w : ℝ) * s - θ₀ (γ s) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((α s - (w : ℝ) * s : ℝ) : ℂ) * Complex.I) *
            (Complex.exp ((θ₀ (γ s) : ℂ) * Complex.I))⁻¹ := by
        rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsub_exp, ← hexp_eq, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    -- `Δ` is continuous and takes values in `ℤ` (since `Circle.exp (2π Δ s) = 1`), hence constant on `ℝ`!
    have hΔ_int : ∀ s, ∃ k : ℤ, Δ s = (k : ℝ) := fun s => by
      have h1 : Complex.exp (((2 * Real.pi * Δ s : ℝ) : ℂ) * Complex.I) = 1 :=
        congrArg Subtype.val (hΔ_one s)
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hk' : (((2 * Real.pi * Δ s : ℝ) : ℂ)) * Complex.I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc] using hk
      have hEqR : 2 * Real.pi * Δ s = (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
      exact ⟨k, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)⟩
    have hΔ_const : Δ (2 * Real.pi) = Δ 0 := by
      by_contra hne
      obtain ⟨k0, hk0⟩ := hΔ_int 0
      have hmid : ∃ y ∈ Set.Icc (min (Δ 0) (Δ (2 * Real.pi))) (max (Δ 0) (Δ (2 * Real.pi))),
          ∀ k : ℤ, y ≠ (k : ℝ) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(k0 : ℝ) - 1 / 2, ⟨?_, ?_⟩, fun k hk => ?_⟩
          · obtain ⟨k1, hk1⟩ := hΔ_int (2 * Real.pi)
            have hltZ : k1 < k0 := by exact_mod_cast (show (k1 : ℝ) < (k0 : ℝ) by linarith)
            have : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hltZ
            rw [min_eq_right hlt.le]; linarith
          · rw [max_eq_left hlt.le]; linarith
          · have h2 : (2 * k : ℤ) = 2 * k0 - 1 := by
              exact_mod_cast (by linarith : (2 * (k : ℝ)) = 2 * (k0 : ℝ) - 1)
            omega
        · refine ⟨(k0 : ℝ) + 1 / 2, ⟨?_, ?_⟩, fun k hk => ?_⟩
          · rw [min_eq_left hgt.le]; linarith
          · obtain ⟨k1, hk1⟩ := hΔ_int (2 * Real.pi)
            have hgtZ : k0 < k1 := by exact_mod_cast (show (k0 : ℝ) < (k1 : ℝ) by linarith)
            have : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgtZ
            rw [max_eq_right hgt.le]; linarith
          · have h2 : (2 * k : ℤ) = 2 * k0 + 1 := by
              exact_mod_cast (by linarith : (2 * (k : ℝ)) = 2 * (k0 : ℝ) + 1)
            omega
      obtain ⟨y, hyI, hyN⟩ := hmid
      have hIcc : Set.Icc (min (Δ 0) (Δ (2 * Real.pi))) (max (Δ 0) (Δ (2 * Real.pi))) ⊆
          Δ '' Set.Icc 0 (2 * Real.pi) := by
        rcases le_total (Δ 0) (Δ (2 * Real.pi)) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          exact intermediate_value_Icc (by positivity) hΔ_cont.continuousOn
        · rw [min_eq_right hle, max_eq_left hle]
          exact intermediate_value_Icc' (by positivity) hΔ_cont.continuousOn
      obtain ⟨s, -, hs⟩ := hIcc hyI
      obtain ⟨k, hk⟩ := hΔ_int s
      exact hyN k (hs.symm.trans hk)
    have hγ_2pi : γ (2 * Real.pi) = γ 0 := by
      ext i; fin_cases i <;> simp [γ, Real.cos_two_pi, Real.sin_two_pi]
    have hα_2pi : α (2 * Real.pi) = α 0 := by simpa using hα_per 0
    dsimp only [Δ] at hΔ_const
    rw [hα_2pi, hγ_2pi] at hΔ_const
    have hdiff : α 0 - (w : ℝ) * (2 * Real.pi) - θ₀ (γ 0) = α 0 - (w : ℝ) * 0 - θ₀ (γ 0) :=
      (div_left_inj' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hΔ_const
    have hwR : (w : ℝ) = 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast hwR
  -- Since `w = 0`, `circlePow (-0) _ = 1`, so `θ₀` satisfies `SwarmL4ActualPreOutletCap` verbatim!
  have hG_id : ∀ u : Euc2, l4Disk_complexMulCLM ((OAIBridge.circlePow (-w)
      (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u) = F u := by
    intro u; subst hw0
    rw [neg_zero, OAIBridge.circlePow_zero, l4Disk_complexMulCLM_apply]
    change complexToEuc2CLE_A8 (1 * complexToEuc2CLE_A8.symm (F u)) = F u
    rw [one_mul, complexToEuc2CLE_A8.apply_symm_apply]
  refine ⟨{
    b_t := b_t
    D := D
    dp_open := hdp_open
    transverse := htransverse
    no_triple := hno_triple
    core_sub_A := hcore_sub_A
    openCore_avoid_base := hopenCore_avoid_base
    openCore_avoid_collar := hopenCore_avoid_collar
    U_col := U_col
    V_col := V_col
    Φ_inv := Φ_inv
    Ucol_open := hUcol_open
    Vcol_open := hVcol_open
    d := d'
    R_col := R'
    ε_col := ε_col
    d_pos := lt_of_lt_of_le hd_pos hd_le
    d_lt1 := hd'_lt
    R_col_gt1 := hR'_gt
    ε_col_pos := hε_col_pos
    ann_sub_U := fun q hq => hann_sub_U ⟨lt_of_le_of_lt hd_le hq.1, lt_of_lt_of_le hq.2.1 hR'_le, hq.2.2⟩
    Φcol_cd := hΦcol_cd
    Φcol_bij := hΦcol_bij
    Φcol_maps := hΦcol_maps
    Φinv_cd := hΦinv_cd
    Φ_left := hΦ_left
    Φ_right := hΦ_right
    core_match := fun u h1 h2 => hcore_match u (lt_of_le_of_lt hd_le h1) (lt_of_lt_of_le h2 hR'_le)
    θ₀ := θ₀
    A_det := fun u h1 h2 => hA_det u (lt_of_le_of_lt hd_le h1) (lt_of_lt_of_le h2 hR'_le)
    θ₀_cd := hθ₀_cd
    θ₀_cos := fun u h1 h2 => by
      have h := (hθ₀_trig u h1 h2).1
      simpa only [hG_id u] using h
    θ₀_sin := fun u h1 h2 => by
      have h := (hθ₀_trig u h1 h2).2
      simpa only [hG_id u] using h
  }, rfl, rfl⟩

/-- **Master Flagship Reduction (`l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches`)**:
Reduces literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` (and hence via
`hP1B_v3_of_separatedGeometricTowerAssembly_v2`, frozen `hP1B_v3`!) directly on top of Codex #3's
**already-proved** Item 1 (`swarm_exists_actual_rerooted_threeLevel`) to purely finite-shell
even/odd within-band Level-4 pre-cap batches — with ZERO `openA` seam obstruction, ZERO
`SwarmLevel4OutletDisk`, ZERO `balanced = 0`, ZERO collar-germ matching, and ZERO `U_mod`/`V_t`/`Ω`! -/
theorem l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches
    (hBatches :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (_hNlf : LocallyFinite N₀)
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k),
          ∃ (A_int : OG.κ → Set M)
            (D_o : ∀ k, (T k).tower.Terminal → ambientSelfMap)
            (P_cap : ∀ k (t : (T k).tower.Terminal), SwarmL4ActualPreOutletCap (T k) (A_int k) t),
            (∀ k, IsOpen (A_int k)) ∧
            (∀ k, A_int k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, (T k).Φ '' ((T k).tower.support ∪ (T k).L) ⊆ A_int k) ∧
            (∀ k t, DiffeoOn (D_o k t) (zeroSlice closedUnitDisk)) ∧
            (∀ k t, SameBoundaryGerm (D_o k t) ((T k).tower.terminalBoundary t).chart) ∧
            (∀ k t, Disjoint (D_o k t '' zeroSlice (Metric.ball (0 : ℂ) 1)) ((T k).tower.support ∪ (T k).L)) ∧
            (∀ k, Pairwise fun t₁ t₂ =>
              Disjoint (D_o k t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
                (D_o k t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1))) ∧
            (∀ k, Pairwise fun t₁ t₂ =>
              Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
                (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2)) ∧
            (∀ k, swarmL4ActualPreCarrier (T k) (P_cap k) ⊆
              r ⁻¹' sepShellBand ε_T (l4SeamShell ε_T OG k)) ∧
            (∀ (q : ℕ) (k l : OG.κ),
              l4SeamShell ε_T OG k = 2 * q → l4SeamShell ε_T OG l = 2 * q → k ≠ l →
              Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k))
                (swarmL4ActualPreCarrier (T l) (P_cap l))) ∧
            (∀ (q : ℕ) (k l : OG.κ),
              l4SeamShell ε_T OG k = 2 * q + 1 →
              (l4SeamShell ε_T OG l = 2 * q ∨ l4SeamShell ε_T OG l = 2 * q + 2) →
              Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k))
                (swarmL4ActualPreCarrier (T l) (P_cap l))) ∧
            (∀ (q : ℕ) (k l : OG.κ),
              l4SeamShell ε_T OG k = 2 * q + 1 →
              (l4SeamShell ε_T OG l = 2 * q + 1 ∨ l4SeamShell ε_T OG l = 2 * q + 3) → k ≠ l →
              Disjoint (swarmL4ActualPreCarrier (T k) (P_cap k))
                (swarmL4ActualPreCarrier (T l) (P_cap l)))) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  -- Step 1: Obtain Codex #3's ALREADY-PROVED Item 1 re-rooted 3-level charts for EVERY `k : OG.κ`!
  let T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k := fun k =>
    Classical.choice (swarm_exists_actual_rerooted_threeLevel E hGW_sub hGW_int hN₀_disj hPair k)
  -- Step 2: Run the 2-round even/odd adaptive `r`-shell cross-index assembly!
  obtain ⟨A_int, D_o, P_cap, hAo, hAsub, hCh, hDd, hDg, hDav, hDp, hCP, hBand, hEv, hOE, hOO⟩ :=
    hBatches ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T
  exact l4Seam_evenOdd_crossIndex_assembly hGW_sub E.N_sep_sup E.N_sep_lf T A_int hAo hAsub hCh
    D_o hDd hDg hDav hDp P_cap hCP hBand hEv hOE hOO

end FiniteBatchAndPackaging

#print axioms l4Seam_openRoom_threeLevelBase_impossible
#print axioms l4Seam_build_level4Only_of_preCaps
#print axioms l4Seam_splitAssembly_of_preCarriers
#print axioms l4Seam_P1B_assembly_of_splitCoreSeam
#print axioms l4Seam_hP1B_v3_of_splitCoreSeam
#print axioms l4Seam_level4_controlRadius_shell_bounds
#print axioms l4Seam_small_set_subset_sepShellBand_of_le_div20
#print axioms l4Seam_level4_shell_fiber_finite
#print axioms l4Seam_preCarrier_pairwise_of_shell_neighbors
#print axioms l4Seam_evenOdd_crossIndex_assembly
#print axioms l4Seam_finiteBatch_separate
#print axioms l4Seam_finiteBatch_properThin
#print axioms l4Seam_orient_and_extract_winding
#print axioms l4Seam_actualPreOutletCap_of_zeroWinding
#print axioms l4Seam_coreSurgerySeam_of_evenOdd_finiteBatches

end Poincare4DModern.Core
