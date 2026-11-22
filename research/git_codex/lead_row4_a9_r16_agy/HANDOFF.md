# HANDOFF — LEAD-R16-AGY-A9 (`a9Target` via one-sided Row 3 rounding, Decision D6)

**Scope:** `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_row4_a9_r16_agy`
**Prefix:** `A9A` | **Audit:** `A9AAudit` (`A9AAudit-001.json`, `exit_code=0`, `A9A_AUDIT_PASS OWNED 325 CLOSURE 88833 AXIOMS [propext, Quot.sound, Classical.choice]`, zero two-sided `CompressionNormalTube` deps, zero `sorry`/`unsafe`/`partial`).

---

## 1. Executive Summary of Targets

| Target | Status | Key Compiled Theorems & Modules |
|---|---|---|
| **T1** (`LANE_STATUS.md` + D6 survival verdict) | **DONE** | `LANE_STATUS.md`; **compiled refutation** in `A9AHandleBoundary` + `A9ARefute`: `row3Geometry_isEmpty_of_port`, `not_torusTransverseOnceTarget`, `not_a9_of_tower`, `not_a9Target_of_exists_tower` |
| **T2** (Remove radius-7/8 cap fold + verified rank 2 on native atlas window + composed relative homotopy) | **DONE** | `A9AUnfoldProfile`, `A9AUnfoldRead`, `A9AUnfoldCap`, `A9AUnfoldSphere`, `A9AUnfoldChartRank`: `unfoldR12_deriv_ne_zero`, `unfoldedRoundingRead_rank_two`, `pushedRoundingRead_rank_two`, `row3UnfoldedRoundedFromOriginal`, `row3UnfoldedRoundedFromInward`, `row3UnfoldedRounded_from_compression`, `row3UnfoldedRounded_meridian`, `nativeChart_unfolded_smooth_and_rank_two`, `nativeChart_cutoff_rank_two` |
| **T3** (Globalise over finitely many windows + prove or reduce repaired Row 3 / A9 targets) | **REDUCED** | `A9AGlobalWindows`: `inwardTorus`, `inwardTorus_homotopic_torus`, `Row3GeometryInward`, `a9_finite_windows_of_unfolded`, `a9_transverse_step_from_unfolded`, `Row3WhitneyDualInward.toOutput`, `torusCompressionBridgeTargetInward_of_parts`, `a9TargetInward_of_parts` |

---

## 2. T1 Finding — Frozen `Row3Geometry` / `torusTransverseOnceTarget` / `a9Target` Are Refuted

Even without `CompressionNormalTube`, frozen `Poincare4D.Thm51Rows34.R2.Row3Geometry Q` (`R34Row3R2.lean:57–71`) is **provably empty** whenever `Nonempty (PortIndex Q 1)` (in particular for all `LowNonterminal Q 2`):

- **Offending clauses:** `Row3Geometry.charts : OrientedCharts FourSpace (Handle T)` (l. 58), `torus_eq` pinning `torus a` to `distinguishedTorus T 2 1` (l. 67), `torus_immersion` (l. 68), `torus_regular` (l. 69).
- **Compiled proof (`A9AHandleBoundary`, `A9ARefute`):**
  1. `row3Rim_exists_misses_attach` yields a resident torus point on `∂(NodeHandle Q 1 a.1)` with `‖y.1‖ < outerRadius`, `‖y.2‖ = normalRadius`.
  2. `cap_mem_boundary_of_normal` (`A9AHandleBoundary`) proves `ActualTreeRegions.cap` maps it onto `∂(Handle Q)` (`row3Torus_mem_handleBoundary`).
  3. `handle_no_open_chart_at_boundary` (via `invariance_of_domain_isOpen_image_of_finrank_eq`) shows no `OpenPartialHomeomorph (Handle Q) FourSpace` contains a point of `∂(Handle Q)`.
  4. Therefore `row3Geometry_isEmpty_of_port`, `not_torusTransverseOnceTarget : ¬ torusTransverseOnceTarget`, `not_a9_of_tower` (every pinned `GeometricTower Q 2` contradicts the body of `a9Target`), and `not_a9Target_of_exists_tower`. Frozen `torusCompressionBridgeTarget` is **vacuously true** (non-informative).
- **Downstream lead alert:** `ImmersedCleanCollar.torus_immersion` (`R34Row4R2.lean:182`) and `PortCollar.torus_immersion` (`R4DStatements.lean:300`) share the exact same `∂(Handle Q)` obstruction at depth 3.
- **Minimal consumer-preserving repair (`A9AGlobalWindows.Row3GeometryInward`):**
  Change **only** `Row3Geometry.torus_eq` to place `torus a` at `inwardTorus T torus_radius _ a` for `torus_radius ∈ Ioo (2/3) 1` inside `row3InwardStripMap` (radially homotopic to `R.torus a.1 a.2` via `inwardTorus_homotopic_torus`, strictly inside `interior (Handle T)`). Zero changes to `Row3WhitneyDual`, `MovedCores`, `lemma31Target`, `towerNeighbourhoodTarget`, or `theorem41Strong_of`.

---

## 3. T2 Construction — Unfolding the Radius-7/8 Cap Fold with Verified Native-Chart Rank 2

- **Smooth non-folding collar (`A9AUnfoldProfile`):** Replaces the folded 1D radial turn-around `1 - min (ρ - 3/4) (1 - ρ)` on `ρ ∈ [3/4, 7/8]` with a 4-quarter `C^∞` curve `(unfoldR1 ρ, unfoldR2 ρ) ∈ [5/8, 1] × [1, 5/4] ⊂ row3InwardStrip` agreeing with `(1, 1)` at `ρ = 3/4` and `(ρ, 1)` for `ρ ≥ 7/8`. On every quarter, one coordinate is affine with nonzero slope, yielding `unfoldR12_deriv_ne_zero : ∀ ρ, deriv unfoldR1 ρ ≠ 0 ∨ deriv unfoldR2 ρ ≠ 0`.
- **Unified smooth rank-2 read (`A9AUnfoldRead`):** `unfoldedRoundingRead β δ b : ℝ × ℝ → ℂ × ℂ` agrees identically with `inwardRoundingRead` on `s ≤ 1/7` (`unfoldedRoundingRead_eq_inward`), stays inside `row3InwardStrip` for `s ≤ 1/3`, and has injective full derivative (`unfoldedRoundingRead_rank_two`) at **every** `(θ, s)` with `s ≤ 1/3` — crossing both the seam `s = 0` and the radius-7/8 cut-off `s = 1/7`. Also proved for the inward-pushed read `pushedRoundingRead_rank_two`.
- **Fold-free sphere and composed relative homotopies (`A9AUnfoldCap`, `A9AUnfoldSphere`):** Builds `row3UnfoldedCollared` (preserving original torus and phase mark) and `row3UnfoldedRounded` on the literal `CylinderSphere`, with boundary-fixed relative homotopies `row3UnfoldedRoundedFromOriginal` (fixing `TorusCompression.piece true`), `row3UnfoldedRoundedFromInward` (composing directly with `row3InwardRoundedFromOriginal`), `row3UnfoldedRounded_from_compression` (literal `Row3WhitneyDual.from_compression` type), and exact meridian evaluation `row3UnfoldedRounded_meridian` for all `s ∈ [-δ, 1/3]`.
- **Native atlas window rank 2 (`A9AUnfoldChartRank`):** Defines the global `C^∞` stereographic chart read `chartUnfoldedRead p β δ b = roundUnfoldedRead β δ b ∘ chartToRound p` in the literal `compressionChartAt p` window (with `chartToRound_eq`) and proves `nativeChart_unfolded_smooth_and_rank_two` and `nativeChart_cutoff_rank_two` (`s₀ = 1/7`, `ρ = 7/8`) via the 2D→2D→4D chain rule and rank-nullity.

---

## 4. T3 Globalisation & Remaining Named Open Obligations (`A9AGlobalWindows`)

- **Proved GPL window globalisation:** `a9_finite_windows_of_unfolded` (via `compactWindow_holds`) supplies simultaneous finite GPL windows covering `univ : Set CylinderSphere` and every proper extended core preimage `E.core b ⁻¹' L`; `a9_transverse_step_from_unfolded` (via `globalDiskTransversality_holds`) runs the native isotopy while preserving `from_compression` to `(R.compression a.1 a.2).sphere`.
- **Compiled reductions:** `torusCompressionBridgeTargetInward_of_parts` and `a9TargetInward_of_parts` (using `r2_row3OutputTarget_holds`, T2 `row3UnfoldedRounded_from_compression`, and `R4DAssembly.pairing_of_whitneyPaired`) reduce the repaired Row 3 / A9 targets cleanly to three named open obligations:
  1. `A9A.CompatibleInwardGeometryTarget`: compatible `OrientedCharts FourSpace (Handle Q)` + proper rank-2 `NormalCrossings` parametrization of `extendedCoreSet Q a` meeting `inwardTorus` transversely once.
  2. `A9A.CapInteriorSmoothingTarget`: smooth rank-2 regularization of the continuous `Classical.choose` cap interior on `‖z‖ ≤ 3/4`, matching the unfolded collar smoothly across `‖z‖ = 3/4`.
  3. `A9A.ParallelCapWhitneyPairingTarget`: simultaneous GPL transversality over all `b : PortIndex Q 1` plus parallel-cap normal push-off and Whitney pairing via `R.dualCap`.

---

## 5. Official Build Receipts (All 9 Modules `exit_code=0`, ≤ 300 Lines)

| Module | Lines | Official Receipt | Attempts | Exit |
|---|---:|---|---:|---:|
| `A9AHandleBoundary` | 205 | `build/A9AHandleBoundary-002.json` | 2/3 | 0 |
| `A9ARefute` | 234 | `build/A9ARefute-001.json` | 1/3 | 0 |
| `A9AUnfoldProfile` | 244 | `build/A9AUnfoldProfile-002.json` | 2/3 | 0 |
| `A9AUnfoldRead` | 255 | `build/A9AUnfoldRead-001.json` | 1/3 | 0 |
| `A9AUnfoldCap` | 300 | `build/A9AUnfoldCap-001.json` | 1/3 | 0 |
| `A9AUnfoldSphere` | 289 | `build/A9AUnfoldSphere-001.json` | 1/3 | 0 |
| `A9AUnfoldChartRank` | 299 | `build/A9AUnfoldChartRank-001.json` | 1/3 | 0 |
| `A9AGlobalWindows` | 257 | `build/A9AGlobalWindows-001.json` | 1/3 | 0 |
| `A9AAudit` | 158 | `build/A9AAudit-001.json` | 1/3 | 0 |
